"""Advisory measurements of preserved attempts; never invokes model roles.

One row is one external generator call. Missing verdicts, generator exceptions,
None, unknowns and interrupted batches remain visible. Coverage uses only
confirmed-valid inputs, in original order, retaining duplicates. No gate.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.cedar.rust_replay import parse, select_groups

PREMISES = {'WfSchema', 'ActionSchemaToRequestTypes', 'SchemaToEnvironments',
            'WfCedarType', 'HasType'}


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def canonical(text):
    """Constructor tree, including all seven fields; never just Rust payload."""
    return json.dumps(parse(text), ensure_ascii=True, separators=(',', ':'))


def jsonl(path):
    with Path(path).open() as stream:
        for line in stream:
            yield json.loads(line)


def observe_batch(batch, requested_attempts, *, attempt_budget=None, valid_target=None):
    """Bounded replay of recorded external attempts, with strict verdict binding.

    Reaching valid_target stops the selected prefix; otherwise at most the
    attempt_budget (default requested_attempts) is consumed. Missing rows are
    explicitly unobserved, not silently counted as None or invalid.
    """
    if requested_attempts <= 0 or (attempt_budget is not None and attempt_budget <= 0):
        raise ValueError('positive finite attempt limits are required')
    if valid_target is not None and valid_target <= 0:
        raise ValueError('positive valid target required')
    budget = requested_attempts if attempt_budget is None else attempt_budget
    if budget > requested_attempts:
        raise ValueError('budget exceeds recorded requested attempts')
    verdicts = {}
    verdict_path = batch / 'verdicts.jsonl'
    for v in jsonl(verdict_path) if verdict_path.exists() else []:
        if v['id'] in verdicts:
            raise ValueError('duplicate verdict id')
        verdicts[v['id']] = v
    counts, seen, valid, selected = Counter(), set(), [], []
    raw = batch / 'raw-attempts.jsonl'
    raw_status = {}
    if raw.exists():
        for i, row in enumerate(jsonl(raw)):
            if row['attempt'] != i:
                raise ValueError('non-contiguous raw attempts')
            raw_status[i] = row.get('status')
    attempts_path = batch / 'attempts.jsonl'
    rows = list(jsonl(attempts_path)) if attempts_path.exists() else []
    if raw_status and len(raw_status) < len(rows):
        raise ValueError('normalized attempts exceed raw calls')
    for i in range(len(rows), len(raw_status)):
        rows.append({'id': '__raw_only_' + str(i), 'attempt': i, 'input_coq': None,
                     'status': raw_status[i], 'raw_only': True})
    ledger_path = batch / 'attempt-events.jsonl'
    events = {}
    if ledger_path.exists():
        for event in jsonl(ledger_path):
            i, kind = event['attempt'], event['event']
            if kind == 'started':
                if i != len(events): raise ValueError('duplicate/non-contiguous call start')
                events[i] = kind
            elif kind in {'finished','raised'} and events.get(i) == 'started':
                events[i] = kind
            else: raise ValueError('invalid external-call ledger')
        if len(events) < len(rows): raise ValueError('attempt result without recorded start')
        for i in range(len(rows), len(events)):
            rows.append({'id':'__started_only_'+str(i),'attempt':i,'input_coq':None,
                         'status':'error' if events[i]=='raised' else 'interrupted','raw_only':True})
    if len(rows) > requested_attempts:
        raise ValueError('more rows than requested attempts')
    for i, row in enumerate(rows):
        if row['id'] in seen or row.get('attempt', i) != i:
            raise ValueError('duplicate or non-contiguous attempt')
        seen.add(row['id'])
    if set(verdicts) - seen:
        raise ValueError('orphan verdict')
    for row in rows[:budget]:
        if valid_target is not None and len(valid) >= valid_target:
            break
        i = len(selected)
        selected.append(row)
        v = verdicts.get(row['id'])
        status = raw_status.get(i, row.get('status'))
        if status == 'interrupted':
            outcome = 'interrupted'
        elif status is not None and status not in {'generated','discard','none','no_generation'}:
            outcome = 'generation_failed'
        elif row.get('raw_only') and status == 'generated':
            outcome = 'unjudged'
        elif row.get('input_coq') is None:
            if v is not None and v.get('overall') != 'no_generation':
                raise ValueError('None has nonempty verdict')
            outcome = 'none'
        elif v is None:
            outcome = 'unjudged'
        else:
            if v.get('input_sha256') != digest(row['input_coq']):
                raise ValueError('verdict/input hash mismatch')
            p = v.get('premises', {})
            expected = ('invalid' if 'invalid' in p.values() else 'valid'
                        if set(p) == PREMISES and set(p.values()) == {'valid'} else 'unknown')
            if not set(p.values()) <= {'valid', 'invalid', 'unknown'} or v.get('overall') != expected:
                raise ValueError('inconsistent original-premise verdict')
            outcome = expected
        counts[outcome] += 1
        if outcome == 'valid':
            valid.append({'row': row, 'verdict': v, 'canonical': canonical(row['input_coq'])})
    observed = len(selected)
    target_met = valid_target is not None and len(valid) >= valid_target
    missing = 0 if target_met else max(0, budget - observed)
    counts = {key: counts[key] for key in
              ('valid', 'invalid', 'unknown', 'none', 'generation_failed', 'unjudged', 'interrupted')}
    counts['unobserved'] = missing
    assert sum(counts.values()) == observed + missing
    result = {'status': 'target_reached' if target_met else 'completed' if not missing else 'interrupted',
              'requested_attempts': requested_attempts, 'attempt_cap': budget,
              'observed_external_attempts': observed, 'counts': counts,
              'confirmed_valid_ratio': len(valid) / observed if observed else None,
              'accuracy_denominator': 'observed external attempts; None/failure/unknown/unjudged included',
              'complete_comparison': not missing and not counts['interrupted'],
              'external_call_starts_recorded': ledger_path.exists(),
              'in_flight_limit': None if ledger_path.exists() else 'historical result rows do not record an unfinished in-flight call',
              'valid_target': valid_target, 'valid_target_reached': target_met if valid_target else None,
              'distinct_valid_inputs': len({v['canonical'] for v in valid}),
              'distinct_identity': 'parsed constructor tree of all seven Original.Input fields',
              'selected_attempt_ids': [r['id'] for r in selected]}
    return result, valid


def historical(source, rust_summary):
    summary = json.loads((source / 'summary.json').read_text())
    groups, seeds = select_groups(summary, 'all-versions')
    rust = json.loads(rust_summary.read_text())
    rm = rust['manifest']
    if Path(rm['source']).resolve() != source.resolve() or rm['seeds'] != seeds:
        raise ValueError('Rust replay source or seed split differs')
    if rm['source_summary_sha256'] != digest((source / 'summary.json').read_text()):
        raise ValueError('source summary differs from Rust replay')
    matched = rm['matched_valid_inputs']
    report = {'status': 'historical_remeasurement_analysis', 'new_generation': False,
              'source': str(source), 'source_summary_sha256': rm['source_summary_sha256'],
              'seeds': seeds, 'size': 2, 'equal_valid_per_seed': matched,
              'rule_coverage': {'status': 'unmeasured', 'reason':
                  'verdict tags contain no rule events; export checked witness bodies with rule_trace.py; '
                  'do not infer specification rules from input shapes or Rust branches'},
              'rust_source': str(rust_summary), 'targets': {}}
    for run, version, reference in groups:
        key = 'P0' if run == 'P0' else run + '-' + version
        base = source / 'baseline-property/.runs' if run == 'P0' else source / run / 'staged-property/.runs'
        stats = {'per_seed': {}, 'fixed_attempts': {}, 'equal_valid': {}}
        all_inputs, matched_inputs, counts = set(), set(), Counter()
        for seed in seeds:
            batch = base / f'benchmark-{version}-{seed}'
            cohort = rm['cohorts'][f'{run}-{version}-{seed}']
            for name in ('attempts', 'verdicts'):
                if digest((batch / (name + '.jsonl')).read_text()) != cohort[name + '_sha256']:
                    raise ValueError('historical input/verdict differs from Rust replay')
            fixed, valid = observe_batch(batch, 10000)
            equal, selected = observe_batch(batch, 10000, valid_target=matched)
            if not fixed['complete_comparison'] or not equal['valid_target_reached']:
                raise ValueError('incomplete historical batch / matched cohort')
            if fixed['counts']['valid'] != reference['per_seed'][str(seed)]['confirmed_valid']:
                raise ValueError('historical summary/verdict differs')
            for result in (fixed, equal):
                result.pop('selected_attempt_ids')
            stats['per_seed'][str(seed)] = {'fixed_attempts': fixed, 'equal_valid': equal}
            all_inputs.update(v['canonical'] for v in valid)
            matched_inputs.update(v['canonical'] for v in selected)
            counts.update(fixed['counts'])
        stats['fixed_attempts'] = {'external_attempts': 10000 * len(seeds), 'counts': dict(counts),
            'confirmed_valid_ratio': counts['valid'] / (10000 * len(seeds)),
            'distinct_valid_inputs': len(all_inputs)}
        stats['equal_valid'] = {'valid_inputs': matched * len(seeds), 'distinct_valid_inputs': len(matched_inputs)}
        for budget, dest in [('outer-10000', 'fixed_attempts'), ('equal-valid', 'equal_valid')]:
            scopes = rust['budgets'][budget][key]['scopes']
            stats[dest]['rust_branch_coverage'] = {scope: {name: value for name, value in s.items()
                if name in {'total', 'union_count', 'mean_covered', 'mean_percent'}} for scope, s in scopes.items()}
        report['targets'][key] = stats
    return report


def role_costs(root):
    """Read actual call records, including failed/no_candidate/not_run calls."""
    calls, excluded = [], []
    for path in sorted(root.rglob('result.json')):
        value = json.loads(path.read_text())
        if 'cost' not in value:
            continue
        cost = value['cost']
        role = value.get('manifest', {}).get('role', value.get('role', path.parent.name))
        if role not in {'reformulator', 'prover'}:
            excluded.append({'path':str(path),'role':role})
            continue
        calls.append({'path': str(path), 'role': role,
                      'execution_status': value.get('execution_status'), 'outcome': value.get('answer', {}).get('status') if isinstance(value.get('answer'), dict) else value.get('outcome'),
                      'cost': cost})
    state_path = root / 'state.json'
    not_run = []
    if state_path.exists():
        state = json.loads(state_path.read_text())
        for run, record in state.get('runs', {}).items():
            for attempt in record.get('attempts', []):
                for role, key in [('reformulator','reformulation_cost'),('prover','proof_cost')]:
                    cost = attempt.get(key)
                    if cost and cost.get('status') == 'not_run':
                        not_run.append({'run':run,'attempt':attempt['id'],'role':role,'cost':cost})
    return {'not_run': not_run, 'excluded_non_role_records': excluded, 'calls': calls, 'wall_definition' : 'role CLI start to termination, including tool waits; excludes inspection/benchmark',
            'missing_wall_time': sum(c['cost'].get('wall_seconds') is None and
                                     c['cost'].get('status') != 'not_run' for c in calls),
            'historical_inference': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='command', required=True)
    p = subs.add_parser('history')
    p.add_argument('--source', type=Path, required=True)
    p.add_argument('--rust-summary', type=Path, required=True)
    p = subs.add_parser('batch')
    p.add_argument('batch', type=Path)
    p.add_argument('--attempts', type=int, required=True)
    p.add_argument('--attempt-cap', type=int)
    p.add_argument('--valid-target', type=int)
    p = subs.add_parser('roles')
    p.add_argument('root', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error('output already exists')
    if args.command == 'history':
        value = historical(args.source, args.rust_summary)
    elif args.command == 'batch':
        value, _ = observe_batch(args.batch, args.attempts, attempt_budget=args.attempt_cap, valid_target=args.valid_target)
    else:
        value = role_costs(args.root)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x') as stream:
        json.dump(value, stream, indent=2)
        stream.write('\n')


if __name__ == '__main__':
    main()
