"""Export specification-constructor observations from checked positive witnesses.

Draft coverage meaning: constructors syntactically present in the body of one
independent positive proof, across the fixed Spec's Prop constructors. This is
witness coverage, not all applicable rules, reachability, generator paths or Rust
coverage. Transparent helper constants are not recursively unfolded; their use
is reported as a limit. Exports are optional observations, never gates.
"""
import argparse
import hashlib
import json
from pathlib import Path
from collections import defaultdict
import re
import subprocess
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.cedar.syntax import candidate_commands, code_only, split_top
from scripts.cedar.observe import jsonl

ROOT = Path(__file__).resolve().parents[2]
IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9']*\Z")


def rule_catalog(source):
    rules = {}
    for command in candidate_commands(code_only(source)):
        if not command.startswith('Inductive '): continue
        for part in re.split(r'\bwith\s+', command):
            match = re.match(r'(?:Inductive\s+)?(\w+)\s*(.*?)\s*:=\s*(.*)', part, re.S)
            if not match or not re.search(r'\bProp\s*$', match[2]): continue
            for constructor in split_top(match[3], '|'):
                c = re.match(r"\s*([A-Za-z_][\w']*)\s*:", constructor)
                if c:
                    if c[1] in rules: raise ValueError('nonunique constructor')
                    rules[c[1]] = match[1]
    if not rules: raise ValueError('no proposition constructors found')
    return rules


def trace_rules(output, definition, catalog):
    matches = re.findall(r'BEGIN:' + re.escape(definition) + r'\n(.*?)END:' + re.escape(definition) + r'(?:\n|$)', output, re.S)
    if len(matches) != 1:
        raise ValueError('missing/ambiguous proof trace')
    unquoted = re.sub(r'"(?:[^"]|"")*"', '""', matches[0])
    if '...' in unquoted:
        raise ValueError('truncated proof print')
    rules = re.findall(r"\b[A-Za-z_][A-Za-z_0-9']*\b", unquoted)
    rules = sorted(set(rules) & set(catalog))
    if not set(rules) <= set(catalog):
        raise ValueError('unknown specification rule')
    return sorted(set(rules))


def export(verdicts, output, limit, env=ROOT / 'environment/env.sh'):
    if limit <= 0: raise ValueError('finite positive limit required')
    output.mkdir(parents=True, exist_ok=False)
    catalog = rule_catalog((ROOT / 'specification/cedar/Spec.v').read_text())
    selected, seen = [], set()
    available = {v['input_sha256'] for v in jsonl(verdicts) if v['overall'] == 'valid'}
    for v in jsonl(verdicts):
        if v['overall'] == 'valid' and v['input_sha256'] not in seen:
            selected.append(v); seen.add(v['input_sha256'])
            if len(selected) == limit: break
    result = {'status': 'partial', 'definition': __doc__, 'catalog': catalog,
              'spec_sha256': hashlib.sha256((ROOT / 'specification/cedar/Spec.v').read_bytes()).hexdigest(),
              'limit': limit, 'unique_positive_witnesses_selected': len(selected),
              'verdicts_sha256': hashlib.sha256(verdicts.read_bytes()).hexdigest(),
              'records': [], 'commands': [], 'coverage_union': []}
    try:
        groups = defaultdict(list)
        for v in selected:
            groups[v['evidence']['source']].append(v)
        for n, (origin, items) in enumerate(groups.items()):
            build = Path(origin).parent
            module = Path(origin).stem
            historical_spec = build / 'specification/cedar/Spec.v'
            if hashlib.sha256(historical_spec.read_bytes()).hexdigest() != result['spec_sha256']:
                raise ValueError('witness specification differs from rule catalog')
            defs = sorted({d for v in items for d in v['evidence']['verdict_definitions']})
            if not IDENT.fullmatch(module) or any(not IDENT.fullmatch(d) for d in defs):
                raise ValueError('unsafe evidence identifier')
            flags = ['-Q', str(build), '', '-R', str(build / 'specification'), 'Specification',
                     '-R', str(build / 'property'), 'Property', '-R', str(build / 'validator'), 'CedarValidator']
            source = output / f'Trace{n:04d}.v'
            source.write_text(f'Require Import {module}.\nRequire Import Specification.cedar.Spec.\n'
                'From Coq Require Import String List ZArith.\nImport ListNotations.\n'
                'Open Scope string_scope.\nOpen Scope Z_scope.\n'
                'Set Printing Depth 1000000.\nSet Printing Implicit.\n'
                + '\n'.join(f'Goal True. idtac "BEGIN:{d}". exact I. Qed.\n'
                    f'Print {module}.{d}.\nPrint Assumptions {module}.{d}.\n'
                    f'Goal True. idtac "END:{d}". exact I. Qed.' for d in defs) + '\n')
            log = output / f'Trace{n:04d}.log'
            cmd = ['bash', str(env), 'coqc', '-q', *flags, str(source.resolve())]
            with log.open('w') as stream:
                p = subprocess.run(cmd, cwd=output, stdout=stream, stderr=subprocess.STDOUT, timeout=90)
            result['commands'].append({'command': cmd, 'returncode': p.returncode, 'log': str(log)})
            if p.returncode: raise ValueError('Coq witness export failed: ' + str(log))
            text = log.read_text()
            if text.count('Closed under the global context') != len(defs):
                raise ValueError('positive witness has assumptions')
            blocks = {m[1]: m[0] for m in re.finditer(r'BEGIN:(\w+)\n(.*?)END:\1(?:\n|$)', text, re.S)}
            if set(blocks) != set(defs):
                raise ValueError('missing or duplicate trace block')
            by_definition = {d: trace_rules(blocks[d], d, catalog) for d in defs}
            for v in items:
                observed = sorted({r for d in v['evidence']['verdict_definitions'] for r in by_definition[d]})
                if not observed: raise ValueError('no specification proof constructors observed')
                result['records'].append({'input_sha256': v['input_sha256'], 'id': v['id'],
                                          'rules': observed, 'source': origin, 'trace': str(source)})
        result['status'] = 'exported_bounded_subset'
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        result['error'] = str(error)
    result['coverage_union'] = sorted({r for item in result['records'] for r in item['rules']})
    result['observed_rules'] = len(result['coverage_union'])
    result['denominator_all_spec_prop_constructors'] = len(catalog)
    result['full_batch_coverage'] = (result['status'] == 'exported_bounded_subset' and len(selected) == len(available))
    result['unique_positive_witnesses_available'] = len(available)
    (output / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verdicts', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--limit', type=int, required=True)
    a = p.parse_args()
    result = export(a.verdicts.resolve(), a.output.resolve(), a.limit)
    print(a.output / 'result.json')
    return 0 if result['status'] == 'exported_bounded_subset' else 1
if __name__ == '__main__': raise SystemExit(main())
