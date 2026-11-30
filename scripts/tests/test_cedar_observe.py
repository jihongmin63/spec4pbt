"""Observation regressions, including a new kernel-checked Cedar witness trace."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts.cedar.observe import observe_batch, digest, canonical, PREMISES, role_costs
from scripts.cedar.source_observer import observe
from scripts.cedar.rule_trace import rule_catalog, trace_rules, export
from scripts.tests.test_cedar_validator import input_term

ROOT = Path(__file__).resolve().parents[2]


def term(**kwargs):
    return 'Original.' + input_term(**kwargs)


class ObservationTests(unittest.TestCase):
    def batch(self, folder, outcomes):
        rows, verdicts = [], []
        for i, status in enumerate(outcomes):
            t = term() if status != 'none' else None
            rows.append({'id': str(i), 'attempt': i, 'input_coq': t,
                         'status': 'error' if status == 'generation_failed' else None})
            if status in {'none', 'unjudged', 'generation_failed'}: continue
            p = {k: 'valid' for k in PREMISES}
            if status != 'valid': p['HasType'] = status
            verdicts.append({'id': str(i), 'input_sha256': digest(t), 'premises': p, 'overall': status})
        for name, values in [('attempts',rows),('verdicts',verdicts)]:
            (folder / (name+'.jsonl')).write_text(''.join(json.dumps(r)+'\n' for r in values))

    def test_denominator_and_interruption_do_not_drop_outcomes(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);self.batch(p,['valid','invalid','unknown','none','generation_failed','unjudged'])
            r,_=observe_batch(p,8)
            self.assertEqual(r['observed_external_attempts'],6)
            self.assertEqual(r['confirmed_valid_ratio'],1/6)
            self.assertEqual(r['counts']['unobserved'],2)
            self.assertEqual(sum(r['counts'].values()),8)
            self.assertFalse(r['complete_comparison'])

    def test_bounded_matching_retains_duplicates_and_insufficient_target(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);self.batch(p,['none','valid','valid','unknown'])
            r,_=observe_batch(p,4,valid_target=2)
            self.assertTrue(r['valid_target_reached'])
            self.assertEqual(r['observed_external_attempts'],3)
            self.assertEqual(r['distinct_valid_inputs'],1)
            r,_=observe_batch(p,4,valid_target=3)
            self.assertFalse(r['valid_target_reached'])
            self.assertEqual(r['observed_external_attempts'],4)

    def test_hash_mismatch_or_inconsistent_verdict_fails(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);self.batch(p,['valid'])
            v=json.loads((p/'verdicts.jsonl').read_text());v['premises']['HasType']='unknown'
            (p/'verdicts.jsonl').write_text(json.dumps(v)+'\n')
            with self.assertRaises(ValueError):observe_batch(p,1)
            v['overall']='unknown';v['input_sha256']='bad'
            (p/'verdicts.jsonl').write_text(json.dumps(v)+'\n')
            with self.assertRaises(ValueError):observe_batch(p,1)

    def test_raw_only_calls_are_not_lost_when_normalization_stops(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)
            (p/'raw-attempts.jsonl').write_text(''.join(json.dumps({'attempt':i,'status':s})+'\n'
                for i,s in enumerate(['generated','discard','error'])))
            r,_=observe_batch(p,4)
            self.assertEqual(r['observed_external_attempts'],3)
            self.assertEqual(r['counts']['unjudged'],1)
            self.assertEqual(r['counts']['none'],1)
            self.assertEqual(r['counts']['generation_failed'],1)
            self.assertEqual(r['counts']['unobserved'],1)

    def test_started_but_interrupted_call_is_in_accuracy_denominator(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);self.batch(p,['valid'])
            (p/'attempt-events.jsonl').write_text(''.join(json.dumps(e)+'\n' for e in [
                {'attempt':0,'event':'started'},{'attempt':0,'event':'finished'},
                {'attempt':1,'event':'started'}]))
            r,_=observe_batch(p,2)
            self.assertEqual(r['confirmed_valid_ratio'],0.5)
            self.assertEqual(r['counts']['interrupted'],1)
            self.assertFalse(r['complete_comparison'])
            self.assertTrue(r['external_call_starts_recorded'])

    def test_identity_includes_fields_outside_rust_payload(self):
        self.assertEqual(canonical(term()),canonical(term().replace(' ', '  ')))
        self.assertNotEqual(canonical(term()),canonical(term(ty='stringType')))

    def test_advisory_source_flags_historical_shortcut_without_gate(self):
        path=ROOT/'properties/cedar_no_type_error/experiments/cedar-poc-20261122T025605Z/run-003/candidates/v002/Candidate.v'
        r=observe(path.read_text())
        self.assertEqual(r['mode'],'advisory')
        self.assertEqual(len(r['predecessor_references']),1)
        c=next(c for c in r['constructors'] if c['constructor']=='SimpleTrue')
        self.assertEqual(c['closed_fields'],['ets','es','ty','expr'])
        r=observe('(* Original.predicate x *)\nInductive predicate : nat -> Prop := C : predicate 0.')
        self.assertEqual(r['predecessor_references'],[])

    def test_rule_catalog_excludes_datatypes_and_traces_require_markers(self):
        c=rule_catalog((ROOT/'specification/cedar/Spec.v').read_text())
        self.assertIn('WfS',c);self.assertNotIn('MkSchema',c)
        self.assertEqual(trace_rules('BEGIN:v\nRULE:WfS\nEND:v\n','v',c),['WfS'])
        with self.assertRaises(ValueError):trace_rules('RULE:WfS','v',c)
        self.assertEqual(trace_rules('BEGIN:v\n"WfS..." Spec.TLitOther\nEND:v\n','v',c),['TLitOther'])

    def test_costs_preserve_missing_and_failed_calls(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/'a').mkdir();(p/'b').mkdir()
            (p/'a/result.json').write_text(json.dumps({'role':'reformulator','cost':{'status':'measured','wall_seconds':3},'outcome':'failed'}))
            (p/'b/result.json').write_text(json.dumps({'role':'prover','cost':{'status':'measured','wall_seconds':None}}))
            r=role_costs(p);self.assertEqual(len(r['calls']),2);self.assertEqual(r['missing_wall_time'],1)

    def test_real_coq_positive_witness_and_compact_trace(self):
        base=ROOT/'properties/cedar_no_type_error/.runs'
        base.mkdir(exist_ok=True)
        p=Path(tempfile.mkdtemp(prefix='observe-real-',dir=base))
        (p/'attempts.jsonl').write_text(json.dumps({'id':'x','attempt':0,'input_coq':term()})+'\n')
        command=[sys.executable,'-B',str(ROOT/'scripts/cedar/validator.py'),
            '--input',str(p/'attempts.jsonl'),'--output',str(p/'verdicts.jsonl'),
            '--evidence-dir',str(p/'evidence'),'--env-script',str(ROOT/'environment/env.sh')]
        done=subprocess.run(command,capture_output=True,text=True,timeout=180)
        (p/'validation.log').write_text(done.stdout+done.stderr)
        self.assertEqual(done.returncode,0,done.stdout+done.stderr)
        r,rows=observe_batch(p,1);self.assertEqual(r['counts']['valid'],1)
        result=export(p/'verdicts.jsonl',p/'trace',1)
        self.assertEqual(result['status'],'exported_bounded_subset',result.get('error'))
        self.assertTrue(result['full_batch_coverage'])
        self.assertIn('WfS',result['coverage_union'])
        self.assertIn('TLitOther',result['coverage_union'])
        self.assertNotIn('MkSchema',result['coverage_union'])

if __name__=='__main__':unittest.main()
