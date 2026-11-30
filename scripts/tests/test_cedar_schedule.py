"""Read actual derivations without turning observations into acceptance gates."""
import importlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
EVIDENCE = ROOT / '_opam-testing-theorems/checks'
ARCHIVE = ROOT / ('properties/cedar_no_type_error/.runs/'
    'cedar-remeasure-20261122T131403Z/run-002/staged-property/.runs/benchmark-v002-101')
LOG = '''Theorem Schedule:
do (n : nat) <-G (Zero n) ;
 tail <-G (list nat) ;
 check (Tagged n (cons nat n tail))
=> check conclusion: (eq bool true true)
Pieces:
'''
ML = '''let genSizedSuchThat_Mixed_O =
  let genSizedSuchThat_Mixed_OGen = fun _ _ size ->
    backtrack ((one, (thunkGen (fun _ ->
      bindOpt (Obj.magic producerGen)
        (Obj.magic genSizedSuchThat_Zero_O size) (fun n0 ->
        bindGen (genListSized genNatSized size) (fun es0 ->
          match decOpt_Tagged_II size n0 (n0 :: es0) with
          | Some b -> if b then returnGen (Some { head = n0; tail = es0 })
                      else returnGen None
          | None -> returnGen None))))) :: [])
  in
  (fun size -> genSizedSuchThat_Mixed_OGen mutual_fuel size size)
let theorem size =
  forAllMaybeChecker showInput (genSizedSuchThat_Mixed_O size)
    (fun _ -> testBool true)
'''


def api():
    # Import inside tests so the initial missing implementation is an explicit failure.
    try:
        return importlib.import_module('scripts.cedar.schedule')
    except ModuleNotFoundError as error:
        raise AssertionError('The schedule summarizer is not implemented yet') from error


def events(report):
    return [event for branch in report['branches'] for event in branch['events']]


class ScheduleTests(unittest.TestCase):
    def test_type_generated_tail_is_checked_and_mapped_to_input_field(self):
        report = api().summarize(LOG, ML, 'genSizedSuchThat_Mixed_O')
        kinds = [(e['kind'], e.get('outputs', [])) for e in events(report)]
        self.assertEqual(kinds, [('generate_relation', ['n0']),
                                ('generate_type', ['es0']), ('check', [])])
        check = events(report)[2]
        self.assertEqual(check['relation'], 'Tagged')
        self.assertEqual(check['variables'], ['n0', 'es0'])
        self.assertEqual(report['branches'][0]['input_fields']['tail'], 'es0')
        variable = report['branches'][0]['variables']['es0']
        self.assertEqual(variable['generation'], 'generate_type')
        self.assertEqual(variable['checks'], ['Tagged'])
        self.assertEqual(variable['input_fields'], ['tail'])
        self.assertTrue(all(e['line'] > 0 for e in events(report)))
        self.assertEqual(report['theorem']['steps'][1]['kind'], 'generate_type')
        self.assertEqual(report['theorem']['steps'][1]['outputs'], ['tail'])

    def test_missing_truncated_or_multiple_schedules_are_not_silently_selected(self):
        for log in ('', LOG.split('=>')[0], LOG + LOG):
            with self.subTest(log=log):
                with self.assertRaises(ValueError):
                    api().summarize(log, ML)

    def test_missing_function_does_not_fall_back_to_unrelated_code(self):
        with self.assertRaises(ValueError):
            api().summarize(LOG, ML, 'genSizedSuchThat_Absent_O')

    def test_comments_and_strings_do_not_create_fake_generators_or_checks(self):
        fake = '\n(* bindGen (genNatSized size) (fun fake -> decOpt_Fake_I size fake) *)\n'
        altered = ML.replace('backtrack', fake + 'backtrack', 1)
        altered += '\nlet message = "bindGen (genNatSized size) (fun fake -> decOpt_Fake_I)"\n'
        self.assertEqual(events(api().summarize(LOG, altered, 'genSizedSuchThat_Mixed_O')),
                         [{**e, 'line': e['line'] + 2} for e in
                          events(api().summarize(LOG, ML, 'genSizedSuchThat_Mixed_O'))])

    def test_alternatives_have_separate_orders_and_aliases(self):
        ml = '''let genSizedSuchThat_P_O =
  backtrack ((one, (thunkGen (fun _ ->
    bindGen (genNatSized size) (fun x -> returnGen (Some { value = x }))))) ::
    ((one, (thunkGen (fun _ ->
    bindOpt (Obj.magic producerGen) (genSizedSuchThat_Zero_O size)
      (fun y -> returnGen (Some { value = y }))))) :: []))
'''
        report = api().summarize(LOG, ml, 'genSizedSuchThat_P_O')
        self.assertEqual(len(report['branches']), 2)
        self.assertEqual([b['events'][0]['outputs'] for b in report['branches']], [['x'], ['y']])
        self.assertEqual([b['input_fields']['value'] for b in report['branches']], ['x', 'y'])

    def test_unknown_generator_is_reported_without_claiming_type_generation(self):
        ml = ML.replace('genListSized genNatSized size', 'customProducer size')
        report = api().summarize(LOG, ml, 'genSizedSuchThat_Mixed_O')
        self.assertEqual(report['status'], 'partial')
        self.assertEqual(events(report)[1]['kind'], 'generate_unknown')
        self.assertTrue(report['unknowns'])

    def test_no_invented_alias_when_only_names_look_similar(self):
        report = api().summarize(LOG, ML.replace('tail = es0', 'tail = []'),
                                 'genSizedSuchThat_Mixed_O')
        self.assertEqual(report['branches'][0]['input_fields']['tail'], '[]')

    def test_conditional_paths_are_not_reported_as_one_execution_order(self):
        ml = '''let theorem size =
  if flag then bindGen (genNatSized size) (fun a -> returnGen (Some a))
  else bindGen (genNatSized size) (fun b -> returnGen (Some b))
'''
        report = api().summarize(LOG, ml)
        self.assertEqual(report['status'], 'partial')
        self.assertTrue(any('conditional' in x['reason'] for x in report['unknowns']))

    def test_unrecognized_body_is_explicitly_partial(self):
        report = api().summarize(LOG, 'let theorem size = opaqueWorkflow size\n')
        self.assertEqual(report['status'], 'partial')
        self.assertTrue(report['unknowns'])

    def test_renamed_relation_is_never_classified_as_a_type_generator(self):
        ml = '''let theorem size =
  bindOpt (Obj.magic producerGen)
    (genSizedSuchThat_HasType_IIOI0 fuel init_size size paths env ty)
    (fun expr -> returnGen (Some expr))
'''
        report = api().summarize(LOG, ml)
        self.assertEqual(report['status'], 'partial')
        self.assertEqual(events(report)[0]['kind'], 'generate_unknown')

    def test_work_before_backtrack_is_not_silently_omitted(self):
        ml = '''let theorem size =
  bindGen (genNatSized size) (fun x ->
    backtrack ((one, (thunkGen (fun _ ->
      match decOpt_R_I size x with
      | Some true -> returnGen (Some { value = x })
      | _ -> returnGen None))) :: []))
'''
        report = api().summarize(LOG, ml)
        self.assertEqual(report['status'], 'partial')
        self.assertTrue(any('outside' in x['reason'] for x in report['unknowns']))

    def test_shadowed_value_is_not_attributed_to_earlier_generation(self):
        ml = '''let theorem size =
  bindGen (genNatSized size) (fun x ->
    let x = 42 in
    match decOpt_R_I size x with
    | Some true -> returnGen (Some { value = x })
    | _ -> returnGen None)
'''
        report = api().summarize(LOG, ml)
        self.assertEqual(report['status'], 'partial')
        x = report['branches'][0]['variables']['x']
        self.assertEqual(x['generation'], 'ambiguous_binding')
        self.assertEqual(x['checks'], [])
        self.assertEqual(x['input_fields'], [])
        self.assertEqual(next(e for e in events(report) if e['kind']=='check')['variables'], [])

    def test_mutual_function_does_not_leak_into_selected_function(self):
        ml = '''let theorem size = returnGen None
and unrelated size =
  bindGen (genNatSized size) (fun fake -> returnGen (Some { value = fake }))
'''
        report = api().summarize(LOG, ml)
        self.assertEqual(events(report), [])
        self.assertEqual(report['branches'][0]['input_fields'], {})
        self.assertEqual(events(api().summarize(LOG, ml, 'unrelated'))[0]['outputs'], ['fake'])

    def test_empty_continuation_or_match_is_not_observed(self):
        for body in ('', 'match decOpt_R_I size x with'):
            with self.subTest(body=body):
                ml = f'let theorem size = bindGen (genNatSized size) (fun x -> {body})'
                self.assertEqual(api().summarize(LOG, ml)['status'], 'partial')

    def test_match_without_leading_bar_keeps_both_conditional_paths(self):
        ml = '''let theorem size = match flag with
  true -> bindGen (genNatSized size) (fun x -> returnGen (Some x))
  | false -> bindGen (genNatSized size) (fun y -> returnGen (Some y))
'''
        report = api().summarize(LOG, ml)
        self.assertEqual(report['status'], 'partial')
        self.assertTrue(any('conditional' in x['reason'] for x in report['unknowns']))

    def test_integer_type_generator_is_recognized(self):
        ml = 'let theorem size = bindGen (genZSized size) (fun x -> returnGen (Some x))'
        report = api().summarize(LOG, ml)
        self.assertEqual(report['status'], 'observed')
        self.assertEqual(events(report)[0]['kind'], 'generate_type')

    def test_cli_json_and_invalid_input_exit(self):
        with tempfile.TemporaryDirectory(dir='/tmp') as tmp:
            log, ml = Path(tmp)/'scheduler.log', Path(tmp)/'theorem.ml'
            log.write_text(LOG); ml.write_text(ML)
            cmd = [sys.executable, '-B', str(ROOT/'scripts/cedar/schedule.py'),
                   '--scheduler-log', str(log), '--extracted', str(ml),
                   '--function', 'genSizedSuchThat_Mixed_O', '--format', 'json']
            done = subprocess.run(cmd, capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            report = json.loads(done.stdout)
            self.assertEqual(report['sources']['extracted']['path'], str(ml))
            self.assertEqual(len(report['sources']['extracted']['sha256']), 64)
            log.write_text('truncated')
            done = subprocess.run(cmd, capture_output=True, text=True)
            self.assertNotEqual(done.returncode, 0)
            self.assertEqual(done.stdout, '')


class RealCoqTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        EVIDENCE.mkdir(parents=True, exist_ok=True)
        cls.evidence = Path(tempfile.mkdtemp(prefix='schedule-', dir=EVIDENCE))
        shutil.copy2(ROOT/'environment/checks/schedule/Probe.v', cls.evidence/'Probe.v')
        cmd = ['bash', str(ROOT/'environment/env.sh'), 'coqc', 'Probe.v']
        done = subprocess.run(cmd, cwd=cls.evidence, capture_output=True, text=True, timeout=120)
        cls.log = done.stdout + done.stderr
        (cls.evidence/'scheduler.log').write_text(cls.log)
        if done.returncode:
            raise AssertionError(cls.log[-4000:])
        # Three theorem blocks: pass the relevant complete header/conclusion only.
        chunks = cls.log.split('Theorem Schedule:')[1:]
        cls.schedules = ['Theorem Schedule:' + x.split('Pieces:')[0] for x in chunks]
        if len(cls.schedules) != 3:
            raise AssertionError(cls.log[-4000:])

    def test_real_reordering_is_reported_in_derived_order(self):
        report = api().summarize(self.schedules[0], (self.evidence/'Reorder.ml').read_text())
        self.assertEqual([s['relation'] for s in report['theorem']['steps']], ['Zero', 'Edge'])

    def test_real_whole_output_uses_relation_generation(self):
        report = api().summarize(self.schedules[1], (self.evidence/'Whole.ml').read_text())
        self.assertEqual([s['kind'] for s in report['theorem']['steps']],
                         ['generate_relation', 'generate_relation'])

    def test_real_mixed_output_exposes_type_generation_and_check(self):
        report = api().summarize(self.schedules[2], (self.evidence/'Mixed.ml').read_text(),
                                 'genSizedSuchThat_Mixed_O')
        tail = report['branches'][0]['input_fields']['tail']
        self.assertTrue(any(e['kind']=='generate_type' and e['outputs']==[tail] for e in events(report)))
        self.assertTrue(any(e['kind']=='check' and tail in e['variables'] for e in events(report)))

    @unittest.skipUnless((ARCHIVE/'sources/theorem.ml').is_file(), 'historical evidence not installed')
    def test_historical_f1_es_is_generated_by_type_then_checked(self):
        report = api().summarize((ARCHIVE/'scheduler.log').read_text(),
                                (ARCHIVE/'sources/theorem.ml').read_text(),
                                'genSizedSuchThat_predicate_v002_O')
        self.assertEqual(report['branches'][0]['input_fields']['es'], 'es0')
        found = events(report)
        generated = next(i for i,e in enumerate(found) if e['kind']=='generate_type' and e['outputs']==['es0'])
        checked = next(i for i,e in enumerate(found) if e['kind']=='check' and e['relation']=='SchemaToEnvironments')
        self.assertLess(generated, checked)
        self.assertIn('es0', found[checked]['variables'])
        self.assertEqual([e['relation'] for e in found if e['kind']=='generate_relation'],
                         ['WfCedarType','WfSchema','ActionSchemaToRequestTypes','HasType'])


if __name__ == '__main__':
    unittest.main()
