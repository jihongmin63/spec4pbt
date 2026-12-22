"""Native observational errors (opt in with PROGRAM_PROOF_NATIVE_ERRORS=1).

Builds only private copies under ignored checks; never invokes Coq.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HARNESS = ROOT / 'scripts/property/native/program_proof'
STATE = ROOT / '_opam-testing-theorems'
FIXTURES = ROOT / 'scripts/tests/fixtures/program_proof'

DRIVER = r'''open Util.Source
module R = Runtime.Dynamic_Runner.Signature
module T = Interp.Interp_Al.Proof_trace
module V = Runtime.Value
module External = struct
 module Cache = struct let cache_on ()=() let cache_off ()=() end
 let eval_extern_rel _ _ = failwith "unused"
 let eval_extern_func _ _ _ = failwith "unused"
 let checkpoint () = Interface.P4.checkpoint ()
 let seff a b = a <> b
 let clear () = ()
 let init_mode _ = Ok ()
end
module Engine = Interp.Interp_Al.Interp.Make (Interface.P4) (External) ()
let get = function Ok x -> x | Error _ -> failwith "frontend"
let () =
 let root=Sys.argv.(1) and name=Sys.argv.(3) in
 if name="digest" then (
   let leaf message=Util.Attempt.Failtrace(no_region,(fun ()->message),[]) in
   let deep=ref [leaf "ordinary failure"] in
   for _=1 to 50000 do deep:=[Util.Attempt.Failtrace(no_region,(fun ()->failwith "nonleaf message forced"),!deep)] done;
   let deep_digest,deep_nondet=Probe_support.failtrace_digest root !deep in
   let leaf_digest,_=Probe_support.failtrace_digest root [leaf "ordinary failure"] in
   let _,nondet=Probe_support.failtrace_digest root [leaf "non-deterministic application of duplicate"] in
   let output=`Assoc["deep_digest",`String deep_digest;"leaf_digest",`String leaf_digest;
     "deep_nondet",`Bool deep_nondet;"nondet",`Bool nondet] in
   Yojson.Safe.to_file (Filename.concat root "digest.json") output; exit 0);
 if name="exceptions" then (
   let overflow=try ignore(Bigint.to_int_exn(Bigint.of_string "4611686018427387904")); Failure "unexpected" with exn->exn in
   let exceptions=[Failure "hd";Invalid_argument "host";Assert_failure("fixture.ml",1,2);overflow;
     R.ExternError(R.Unmatch []);R.ExternError(R.abort ~source:"fixture" no_region "abort");Not_found] in
   T.reset true;
   List.iter(fun exn -> let token=T.enter "expr" "test" [] [] 0 in
     T.note_exception token exn; T.leave token (T.Exception(Printexc.to_string exn)) 0)exceptions;
   ignore(T.dump(Filename.concat root "trace.jsonl"));exit 0);
 let source=get(Pass.parse [Sys.argv.(2)]) in
 let raw=get(Pass.algo [Sys.argv.(2)]) in
 let al,_=Context.restore_empty_syntax source raw in
 let ctx=match Context.build ~profile:{Coq_ir.name="p4"} al with Ok c->c|Error _->failwith "context" in
 get(Engine.init ~cache:false ~det:true ~guard:false raw);
 Interface.P4.Builtin_P4.init(); Engine.clear(); V.Fresh_.refresh(); T.reset true;
 let nat n=V.Make.nat(Bigint.of_int n) in
 let args=if name="text_slice" then
   [V.Make.text "a"; V.Make.nat(Bigint.of_string Sys.argv.(4)); V.Make.nat(Bigint.of_string Sys.argv.(5))]
 else if name="higher" then [nat 1]
 else if name="first" || name="nested" then
 [V.Make.case (Runtime.Type.Typ.Make.var ("tag" $ no_region) []) (Domain.Mixfix.Atom (Domain.Atom.Keyword "TAG" $ no_region))]
 else [] in
 (try ignore(Engine.eval_func name [] args) with _ -> ());
 ignore(T.dump(Filename.concat root "trace.jsonl")); Replay_data.run root ctx
'''

@unittest.skipUnless(os.environ.get('PROGRAM_PROOF_NATIVE_ERRORS'), 'native build opt-in')
class NativeErrorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence = Path(tempfile.mkdtemp(prefix='program-proof.native-errors.', dir=STATE / 'checks'))
        profile = json.loads((ROOT / 'translator/profiles/p4.json').read_text())
        cls.source = cls.evidence / 'source'
        cls.source.mkdir()
        with tarfile.open(ROOT / profile['frontend']['archive']) as archive:
            archive.extractall(cls.source, filter='data')
        target = cls.source / 'p4spec/plan_proof'
        target.mkdir()
        for name in ('probe.ml', 'replay_data.ml', 'dune'):
            shutil.copy2(HARNESS / name, target / name)
        for name in ('coq_ir.ml', 'naming.ml', 'context.ml', 'data.ml', 'emit_data.ml'):
            shutil.copy2(ROOT / 'translator/src' / name, target / name)
        shutil.copy2(HARNESS / 'proof_trace.ml', cls.source / 'p4spec/lib/interp/interp-al/proof_trace.ml')
        cls.execute(['patch', '--batch', '--forward', '--fuzz=0', '-p1', '-i', str(HARNESS / 'recording.patch')], cls.source, 'patch')
        (target / 'native_errors.ml').write_text(DRIVER)
        (target / 'probe_support.ml').write_text((target / 'probe.ml').read_text().split('let () =', 1)[0])
        dune=(target / 'dune').read_text().replace('(executable (name probe)', '(executables (names probe native_errors)').replace('(modules probe ', '(modules probe native_errors probe_support ')
        (target / 'dune').write_text(dune)
        cls.execute(['bash', str(ROOT / 'environment/env.sh'), 'frontend', 'dune', 'build', '--root', str(cls.source), '-j', '1', 'p4spec/plan_proof/probe.exe', 'p4spec/plan_proof/native_errors.exe'], ROOT, 'build')
        cls.executable=cls.source / '_build/default/p4spec/plan_proof/native_errors.exe'
        cls.probe=cls.source / '_build/default/p4spec/plan_proof/probe.exe'
        cls.spec_inputs=cls.evidence / 'spec-inputs.json'
        cls.spec_inputs.write_text(json.dumps([{'path': str(ROOT / row['path'])} for row in profile['inputs']]))
        print('native error evidence: ' + str(cls.evidence), flush=True)

    @classmethod
    def execute(cls, argv, cwd, label):
        log=cls.evidence / (label + '.log')
        with log.open('w') as stream:
            result=subprocess.run(argv, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT,
                                  env={**os.environ, 'JOBS':'1', 'OPAMJOBS':'1', 'PYTHONDONTWRITEBYTECODE':'1'}, timeout=600)
        if result.returncode:
            raise AssertionError(str(log) + '\n' + log.read_text()[-5000:])

    def collect(self, name, *arguments):
        output=self.evidence / self._testMethodName
        (output / 'coq').mkdir(parents=True)
        fixture=ROOT / ('translator/tests/expressions/native_slices.watsup' if name=='text_slice' else 'translator/tests/determinism/policies.watsup')
        self.execute([str(self.executable), str(output), str(fixture), name, *arguments], ROOT, self._testMethodName)
        rows=json.loads((output / 'replay-events.json').read_text())
        trace=[json.loads(line) for line in (output / 'trace.jsonl').read_text().splitlines()]
        return rows, [row for row in trace if row['record']=='event']

    def test_digest_handles_deep_trees_and_only_forces_leaf_messages(self):
        output=self.evidence / self._testMethodName
        output.mkdir()
        self.execute([str(self.executable), str(output), '', 'digest'], ROOT, self._testMethodName)
        report=json.loads((output / 'digest.json').read_text())
        self.assertNotEqual(report['deep_digest'], report['leaf_digest'])
        self.assertRegex(report['deep_digest'], r'^[0-9a-f]{32}$')
        self.assertFalse(report['deep_nondet'])
        self.assertTrue(report['nondet'])
        self.assertEqual(list(output.glob('*.digest-input')), [])

    def test_exception_payloads_preserve_external_and_host_classes(self):
        output=self.evidence / self._testMethodName
        output.mkdir()
        self.execute([str(self.executable), str(output), '', 'exceptions'], ROOT, self._testMethodName)
        rows=[json.loads(line) for line in (output / 'trace.jsonl').read_text().splitlines()]
        self.assertEqual([(row['exception']['origin'], row['exception']['payload']) for row in rows], [
            ('HostRaised','Failure'), ('HostRaised','Invalid_argument'), ('HostRaised','Assert_failure'),
            ('HostRaised','Z.Overflow'), ('ExternalRaised','Unmatch'), ('ExternalRaised','Abort'), ('HostRaised','Uncaught')])
        self.assertEqual(rows[2]['exception']['location'], 'fixture.ml:1:2')
        self.assertEqual(rows[0]['exception']['message'], 'hd')

    def test_nondeterminism_cause_propagates_from_innermost_callable(self):
        rows,_=self.collect('higher')
        cause=rows[0]['cause']
        self.assertEqual(rows[0]['outcome'], 'Error')
        self.assertEqual(cause['kind'], 'Nondeterminism')
        self.assertEqual(cause['origin_source'], 'duplicate')
        self.assertTrue(cause['propagated'])
        self.assertEqual(cause['first_branch']['source'], 'duplicate:0')
        self.assertEqual(cause['second_branch']['source'], 'duplicate:1')

    def test_host_assertion_keeps_expression_origin(self):
        rows,trace=self.collect('host')
        cause=rows[0]['cause']
        self.assertEqual(cause['kind'], 'HostRaised')
        self.assertEqual(cause['ocaml_payload'], 'Assert_failure')
        self.assertEqual(cause['origin_site']['kind'], 'HostAssertion')
        self.assertTrue(any(row.get('origin_site') for row in trace if row['kind']=='expr'))

    def test_out_of_bounds_keeps_error_leaves(self):
        rows,trace=self.collect('text_slice', '2', '0')
        cause=rows[0]['cause']
        self.assertEqual(cause['kind'], 'InternalFailure')
        self.assertEqual(cause['origin_site']['kind'], 'ALAbort')
        self.assertIn('out of bounds', cause['leaves'][0]['message'])
        self.assertEqual(cause['origin_source'], 'text_slice')
        self.assertTrue(any(row.get('error_leaves') for row in trace))

    def test_overflow_keeps_conversion_and_index_origin(self):
        rows,_=self.collect('text_slice', '4611686018427387904', '0')
        cause=rows[0]['cause']
        self.assertEqual(cause['ocaml_payload'], 'Z.Overflow')
        self.assertEqual(cause['origin_site']['kind'], 'HostConversion')
        self.assertTrue(cause['origin_site']['location'].endswith('native_slices.watsup:6.42-6.49'))

    def test_slice_length_overflow_has_distinct_origin(self):
        rows,_=self.collect('text_slice', '0', '4611686018427387904')
        cause=rows[0]['cause']
        self.assertEqual(cause['ocaml_payload'], 'Z.Overflow')
        self.assertEqual(cause['origin_site']['kind'], 'HostConversion')
        self.assertTrue(cause['origin_site']['location'].endswith('native_slices.watsup:6.50-6.57'))

    def test_string_slice_exception_keeps_host_class(self):
        rows,_=self.collect('text_slice', '4611686018427387903', '1')
        cause=rows[0]['cause']
        self.assertEqual(cause['ocaml_payload'], 'Invalid_argument')
        self.assertEqual(cause['origin_site']['kind'], 'HostInvalidArgument')

    def test_table_rows_are_observable(self):
        rows,_=self.collect('first')
        self.assertTrue(any(row['kind']=='clause' and row['source']=='first:row:0' for row in rows))

    def test_nested_table_error_inherits_cause(self):
        rows,_=self.collect('nested')
        self.assertEqual(rows[0]['cause']['origin_source'], 'duplicate_bool')
        self.assertTrue(any(row['source']=='nested:row:0' and row['outcome']=='Error' for row in rows))

    def test_parse_error_returns_report_without_case_data(self):
        output=self.evidence / self._testMethodName
        (output / 'coq').mkdir(parents=True)
        bad=output / 'bad.p4'
        bad.write_text('const !!! syntax error;\n')
        includes=output / 'includes.json'
        includes.write_text('[]')
        self.execute([str(self.probe), str(output), 'replay', str(bad), str(includes), str(self.spec_inputs)], ROOT, self._testMethodName)
        report=json.loads((output / 'replay-result.json').read_text())
        self.assertEqual(report['outcome'], 'ParseError')
        self.assertIn('message', report['parse_error'])
        self.assertEqual(list((output / 'coq').iterdir()), [])

if __name__=='__main__':
    unittest.main()
