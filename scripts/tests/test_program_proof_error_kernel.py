"""Isolated native Error-to-kernel fixtures; opt in with PROGRAM_PROOF_ERROR_KERNEL=1.

Function-root replay uses a fixture-owned hash-sealed loader. Public Program_ok
collection/import/verification boundaries are deliberately unchanged.
"""
from __future__ import annotations

from dataclasses import replace
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tarfile
import unittest

from scripts.property.program_proof import evidence, native, reconstruct

ROOT=evidence.ROOT
STATE=evidence.STATE
FIXTURE_INDEX=STATE/'checks/program-proof.fixtures.5lsymy_r/fixtures.json'
NATIVE_EVIDENCE=STATE/'checks/program-proof.native-errors.r7fum5m9'
FIXTURES=ROOT/'scripts/tests/fixtures/program_proof'


@unittest.skipUnless(os.environ.get('PROGRAM_PROOF_ERROR_KERNEL'), 'error/kernel opt-in')
class ErrorKernelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root=Path(tempfile.mkdtemp(prefix='program-proof.error-kernel.',dir=STATE/'checks'))
        cls.index=json.loads(Path(os.environ.get('PROGRAM_PROOF_FIXTURES',FIXTURE_INDEX)).read_text())
        cls.fixed=evidence.load_translation(Path(cls.index['translation']))
        cls.runtime=STATE/'program-proof-spec/ea9ea13480414024bbc19073b278248c92ba9cb50b64b9f7885bdb0bb5361180/support'
        cls.specs={}
        print('error kernel evidence: '+str(cls.root),flush=True)

    @classmethod
    def command(cls, argv, directory, name):
        log=directory/(name+'.log')
        with log.open('w') as stream:
            result=subprocess.run(list(map(str,argv)),cwd=directory,stdout=stream,stderr=subprocess.STDOUT,
                timeout=600,env={**os.environ,'JOBS':'1','OPAMJOBS':'1','PYTHONDONTWRITEBYTECODE':'1'})
        if result.returncode:
            raise AssertionError(str(log)+'\n'+log.read_text()[-6000:])
        return log.read_text()

    @classmethod
    def flags(cls,spec,proof=None):
        flags=['-Q',str(cls.runtime),'ALCoq','-Q',str(spec),'P4Spec']
        if proof is not None:
            flags+=['-Q',str(proof),'Replay']
        return flags

    @classmethod
    def spec(cls,name):
        if name in cls.specs:
            return cls.specs[name]
        target=cls.root/('spec-'+name)
        target.mkdir()
        if name=='policies':
            previous=Path(cls.index['determinism'])/'policies/spec'
            for path in previous.rglob('*.v'):
                destination=target/path.relative_to(previous)
                destination.parent.mkdir(parents=True,exist_ok=True)
                shutil.copy2(path,destination)
            shutil.copy2(previous/'replay-metadata.json',target/'replay-metadata.json')
        else:
            source=ROOT/'translator/tests/expressions/native_slices.watsup'
            cls.command([cls.fixed.backend['path'],'--profile','p4','--input',source,'--output',target,
                         '--manifest',target/'manifest.json'],target,'generate')
        cls.compile_spec(target)
        cls.specs[name]=target
        return target

    @classmethod
    def compile_spec(cls,target):
        generated=target/'Generated'
        units=[generated/name for name in ('Types_0000.v','Casts.v','References.v','Calls.v','ExternalModels.v')]
        units+=sorted(generated.glob('InductiveRelations_*.v'))
        for index,path in enumerate(units):
            cls.command(['bash',ROOT/'environment/env.sh','coqc','-q','-noglob',*cls.flags(target),path],target,f'compile-{index:03d}-{path.stem}')

    @classmethod
    def native_matrix(cls):
        if hasattr(cls,'matrix_executable'):
            return cls.matrix_executable
        directory=cls.root/'native-matrix'
        directory.mkdir()
        profile=json.loads((ROOT/'translator/profiles/p4.json').read_text())
        archive=ROOT/profile['frontend']['archive']
        if evidence._sha256(archive)!=profile['frontend']['archive_sha256']:
            raise ValueError('native fixture archive differs')
        source=directory/'source'
        source.mkdir()
        with tarfile.open(archive) as bundle:
            bundle.extractall(source,filter='data')
        native_harness=ROOT/'scripts/property/native/program_proof'
        cls.command(['patch','--batch','--forward','--fuzz=0','-p1','-i',native_harness/'recording.patch'],source,'recording-patch')
        shutil.copy2(native_harness/'proof_trace.ml',source/'p4spec/lib/interp/interp-al/proof_trace.ml')
        harness=source/'p4spec/error_kernel'
        harness.mkdir()
        for path in (ROOT/'translator/src').glob('*.ml'):
            if path.name!='main.ml':
                shutil.copy2(path,harness/path.name)
        shutil.copy2(native_harness/'replay_data.ml',harness/'replay_data.ml')
        shutil.copy2(FIXTURES/'error_kernel_native.ml',harness/'native_kernel.ml')
        (harness/'dune').write_text('(executable (name native_kernel) (libraries p4spectec pass lang domain util runtime interface interp diagnostic yojson unix))\n')
        cls.command(['bash',ROOT/'environment/env.sh','frontend','dune','build','--root',source,'-j','1',
                     'p4spec/error_kernel/native_kernel.exe'],directory,'native-build')
        cls.matrix_executable=source/'_build/default/p4spec/error_kernel/native_kernel.exe'
        return cls.matrix_executable

    def collect_matrix(self,label):
        executable=self.native_matrix()
        run=self.root/self._testMethodName
        (run/'coq').mkdir(parents=True)
        spec=self.root/'spec-matrix'
        spec.mkdir(exist_ok=True)
        self.command([executable,run,FIXTURES/'error_kernel.watsup',label,spec,FIXTURES/'ErrorKernelModels.v'],run,'native')
        if 'matrix' not in self.specs:
            self.compile_spec(spec)
            self.specs['matrix']=spec
        raw=json.loads((run/'replay-events.json').read_text())
        rows,definitions=native.resolve_error_certificate(raw,spec/'replay-metadata.json')
        (run/'data').mkdir()
        (run/'data/TraceData.v').write_text((run/'coq/TraceData.v').read_text()+definitions)
        (run/'data/CaseData.v').write_text('From ALCoq Require Import Execution.\n')
        (run/'data/events.json').write_text(json.dumps(rows,indent=2)+'\n')
        self.seal(run)
        return run,spec

    def collect_existing(self,method,spec_name):
        previous=NATIVE_EVIDENCE/method
        run=self.root/self._testMethodName
        (run/'data').mkdir(parents=True)
        raw=json.loads((previous/'replay-events.json').read_text())
        spec=self.spec(spec_name)
        rows,definitions=native.resolve_error_certificate(raw,spec/'replay-metadata.json')
        trace=(previous/'coq/TraceData.v').read_text()+definitions
        (run/'data/TraceData.v').write_text(trace)
        (run/'data/CaseData.v').write_text('From ALCoq Require Import Execution.\n')
        (run/'data/events.json').write_text(json.dumps(rows,indent=2)+'\n')
        self.seal(run)
        return run,spec

    @staticmethod
    def seal(run):
        files={name:evidence._sha256(run/'data'/name) for name in ('TraceData.v','CaseData.v','events.json')}
        (run/'fixture-replay.json').write_text(json.dumps({'kind':'function-root-fixture-replay','files':files},indent=2)+'\n')

    def load_fixture(self,run,spec):
        manifest=json.loads((run/'fixture-replay.json').read_text())
        self.assertEqual(manifest['kind'],'function-root-fixture-replay')
        self.assertEqual(set(manifest['files']),{'TraceData.v','CaseData.v','events.json'})
        for name,digest in manifest['files'].items():
            self.assertEqual(evidence._sha256(run/'data'/name),digest)
        rows=json.loads((run/'data/events.json').read_text())
        resolved,definitions=native.resolve_error_certificate(rows,spec/'replay-metadata.json')
        self.assertEqual(resolved,rows)
        self.assertTrue((run/'data/TraceData.v').read_text().endswith(definitions))
        root=rows[0]
        outcome_kind='Error' if root['outcome'].startswith('Error ') else 'Unmatch' if root['outcome']=='Unmatch' else 'Success'
        expected='case_error' if outcome_kind=='Error' else '' if outcome_kind=='Unmatch' else root['outcome'].removeprefix('Success ')
        goal=evidence.Goal(root['target']+'_eval',' '.join('('+arg+')' for arg in root['args']),
            expected,root['before'],root['after'],'fixture_checked',outcome_kind)
        return evidence.CaseBundle('error_fixture',goal,replace(self.fixed,spec_dir=spec,metadata_path=spec/'replay-metadata.json'),
            evidence.parse_events(rows),run/'data/TraceData.v',run/'data/CaseData.v',run,'complete',run/'fixture-replay.json')

    def kernel(self,run,spec):
        case=self.load_fixture(run,spec)
        sources=reconstruct.emit_case(case,run,fixture_goal=True)
        flags=self.flags(spec,run/'proof')
        for index,path in enumerate(sources.sources):
            text=self.command(['bash',ROOT/'environment/env.sh','coqc','-q','-noglob',*flags,path],run,f'proof-{index:03d}-{path.stem}')
        self.assertIn('Closed under the global context',text)
        exact=run/'proof/GoalCheck.v'
        exact.write_text('From Coq Require Import String List ZArith NArith.\n'
            'From ALCoq Require Import Execution.\n'
            'From P4Spec.Generated Require Import '+' '.join(dict.fromkeys([sources.paths_unit,sources.dependency_unit]))+'.\n'
            'From Replay Require Import TraceData CaseData ProgramProof.\n'
            'Open Scope string_scope.\nDefinition checked_goal : '+case.goal.statement()+' := '+sources.theorem_name+'.\n'
            'Print Assumptions checked_goal.\n')
        text=self.command(['bash',ROOT/'environment/env.sh','coqc','-q','-noglob',*flags,exact],run,'exact-goal')
        self.assertIn('Closed under the global context',text)
        text=self.command(['bash',ROOT/'environment/env.sh','coqchk',*flags,'Replay.GoalCheck'],run,'coqchk')
        self.assertIn('Modules were successfully checked',text)
        return case

    def test_native_iteration_structure_error(self):
        run,spec=self.collect_matrix('structure')
        source=(run/'data/TraceData.v').read_text()
        self.assertIn('InternalErr (InternalFailure',source)
        rows=json.loads((run/'data/events.json').read_text())
        self.assertEqual(rows[0]['cause']['origin_site']['kind'],'StructureError')
        self.kernel(run,spec)

    def test_builtin_bitacc_invalid_argument(self):
        run,spec=self.collect_matrix('bitacc_invalid')
        self.assertIn('bitslice x[y:z] must have y > z > 0',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_builtin_bitacc_overflow(self):
        run,spec=self.collect_matrix('bitacc_overflow')
        self.assertIn('Bigint.to_int_exn',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_builtin_bitacc_replace_overflow(self):
        run,spec=self.collect_matrix('replace_overflow')
        self.assertIn('Bigint.to_int_exn',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_builtin_bitacc_replace_negative_shift(self):
        run,spec=self.collect_matrix('replace_negative')
        self.assertIn('Bigint.shift_left: negative shift',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_builtin_text_to_int_failure(self):
        run,spec=self.collect_matrix('text_bad')
        self.assertIn('Bigint.of_string',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_bound_external_abort(self):
        run,spec=self.collect_matrix('external_abort')
        self.assertIn('ExternalRaised (Abort "" "abort")',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_bound_external_public_unmatch(self):
        run,spec=self.collect_matrix('external_miss')
        self.assertIn('ExternalRaised PublicUnmatch',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_table_first_success(self):
        run,spec=self.collect_matrix('table_success')
        self.assertTrue(any(row['source']=='select:row:0' for row in json.loads((run/'data/events.json').read_text())))
        self.assertEqual(self.kernel(run,spec).goal.outcome_kind,'Success')

    def test_table_first_success_unmatch(self):
        run,spec=self.collect_matrix('table_unmatch')
        self.assertEqual(self.kernel(run,spec).goal.outcome_kind,'Unmatch')

    def test_table_first_success_error(self):
        run,spec=self.collect_matrix('table_error')
        rows=json.loads((run/'data/events.json').read_text())
        self.assertTrue(any(row['source']=='error_table:row:0' and row['outcome'].startswith('Error ') for row in rows))
        self.assertEqual(self.kernel(run,spec).goal.outcome_kind,'Error')

    def test_nondeterminism_native_certificate_and_fixture_replay(self):
        run,spec=self.collect_existing('test_nondeterminism_cause_propagates_from_innermost_callable','policies')
        case=self.kernel(run,spec)
        self.assertEqual(case.goal.outcome_kind,'Error')
        replay=self.root/(self._testMethodName+'-fixture-replay')
        shutil.copytree(run/'data',replay/'data')
        shutil.copy2(run/'fixture-replay.json',replay/'fixture-replay.json')
        self.kernel(replay,spec)

    def test_reachable_native_slice_alabort(self):
        run,spec=self.collect_existing('test_out_of_bounds_keeps_error_leaves','slices')
        self.assertIn('InternalErr (InternalFailure',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_nondeterminism_wrong_path_is_rejected(self):
        raw=json.loads((NATIVE_EVIDENCE/'test_nondeterminism_cause_propagates_from_innermost_callable/replay-events.json').read_text())
        for row in raw:
            if isinstance(row.get('cause'),dict) and row['cause'].get('kind')=='Nondeterminism':
                row['cause']['second_branch']['source']='forged:1'
        with self.assertRaisesRegex(native.IncompleteError,'nondeterminism branch identity or order differs'):
            native.resolve_error_certificate(raw,self.spec('policies')/'replay-metadata.json')

    def test_nondeterminism_wrong_final_state_fails_compilation(self):
        run,spec=self.collect_existing('test_nondeterminism_cause_propagates_from_innermost_callable','policies')
        case=self.load_fixture(run,spec)
        case=replace(case,goal=replace(case.goal,final_fresh=case.goal.final_fresh+1))
        sources=reconstruct.emit_case(case,run,fixture_goal=True)
        flags=self.flags(spec,run/'proof')
        for index,path in enumerate(sources.sources[:-1]):
            self.command(['bash',ROOT/'environment/env.sh','coqc','-q','-noglob',*flags,path],run,f'proof-{index:03d}-{path.stem}')
        with self.assertRaisesRegex(AssertionError,'Error:'):
            self.command(['bash',ROOT/'environment/env.sh','coqc','-q','-noglob',*flags,sources.sources[-1]],run,'wrong-final-goal')

    def test_fixture_replay_rejects_tampered_error_definition(self):
        run,spec=self.collect_existing('test_nondeterminism_cause_propagates_from_innermost_callable','policies')
        trace=run/'data/TraceData.v'
        trace.write_text(trace.read_text()+'(* tampered *)\n')
        with self.assertRaises(AssertionError):
            self.load_fixture(run,spec)

    def test_native_host_assertion(self):
        run,spec=self.collect_existing('test_host_assertion_keeps_expression_origin','policies')
        self.assertIn('host_kind := HostAssertion',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_native_host_conversion(self):
        run,spec=self.collect_existing('test_overflow_keeps_conversion_and_index_origin','slices')
        self.assertIn('host_kind := HostConversion',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

    def test_native_host_invalid_argument(self):
        run,spec=self.collect_existing('test_string_slice_exception_keeps_host_class','slices')
        self.assertIn('host_kind := HostInvalidArgument',(run/'data/TraceData.v').read_text())
        self.kernel(run,spec)

if __name__=='__main__':
    unittest.main()
