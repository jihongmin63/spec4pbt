"""Pure source-generation regressions for rejection and deep trace replay."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from scripts.property.program_proof import evidence, reconstruct

STATE=evidence.STATE


def event(number, parent=0, target='Leaf', *, before=0, after=0,
          outcome='Success value', kind='func', args=()):
    return evidence.ReplayEvent(number, parent, kind, target, target, '',
                                tuple(args), outcome, before, after, True)


class RejectionReconstructTests(unittest.TestCase):
    def fixture(self, events, *, outcome_kind='Success', public=False, constructors=None):
        run=Path(tempfile.mkdtemp(prefix='program-proof.rejection-reconstruct.', dir=STATE / 'checks'))
        generated=run / 'spec/Generated'
        generated.mkdir(parents=True)
        targets=list(dict.fromkeys(row.target for row in events))
        relations=[]
        text=''
        for target in targets:
            text+=f'Definition {target}_paths (_ : unit) := nil.\n'
            text+=f'Inductive {target}_eval : Prop := .\n'
            relations.append({'name':target+'_eval', 'constructors':(constructors or {}).get(target, [])})
        (generated / 'InductiveRelations_0000.v').write_text(text)
        metadata=run / 'spec/replay-metadata.json'
        metadata.write_text(json.dumps({'relations':relations, 'branches':[]}))
        translation=evidence.TranslationBundle(run/'spec',run/'spec',metadata,'',(),{},{},{},{},{},'','','',None)
        data=run / 'data'
        data.mkdir()
        for name in ('TraceData.v','CaseData.v'):
            (data/name).write_text('From Coq Require Import String.\n')
        expected={'Success':'case_expected','Unmatch':'','Error':'case_error'}[outcome_kind]
        goal=evidence.Goal(events[0].target+'_eval','case_input' if public else '',expected,
                           events[0].before,events[0].after,'checked_replay',outcome_kind)
        return evidence.CaseBundle('rejection_reconstruct',goal,translation,tuple(events),
            data/'TraceData.v',data/'CaseData.v',run,'complete',run/'provenance.json')

    def emit(self, case, **kwargs):
        return reconstruct.emit_case(case,case.run,**kwargs)

    def test_more_than_1500_frames_preserves_postorder(self):
        rows=[event(i, i-1 if i>1 else 0, args=(f'value_{i}',)) for i in range(1,1602)]
        case=self.fixture(rows)
        sources=self.emit(case,fixture_goal=True)
        manifest=json.loads((case.run/'proof-manifest.json').read_text())
        self.assertEqual([row['id'] for row in manifest['lemmas']],list(range(1601,0,-1)))
        self.assertEqual(manifest['root'],'replay_1')
        self.assertEqual(len(sources.proof_modules),2)

    def test_success_fixture_keeps_success_outcome(self):
        case=self.fixture([event(1)])
        self.emit(case,fixture_goal=True)
        source=(case.run/'proof/ProgramProof.v').read_text()
        self.assertIn('(Success case_expected)',source)
        self.assertIn('Proof. eapply replay_1. Qed.',source)
        self.assertIn('Open Scope string_scope.',source)

    def test_success_public_goal_keeps_composition(self):
        rows=[event(1,target='Program_ok',kind='rel'),
              event(2,1,target='Program_ok',kind='rule'),
              event(3,2,target='flatten_p4program'),
              event(4,2,target='empty_typingContext'),
              event(5,2,target='Decls_ok',kind='rel')]
        constructors={'Program_ok':[
            '| Program_ok_eval_saved : Program_ok_eval ([]) (Some (p, v)) s (Success v) s',
            '| Program_ok_eval_empty : Program_ok_eval ([]) (None) s (Unmatch) s',
            '| Program_ok_eval_unmatch : Program_ok_eval_path p s (Unmatch) m -> Program_ok_eval ps saved m o t',
            '| Program_ok_eval_error : Program_ok_eval_path p s (Error err) m -> Program_ok_eval ps saved s (Error err) m',
            '| Program_ok_eval_success : Program_ok_eval_path p s (Success v) m -> Program_ok_eval ps None s (Success v) m']}
        case=self.fixture(rows,public=True,constructors=constructors)
        metadata=json.loads(case.translation.metadata_path.read_text())
        metadata['relations'].append({'name':'Program_ok_eval_path','constructors':[]})
        metadata['branches']=[{'call':'Program_ok','id':'Program_ok','location':'',
                               'helper':'Program_ok_path_1_id','otherwise':False}]
        case.translation.metadata_path.write_text(json.dumps(metadata))
        generated=case.translation.spec_dir/'Generated/InductiveRelations_0000.v'
        generated.write_text(generated.read_text()+'Inductive Program_ok_eval_path : Prop := .\n')
        self.emit(case)
        source=(case.run/'proof/ProgramProof.v').read_text()
        self.assertIn('From ProgramProofSupport Require Import ProgramComposition.',source)
        self.assertIn('eapply program_ok_compose; [eapply replay_3 | eapply replay_4 | eapply replay_5].',source)
        self.assertIn('(Success case_expected)',source)

    def test_unmatch_public_goal_directly_applies_root(self):
        case=self.fixture([event(1,target='Program_ok',outcome='Unmatch',after=3)],outcome_kind='Unmatch',public=True)
        self.emit(case)
        source=(case.run/'proof/ProgramProof.v').read_text()
        self.assertIn('\n Unmatch {| next_fresh := 3 |}',source)
        self.assertIn('Proof. eapply replay_1. Qed.',source)
        self.assertNotIn('ProgramComposition',source)

    def test_error_public_goal_directly_applies_root(self):
        case=self.fixture([event(1,target='Program_ok',outcome='Error (case_error)')],outcome_kind='Error',public=True)
        self.emit(case)
        source=(case.run/'proof/ProgramProof.v').read_text()
        self.assertIn('\n (Error case_error) {| next_fresh := 0 |}',source)
        self.assertIn('Proof. eapply replay_1. Qed.',source)
        self.assertNotIn('ProgramComposition',source)

    def test_nonbranching_error_uses_result_equality(self):
        case=self.fixture([event(1,outcome='Error (case_error)')],outcome_kind='Error')
        sources=self.emit(case,fixture_goal=True)
        source=sources.proof_modules[0].read_text()
        self.assertIn('replay_result_eq (fun e => Leaf_eval',source)
        self.assertIn('(Error e)',source)
        self.assertIn('} reflexivity.',source)

    def test_cache_retry_generalizes_dependency_subtree_and_preserves_left_to_right_reuse(self):
        rows=[event(1,target='Root',before=0,after=1),
              event(2,1,target='Cached',before=0,after=0),
              event(3,2,target='Dependency',before=0,after=0),
              event(4,1,target='Other',before=0,after=0),
              event(5,1,target='Cached',before=1,after=1),
              event(6,5,target='Cached',kind='cache-hit-func',before=1,after=1)]
        case=self.fixture(rows)
        self.emit(case,fixture_goal=True,concrete_stable=True)
        manifest=json.loads((case.run/'proof-manifest.json').read_text())
        self.assertEqual([row['id'] for row in manifest['lemmas']],[3,2,4,1])
        by_id={row['id']:row for row in manifest['lemmas']}
        self.assertTrue(by_id[2]['general'])
        self.assertTrue(by_id[3]['general'])
        self.assertFalse(by_id[4]['general'])
        self.assertEqual(by_id[1]['children'],['replay_2','replay_4'])

    def test_retry_without_cache_hits_keeps_stable_lemmas_concrete(self):
        case=self.fixture([event(1),event(2,1,target='Dependency')])
        sources=self.emit(case,fixture_goal=True,concrete_stable=True)
        self.assertNotIn('forall st',sources.proof_modules[0].read_text())

    def test_unbound_external_event_is_rejected_before_sources_are_emitted(self):
        case=self.fixture([event(1),event(2,1,target='Absent')],constructors={
            'Absent':['| Absent_eval_case_0 : @UnboundExternal N N "absent" -> Absent_eval']})
        with self.assertRaisesRegex(reconstruct.IncompleteProofError,'unbound external callable: Absent'):
            self.emit(case,fixture_goal=True)
        self.assertFalse((case.run/'proof').exists())

if __name__=='__main__':
    unittest.main()
