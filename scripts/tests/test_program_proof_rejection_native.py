"""Unit regressions for native rejection evidence; never build toolchains."""
from copy import deepcopy
from pathlib import Path
import json
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from scripts.property.program_proof import native


class CertificateTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir=native.STATE / 'checks')
        self.addCleanup(self.temp.cleanup)
        self.metadata = Path(self.temp.name) / 'metadata.json'
        self.write_metadata()

    def write_metadata(self, family="callableId'", sites=None, branches=None, extra=None):
        if sites is None:
            sites = [('ALAbort', 'fixture:4', 'partial expression failed'),
                     ('StructureError', 'fixture:4', 'assignment structure mismatch'),
                     ('(HostKind HostAssertion)', 'fixture:5', 'partial expression failed'),
                     ('(HostKind HostConversion)', 'fixture:6', 'index exceeds the pinned OCaml int range'),
                     ('(HostKind HostInvalidArgument)', 'fixture:7', 'String.sub / Bytes.sub')]
        rows = [f'| {family}_eval_path_case_{i} : Error (error_at "{loc}" (primitive_error {kind} "{msg}"))'
                for i, (kind, loc, msg) in enumerate(sites)]
        relations = [{'name': family + '_eval', 'constructors': extra or ['| ' + family + '_eval_case_0 : True']},
                     {'name': family + '_eval_path', 'constructors': rows}]
        self.metadata.write_text(json.dumps({'relations': relations, 'branches': branches or []}))

    def event(self, id=1, parent=0, kind='func', source="callableId'", target="callableId'", outcome='Error', cause=None):
        return dict(id=id, parent=parent, kind=kind, source=source, target=target,
                    location='fixture:1' if kind in ('clause', 'rule') else '',
                    args=[], outcome=outcome, before=0, after=0, complete=True, cause=cause)

    def cause(self, kind='InternalFailure', **fields):
        cause = dict(kind=kind, origin_id=1, origin_source="callableId'",
                     origin_target="callableId'", propagated=False)
        if kind == 'InternalFailure':
            cause.update(origin_site=dict(kind='ALAbort', location='fixture:4'),
                         leaves=[dict(location='native:4', message='index out of bounds')],
                         decl_location='fixture:0')
        elif kind == 'HostRaised':
            cause.update(ocaml_payload='Assert_failure', ocaml_location='interp.ml:1:2',
                         ocaml_message='assertion failed', origin_site=dict(kind='HostAssertion', location='fixture:5'),
                         decl_kind='FuncDecD', decl_location='fixture:0')
        cause.update(fields)
        return cause

    def resolve(self, rows):
        return native.resolve_error_certificate(rows, self.metadata)

    def test_primitive_kind_disambiguates_shared_location_without_mutating_input(self):
        rows = [self.event(cause=self.cause())]
        original = deepcopy(rows)
        resolved, definitions = self.resolve(rows)
        self.assertEqual(rows, original)
        self.assertEqual(resolved[0]['outcome'], 'Error (case_error)')
        self.assertEqual(definitions, 'Definition case_error : ExecutionError := InternalErr (InternalFailure "fixture:4" "partial expression failed").\n')
        rows[0]['cause']['origin_site']['kind'] = 'StructureError'
        self.assertIn('"assignment structure mismatch"', self.resolve(rows)[1])

    def test_inline_host_payloads_require_matching_primitive_site(self):
        for payload, kind, location, detail in [
            ('Assert_failure', 'HostAssertion', 'fixture:5', 'partial expression failed'),
            ('Z.Overflow', 'HostConversion', 'fixture:6', 'index exceeds the pinned OCaml int range'),
            ('Invalid_argument', 'HostInvalidArgument', 'fixture:7', 'String.sub / Bytes.sub')]:
            with self.subTest(payload=payload):
                rows = [self.event(cause=self.cause('HostRaised', ocaml_payload=payload,
                        origin_site=dict(kind=kind, location=location),
                        ocaml_message={'Assert_failure':'assertion failed','Z.Overflow':'Z.Overflow','Invalid_argument':'String.sub / Bytes.sub'}[payload]))]
                text = self.resolve(rows)[1]
                self.assertIn('host_kind := ' + kind, text)
                self.assertIn('host_detail := "' + detail + '"', text)
        for payload, site in [('Failure', 'HostConversion'), ('Invalid_argument', 'ALAbort'),
                              ('Z.Overflow', 'HostAssertion')]:
            with self.subTest(rejected=payload, site=site):
                with self.assertRaisesRegex(native.IncompleteError, 'host-vs-internal cause mismatch'):
                    self.resolve([self.event(cause=self.cause('HostRaised', ocaml_payload=payload,
                        origin_site=dict(kind=site, location='fixture:4')))])

    def test_exact_sites_and_ambiguous_metadata_are_rejected(self):
        for site in [None, {'kind': 'ALAbort', 'location': 'other:4'},
                     {'kind': 'HostConversion', 'location': 'fixture:6'},
                     {'kind': [], 'location': 'fixture:4'}]:
            with self.subTest(site=site), self.assertRaises(native.IncompleteError):
                self.resolve([self.event(cause=self.cause(origin_site=site))])
        self.write_metadata(sites=[('ALAbort', 'fixture:4', 'one'), ('ALAbort', 'fixture:4', 'two')])
        with self.assertRaisesRegex(native.IncompleteError, 'ambiguous'):
            self.resolve([self.event(cause=self.cause())])

    def test_propagating_root_and_caught_inner_origin_get_distinct_definitions(self):
        root = self.cause(origin_id=4, propagated=True)
        caught = self.cause(origin_id=3, origin_site={'kind': 'StructureError', 'location': 'fixture:4'})
        rows = [self.event(cause=root), self.event(2, 1, outcome='Success 7%N'),
                self.event(3, 2, cause=caught), self.event(4, 1, cause=self.cause(origin_id=4))]
        resolved, text = self.resolve(rows)
        self.assertEqual([r['outcome'] for r in resolved],
                         ['Error (case_error)', 'Success 7%N', 'Error (case_error_3)', 'Error (case_error)'])
        self.assertEqual(text.count('Definition '), 2)
        self.assertIn('Definition case_error_3 :', text)
        self.assertEqual(self.resolve(resolved), (resolved, text))

    def test_broken_origin_identity_or_propagation_is_rejected(self):
        for changes in [dict(origin_id=99), dict(origin_source='other'), dict(origin_target='other'),
                        dict(propagated=True), dict(origin_id=True)]:
            with self.subTest(changes=changes), self.assertRaises(native.IncompleteError):
                self.resolve([self.event(cause=self.cause(**changes))])
        origin = self.cause(origin_id=3)
        rows = [self.event(cause={**origin, 'propagated': True}),
                self.event(2, 1, outcome='Success 7%N'), self.event(3, 2, cause=origin)]
        with self.assertRaises(native.IncompleteError):
            self.resolve(rows)
        rows = [self.event(cause=self.cause()), self.event(2, 1, cause=self.cause(origin_id=2))]
        with self.assertRaises(native.IncompleteError):
            self.resolve(rows)

    def test_host_exception_cannot_use_an_internal_only_site(self):
        with self.assertRaisesRegex(native.IncompleteError, 'host-vs-internal cause mismatch'):
            self.resolve([self.event(cause=self.cause('HostRaised', ocaml_payload='Z.Overflow',
                ocaml_message='Z.Overflow', origin_site={'kind':'HostConversion','location':'fixture:4'}))])

    def test_sealed_wrong_error_name_or_error_without_cause_is_rejected(self):
        for row in [self.event(cause=None), self.event(outcome='Error (case_error_99)', cause=self.cause()),
                    self.event(outcome='Success 1%N', cause=self.cause())]:
            with self.subTest(row=row), self.assertRaises(native.IncompleteError):
                self.resolve([row])

    def test_nondeterminism_matches_actual_successful_branches_and_order(self):
        branches = [dict(call="callableId'", id='first', location='fixture:1', helper="callableId'_path_1_id", otherwise=False),
                    dict(call="callableId'", id='second', location='fixture:1', helper="callableId'_path_2_id", otherwise=False)]
        self.write_metadata(branches=branches)
        c = self.cause('Nondeterminism', first_branch={'source':'first','location':'fixture:1'},
                       second_branch={'source':'second','location':'fixture:1'})
        rows = [self.event(cause=c), self.event(2,1,'clause','first',outcome='Success 7%N'),
                self.event(3,1,'clause','second',outcome='Success 7%N')]
        text = self.resolve(rows)[1]
        self.assertIn('Nondeterminism {| path_name := "first";', text)
        for mutate in ['location', 'order', 'unmatch']:
            altered = deepcopy(rows)
            if mutate == 'location': altered[0]['cause']['first_branch']['location'] = 'bad'
            if mutate == 'order': altered[0]['cause']['first_branch'], altered[0]['cause']['second_branch'] = c['second_branch'], c['first_branch']
            if mutate == 'unmatch': altered[1]['outcome'] = 'Unmatch'
            with self.subTest(mutate=mutate), self.assertRaises(native.IncompleteError): self.resolve(altered)

    def test_external_payloads_quote_strings_and_reject_unbound_model(self):
        for payload, location, message, term in [('Unmatch','','','ExternalRaised PublicUnmatch'),
            ('Abort','stub','a "quote"','ExternalRaised (Abort "stub" "a ""quote""")')]:
            c=self.cause('ExternalRaised',payload=payload,location=location,message=message)
            self.assertIn(term, self.resolve([self.event(cause=c)])[1])
        self.write_metadata(extra=["| callableId'_eval_case_0 : @UnboundExternal N N \"missing\" tt"])
        with self.assertRaisesRegex(native.IncompleteError, 'unbound external callable'):
            self.resolve([self.event(cause=self.cause('ExternalRaised',payload='Unmatch',location='',message=''))])

    def test_builtin_contract_uses_payload_and_message(self):
        cases = [
            ('bitacc','Invalid_argument','bitslice x[y:z] must have y > z > 0','bitslice x[y:z] must have y > z > 0'),
            ('bitacc','Z.Overflow','Z.Overflow','Bigint.to_int_exn'),
            ('bitacc_replace','Z.Overflow','Z.Overflow','Bigint.to_int_exn'),
            ('bitacc_replace','Invalid_argument','Z.shift_left: count argument must be nonnegative','Bigint.shift_left: negative shift'),
            ('partition_','Z.Overflow','Z.Overflow','partition_: Bigint.to_int_exn'),
            ('text_to_int','Failure','of_string.Bigint: invalid digit','Bigint.of_string'),
            ('print_','Failure','unsupported p4 value','P4.Unparse: unsupported value'),
            ('split_text','Assert_failure','assertion failed','split_text: separator length must be one'),
            ('strip_prefix','Assert_failure','assertion failed','strip_prefix: prefix assertion'),
            ('strip_suffix','Assert_failure','assertion failed','strip_suffix: suffix assertion'),
            ('adds_map','Invalid_argument','List.fold_left2','List.fold_left2: length mismatch'),
            ('int_to_bits_unsigned','Invalid_argument','Array.make','Array.init: negative width'),
            ('int_to_bits_signed','Invalid_argument','Array.make','Array.init: negative width')]
        for builtin,payload,message,detail in cases:
            with self.subTest(builtin=builtin,payload=payload):
                self.write_metadata(family=builtin,sites=[],extra=[f'| {builtin}_eval_case_1 : Error (error_at "decl:1" primitive_error_2)'])
                c=self.cause('HostRaised',origin_source=builtin,origin_target=builtin,decl_kind='BuiltinDecD',
                             decl_location='decl:1',origin_site=None,ocaml_payload=payload,ocaml_message=message)
                rows=[self.event(source=builtin,target=builtin,cause=c)]
                text=self.resolve(rows)[1]
                self.assertIn('host_location := "decl:1"',text)
                self.assertIn('host_detail := "'+detail+'"',text)
                rows[0]['cause']['ocaml_payload']='Uncaught'
                with self.assertRaises(native.IncompleteError):self.resolve(rows)
        for payload,message in [('Invalid_argument','unrelated'),('Failure','of_string.Bigint: bad'),('Z.Overflow','bad')]:
            self.write_metadata(family='bitacc',sites=[],extra=['| bitacc_eval_case_0 : Error (error_at "decl:1" e)'])
            with self.subTest(rejected=(payload,message)),self.assertRaises(native.IncompleteError):
                self.resolve([self.event(source='bitacc',target='bitacc',cause=self.cause('HostRaised',
                    origin_source='bitacc',origin_target='bitacc',decl_kind='BuiltinDecD',decl_location='decl:1',
                    origin_site=None,ocaml_payload=payload,ocaml_message=message))])

    def test_real_metadata_collision_counts_and_apostrophe_resolution(self):
        path=native.STATE/'checks/program-proof.translation._h7oaw2f/spec/replay-metadata.json'
        if not path.is_file():self.skipTest('fixed P4 translation absent')
        sites=native._primitive_error_sites(json.loads(path.read_text()))
        coarse={}
        for (family,kind,location),details in sites.items():
            cls='HostRaised' if kind.startswith('Host') else 'InternalFailure'
            coarse.setdefault((family,cls,location),set()).update((kind,d) for d in details)
        self.assertEqual(sum(len(v)>1 for v in coarse.values()),376)
        self.assertEqual(sum(len(v)>1 for v in sites.values()),0)
        data=json.loads(path.read_text())
        location=next(loc for family,kind,loc in sites if family=='flatten_parameterList' and kind=='StructureError' and loc.endswith(':226.28-226.63'))
        for kind,detail in [('ALAbort','partial expression failed'),('StructureError','assignment structure mismatch')]:
            c=self.cause(origin_source='flatten_parameterList',origin_target='flatten_parameterList',origin_site={'kind':kind,'location':location})
            self.assertIn('"'+detail+'"',native.resolve_error_certificate([self.event(source='flatten_parameterList',target='flatten_parameterList',cause=c)],path)[1])


class NativeReportTests(unittest.TestCase):
    def reports(self, outcome='Success'):
        report=dict(outcome=outcome,initial_fresh=0,fresh=2,input_digest='input',output_digest='output',
                    failtrace_digest='trace',has_nondeterminism=False,
                    abort={'location':'stub:1','message':'abort'},
                    exception={'payload':'Z.Overflow','location':'native.ml:1','message':'Z.Overflow'})
        return [deepcopy(report) for _ in range(3)]

    def compare(self,reports,data=None):
        return native._compare_native_reports(reports,data or [b'CaseData']*3)

    def test_each_modeled_outcome_requires_exact_three_way_agreement(self):
        for outcome in ['Success','Unmatch','Abort','HostException']:
            reports=self.reports(outcome)
            self.assertTrue(self.compare(reports)['same_fresh'])
            for field,value in [('outcome','other'),('fresh',3),('input_digest','other')]:
                altered=deepcopy(reports);altered[2][field]=value
                with self.subTest(outcome=outcome,field=field),self.assertRaises(native.IncompleteError):self.compare(altered)
            with self.subTest(data=outcome),self.assertRaises(native.IncompleteError):self.compare(reports,[b'a',b'b',b'a'])

    def test_unmatch_digest_and_nondeterminism_disagreement_rejected(self):
        for field,value in [('failtrace_digest','different'),('has_nondeterminism',True)]:
            reports=self.reports('Unmatch');reports[1][field]=value
            with self.subTest(field=field),self.assertRaises(native.IncompleteError):self.compare(reports)

    def test_host_location_is_variant_local_but_payload_and_message_are_exact(self):
        reports=self.reports('HostException');reports[1]['exception']['location']='other/native.ml:1'
        self.assertTrue(self.compare(reports)['same_exception'])
        for field in ['payload','message']:
            altered=deepcopy(reports);altered[1]['exception'][field]='different'
            with self.subTest(field=field),self.assertRaises(native.IncompleteError):self.compare(altered)

    def test_abort_location_is_semantic_and_must_match(self):
        reports=self.reports('Abort');reports[1]['abort']['location']='other'
        with self.assertRaises(native.IncompleteError):self.compare(reports)

    def test_parse_error_locations_do_not_mask_parse_error_classification(self):
        reports=[{'outcome':'ParseError','parse_error':{'location':loc,'message':'bad syntax'}} for loc in ['original/a:1','snapshot/a:1','snapshot/a:1']]
        with self.assertRaisesRegex(native.IncompleteError,'parse-error:'):self.compare(reports)
        reports[1]['outcome']='Success'
        with self.assertRaisesRegex(native.IncompleteError,'outcome'):self.compare(reports)

    def test_malformed_or_missing_native_fields_fail_closed(self):
        for field,value in [('fresh',True),('has_nondeterminism','false'),('failtrace_digest',None)]:
            reports=self.reports('Unmatch');reports[0][field]=value
            with self.subTest(field=field),self.assertRaises(native.IncompleteError):self.compare(reports)


class CollectionTests(unittest.TestCase):
    def collect(self, outcome, root_outcome, cause=None):
        temporary = tempfile.TemporaryDirectory(dir=native.STATE / 'checks')
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        run = root / 'run'
        run.mkdir()
        inputs = run / 'inputs'
        inputs.mkdir()
        provenance = inputs / 'provenance.json'
        provenance.write_text('{"files": []}')
        source = root / 'input.p4'
        source.write_text('const bit<8> wrong = true;\n')
        metadata = root / 'metadata.json'
        metadata.write_text(json.dumps({'relations': [
            {'name': 'Program_ok_eval', 'constructors': ['| Program_ok_eval_case_0 : True']},
            {'name': 'Program_ok_eval_path', 'constructors': [
                '| Program_ok_eval_path_case_1 : Error (error_at "fixture:4" (primitive_error ALAbort "partial expression failed"))']}],
            'branches': []}))
        translation = SimpleNamespace(root=root, inputs=[], metadata_path=metadata,
            metadata_sha256='metadata', translation_sha256='translation', source_provenance_sha256='source')
        cache = root / 'cache'
        (cache / 'logs').mkdir(parents=True)
        (cache / 'logs/recording-patch.log').write_text('applied')
        probe = SimpleNamespace(path=cache, key='probe', manifest_sha256='manifest')
        report = NativeReportTests().reports(outcome)[0]
        report['fresh'] = 0
        row = dict(id=1, parent=0, kind='rel', source='Program_ok', target='Program_ok',
                   location='', args=['case_input'], before=0, after=0, complete=True,
                   outcome=root_outcome, cause=cause)

        def execute(label, argv, current_run, timeout):
            output, mode = Path(argv[1]), argv[2]
            (output / (mode + '-result.json')).write_text(json.dumps(report))
            if outcome != 'ParseError':
                (output / ('coq/CaseData-' + mode + '.v')).write_text('Definition case_input := tt.\n')
            if mode == 'replay' and outcome != 'ParseError':
                (output / 'replay-events.json').write_text(json.dumps([row]))
                (output / 'coq/TraceData.v').write_text('From ALCoq Require Import Execution.\n')

        with patch.object(native, 'snapshot_input', return_value=native.InputSnapshot(source, (), provenance)), \
             patch.object(native, '_frontend_source', return_value=(root/'archive', {})), \
             patch('scripts.property.program_proof.shared_probe.ensure', return_value=probe), \
             patch.object(native, '_checked_run', side_effect=execute):
            return native.collect_case(translation, source, (), 'rejection_unit', run, 20)

    def test_unmatch_collection_seals_seven_field_goal_without_expected_value(self):
        case = self.collect('Unmatch', 'Unmatch')
        self.assertEqual(case.goal.outcome_kind, 'Unmatch')
        self.assertEqual(case.goal.expected_term, '')
        self.assertEqual(json.loads((case.run/'case-bundle.json').read_text())['goal']['outcome_kind'], 'Unmatch')

    def test_error_collection_resolves_before_parsing_and_appends_only_trace_data(self):
        cause = dict(kind='InternalFailure', origin_id=1, origin_source='Program_ok',
                     origin_target='Program_ok', propagated=False,
                     origin_site={'kind':'ALAbort','location':'fixture:4'},
                     leaves=[{'location':'native:4','message':'out of bounds'}], decl_location='fixture:0')
        case = self.collect('Unmatch', 'Error', cause)
        self.assertEqual(case.goal.outcome_kind, 'Error')
        self.assertEqual(case.goal.expected_term, 'case_error')
        self.assertEqual(case.events[0].outcome, 'Error (case_error)')
        self.assertIn('Definition case_error : ExecutionError', case.trace_data.read_text())
        self.assertNotIn('case_error', case.case_data.read_text())

    def test_parse_error_collection_does_not_require_case_data(self):
        with self.assertRaisesRegex(native.IncompleteError, 'parse-error:'):
            self.collect('ParseError', '')

    def test_thrown_external_unmatch_keeps_external_error_class(self):
        cause = dict(kind='ExternalRaised', origin_id=1, origin_source='Program_ok',
                     origin_target='Program_ok', propagated=False, payload='Unmatch', location='', message='')
        case = self.collect('Unmatch', 'Error', cause)
        self.assertEqual(case.goal.outcome_kind, 'Error')
        self.assertIn('ExternalRaised PublicUnmatch', case.trace_data.read_text())


if __name__=='__main__':unittest.main()
