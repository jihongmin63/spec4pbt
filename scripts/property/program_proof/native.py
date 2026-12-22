"""Collect an independent baseline and a complete P4 proof trace."""

from __future__ import annotations

from dataclasses import dataclass
from copy import deepcopy
from pathlib import Path
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import tarfile

from .evidence import (CASE_ID, CaseBundle, Goal, ROOT, TranslationBundle,
                       parse_events, record_case)
from .verify import run_command


STATE = ROOT / '_opam-testing-theorems'
HARNESS = ROOT / 'scripts/property/native/program_proof'
SAFE_PATH = re.compile(r'[A-Za-z0-9_./-]+\Z')
ORIGINAL_INTERP_SHA256 = '124d9b1b87c4d5301cc9731e798d2d101cc3709c62284957145e829be60ebb85'
ORIGINAL_CTX_SHA256 = '6278c04e133826fdd20f240e8e6913f50d15692d9f003fdb277834d7eac7d507'


class IncompleteError(RuntimeError):
    """A concrete execution cannot yet be turned into a full proof."""


_IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_']*"
_COQ_STRING = r'"((?:[^\"]|\"\")*)"'
_PRIMITIVE_ERROR = re.compile(
    r'\berror_at\s+' + _COQ_STRING + r'\s+\(primitive_error\s+'
    r'(ALAbort|StructureError|\(HostKind\s+(HostAssertion|HostConversion|HostInvalidArgument)\))'
    r'\s+' + _COQ_STRING + r'\)')
_SEALED_ERROR = re.compile(r'Error \((case_error(?:_[1-9][0-9]*)?)\)\Z')


def _quote(value: str) -> str:
    return '"' + value.replace('"', '""') + '"'


def _primitive_error_sites(metadata: dict) -> dict[tuple[str, str, str], set[str]]:
    """Index primitive sites without conflating the two InternalFailure kinds."""
    from .reconstruct import _constructors, _family
    relations = {row['name']: row['constructors'] for row in metadata['relations']}
    families = _family(relations)
    sites: dict[tuple[str, str, str], set[str]] = {}
    for family, names in families.items():
        for name in names:
            _constructors(relations[name])
            for constructor in relations[name]:
                for location, kind, host_kind, detail in _PRIMITIVE_ERROR.findall(constructor):
                    key = family, host_kind or kind, location.replace('""', '"')
                    sites.setdefault(key, set()).add(detail.replace('""', '"'))
    return sites


def _builtin_host_detail(name: str, payload: str, message: str) -> str:
    """The pinned native builtin exception contract, distinct from inline AL."""
    if payload == 'Z.Overflow' and message == 'Z.Overflow':
        details = {'bitacc': 'Bigint.to_int_exn', 'bitacc_replace': 'Bigint.to_int_exn',
                   'partition_': 'partition_: Bigint.to_int_exn'}
        if name in details:
            return details[name]
    if payload == 'Invalid_argument':
        exact = {
            ('bitacc', 'bitslice x[y:z] must have y > z > 0'):
                'bitslice x[y:z] must have y > z > 0',
            ('adds_map', 'List.fold_left2'): 'List.fold_left2: length mismatch',
            ('int_to_bits_unsigned', 'Array.make'): 'Array.init: negative width',
            ('int_to_bits_signed', 'Array.make'): 'Array.init: negative width',
        }
        if (name, message) in exact:
            return exact[name, message]
        if name == 'bitacc_replace' and message.startswith('Z.shift_left: '):
            return 'Bigint.shift_left: negative shift'
    if payload == 'Failure':
        if name == 'text_to_int' and message.startswith('of_string.Bigint: '):
            return 'Bigint.of_string'
        if name == 'print_' and message:
            return 'P4.Unparse: unsupported value'
    if payload == 'Assert_failure' and message == 'assertion failed':
        details = {'split_text': 'split_text: separator length must be one',
                   'strip_prefix': 'strip_prefix: prefix assertion',
                   'strip_suffix': 'strip_suffix: suffix assertion'}
        if name in details:
            return details[name]
    raise IncompleteError('host-vs-internal cause mismatch: unsupported builtin exception ' + name)


def resolve_error_certificate(raw_events: list[dict], metadata_path: Path
                              ) -> tuple[list[dict], str]:
    """Resolve every independent cause chain, preserving caught inner errors.

    Re-resolving sealed rows is deliberately idempotent: imports can compare the
    returned definitions with TraceData instead of trusting supplied Coq terms.
    """
    try:
        metadata = json.loads(metadata_path.read_text())
        relations = {row['name']: row['constructors'] for row in metadata['relations']}
        if len(relations) != len(metadata['relations']):
            raise ValueError('duplicate relation')
        sites = _primitive_error_sites(metadata)
        branches = {(b['call'], b['id'], b['location']) for b in metadata['branches']}
        if len(branches) != len(metadata['branches']):
            raise ValueError('duplicate branch')
    except (KeyError, TypeError, ValueError) as error:
        raise IncompleteError('invalid error certificate metadata: ' + str(error)) from error
    if not isinstance(raw_events, list) or not raw_events:
        raise IncompleteError('error certificate needs a nonempty event list')
    rows = deepcopy(raw_events)
    by_id: dict[int, dict] = {}
    children: dict[int, list[dict]] = {}
    callers: dict[int, dict] = {}
    failing: dict[int, dict] = {}
    active: list[int] = []
    for row in rows:
        if not isinstance(row, dict):
            raise IncompleteError('malformed error certificate event')
        ident, parent = row.get('id'), row.get('parent')
        if type(ident) is not int or ident <= 0 or ident in by_id or type(parent) is not int:
            raise IncompleteError('invalid error certificate event identity')
        if not by_id:
            if parent != 0 or row.get('kind') not in ('rel', 'func'):
                raise IncompleteError('invalid error certificate root')
        else:
            while active and active[-1] != parent:
                active.pop()
            if not active:
                raise IncompleteError('invalid error certificate parent or event order')
        if row.get('kind') not in ('rel', 'func', 'rule', 'clause', 'cache-hit-rel', 'cache-hit-func') or \
                any(not isinstance(row.get(key), str) for key in ('source', 'target', 'location', 'outcome')) or \
                re.fullmatch(_IDENTIFIER, row['target']) is None or \
                row['target'] + '_eval' not in relations or row.get('complete') is not True:
            raise IncompleteError('malformed or incomplete error certificate event')
        for key in ('before', 'after'):
            if type(row.get(key)) is not int or row[key] < 0:
                raise IncompleteError('invalid error certificate fresh state')
        if not isinstance(row.get('args'), list) or any(not isinstance(arg, str) for arg in row['args']):
            raise IncompleteError('invalid error certificate event arguments')
        by_id[ident] = row
        children.setdefault(parent, []).append(row)
        callers[ident] = row if row['kind'] in ('rel', 'func') else callers[parent]
        active.append(ident)
        if row['kind'] in ('rule', 'clause') and (row['target'], row['source'], row['location']) not in branches:
            raise IncompleteError('recorded branch identity differs from translation')
        outcome, cause = row['outcome'], row.get('cause')
        if outcome == 'Error' or _SEALED_ERROR.fullmatch(outcome):
            if not isinstance(cause, dict):
                raise IncompleteError('Error event lacks a structured cause')
            failing[ident] = row
        elif outcome == 'Unmatch' or outcome.startswith('Success '):
            if cause is not None:
                raise IncompleteError('non-error event has an error cause')
        else:
            raise IncompleteError('unsupported error certificate outcome')

    def same_origin(a: dict, b: dict) -> bool:
        return {k: v for k, v in a.items() if k != 'propagated'} == \
               {k: v for k, v in b.items() if k != 'propagated'}

    origins: dict[int, dict] = {}
    for ident, row in failing.items():
        cause = row['cause']
        origin_id = cause.get('origin_id')
        if type(origin_id) is not int or origin_id not in failing or type(cause.get('propagated')) is not bool:
            raise IncompleteError('invalid error cause origin')
        origin = failing[origin_id]
        if origin['cause'].get('origin_id') != origin_id or origin['cause'].get('propagated') is not False:
            raise IncompleteError('error cause origin is itself propagated')
        call = callers[origin_id]
        if (cause.get('origin_source'), cause.get('origin_target')) != (call['source'], call['target']):
            raise IncompleteError('error cause source/target differs from its origin event')
        if not same_origin(cause, origin['cause']):
            raise IncompleteError('inconsistent propagated error cause')
        error_children = [child for child in children.get(ident, []) if child['id'] in failing]
        if cause['propagated']:
            if ident == origin_id or not error_children or \
                    not same_origin(cause, error_children[0]['cause']):
                raise IncompleteError('error cause does not follow the failing child chain')
        elif ident != origin_id or error_children:
            raise IncompleteError('error origin has a propagating error child')
        origins[origin_id] = origin

    def text(cause: dict, key: str) -> str:
        value = cause.get(key)
        if not isinstance(value, str):
            raise IncompleteError('malformed error cause ' + key)
        return value

    def primitive(cause: dict, allowed: set[str]) -> tuple[str, str, str]:
        site = cause.get('origin_site')
        if not isinstance(site, dict) or not isinstance(site.get('kind'), str) or site['kind'] not in allowed or \
                not isinstance(site.get('location'), str):
            raise IncompleteError('host-vs-internal cause mismatch: missing or incompatible origin site')
        key = cause['origin_target'], site['kind'], site['location']
        details = sites.get(key, set())
        if len(details) != 1:
            prefix = 'host-vs-internal cause mismatch: ' if site['kind'].startswith('Host') else ''
            raise IncompleteError(prefix + 'ambiguous or absent primitive error site: ' + str(key))
        return site['kind'], site['location'], next(iter(details))

    expressions: dict[int, str] = {}
    for ident, row in origins.items():
        cause = row['cause']
        target, kind = cause['origin_target'], cause.get('kind')
        declarations = relations[target + '_eval']
        if any('@UnboundExternal' in constructor for constructor in declarations):
            raise IncompleteError('unbound external callable: ' + target)
        if kind == 'Nondeterminism':
            successes = [child for child in children.get(ident, [])
                         if child['kind'] in ('rule', 'clause') and child['outcome'].startswith('Success ')]
            if row['kind'] not in ('rel', 'func') or len(successes) != 2:
                raise IncompleteError('nondeterminism lacks two successful branches')
            paths = []
            for field, child in zip(('first_branch', 'second_branch'), successes):
                branch = cause.get(field)
                if not isinstance(branch, dict) or \
                        (branch.get('source'), branch.get('location')) != (child['source'], child['location']) or \
                        (target, child['source'], child['location']) not in branches:
                    raise IncompleteError('nondeterminism branch identity or order differs')
                paths.append('{| path_name := ' + _quote(child['source']) +
                             '; path_location := ' + _quote(child['location']) + ' |}')
            expressions[ident] = 'InternalErr (Nondeterminism ' + ' '.join(paths) + ')'
        elif kind == 'InternalFailure':
            leaves = cause.get('leaves')
            if not isinstance(leaves, list) or not leaves or any(
                    not isinstance(leaf, dict) or any(not isinstance(leaf.get(k), str)
                    for k in ('location', 'message')) for leaf in leaves):
                raise IncompleteError('internal error lacks structured failtrace leaves')
            text(cause, 'decl_location')
            _, location, detail = primitive(cause, {'ALAbort', 'StructureError'})
            expressions[ident] = 'InternalErr (InternalFailure ' + _quote(location) + ' ' + _quote(detail) + ')'
        elif kind == 'ExternalRaised':
            payload, location, message = (text(cause, k) for k in ('payload', 'location', 'message'))
            if payload == 'Unmatch' and not location and not message:
                expressions[ident] = 'ExternalRaised PublicUnmatch'
            elif payload == 'Abort':
                expressions[ident] = 'ExternalRaised (Abort ' + _quote(location) + ' ' + _quote(message) + ')'
            else:
                raise IncompleteError('unsupported external error payload')
        elif kind == 'HostRaised':
            payload, _, message, decl_kind, decl_location = (text(cause, k) for k in
                ('ocaml_payload', 'ocaml_location', 'ocaml_message', 'decl_kind', 'decl_location'))
            if decl_kind == 'BuiltinDecD':
                detail = _builtin_host_detail(target, payload, message)
                locations = {match.replace('""', '"') for constructor in declarations
                             for match in re.findall(r'\berror_at\s+' + _COQ_STRING, constructor)}
                if locations != {decl_location}:
                    raise IncompleteError('builtin error declaration location differs from metadata')
                host_kind, location = 'HostConversion', decl_location
            else:
                expected = {'Assert_failure': 'HostAssertion', 'Z.Overflow': 'HostConversion',
                            'Invalid_argument': 'HostInvalidArgument'}.get(payload)
                if expected is None:
                    raise IncompleteError('host-vs-internal cause mismatch: unmodeled inline host exception')
                host_kind, location, detail = primitive(cause, {expected})
                native_message = {'Assert_failure': 'assertion failed', 'Z.Overflow': 'Z.Overflow',
                                  'Invalid_argument': detail}[payload]
                if message != native_message:
                    raise IncompleteError('host-vs-internal cause mismatch: inline exception detail differs')
            expressions[ident] = 'HostRaised {| host_kind := ' + host_kind + \
                '; host_location := ' + _quote(location) + '; host_detail := ' + _quote(detail) + ' |}'
        else:
            raise IncompleteError('unsupported structured error cause: ' + str(kind))
    root_origin = rows[0]['cause']['origin_id'] if rows[0]['id'] in failing else None
    names = {ident: 'case_error' if ident == root_origin else 'case_error_' + str(ident)
             for ident in origins}
    for ident, row in failing.items():
        expected = 'Error (' + names[row['cause']['origin_id']] + ')'
        if row['outcome'] != 'Error' and row['outcome'] != expected:
            raise IncompleteError('sealed error name differs from its cause chain')
        row['outcome'] = expected
    ordered = sorted(origins, key=lambda ident: (ident != root_origin, ident))
    definitions = ''.join('Definition ' + names[ident] + ' : ExecutionError := ' +
                          expressions[ident] + '.\n' for ident in ordered)
    return rows, definitions


def _compare_native_reports(reports: list[dict], case_data: list[bytes] | None = None) -> dict[str, bool]:
    """Compare semantic observations, excluding variant-local parser/host paths."""
    if len(reports) != 3 or any(not isinstance(report, dict) for report in reports):
        raise IncompleteError('native outcome reports are malformed')
    outcomes = [report.get('outcome') for report in reports]
    if any(not isinstance(outcome, str) for outcome in outcomes) or len(set(outcomes)) != 1:
        raise IncompleteError('native outcome differs across original, baseline, and recording')
    outcome = outcomes[0]
    if outcome == 'ParseError':
        raise IncompleteError('parse-error: Program_ok input could not be parsed')
    if outcome not in ('Success', 'Unmatch', 'Abort', 'HostException'):
        raise IncompleteError('unsupported native outcome: ' + str(outcome))
    for report in reports:
        if any(type(report.get(key)) is not int or report[key] < 0 for key in ('initial_fresh', 'fresh')) or \
                not isinstance(report.get('input_digest'), str):
            raise IncompleteError('native input or fresh report is malformed')
    comparison = {'same_fresh': len({(r['initial_fresh'], r['fresh']) for r in reports}) == 1,
                  'same_input_ast': len({r['input_digest'] for r in reports}) == 1}
    if case_data is not None:
        comparison['same_case_data'] = len(case_data) == 3 and case_data[0] == case_data[1] == case_data[2]
    if outcome == 'Success':
        comparison['same_output_ir'] = all(isinstance(r.get('output_digest'), str) for r in reports) and \
            len({r['output_digest'] for r in reports}) == 1
    elif outcome == 'Unmatch':
        if any(not isinstance(r.get('failtrace_digest'), str) or
               type(r.get('has_nondeterminism')) is not bool for r in reports):
            raise IncompleteError('native Unmatch digest or nondeterminism report is malformed')
        comparison['same_failtrace_digest'] = len({r['failtrace_digest'] for r in reports}) == 1
        comparison['same_has_nondeterminism'] = len({r['has_nondeterminism'] for r in reports}) == 1
    else:
        key, fields = ('abort', ('location', 'message')) if outcome == 'Abort' else \
                      ('exception', ('payload', 'message'))
        if any(not isinstance(r.get(key), dict) or any(not isinstance(r[key].get(field), str)
               for field in fields) for r in reports):
            raise IncompleteError('native ' + key + ' report is malformed')
        comparison['same_' + key] = len({tuple(r[key][field] for field in fields) for r in reports}) == 1
    if not all(comparison.values()):
        raise IncompleteError('native original, baseline, and recording differ: ' +
                              ', '.join(k for k, same in comparison.items() if not same))
    return comparison


@dataclass(frozen=True)
class InputSnapshot:
    input_path: Path
    include_dirs: tuple[Path, ...]
    provenance: Path


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def _safe(path: Path) -> Path:
    path = path.resolve()
    if not SAFE_PATH.fullmatch(str(path)):
        raise IncompleteError(f'unsupported-preprocessor-path: {path}')
    return path


def snapshot_input(input_file: Path, includes: tuple[Path, ...],
                   run: Path, timeout: int = 1800) -> InputSnapshot:
    """Snapshot exactly the preprocessor dependencies, keeping lookup order."""
    input_file = _safe(input_file)
    includes = tuple(_safe(path) for path in includes)
    _safe(run)
    if not input_file.is_file() or any(not path.is_dir() for path in includes):
        raise ValueError('missing P4 input or include directory')
    command = ['cc', *('-I' + str(path) for path in includes),
               '-undef', '-nostdinc', '-M', '-x', 'c', str(input_file)]
    try:
        result = subprocess.run(command, cwd=input_file.parent,
                                capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        raise IncompleteError('timeout: include dependency scan') from error
    if result.returncode:
        if 'No such file or directory' in result.stderr:
            raise ValueError('missing include dependency: ' + result.stderr[-1000:])
        raise IncompleteError('include dependency scan failed: ' + result.stderr[-1000:])
    try:
        dependencies = shlex.split(result.stdout.replace('\\\n', ' ').split(':', 1)[1])
    except (IndexError, ValueError) as error:
        raise IncompleteError('unreadable include dependency list') from error
    paths = [Path(name).resolve() for name in dependencies]
    if input_file not in paths:
        raise IncompleteError('include dependency list omits input')
    source_paths = [path for path in paths if path == input_file or
                    path.is_relative_to(input_file.parent) or
                    not any(path.is_relative_to(directory) for directory in includes)]
    source_anchor = Path(os.path.commonpath(
        [str(input_file.parent), *(str(path.parent) for path in source_paths)]))
    root = run / 'inputs'
    source_dir = root / 'source'
    include_dirs = tuple(root / f'include_{index:03d}' for index in range(len(includes)))
    source_dir.mkdir(parents=True, exist_ok=False)
    for path in include_dirs:
        path.mkdir()
    entries: list[dict[str, object]] = []
    for path in paths:
        _safe(path)
        if not path.is_file():
            raise ValueError(f'missing include dependency: {path}')
        targets: list[Path] = []
        if path in source_paths:
            targets.append(source_dir / path.relative_to(source_anchor))
        targets += [staged / path.relative_to(directory)
                    for directory, staged in zip(includes, include_dirs)
                    if path.is_relative_to(directory)]
        if not targets:
            raise IncompleteError(f'unsupported-include-layout: {path}')
        for target in dict.fromkeys(targets):
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
            if _sha256(path) != _sha256(target):
                raise ValueError(f'include snapshot changed: {path}')
        entries.append({'original': str(path), 'snapshot': str(targets[0]),
                        'alternate_snapshots': [str(target) for target in targets[1:]],
                        'sha256': _sha256(targets[0])})
    provenance = root / 'provenance.json'
    provenance.write_text(json.dumps({
        'input': str(input_file),
        'snapshot_input': str(source_dir / input_file.relative_to(source_anchor)),
        'include_order': [str(path) for path in includes],
        'snapshot_include_order': [str(path) for path in include_dirs],
        'files': entries,
    }, indent=2) + '\n')
    return InputSnapshot(source_dir / input_file.relative_to(source_anchor),
                         include_dirs, provenance)


def _frontend_source() -> tuple[Path, dict]:
    profile = json.loads((ROOT / 'translator/profiles/p4.json').read_text())
    source = ROOT / profile['frontend']['source_root']
    archive = ROOT / profile['frontend']['archive']
    if not source.is_dir() or _sha256(archive) != profile['frontend']['archive_sha256']:
        raise IncompleteError('pinned frontend source archive hash mismatch')
    with tarfile.open(archive) as bundle:
        for member in bundle:
            if not member.isfile():
                continue
            relative = Path(member.name)
            if relative.is_absolute() or '..' in relative.parts:
                raise ValueError('unsafe pinned frontend archive member')
            candidate = source / relative
            member_data = bundle.extractfile(member)
            if not candidate.is_file() or member_data is None or \
                    candidate.read_bytes() != member_data.read():
                raise ValueError(f'frontend source differs from pinned archive: {relative}')
    return archive, profile['frontend']


def _checked_run(label: str, argv: list[str], run: Path,
                 timeout: int) -> None:
    result = run_command(argv, run, run / 'logs' / (label + '.log'), timeout)
    if result.timed_out:
        raise IncompleteError(f'timeout: {label}')
    if result.returncode:
        raise IncompleteError(f'{label} failed: {result.log}')


def collect_case(translation: TranslationBundle, input: Path,
                 includes: tuple[Path, ...], case_id: str,
                 run: Path, timeout: int) -> CaseBundle:
    if not CASE_ID.fullmatch(case_id) or timeout <= 0:
        raise ValueError('invalid case id or timeout')
    run = run.resolve()
    snapshot = snapshot_input(input, includes, run, timeout)
    archive, frontend = _frontend_source()
    native = run / 'native'
    native.mkdir()
    spec_inputs = native / 'spec-inputs.json'
    spec_inputs.write_text(json.dumps([
        {'path': str(path), 'sha256': digest} for path, digest in translation.inputs
    ], indent=2) + '\n')
    for path, digest in translation.inputs:
        if _sha256(path) != digest:
            raise ValueError(f'translation input hash changed: {path}')
    from . import shared_probe
    try:
        probe = shared_probe.ensure(timeout)
    except shared_probe.CompilationError as error:
        raise IncompleteError(str(error)) from error
    executables = {variant: probe.path / variant / 'probe.exe'
                   for variant in ('baseline', 'recording')}
    patch_log = native / 'recording/logs/recording-patch.log'
    patch_log.parent.mkdir(parents=True)
    shutil.copy2(probe.path / 'logs/recording-patch.log', patch_log)

    def execute(label: str, variant: str, input_path: Path,
                include_dirs: tuple[Path, ...], mode: str) -> Path:
        output = native / label
        (output / 'coq').mkdir(parents=True)
        include_file = output / 'includes.json'
        include_file.write_text(json.dumps([str(path) for path in include_dirs]) + '\n')
        _checked_run(label,
            [str(executables[variant]), str(output), mode, str(input_path),
             str(include_file), str(spec_inputs)], run, timeout)
        return output

    snapshot_manifest = json.loads(snapshot.provenance.read_text())
    for entry in snapshot_manifest['files']:
        if _sha256(Path(entry['original'])) != entry['sha256']:
            raise ValueError('P4 source changed after snapshot: ' + entry['original'])
    original = execute('original', 'baseline', _safe(input),
                       tuple(_safe(path) for path in includes), 'cached')
    baseline = execute('baseline-result', 'baseline', snapshot.input_path,
                       snapshot.include_dirs, 'cached')
    recording = execute('recording-result', 'recording', snapshot.input_path,
                        snapshot.include_dirs, 'replay')
    reports = [json.loads((directory / (mode + '-result.json')).read_text())
               for directory, mode in [(original, 'cached'), (baseline, 'cached'),
                                       (recording, 'replay')]]
    # ParseError reports intentionally have no CaseData. Compare reports before
    # opening data files so differing original/snapshot parser paths stay local.
    comparison = _compare_native_reports(reports)
    data_files = [original / 'coq/CaseData-cached.v',
                  baseline / 'coq/CaseData-cached.v',
                  recording / 'coq/CaseData-replay.v']
    comparison = _compare_native_reports(reports, [path.read_bytes() for path in data_files])
    event_file = recording / 'replay-events.json'
    rows, error_definitions = resolve_error_certificate(json.loads(event_file.read_text()),
                                                        translation.metadata_path)
    events = parse_events(rows)
    initial, final = reports[2]['initial_fresh'], reports[2]['fresh']
    if events[0].target != 'Program_ok' or \
            (events[0].before, events[0].after) != (initial, final):
        raise IncompleteError('recorded root differs from Program_ok result')
    native_outcome = reports[2]['outcome']
    root = rows[0]
    outcome_kind = 'Error' if root['outcome'].startswith('Error ') else \
                   'Unmatch' if root['outcome'] == 'Unmatch' else 'Success'
    root_cause = root.get('cause') or {}
    compatible = {
        'Success': outcome_kind == 'Success',
        'Unmatch': outcome_kind == 'Unmatch' or outcome_kind == 'Error' and
                   (root_cause.get('kind') in ('InternalFailure', 'Nondeterminism') or
                    root_cause.get('kind') == 'ExternalRaised' and root_cause.get('payload') == 'Unmatch'),
        'Abort': outcome_kind == 'Error' and root_cause.get('kind') == 'ExternalRaised' and
                 root_cause.get('payload') == 'Abort' and
                 (root_cause.get('location'), root_cause.get('message')) ==
                 (reports[2].get('abort', {}).get('location'), reports[2].get('abort', {}).get('message')),
        'HostException': outcome_kind == 'Error' and root_cause.get('kind') == 'HostRaised' and
                        (root_cause.get('ocaml_payload'), root_cause.get('ocaml_message')) ==
                        (reports[2].get('exception', {}).get('payload'), reports[2].get('exception', {}).get('message')),
    }
    if not compatible[native_outcome]:
        raise IncompleteError('native outcome differs from the recorded root cause')
    data = run / 'data'
    data.mkdir()
    (data / 'events.json').write_text(json.dumps(rows, indent=2) + '\n')
    trace_text = (recording / 'coq/TraceData.v').read_text()
    (data / 'TraceData.v').write_text(trace_text +
        ('\n' if error_definitions and trace_text and not trace_text.endswith('\n') else '') + error_definitions)
    shutil.copy2(data_files[2], data / 'CaseData.v')
    comparison = {**comparison,
        'initial_fresh': initial, 'final_fresh': final,
        'event_count': len(events),
    }
    (native / 'comparison.json').write_text(json.dumps(comparison, indent=2) + '\n')
    expected = {'Success': 'case_expected', 'Unmatch': '', 'Error': 'case_error'}[outcome_kind]
    goal = Goal('Program_ok_eval', 'case_input', expected,
                initial, final, case_id + '_Program_ok', outcome_kind)
    provenance = run / 'provenance.json'
    provenance.write_text(json.dumps({
        'translation': str(translation.root),
        'metadata_sha256': translation.metadata_sha256,
        'input_snapshot': str(snapshot.provenance),
        'frontend': frontend,
        'shared_probe': {'path': str(probe.path), 'key': probe.key,
                         'manifest_sha256': probe.manifest_sha256},
        'recording_patch_sha256': _sha256(HARNESS / 'recording.patch'),
        'trace_module_sha256': _sha256(HARNESS / 'proof_trace.ml'),
        'original_interpreter_sha256': ORIGINAL_INTERP_SHA256,
        'original_context_sha256': ORIGINAL_CTX_SHA256,
        'goal': goal.__dict__,
    }, indent=2) + '\n')
    case = CaseBundle(case_id, goal, translation, events,
                      data / 'TraceData.v', data / 'CaseData.v', run,
                      'complete', provenance)

    record_case(case)
    return case
