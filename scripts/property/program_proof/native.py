"""Collect an independent baseline and a complete P4 proof trace."""

from __future__ import annotations

from dataclasses import dataclass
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
    frontend_env = Path(os.environ.get('PROGRAM_PROOF_FRONTEND_ENV',
                                       ROOT / 'environment/env.sh'))
    executables: dict[str, Path] = {}
    for variant in ('baseline', 'recording'):
        private = native / variant
        private.mkdir()
        with tarfile.open(archive) as bundle:
            bundle.extractall(private, filter='data')
        interp = private / 'p4spec/lib/interp/interp-al/interp.ml'
        ctx = private / 'p4spec/lib/interp/interp-al/ctx.ml'
        if _sha256(interp) != ORIGINAL_INTERP_SHA256 or \
                _sha256(ctx) != ORIGINAL_CTX_SHA256:
            raise IncompleteError('pinned interpreter source hash mismatch')
        target = private / 'p4spec/plan_proof'
        target.mkdir()
        for name in ('probe.ml', 'replay_data.ml', 'dune'):
            shutil.copy2(HARNESS / name, target / name)
        for name in ('coq_ir.ml', 'naming.ml', 'context.ml', 'data.ml', 'emit_data.ml'):
            shutil.copy2(ROOT / 'translator/src' / name, target / name)
        shutil.copy2(HARNESS / 'proof_trace.ml',
                     private / 'p4spec/lib/interp/interp-al/proof_trace.ml')
        if variant == 'recording':
            _checked_run('recording-patch',
                ['patch', '--batch', '--forward', '--fuzz=0', '-p1', '-i',
                 str(HARNESS / 'recording.patch')], private, timeout)
        _checked_run(variant + '-build',
            ['bash', str(frontend_env), 'frontend', 'dune', 'build',
             '--root', str(private), '-j', os.environ.get('JOBS', '1'),
             'p4spec/plan_proof/probe.exe'], run, timeout)
        executable = private / '_build/default/p4spec/plan_proof/probe.exe'
        if not executable.is_file():
            raise IncompleteError(f'{variant} build has no probe')
        executables[variant] = executable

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
    if any(report['outcome'] != 'Success' for report in reports):
        raise IncompleteError('Program_ok oracle did not succeed')
    data_files = [original / 'coq/CaseData-cached.v',
                  baseline / 'coq/CaseData-cached.v',
                  recording / 'coq/CaseData-replay.v']
    same_data = data_files[0].read_bytes() == data_files[1].read_bytes() == data_files[2].read_bytes()
    same_fresh = len({(report['initial_fresh'], report['fresh']) for report in reports}) == 1
    same_input_ast = len({report['input_digest'] for report in reports}) == 1
    same_output_ir = len({report['output_digest'] for report in reports}) == 1
    if not same_data or not same_fresh or not same_input_ast or not same_output_ir:
        raise IncompleteError('baseline and recording input, output, or fresh differ')
    event_file = recording / 'replay-events.json'
    events = parse_events(json.loads(event_file.read_text()))
    metadata = json.loads(translation.metadata_path.read_text())
    branches = {(row['call'], row['id'], row['location']) for row in metadata['branches']}
    if any((event.target, event.source, event.location) not in branches
           for event in events if event.kind in ('rule', 'clause')):
        raise IncompleteError('recorded branch identity differs from translation')
    if not all(event.complete is True for event in events):
        raise IncompleteError('recording has incomplete events')
    initial, final = reports[2]['initial_fresh'], reports[2]['fresh']
    if events[0].target != 'Program_ok' or \
            (events[0].before, events[0].after) != (initial, final):
        raise IncompleteError('recorded root differs from Program_ok result')
    data = run / 'data'
    data.mkdir()
    shutil.copy2(event_file, data / 'events.json')
    shutil.copy2(recording / 'coq/TraceData.v', data / 'TraceData.v')
    shutil.copy2(data_files[2], data / 'CaseData.v')
    comparison = {
        'same_input_ast': same_input_ast,
        'same_output_ir': same_output_ir,
        'same_fresh': same_fresh, 'same_case_data': same_data,
        'initial_fresh': initial, 'final_fresh': final,
        'event_count': len(events),
    }
    (native / 'comparison.json').write_text(json.dumps(comparison, indent=2) + '\n')
    goal = Goal('Program_ok_eval', 'case_input', 'case_expected',
                initial, final, case_id + '_Program_ok')
    provenance = run / 'provenance.json'
    provenance.write_text(json.dumps({
        'translation': str(translation.root),
        'metadata_sha256': translation.metadata_sha256,
        'input_snapshot': str(snapshot.provenance),
        'frontend': frontend,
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
