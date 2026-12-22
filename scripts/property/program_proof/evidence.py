"""Validate fixed translation and replay data before constructing Coq proofs."""

from __future__ import annotations

from dataclasses import dataclass, replace
from pathlib import Path
import hashlib
import json
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]
STATE = ROOT / "_opam-testing-theorems"
CASE_ID = re.compile(r"[A-Za-z][A-Za-z0-9_]*\Z")


@dataclass(frozen=True)
class TranslationBundle:
    root: Path
    spec_dir: Path
    metadata_path: Path
    metadata_sha256: str
    inputs: tuple[tuple[Path, str], ...]
    output_sha256: dict[str, str]
    runtime_sha256: dict[str, str]
    environment_sha256: dict[str, str]
    backend: dict[str, str]
    extern_bindings: dict[str, str]
    translation_sha256: str
    source_provenance_sha256: str
    proof_manifest_sha256: str
    extern_model_sha256: dict[str, str] | None


@dataclass(frozen=True)
class Goal:
    entry_relation: str
    input_term: str
    expected_term: str
    initial_fresh: int
    final_fresh: int
    theorem_name: str
    outcome_kind: str = 'Success'

    def __post_init__(self) -> None:
        if self.outcome_kind not in ('Success', 'Unmatch', 'Error'):
            raise ValueError('invalid goal outcome kind')
        if not isinstance(self.expected_term, str) or (
                self.expected_term != '' if self.outcome_kind == 'Unmatch'
                else not self.expected_term.strip()):
            raise ValueError('goal expected term differs from outcome kind')
        if any(type(value) is not int or value < 0
               for value in (self.initial_fresh, self.final_fresh)):
            raise ValueError('goal fresh states must be nonnegative integers')

    def outcome_term(self) -> str:
        return ('Unmatch' if self.outcome_kind == 'Unmatch' else
                '(' + self.outcome_kind + ' ' + self.expected_term + ')')

    def statement(self) -> str:
        base = self.entry_relation.removesuffix('_eval')
        input_term = (' ' + self.input_term) if self.input_term else ''
        return (f'{self.entry_relation}{input_term} ({base}_paths tt) None '
                f'{{| next_fresh := {self.initial_fresh} |}} {self.outcome_term()} '
                f'{{| next_fresh := {self.final_fresh} |}}')


@dataclass(frozen=True)
class ReplayEvent:
    id: int
    parent: int
    kind: str
    target: str
    source: str
    location: str
    args: tuple[str, ...]
    outcome: str
    before: int
    after: int
    complete: bool | None
    cause: dict | None = None


@dataclass(frozen=True)
class CaseBundle:
    case_id: str
    goal: Goal
    translation: TranslationBundle
    events: tuple[ReplayEvent, ...]
    trace_data: Path
    case_data: Path
    run: Path
    completeness: str
    provenance: Path
    trace_sha256: str = ""
    case_sha256: str = ""

    def __post_init__(self) -> None:
        if not self.trace_sha256:
            object.__setattr__(self, "trace_sha256", _sha256(self.trace_data))
        if not self.case_sha256:
            object.__setattr__(self, "case_sha256", _sha256(self.case_data))


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def _checked(path: Path, digest: str) -> Path:
    if not path.is_file() or _sha256(path) != digest:
        raise ValueError(f"source hash mismatch: {path}")
    return path


def _json(path: Path):
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError) as error:
        raise ValueError(f"invalid evidence: {path}: {error}") from error


def _inside(path: Path, ancestor: Path) -> bool:
    return path == ancestor or ancestor in path.parents


def load_translation(root: Path) -> TranslationBundle:
    """Read a generated relation bundle and check recorded source identities."""
    root = root.resolve()
    translation = _json(root / "translation.json")
    source = _json(root / "source-provenance.json")
    proof_sources = _json(root / "proof-source-manifest.json")["source_sha256"]
    if translation.get("profile") != "p4" or not translation.get("code_generation_complete"):
        raise ValueError("translation has no completed P4 code generation")
    spec_dir = root / "spec"
    output_sha256: dict[str, str] = {}
    for row in translation["output_files"]:
        relative = Path(row["path"])
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError(f"unsafe translation output path: {relative}")
        _checked(spec_dir / relative, row["sha256"])
        output_sha256[str(relative)] = row["sha256"]
    inputs = tuple((Path(row["path"]), row["sha256"]) for row in translation["inputs"])
    if [(str(p), h) for p, h in inputs] != [
        (row["path"], row["sha256"]) for row in source["input_sources"]
    ]:
        raise ValueError("translation input order or hash differs from provenance")
    for path, digest in inputs:
        _checked(path, digest)
    runtime = {
        name.removeprefix("support/"): digest
        for name, digest in proof_sources.items() if name.startswith("support/")
    }
    for name, digest in runtime.items():
        _checked(root / "support" / name, digest)
    for name, digest in source["environment_sha256"].items():
        # The recorded worktree may be copied; compare the tracked equivalent.
        _checked(ROOT / name, digest)
    for name, digest in source["translator_sha256"].items():
        _checked(ROOT / name, digest)
    backend = source["backend"]
    _checked(Path(backend["path"]), backend["sha256"])
    metadata_path = spec_dir / "replay-metadata.json"
    metadata = _json(metadata_path)
    relations = {row["name"]: row for row in metadata["relations"]}
    if len(relations) != len(metadata["relations"]):
        raise ValueError("duplicate metadata relation")
    from .reconstruct import _family
    _family({name: row['constructors'] for name, row in relations.items()})
    if 'Program_ok_eval' not in relations:
        raise ValueError('translation has no eval API v2 Program_ok relation')
    relation_names: set[str] = set()
    constructor_lines: dict[str, str] = {}
    for path in sorted((spec_dir / "Generated").glob("InductiveRelations_*.v")):
        for line in path.read_text().splitlines():
            relation = re.match(r"(?:(?:Monomorphic )?Inductive|with) ([A-Za-z_][A-Za-z0-9_']*) :", line)
            if relation:
                relation_names.add(relation[1])
            constructor = re.match(r"\| ([A-Za-z_][A-Za-z0-9_']*) :", line)
            if constructor:
                constructor_lines[constructor[1]] = line
    for row in metadata["relations"]:
        if row["name"] not in relation_names:
            raise ValueError(f"metadata relation absent from generated source: {row['name']}")
        for constructor in row["constructors"]:
            name = re.match(r"\| ([A-Za-z_][A-Za-z0-9_']*) :", constructor)
            if name is None or not constructor_lines.get(name[1], "").startswith(constructor):
                raise ValueError(f"metadata constructor absent from generated source: {row['name']}")
    return TranslationBundle(root, spec_dir, metadata_path, _sha256(metadata_path),
                             inputs, output_sha256, runtime,
                             source["environment_sha256"], backend,
                             translation["extern_bindings"],
                             _sha256(root / "translation.json"),
                             _sha256(root / "source-provenance.json"),
                             _sha256(root / "proof-source-manifest.json"),
                             translation["extern_model_sha256"])


def translation_identity(bundle: TranslationBundle) -> dict:
    """JSON-stable immutable content identity, independent of the bundle directory."""
    fields = ("metadata_sha256", "output_sha256", "runtime_sha256",
              "environment_sha256", "backend", "extern_bindings",
              "translation_sha256", "source_provenance_sha256",
              "proof_manifest_sha256", "extern_model_sha256")
    return {**{name: getattr(bundle, name) for name in fields},
            "inputs": [[str(path), digest] for path, digest in bundle.inputs]}


def same_translation(left: TranslationBundle, right: TranslationBundle) -> bool:
    """Compare immutable translation content independently of its directory."""
    return translation_identity(left) == translation_identity(right)


def create_run(parent: Path, case_id: str) -> Path:
    if not CASE_ID.fullmatch(case_id):
        raise ValueError(f"invalid case id: {case_id}")
    parent = parent.resolve()
    if not _inside(parent, STATE.resolve()) or parent == STATE.resolve():
        raise ValueError("run parent must be a target-owned ignored directory")
    if not parent.is_dir():
        raise ValueError("run parent does not exist")
    current = parent
    while current != STATE.resolve():
        if any((current / name).exists() for name in
               ("translation.json", "source-provenance.json", "result.json")):
            raise ValueError("cannot create a run inside existing evidence")
        current = current.parent
    ignored = subprocess.run(["git", "check-ignore", "-q", str(parent)],
                             cwd=ROOT, capture_output=True)
    if ignored.returncode:
        raise ValueError("run parent is not ignored")
    return Path(tempfile.mkdtemp(prefix=f"program-proof.{case_id}.", dir=parent))


def parse_events(rows: list[dict]) -> tuple[ReplayEvent, ...]:
    """Reject malformed traces before proof generation can consume them."""
    if not isinstance(rows, list):
        raise ValueError('replay events must be a list')
    events: list[ReplayEvent] = []
    seen: set[int] = set()
    roots = 0
    for row in rows:
        if not isinstance(row, dict):
            raise ValueError('malformed replay event: expected an object')
        try:
            if any(not isinstance(row[key], str) for key in
                   ('kind', 'target', 'source', 'location', 'outcome')) or \
                    not isinstance(row['args'], list) or \
                    any(not isinstance(arg, str) for arg in row['args']) or \
                    any(type(row[key]) is not int or row[key] < 0
                        for key in ('id', 'parent', 'before', 'after')) or \
                    (row.get('cause') is not None and not isinstance(row['cause'], dict)):
                raise ValueError('malformed replay event field types')
            outcome = row['outcome']
            if outcome != 'Unmatch' and not (
                    outcome.startswith('Success ') and outcome[8:].strip() or
                    outcome.startswith('Error (') and outcome.endswith(')') and outcome[7:-1].strip()):
                raise ValueError('unresolved or invalid replay outcome')
            event = ReplayEvent(row['id'], row['parent'], row['kind'], row['target'],
                                row['source'], row['location'], tuple(row['args']),
                                outcome, row['before'], row['after'], row.get('complete'),
                                row.get('cause'))
        except (KeyError, TypeError) as error:
            raise ValueError(f'malformed replay event: {error}') from error
        if event.id <= 0 or event.id in seen:
            raise ValueError(f'duplicate or invalid event id: {event.id}')
        if event.parent == 0:
            roots += 1
        elif event.parent not in seen:
            raise ValueError(f'missing, forward, or cyclic parent for event {event.id}')
        if event.complete is not None and event.complete is not True:
            raise ValueError(f'incomplete replay event {event.id}')
        seen.add(event.id)
        events.append(event)
    if roots != 1 or not events or events[0].parent != 0:
        raise ValueError('replay must have exactly one root')
    return tuple(events)


def record_case(case: CaseBundle) -> Path:
    """Seal collected data for replay; this record makes no proof claim."""
    files = [case.trace_data, case.case_data, case.run / 'data/events.json', case.provenance,
             *sorted((case.run / 'inputs').rglob('*'))]
    hashes = {str(p.relative_to(case.run)): _sha256(p) for p in files if p.is_file()}
    path = case.run / 'case-bundle.json'
    if path.exists():
        raise ValueError('case bundle already exists')
    path.write_text(json.dumps({'schema_version': 1, 'translation': str(case.translation.root),
        'translation_sha256': case.translation.translation_sha256,
        'source_provenance_sha256': case.translation.source_provenance_sha256,
        'goal': case.goal.__dict__, 'completeness': case.completeness,
        'files': hashes}, indent=2) + '\n')
    return path



def _input_snapshot(previous: Path, hashes: dict[str, str]) -> tuple[dict, Path]:
    """Require the complete sealed snapshot, independent of earlier run paths."""
    if 'inputs/provenance.json' not in hashes:
        raise ValueError('replay manifest omits input snapshot provenance')
    provenance = _json(previous / 'provenance.json')
    recorded = Path(provenance.get('input_snapshot', ''))
    if not recorded.is_absolute() or recorded.name != 'provenance.json' or \
            recorded.parent.name != 'inputs':
        raise ValueError('invalid input snapshot provenance path')
    recorded_root = recorded.parent
    snapshot = _json(previous / 'inputs/provenance.json')

    def relative(name: str) -> str:
        path = Path(name)
        if not path.is_absolute() or '..' in path.parts or \
                not path.is_relative_to(recorded_root):
            raise ValueError('input snapshot path escapes snapshot')
        return str(Path('inputs') / path.relative_to(recorded_root))

    main = relative(snapshot['snapshot_input'])
    has_input = False
    for row in snapshot['files']:
        names = [row['snapshot'], *row['alternate_snapshots']]
        for name in names:
            if hashes.get(relative(name)) != row['sha256']:
                raise ValueError('replay manifest omits or changes input snapshot file')
        has_input |= row['original'] == snapshot['input'] and relative(names[0]) == main
    if not has_input:
        raise ValueError('input snapshot omits the P4 input')
    for name in snapshot['snapshot_include_order']:
        relative(name)
    return snapshot, recorded_root


def _matches_goal(goal: Goal, outcome: str) -> bool:
    return ((goal.outcome_kind == 'Success' and goal.expected_term == 'case_expected'
             and outcome.startswith('Success ')) or
            (goal.outcome_kind == 'Unmatch' and goal.expected_term == '' and outcome == 'Unmatch') or
            (goal.outcome_kind == 'Error' and goal.expected_term == 'case_error'
             and outcome == 'Error (case_error)'))


def _check_error_certificates(rows: list[dict], trace_text: str, metadata_path: Path) -> None:
    """Bind sealed error observations to metadata-derived concrete definitions."""
    if not isinstance(rows, list) or any(not isinstance(row, dict) for row in rows):
        raise ValueError('malformed sealed replay events')
    if not any(row.get('cause') is not None or str(row.get('outcome', '')).startswith('Error')
               for row in rows):
        return
    from .native import IncompleteError, resolve_error_certificate
    try:
        resolved, definitions = resolve_error_certificate(rows, metadata_path)
    except IncompleteError as error:
        raise ValueError('invalid sealed error certificate: ' + str(error)) from error
    actual = re.findall(r'^Definition case_error(?:_[0-9]+)? : ExecutionError := .*\n', trace_text, re.M)
    if resolved != rows or ''.join(actual) != definitions or not trace_text.endswith(definitions):
        raise ValueError('sealed error certificate differs from concrete TraceData definitions')


def import_case(translation: TranslationBundle, previous: Path,
                case_id: str, run: Path) -> CaseBundle:
    """Replay a newly collected bundle without importing any previous proof."""
    if not CASE_ID.fullmatch(case_id):
        raise ValueError(f"invalid case id: {case_id}")
    previous, run = previous.resolve(), run.resolve()
    if _inside(run, previous) or _inside(previous, run):
        raise ValueError('replay evidence and output run must be distinct')
    manifest = _json(previous / 'case-bundle.json')
    if manifest['schema_version'] != 1:
        raise ValueError('unsupported case bundle schema')
    old_translation = load_translation(Path(manifest['translation']))
    if not same_translation(translation, old_translation) or \
            manifest['translation_sha256'] != translation.translation_sha256 or \
            manifest['source_provenance_sha256'] != translation.source_provenance_sha256:
        raise ValueError('replay evidence differs from fixed translation')
    required = {'data/TraceData.v', 'data/CaseData.v', 'data/events.json', 'provenance.json'}
    if not required.issubset(manifest['files']):
        raise ValueError('replay manifest omits required data')
    for name, digest in manifest['files'].items():
        path = (previous / name).resolve()
        if not _inside(path, previous):
            raise ValueError('replay data path escapes bundle')
        _checked(path, digest)
    snapshot, snapshot_root = _input_snapshot(previous, manifest['files'])
    raw_events = _json(previous / 'data/events.json')
    _check_error_certificates(raw_events, (previous / 'data/TraceData.v').read_text(),
                              translation.metadata_path)
    events = parse_events(raw_events)
    goal = Goal(**manifest['goal'])
    if goal.entry_relation != 'Program_ok_eval' or \
            goal.input_term != 'case_input' or \
            events[0].kind != 'rel' or events[0].source != 'Program_ok' or \
            events[0].target != 'Program_ok' or \
            not _matches_goal(goal, events[0].outcome) or \
            (events[0].before, events[0].after) != (goal.initial_fresh, goal.final_fresh):
        raise ValueError('replay root differs from Program_ok goal')
    if manifest['completeness'] != 'complete' or not all(e.complete is True for e in events):
        raise ValueError('replay has incomplete events')
    data = run / 'data'
    data.mkdir()
    for name in ('TraceData.v', 'CaseData.v', 'events.json'):
        shutil.copy2(previous / 'data' / name, data / name)
        _checked(data / name, manifest['files']['data/' + name])
    for name, digest in manifest['files'].items():
        if name.startswith('inputs/'):
            destination = run / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(previous / name, destination)
            _checked(destination, digest)

    def relocate(name: str) -> str:
        return str(run / 'inputs' / Path(name).relative_to(snapshot_root))

    snapshot['snapshot_input'] = relocate(snapshot['snapshot_input'])
    snapshot['snapshot_include_order'] = [relocate(name)
                                         for name in snapshot['snapshot_include_order']]
    for name in snapshot['snapshot_include_order']:
        Path(name).mkdir(parents=True, exist_ok=True)
    for row in snapshot['files']:
        row['snapshot'] = relocate(row['snapshot'])
        row['alternate_snapshots'] = [relocate(name) for name in row['alternate_snapshots']]
    (run / 'inputs/provenance.json').write_text(json.dumps(snapshot, indent=2) + '\n')
    goal = replace(goal, theorem_name=case_id + '_Program_ok')
    provenance = run / 'provenance.json'
    provenance.write_text(json.dumps({'translation': str(translation.root),
        'replay': str(previous), 'case_bundle_sha256': _sha256(previous / 'case-bundle.json'),
        'input_snapshot': str(run / 'inputs/provenance.json'),
        'goal': goal.__dict__}, indent=2) + '\n')
    case = CaseBundle(case_id, goal, translation, events, data / 'TraceData.v',
                      data / 'CaseData.v', run, 'complete', provenance)
    record_case(case)
    return case
