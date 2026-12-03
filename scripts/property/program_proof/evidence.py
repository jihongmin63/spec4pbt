"""Validate fixed translation and replay data before constructing Coq proofs."""

from __future__ import annotations

from dataclasses import dataclass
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
    relation_names: set[str] = set()
    constructor_lines: dict[str, str] = {}
    for path in sorted((spec_dir / "Generated").glob("InductiveRelations_*.v")):
        for line in path.read_text().splitlines():
            relation = re.match(r"(?:(?:Monomorphic )?Inductive|with) (\w+) :", line)
            if relation:
                relation_names.add(relation[1])
            constructor = re.match(r"\| (\w+) :", line)
            if constructor:
                constructor_lines[constructor[1]] = line
    for row in metadata["relations"]:
        if row["name"] not in relation_names:
            raise ValueError(f"metadata relation absent from generated source: {row['name']}")
        for constructor in row["constructors"]:
            name = re.match(r"\| (\w+) :", constructor)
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
    events: list[ReplayEvent] = []
    seen: set[int] = set()
    roots = 0
    for row in rows:
        try:
            event = ReplayEvent(row["id"], row["parent"], row["kind"], row["target"],
                                row["source"], row["location"], tuple(row["args"]),
                                row["outcome"], row["before"], row["after"],
                                row.get("complete"))
        except (KeyError, TypeError) as error:
            raise ValueError(f"malformed replay event: {error}") from error
        if not isinstance(event.id, int) or event.id <= 0 or event.id in seen:
            raise ValueError(f"duplicate or invalid event id: {event.id}")
        if event.parent == 0:
            roots += 1
        elif event.parent not in seen:
            raise ValueError(f"missing, forward, or cyclic parent for event {event.id}")
        if event.complete is not None and event.complete is not True:
            raise ValueError(f"incomplete replay event {event.id}")
        seen.add(event.id)
        events.append(event)
    if roots != 1 or not events or events[0].parent != 0:
        raise ValueError("replay must have exactly one root")
    return tuple(events)


def import_replay(translation: TranslationBundle, legacy: Path,
                  case_id: str, run: Path) -> CaseBundle:
    """Import E/L values and trace without copying any prior proof module."""
    if not CASE_ID.fullmatch(case_id):
        raise ValueError(f"invalid case id: {case_id}")
    legacy = legacy.resolve()
    run = run.resolve()
    if _inside(run, legacy) or _inside(legacy, run):
        raise ValueError("legacy evidence and output run must be distinct")
    if not same_translation(translation, load_translation(legacy)):
        raise ValueError("legacy evidence differs from fixed translation")
    source = _json(legacy / "source-provenance.json")
    files = source["reused_data_sha256"]
    for name, digest in files.items():
        _checked(Path(name), digest)
    original = Path(source["original_experiment"])
    events_path = original / "replay-events.json"
    trace_path = original / "coq/TraceData.v"
    case_path = original / "coq/CaseData-replay.v"
    events = parse_events(_json(events_path))
    root = events[0]
    old_result = _json(legacy / "result.json")
    if root.kind != "rel" or root.source != "Program_ok" or root.target != \
            "g_p4_rel_Program_x5f_ok" or not root.outcome.startswith("Success "):
        raise ValueError("legacy replay root is not a successful Program_ok call")
    initial, final = old_result["initial_fresh"], old_result["final_fresh"]
    if (root.before, root.after) != (initial, final):
        raise ValueError("legacy root fresh state differs from result")
    theorem = f"{case_id}_Program_ok"
    goal = Goal("g_p4_rel_Program_x5f_ok_execute", "case_input", "case_expected",
                initial, final, theorem)
    data = run / "data"
    data.mkdir(exist_ok=False)
    shutil.copy2(events_path, data / "events.json")
    shutil.copy2(trace_path, data / "TraceData.v")
    shutil.copy2(case_path, data / "CaseData.v")
    for original_path, copy in ((trace_path, data / "TraceData.v"),
                                (case_path, data / "CaseData.v")):
        if _sha256(original_path) != _sha256(copy):
            raise ValueError(f"legacy data changed during import: {original_path}")
    completeness = ("legacy-completeness-unrecorded" if any(e.complete is None for e in events)
                    else "complete")
    provenance = run / "provenance.json"
    provenance.write_text(json.dumps({
        "translation": str(translation.root),
        "metadata_sha256": translation.metadata_sha256,
        "legacy": str(legacy),
        "original_experiment": str(original),
        "source_sha256": files,
        "completeness": completeness,
        "goal": goal.__dict__,
    }, indent=2) + "\n")
    return CaseBundle(case_id, goal, translation, events, data / "TraceData.v",
                      data / "CaseData.v", run, completeness, provenance)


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
    events = parse_events(_json(previous / 'data/events.json'))
    goal = Goal(**manifest['goal'])
    if goal.entry_relation != 'g_p4_rel_Program_x5f_ok_execute' or \
            goal.input_term != 'case_input' or goal.expected_term != 'case_expected' or \
            events[0].kind != 'rel' or events[0].source != 'Program_ok' or \
            events[0].target != 'g_p4_rel_Program_x5f_ok' or \
            not events[0].outcome.startswith('Success ') or \
            (events[0].before, events[0].after) != (goal.initial_fresh, goal.final_fresh):
        raise ValueError('replay root differs from Program_ok goal')
    if manifest['completeness'] != 'complete' or not all(e.complete is True for e in events):
        raise ValueError('replay has incomplete events')
    data = run / 'data'
    data.mkdir()
    for name in ('TraceData.v', 'CaseData.v', 'events.json'):
        shutil.copy2(previous / 'data' / name, data / name)
        _checked(data / name, manifest['files']['data/' + name])
    goal = Goal(goal.entry_relation, goal.input_term, goal.expected_term,
                goal.initial_fresh, goal.final_fresh, case_id + '_Program_ok')
    provenance = run / 'provenance.json'
    provenance.write_text(json.dumps({'translation': str(translation.root),
        'replay': str(previous), 'case_bundle_sha256': _sha256(previous / 'case-bundle.json'),
        'goal': goal.__dict__}, indent=2) + '\n')
    case = CaseBundle(case_id, goal, translation, events, data / 'TraceData.v',
                      data / 'CaseData.v', run, 'complete', provenance)
    record_case(case)
    return case
