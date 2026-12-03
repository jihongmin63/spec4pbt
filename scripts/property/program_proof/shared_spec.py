"""Publish immutable, content-addressed Coq specifications under local ignored state."""
from __future__ import annotations

from dataclasses import asdict, dataclass
from pathlib import Path
import fcntl
import hashlib
import json
import os
import shutil
import subprocess
import time

from . import evidence
from .coq import _copy_sources, _generated_units, _sha256, flags, run_command

CACHE_ROOT = evidence.STATE / 'program-proof-spec'
# Record absolute bundle mappings as templates, independent of the temporary path.
COMPILATION_FLAGS = ['-q', '-noglob', *flags(Path('{build}'))]


class CompilationError(RuntimeError):
    """A build failed; its unpublished directory and logs have been preserved."""


@dataclass(frozen=True)
class SharedSpec:
    path: Path
    key: str
    manifest_sha256: str
    created: bool
    seconds: float


def _coq_env() -> Path:
    return Path(os.environ.get('PROGRAM_PROOF_COQ_ENV',
                               evidence.ROOT / 'environment/env.sh'))


def _identity(bundle: evidence.TranslationBundle, timeout: int) -> dict:
    current = evidence.load_translation(bundle.root)
    if not evidence.same_translation(current, bundle):
        raise ValueError('fixed translation changed before shared compilation')
    try:
        version = subprocess.run(['bash', str(_coq_env()), 'coqc', '--version'],
                                 cwd=evidence.ROOT, capture_output=True, text=True,
                                 timeout=timeout, check=True).stdout.strip()
    except (subprocess.SubprocessError, OSError) as error:
        raise CompilationError(f'cannot identify Coq version: {error}') from error
    if not version:
        raise CompilationError('empty Coq version')
    identity = evidence.translation_identity(bundle)
    return {'translation': identity,
            'composition_sha256': _sha256(
                evidence.ROOT / 'translator/proofs/p4/ProgramComposition.v'),
            'coq_version': version, 'compilation_flags': COMPILATION_FLAGS}


def _key(identity: dict) -> str:
    return hashlib.sha256(json.dumps(identity, sort_keys=True,
                                    separators=(',', ':')).encode()).hexdigest()


def _source_hashes(bundle: evidence.TranslationBundle, identity: dict) -> dict[str, str]:
    sources = {f'spec/{name}': digest for name, digest in bundle.output_sha256.items()
               if name.endswith('.v')}
    sources.update({f'support/{name}': digest for name, digest in bundle.runtime_sha256.items()
                    if name.endswith('.v')})
    sources['proof-support/ProgramComposition.v'] = identity['composition_sha256']
    return sources


def _inventory(path: Path, pattern: str) -> set[str]:
    return {str(p.relative_to(path)) for p in path.rglob(pattern) if p.is_file()}


def _validate(path: Path, bundle: evidence.TranslationBundle, identity: dict) -> str:
    if path.is_symlink() or any(p.is_symlink() for p in path.rglob('*')):
        raise ValueError('shared specification must not contain symlinks')
    manifest_path = path / 'manifest.json'
    manifest = evidence._json(manifest_path)
    if not isinstance(manifest, dict):
        raise ValueError('invalid shared specification manifest')
    if manifest.get('schema_version') != 1 or manifest.get('identity') != identity or \
            manifest.get('key') != _key(identity) or path.name != _key(identity):
        raise ValueError('shared specification identity mismatch')
    sources = _source_hashes(bundle, identity)
    if manifest.get('source_sha256') != sources or _inventory(path, '*.v') != set(sources):
        raise ValueError('shared source inventory mismatch')
    # Every compiled unit, including ProgramComposition, must be present. Never
    # accept a truncated inventory just because the remaining objects hash correctly.
    units = [*_generated_units(path), path / 'proof-support/ProgramComposition.v']
    objects = {str(p.with_suffix('.vo').relative_to(path)) for p in units}
    recorded_objects = manifest.get('vo_sha256', {})
    if set(recorded_objects) != objects or _inventory(path, '*.vo') != objects:
        raise ValueError('shared object inventory mismatch')
    logs = manifest.get('log_sha256', {})
    expected_logs = {'logs/coq-version.log', 'logs/composition.log',
                     *(f'logs/spec-{i:03d}-{p.stem}.log' for i, p in enumerate(units[:-1]))}
    if set(logs) != expected_logs or _inventory(path, '*.log') != expected_logs:
        raise ValueError('shared log inventory mismatch')
    for label, hashes in (('source', sources), ('object', recorded_objects), ('log', logs)):
        for name, digest in hashes.items():
            if _sha256(path / name) != digest:
                raise ValueError(f'shared {label} hash mismatch: {name}')
    commands = manifest.get('commands', [])
    if len(commands) != len(units) or any(c.get('returncode') != 0 or
            c.get('timed_out') is not False for c in commands):
        raise ValueError('shared compilation is incomplete')
    if manifest.get('composition_assumptions_closed') is not True or \
            'Closed under the global context' not in (path / 'logs/composition.log').read_text():
        raise ValueError('shared composition proof has assumptions')
    return _sha256(manifest_path)


def validate(path: Path, bundle: evidence.TranslationBundle, timeout: int = 1800) -> str:
    """Rehash all sources, compiled objects and logs against the requested identity."""
    return _validate(path, bundle, _identity(bundle, timeout))


def ensure(bundle: evidence.TranslationBundle, timeout: int = 1800, *,
           cache_root: Path | None = None) -> SharedSpec:
    """Build at most once under flock; reject damaged publications without repairing them."""
    if timeout <= 0:
        raise ValueError('invalid shared compilation timeout')
    start = time.monotonic()
    identity = _identity(bundle, timeout)
    key = _key(identity)
    root = (cache_root if cache_root is not None else CACHE_ROOT).resolve()
    state = evidence.STATE.resolve()
    if root == state or not root.is_relative_to(state):
        raise ValueError('shared specification cache must be target-owned ignored state')
    root.mkdir(parents=True, exist_ok=True)
    path = root / key
    created = False
    with (root / (key + '.lock')).open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not path.exists() and not path.is_symlink():
            # Preserve the established fresh-compilation layout. Coq's VM segment
            # records physical object sharing and can change byte representation
            # with different invocation paths, even for structurally equal values.
            scratch = evidence.STATE / 'checks'
            scratch.mkdir(parents=True, exist_ok=True)
            build = evidence.create_run(scratch, 'shared_spec')
            _copy_sources(bundle.spec_dir, build / 'spec')
            _copy_sources(bundle.root / 'support', build / 'support')
            (build / 'proof-support').mkdir()
            (build / 'proof').mkdir()
            (build / 'logs').mkdir()
            composition = build / 'proof-support/ProgramComposition.v'
            shutil.copy2(evidence.ROOT / 'translator/proofs/p4/ProgramComposition.v', composition)
            sources = _source_hashes(bundle, identity)
            if _inventory(build, '*.v') != set(sources):
                raise ValueError(f'shared source inventory mismatch during copy: {build}')
            for name, digest in sources.items():
                if _sha256(build / name) != digest:
                    raise ValueError(f'shared source changed during copy: {name}')
            (build / 'logs/coq-version.log').write_text(identity['coq_version'] + '\n')
            commands = []
            units = _generated_units(build)
            for index, unit in enumerate([*units, composition]):
                label = ('composition' if unit == composition else
                         f'spec-{index:03d}-{unit.stem}')
                result = run_command(['bash', str(_coq_env()), 'coqc', '-q', '-noglob',
                                      *flags(build), str(unit)], build,
                                     build / 'logs' / (label + '.log'), timeout)
                commands.append(asdict(result))
                if result.timed_out or result.returncode != 0:
                    raise CompilationError(f'shared compilation failed: {unit}; logs preserved in {build}')
            closed = 'Closed under the global context' in (build / 'logs/composition.log').read_text()
            if not closed:
                raise CompilationError(f'shared composition proof has assumptions: {build}')
            # Also revalidate the inputs after compilation, before publishing.
            if _identity(bundle, timeout) != identity:
                raise ValueError(f'shared specification identity changed during build: {build}')
            manifest = {'schema_version': 1, 'key': key, 'identity': identity,
                        'translation_path': str(bundle.root), 'build_directory': str(build),
                        'source_sha256': sources,
                        'vo_sha256': {name: _sha256(build / name)
                                      for name in sorted(_inventory(build, '*.vo'))},
                        'log_sha256': {name: _sha256(build / name)
                                       for name in sorted(_inventory(build, '*.log'))},
                        'commands': commands, 'composition_assumptions_closed': closed,
                        'build_seconds': time.monotonic() - start}
            (build / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
            # No case owns this directory: it is published separately from all runs.
            for child in build.rglob('*'):
                child.chmod(0o555 if child.is_dir() else 0o444)
            build.chmod(0o555)
            build.rename(path)
            created = True
        digest = _validate(path, bundle, identity)
    return SharedSpec(path, key, digest, created, time.monotonic() - start)
