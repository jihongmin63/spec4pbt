"""Publish immutable baseline and recording probes under target-owned state."""
from __future__ import annotations

from dataclasses import dataclass
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tarfile
import tempfile
import time

from . import evidence
from .coq import _sha256, run_command


CACHE_ROOT = evidence.STATE / 'program-proof-probe'
HARNESS_FILES = ('dune', 'probe.ml', 'replay_data.ml', 'proof_trace.ml', 'recording.patch')
TRANSLATOR_FILES = ('coq_ir.ml', 'naming.ml', 'context.ml', 'data.ml', 'emit_data.ml')
BINARY_FILES = {'baseline/probe.exe', 'recording/probe.exe'}
LOG_FILES = {'logs/recording-patch.log', 'logs/baseline-build.log',
             'logs/recording-build.log', 'logs/frontend-version.log'}
DIRECTORIES = {'baseline', 'recording', 'logs'}
RESOURCE_ENV = {'JOBS': '1', 'OPAMJOBS': '1', 'PYTHONDONTWRITEBYTECODE': '1'}


class CompilationError(RuntimeError):
    """A failed probe build remains in its unpublished scratch directory."""


@dataclass(frozen=True)
class SharedProbe:
    path: Path
    key: str
    manifest_sha256: str
    created: bool
    seconds: float


def _frontend_env() -> Path:
    return Path(os.environ.get('PROGRAM_PROOF_FRONTEND_ENV',
                               evidence.ROOT / 'environment/env.sh'))


def _identity(timeout: int) -> dict:
    # native imports this module from collect_case; keep this dependency local.
    from . import native

    archive, frontend = native._frontend_source()
    if _sha256(archive) != frontend['archive_sha256']:
        raise ValueError('pinned frontend source archive hash mismatch')
    wrapper = _frontend_env()
    wrapper_sha256 = _sha256(wrapper)
    versions = {}
    for tool, argument in (('ocamlopt', '-version'), ('dune', '--version')):
        try:
            result = subprocess.run(
                ['bash', str(wrapper), 'frontend', tool, argument],
                cwd=evidence.ROOT, capture_output=True, text=True,
                timeout=timeout, check=True, env={**os.environ, **RESOURCE_ENV})
        except (subprocess.SubprocessError, OSError) as error:
            raise CompilationError(f'cannot identify frontend {tool} version: {error}') from error
        versions[tool] = result.stdout.strip()
        if not versions[tool]:
            raise CompilationError(f'empty frontend {tool} version')
    return {
        'frontend_archive_sha256': frontend['archive_sha256'],
        'original_interpreter_sha256': native.ORIGINAL_INTERP_SHA256,
        'original_context_sha256': native.ORIGINAL_CTX_SHA256,
        'harness_sha256': {name: _sha256(native.HARNESS / name) for name in HARNESS_FILES},
        'translator_sha256': {name: _sha256(native.ROOT / 'translator/src' / name)
                              for name in TRANSLATOR_FILES},
        'frontend_env_sha256': wrapper_sha256,
        'ocamlopt_version': versions['ocamlopt'],
        'dune_version': versions['dune'],
        'build_jobs': 1,
        'patch_flags': ['--batch', '--forward', '--fuzz=0', '-p1'],
    }


def _key(identity: dict) -> str:
    return hashlib.sha256(json.dumps(identity, sort_keys=True,
                                    separators=(',', ':')).encode()).hexdigest()


def _version_log(identity: dict) -> str:
    return ('ocamlopt -version\n' + identity['ocamlopt_version'] + '\n\n'
            'dune --version\n' + identity['dune_version'] + '\n')


def _checked_run(label: str, argv: list[str], cwd: Path,
                 logs: Path, timeout: int, scratch: Path) -> None:
    result = run_command(['env', *(f'{name}={value}' for name, value in RESOURCE_ENV.items()),
                          *argv], cwd, logs / (label + '.log'), timeout)
    if result.timed_out or result.returncode != 0:
        raise CompilationError(f'shared probe {label} failed; logs preserved in {scratch}')


def _copy_checked(source: Path, target: Path, expected: str) -> None:
    shutil.copy2(source, target)
    if _sha256(target) != expected:
        raise ValueError(f'shared probe input changed during copy: {source}')


def _build(scratch: Path, identity: dict, timeout: int) -> Path:
    """Build privately; the returned directory contains publication files only."""
    from . import native

    archive, _ = native._frontend_source()
    if _sha256(archive) != identity['frontend_archive_sha256']:
        raise ValueError(f'shared probe archive changed before build: {scratch}')
    publication = scratch / 'publication'
    logs = publication / 'logs'
    logs.mkdir(parents=True)
    (logs / 'frontend-version.log').write_text(_version_log(identity))
    # Snapshot the patch as well: a changing harness must not affect a build
    # already in progress, even though it is revalidated before publication.
    patch = scratch / 'recording.patch'
    _copy_checked(native.HARNESS / 'recording.patch', patch,
                  identity['harness_sha256']['recording.patch'])
    for variant in ('baseline', 'recording'):
        private = scratch / 'native' / variant
        private.mkdir(parents=True)
        with tarfile.open(archive) as bundle:
            bundle.extractall(private, filter='data')
        interp = private / 'p4spec/lib/interp/interp-al/interp.ml'
        context = private / 'p4spec/lib/interp/interp-al/ctx.ml'
        if _sha256(interp) != identity['original_interpreter_sha256'] or \
                _sha256(context) != identity['original_context_sha256']:
            raise CompilationError(f'pinned interpreter source hash mismatch: {scratch}')
        target = private / 'p4spec/plan_proof'
        target.mkdir()
        for name in ('probe.ml', 'replay_data.ml', 'dune'):
            _copy_checked(native.HARNESS / name, target / name,
                          identity['harness_sha256'][name])
        for name in TRANSLATOR_FILES:
            _copy_checked(native.ROOT / 'translator/src' / name, target / name,
                          identity['translator_sha256'][name])
        _copy_checked(native.HARNESS / 'proof_trace.ml', interp.parent / 'proof_trace.ml',
                      identity['harness_sha256']['proof_trace.ml'])
        if variant == 'recording':
            _checked_run('recording-patch',
                         ['patch', *identity['patch_flags'], '-i', str(patch)],
                         private, logs, timeout, scratch)
        _checked_run(variant + '-build',
                     ['bash', str(_frontend_env()), 'frontend', 'dune', 'build',
                      '--root', str(private), '-j', '1', 'p4spec/plan_proof/probe.exe'],
                     scratch, logs, timeout, scratch)
        executable = private / '_build/default/p4spec/plan_proof/probe.exe'
        if executable.is_symlink() or not executable.is_file():
            raise CompilationError(f'{variant} build has no regular probe: {scratch}')
        (publication / variant).mkdir()
        shutil.copy2(executable, publication / variant / 'probe.exe')
    return publication


def _validate(path: Path, identity: dict) -> str:
    if path.is_symlink() or not path.is_dir():
        raise ValueError('shared probe must be a regular directory')
    files, directories = set(), set()
    for child in path.rglob('*'):
        mode = child.lstat().st_mode
        if stat.S_ISLNK(mode):
            raise ValueError('shared probe must not contain symlinks')
        relative = str(child.relative_to(path))
        if stat.S_ISDIR(mode):
            directories.add(relative)
        elif stat.S_ISREG(mode):
            files.add(relative)
        else:
            raise ValueError(f'shared probe has non-regular entry: {relative}')
        expected_mode = 0o555 if stat.S_ISDIR(mode) or relative in BINARY_FILES else 0o444
        if stat.S_IMODE(mode) != expected_mode:
            raise ValueError(f'shared probe is not read-only: {relative}')
    if files != BINARY_FILES | LOG_FILES | {'manifest.json'} or directories != DIRECTORIES:
        raise ValueError('shared probe inventory mismatch')
    if stat.S_IMODE(path.stat().st_mode) != 0o555:
        raise ValueError('shared probe directory is not read-only')
    manifest_path = path / 'manifest.json'
    try:
        manifest = json.loads(manifest_path.read_text())
    except (ValueError, UnicodeError) as error:
        raise ValueError('invalid shared probe manifest') from error
    fields = {'schema_version', 'key', 'identity', 'binary_sha256', 'log_sha256'}
    if not isinstance(manifest, dict) or set(manifest) != fields or \
            type(manifest.get('schema_version')) is not int or manifest['schema_version'] != 1 or \
            _key(manifest.get('identity')) != _key(identity) or \
            manifest.get('key') != _key(identity) or path.name != _key(identity):
        raise ValueError('shared probe identity mismatch')
    # A canonical representation also detects whitespace/trailing-data edits.
    if manifest_path.read_text() != json.dumps(manifest, indent=2) + '\n':
        raise ValueError('shared probe manifest encoding mismatch')
    for label, expected in (('binary', BINARY_FILES), ('log', LOG_FILES)):
        hashes = manifest.get(label + '_sha256')
        if not isinstance(hashes, dict) or set(hashes) != expected:
            raise ValueError(f'shared probe {label} inventory mismatch')
        for name, digest in hashes.items():
            if _sha256(path / name) != digest:
                raise ValueError(f'shared probe {label} hash mismatch: {name}')
    if (path / 'logs/frontend-version.log').read_text() != _version_log(identity):
        raise ValueError('shared probe frontend version log mismatch')
    return _sha256(manifest_path)


def validate(path: Path, timeout: int = 1800) -> str:
    """Rehash the exact publication against the current pinned build inputs."""
    if timeout <= 0:
        raise ValueError('invalid shared probe timeout')
    return _validate(Path(path), _identity(timeout))


def ensure(timeout: int = 1800, *, cache_root: Path | None = None) -> SharedProbe:
    """Build once under flock; reject damaged publications without repairing them."""
    if timeout <= 0:
        raise ValueError('invalid shared probe timeout')
    start = time.monotonic()
    state = evidence.STATE.resolve()
    root = Path(os.path.abspath(cache_root if cache_root is not None else CACHE_ROOT))
    if root == state or not root.is_relative_to(state):
        raise ValueError('shared probe cache must be target-owned ignored state')
    if any(path.is_symlink() for path in [root, *root.parents] if path.is_relative_to(state)):
        raise ValueError('shared probe cache must not use symlinks')
    root.mkdir(parents=True, exist_ok=True)
    identity = _identity(timeout)
    key = _key(identity)
    path = root / key
    lock_path = root / (key + '.lock')
    descriptor = os.open(lock_path, os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW, 0o644)
    created = False
    with os.fdopen(descriptor, 'w') as lock:
        if not stat.S_ISREG(os.fstat(lock.fileno()).st_mode):
            raise ValueError('shared probe lock must be a regular file')
        fcntl.flock(lock, fcntl.LOCK_EX)
        if _identity(timeout) != identity:
            raise ValueError('shared probe identity changed while waiting for cache lock')
        if not path.exists() and not path.is_symlink():
            checks = evidence.STATE / 'checks'
            checks.mkdir(parents=True, exist_ok=True)
            scratch = Path(tempfile.mkdtemp(prefix='shared-probe.', dir=checks))
            publication = _build(scratch, identity, timeout)
            if _identity(timeout) != identity:
                raise ValueError(f'shared probe identity changed during build: {scratch}')
            manifest = {
                'schema_version': 1, 'key': key, 'identity': identity,
                'binary_sha256': {name: _sha256(publication / name)
                                  for name in sorted(BINARY_FILES)},
                'log_sha256': {name: _sha256(publication / name)
                               for name in sorted(LOG_FILES)},
            }
            (publication / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
            for child in publication.rglob('*'):
                child.chmod(0o555 if child.is_dir() or
                            str(child.relative_to(publication)) in BINARY_FILES else 0o444)
            publication.chmod(0o555)
            # Validate the prospective publication before its atomic rename.
            staging = scratch / key
            publication.rename(staging)
            _validate(staging, identity)
            staging.rename(path)
            created = True
        manifest_sha256 = _validate(path, identity)
        if created:
            # Logs and executables have been copied into the validated immutable
            # publication. Preserve failures and all older scratch evidence.
            shutil.rmtree(scratch)
    return SharedProbe(path, key, manifest_sha256, created, time.monotonic() - start)
