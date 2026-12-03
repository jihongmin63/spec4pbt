"""Shared command execution and Coq source ordering for program proofs."""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import hashlib
import os
import shutil
import signal
import subprocess
import time

@dataclass(frozen=True)
class CommandResult:
    argv: tuple[str, ...]
    returncode: int | None
    timed_out: bool
    seconds: float
    log: str


def run_command(argv: list[str], cwd: Path, log: Path, timeout: int) -> CommandResult:
    """Run one command, killing its process group when the limit expires."""
    log.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    with log.open('w') as stream:
        process = subprocess.Popen(argv, cwd=cwd, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            code = None
            timed_out = True
    return CommandResult(tuple(argv), code, timed_out,
                         time.monotonic() - start, str(log))


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def _copy_sources(source: Path, destination: Path) -> None:
    for path in source.rglob('*.v'):
        target = destination / path.relative_to(source)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)


def _generated_units(run: Path) -> list[Path]:
    support, generated = run / 'support', run / 'spec/Generated'
    units = [support / name for name in
             ('Execution.v', 'Values.v', 'Builtins/Common.v', 'Builtins/P4.v')]
    units += [generated / name for name in
              ('Types_0000.v', 'Casts.v', 'References.v', 'Calls.v')]
    external = generated / 'ExternalModels.v'
    if external.exists():
        units.append(external)
    relation_files = sorted(generated.glob('InductiveRelations_*.v'))
    if relation_files:
        units += relation_files + [generated / 'InductiveRelations.v']
    units += [generated / 'Relations_0000.v', run / 'spec/Spec.v']
    if any(not path.is_file() for path in units):
        raise ValueError('generated Coq source is incomplete')
    return units


def flags(root: Path, proof: Path | None = None) -> list[str]:
    return ['-Q', str(root / 'support'), 'ALCoq',
            '-Q', str(root / 'spec'), 'P4Spec',
            '-Q', str(root / 'proof-support'), 'ProgramProofSupport',
            '-Q', str(proof if proof is not None else root / 'proof'), 'Replay']
