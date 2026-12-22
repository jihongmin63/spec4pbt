"""Linux cleanup for one explicitly spawned worker and its owned descendants.

No process-group signals or broad waitpid calls are used. An inherited marker
attributes adopted children after an intermediate parent exits; pidfds bind
every signal and reap to the originally observed kernel process.
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass
import math
import os
from pathlib import Path
import signal
import subprocess
import time
from uuid import uuid4


ROOT = Path(__file__).resolve().parents[3]
OWNER_ENV = 'SPEC4PBT_PROCESS_TREE_OWNER'
_SPAWN_CAPABILITY = object()


class OwnershipError(RuntimeError):
    """Cleanup cannot establish permission to signal a particular process."""


@dataclass(frozen=True)
class ProcessIdentity:
    pid: int
    starttime: int


@dataclass(frozen=True)
class _ProcessInfo:
    identity: ProcessIdentity
    parent: int
    state: str
    command: str


def _read_process(pid: int) -> _ProcessInfo | None:
    try:
        stat = Path('/proc', str(pid), 'stat').read_text()
        opening, closing = stat.index('('), stat.rindex(')')
        fields = stat[closing + 1:].split()
        return _ProcessInfo(ProcessIdentity(pid, int(fields[19])), int(fields[1]),
                            fields[0], stat[opening + 1:closing])
    except (FileNotFoundError, ProcessLookupError):
        return None


def _children(pid: int) -> set[int]:
    """Linux attributes forked children to the specific spawning thread."""
    result: set[int] = set()
    try:
        tasks = list(Path('/proc', str(pid), 'task').iterdir())
    except (FileNotFoundError, ProcessLookupError):
        return result
    for task in tasks:
        try:
            result.update(map(int, (task / 'children').read_text().split()))
        except (FileNotFoundError, ProcessLookupError):
            continue
    return result


def enable_subreaper() -> None:
    """Let this manager reap its own orphaned grandchildren on Linux."""
    if not hasattr(os, 'pidfd_open') or not hasattr(signal, 'pidfd_send_signal') or \
            not hasattr(os, 'P_PIDFD'):
        raise RuntimeError('owned process cleanup requires Linux pidfd support')
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error))


class ProcessTree:
    """Own a worker created by spawn(); call terminate before deleting its run.

    The environment marker must remain inherited by subprocesses. Descendants
    observed directly through /proc ancestry remain owned even after exec;
    already-adopted descendants require the marker. close() releases pidfds
    after normal completion or successful termination, without sending signals.
    """

    @classmethod
    def spawn(cls, argv, **popen_kwargs) -> ProcessTree:
        enable_subreaper()
        baseline = {info.identity for pid in _children(os.getpid())
                    if (info := _read_process(pid)) is not None}
        owner = str(os.getpid()) + ':' + uuid4().hex
        environment = dict(os.environ)
        supplied = popen_kwargs.pop('env', None)
        if supplied is not None:
            environment.update(supplied)
        environment.update({OWNER_ENV: owner, 'JOBS': '1', 'OPAMJOBS': '1',
                            'PYTHONDONTWRITEBYTECODE': '1'})
        popen_kwargs.setdefault('start_new_session', True)
        process = subprocess.Popen(argv, env=environment, **popen_kwargs)
        return cls(process, owner=owner, baseline=baseline, _capability=_SPAWN_CAPABILITY)

    def __init__(self, process: subprocess.Popen, *, owner: str,
                 baseline: set[ProcessIdentity], _capability=None):
        if _capability is not _SPAWN_CAPABILITY:
            raise OwnershipError('process ownership must be established by spawn()')
        self.process = process
        self._owner = owner
        self._baseline = baseline
        self._members: dict[ProcessIdentity, int] = {}
        self._closed = False
        self._terminated = False
        info = _read_process(process.pid)
        if info is None or info.parent != os.getpid():
            raise OwnershipError('worker is not a current direct child')
        self.identity = info.identity
        # spawn() grants ownership of its direct Popen child. Do not demand an
        # environ read here: the worker may exit between stat and environ. The
        # marker is necessary only when attributing newly adopted descendants.
        self._remember(info)

    @property
    def pid(self) -> int:
        return self.process.pid

    def _marked(self, pid: int) -> bool:
        try:
            wanted = (OWNER_ENV + '=' + self._owner).encode()
            return wanted in Path('/proc', str(pid), 'environ').read_bytes().split(b'\0')
        except (FileNotFoundError, ProcessLookupError):
            return False

    def _guard(self, info: _ProcessInfo) -> None:
        if info.identity.pid <= 1 or info.identity.pid == os.getpid():
            raise OwnershipError('refusing manager or system PID')
        try:
            command = Path('/proc', str(info.identity.pid), 'cmdline').read_bytes().split(b'\0')[0]
            executable = Path(os.fsdecode(command)).name
        except (FileNotFoundError, ProcessLookupError):
            return
        if any(name == 'qc3' or name.startswith('rocqworker')
               for name in (info.command, executable)):
            raise OwnershipError('refusing protected qc3/rocqworker process')
        # Descendant ownership is established by frozen ancestry or the unique
        # inherited marker. Preprocessor children legitimately run in the
        # external corpus directory; cwd does not revoke that ownership.
        if info.state == 'Z' or info.identity != self.identity:
            return
        try:
            cwd = Path(os.readlink(Path('/proc', str(info.identity.pid), 'cwd'))).resolve()
        except (FileNotFoundError, ProcessLookupError):
            return
        if not cwd.is_relative_to(ROOT):
            raise OwnershipError('refusing process outside the target worktree')

    def _remember(self, info: _ProcessInfo) -> bool:
        identity = info.identity
        if identity in self._members:
            return False
        self._guard(info)
        try:
            descriptor = os.pidfd_open(identity.pid)
        except ProcessLookupError:
            return False
        current = _read_process(identity.pid)
        if current is None or current.identity != identity:
            os.close(descriptor)
            return False
        self._members[identity] = descriptor
        return True

    def _current(self, identity: ProcessIdentity) -> _ProcessInfo | None:
        info = _read_process(identity.pid)
        return info if info is not None and info.identity == identity else None

    def _signal(self, identity: ProcessIdentity, sig: int) -> bool:
        info = self._current(identity)
        if info is None or info.state == 'Z':
            return False
        self._guard(info)
        descriptor = self._members[identity]
        try:
            signal.pidfd_send_signal(descriptor, sig)
            return True
        except ProcessLookupError:
            return False

    def _wait_tick(self, deadline: float) -> None:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError('owned process cleanup did not finish before its deadline')
        # A bounded poll is needed for group-stop and adoption, which have no
        # userspace notification fd. Never wait on an unrelated child.
        time.sleep(min(0.005, remaining))

    def _stop(self, identity: ProcessIdentity, deadline: float) -> None:
        self._signal(identity, signal.SIGSTOP)
        while (info := self._current(identity)) is not None and info.state != 'Z':
            try:
                tasks = list(Path('/proc', str(identity.pid), 'task').iterdir())
            except (FileNotFoundError, ProcessLookupError):
                return
            stopped = True
            for task in tasks:
                thread = _read_process(int(task.name))
                if thread is not None and thread.state not in ('T', 't', 'Z'):
                    stopped = False
                    break
            if stopped:
                return
            self._wait_tick(deadline)

    def _adopted(self) -> list[ProcessIdentity]:
        discovered = []
        for pid in _children(os.getpid()):
            info = _read_process(pid)
            if info is None or info.identity in self._baseline or \
                    info.identity.starttime < self.identity.starttime:
                continue
            if info.identity in self._members:
                continue
            if self._marked(pid) and self._remember(info):
                discovered.append(info.identity)
        return discovered

    def terminate(self, timeout: float = 10.0) -> tuple[int, ...]:
        """Freeze, discover, kill, and reap this worker's complete owned tree.

        Raise on ownership uncertainty or a deadline; the caller must retain the
        active run until this method succeeds. Repeated successful calls are safe.
        """
        if isinstance(timeout, bool) or not isinstance(timeout, (int, float)) or \
                not math.isfinite(timeout) or timeout <= 0:
            raise ValueError('cleanup timeout must be finite and positive')
        if self._terminated:
            return tuple(identity.pid for identity in self._members)
        if self._closed:
            raise OwnershipError('process tree pidfds are already closed')
        deadline = time.monotonic() + timeout
        root = _read_process(self.pid)
        if root is not None and root.identity != self.identity:
            raise OwnershipError('worker PID starttime no longer matches the owned worker')
        # Freeze the worker before any descendant walk, including adopted scans.
        self._stop(self.identity, deadline)
        pending = [self.identity]
        frozen: set[ProcessIdentity] = set()
        while pending:
            identity = pending.pop()
            if identity in frozen:
                continue
            self._stop(identity, deadline)
            frozen.add(identity)
            if self._current(identity) is not None:
                for pid in _children(identity.pid):
                    info = _read_process(pid)
                    if info is None:
                        continue
                    if info.parent != identity.pid and not self._marked(pid):
                        raise OwnershipError('descendant lost both ancestry and ownership marker')
                    if self._remember(info):
                        pending.append(info.identity)
            pending.extend(self._adopted())
        # Individual pidfds are safe even when a member shares the manager's or
        # an unrelated sentinel's PGID. No killpg fallback is permitted.
        for identity in reversed(self._members):
            self._signal(identity, signal.SIGKILL)
        while True:
            self.process.poll()
            remaining = []
            for identity, descriptor in self._members.items():
                info = self._current(identity)
                if info is None:
                    continue
                if identity != self.identity and info.state == 'Z':
                    try:
                        os.waitid(os.P_PIDFD, descriptor, os.WEXITED | os.WNOHANG)
                    except ChildProcessError:
                        pass  # A dying intermediate has not reparented it yet.
                    if self._current(identity) is None:
                        continue
                remaining.append(identity.pid)
            if not remaining:
                self._terminated = True
                return tuple(identity.pid for identity in self._members)
            self._wait_tick(deadline)

    def close(self) -> None:
        """Release owned pidfds; this method never signals or reaps processes."""
        if not self._closed:
            for descriptor in self._members.values():
                os.close(descriptor)
            self._closed = True
