#!/usr/bin/env python3
"""Limit and record one owned process tree; never signal unrelated jobs.

CPU affinity and each process's address-space limit are enforced by the kernel.
The aggregate RSS budget is polled (shared pages are conservatively counted for
each process). It is a watchdog, not an instantaneous cgroup memory limit.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time


def processes(session, known):
    observed = {}
    for entry in Path('/proc').iterdir():
        if not entry.name.isdigit():
            continue
        try:
            data = (entry / 'stat').read_text()
            fields = data[data.rfind(')') + 2:].split()
            observed[int(entry.name)] = {
                'parent': int(fields[1]), 'group': int(fields[2]), 'session': int(fields[3]),
                'started': int(fields[19]), 'rss': int(fields[21]) * os.sysconf('SC_PAGE_SIZE')}
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    # Dune gives each compiler its own process group. Session membership keeps
    # those jobs visible even if their parent exits between samples. Also track
    # descendants that start a separate session, checking PID creation times.
    owned = {pid for pid, info in observed.items() if info['session'] == session or
             known.get(pid) == info['started']}
    while True:
        expanded = owned | {pid for pid, info in observed.items() if info['parent'] in owned}
        if expanded == owned:
            break
        owned = expanded
    result = {pid: observed[pid] for pid in owned}
    known.update({pid: info['started'] for pid, info in result.items()})
    return result


def signal_owned(session, known, signum):
    for pid, info in processes(session, known).items():
        try:
            # Recheck identity immediately before signalling, so an exited PID
            # cannot accidentally identify a different workload.
            current = Path(f'/proc/{pid}/stat').read_text().rsplit(') ', 1)[1].split()
            if int(current[19]) == info['started']:
                os.kill(pid, signum)
        except (ProcessLookupError, FileNotFoundError):
            pass


def run(command, cpus, memory_mib, virtual_mib, timeout, report):
    affinity = sorted(os.sched_getaffinity(0))[:cpus]
    os.sched_setaffinity(0, affinity)
    limit = memory_mib * 1024 * 1024
    address_limit = virtual_mib * 1024 * 1024
    started = time.monotonic()
    received = []
    previous_handlers = {}
    for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        previous_handlers[signum] = signal.signal(signum, lambda sig, frame: received.append(sig))

    def child_limits():
        # Descendants inherit both limits, including native extraction compilers.
        resource.setrlimit(resource.RLIMIT_AS, (address_limit, address_limit))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    environment = dict(os.environ, QC_RESOURCE_ACTIVE='1')
    child = subprocess.Popen(command, start_new_session=True, env=environment,
                             preexec_fn=child_limits)
    peak_rss = 0
    peak_processes = 0
    command_peaks = {}
    reason = None
    terminating_at = None
    parent_exited_at = None
    known_pids = {}
    try:
        while True:
            members = processes(child.pid, known_pids)
            # Include the monitor itself in the task budget.
            monitor_stat = Path('/proc/self/stat').read_text().split(') ', 1)[1].split()
            rss = sum(info['rss'] for info in members.values()) + int(monitor_stat[21]) * os.sysconf('SC_PAGE_SIZE')
            peak_rss = max(peak_rss, rss)
            peak_processes = max(peak_processes, len(members))
            for pid, info in members.items():
                try:
                    command = Path(f"/proc/{pid}/comm").read_text().strip()
                    command_peaks[command] = max(command_peaks.get(command, 0), info['rss'])
                except (FileNotFoundError, ProcessLookupError, PermissionError):
                    pass
            now = time.monotonic()
            status = child.poll()
            if status is not None and parent_exited_at is None:
                parent_exited_at = now
            if reason is None:
                if received:
                    reason = 'signal'
                elif rss > limit:
                    reason = 'rss_limit'
                elif timeout and now - started >= timeout:
                    reason = 'timeout'
                elif status is not None and now - parent_exited_at > 0.5:
                    # A command cannot leave an unmonitored detached worker in
                    # its owned group. Zombies have zero RSS and are harmless.
                    if any(info['rss'] for info in members.values()):
                        reason = 'remaining_children'
                if reason is not None:
                    terminating_at = now
                    signal_owned(child.pid, known_pids, signal.SIGTERM)
            if terminating_at is not None and now - terminating_at >= 1:
                signal_owned(child.pid, known_pids, signal.SIGKILL)
            if status is not None and not any(info['rss'] for info in members.values()):
                break
            time.sleep(0.05)
        status = child.wait()
    finally:
        # On an exception, terminate only this command's verified descendants.
        signal_owned(child.pid, known_pids, signal.SIGKILL)
        child.wait()
        for signum, handler in previous_handlers.items():
            signal.signal(signum, handler)
    code = (128 + received[0] if reason == 'signal' else
            124 if reason == 'timeout' else 125 if reason else
            128 - status if status < 0 else status)
    record = {'argv': command, 'returncode': code, 'child_returncode': status,
              'termination_reason': reason, 'seconds': time.monotonic() - started,
              'cpu_affinity': affinity, 'rss_limit_bytes': limit,
              'per_process_address_space_limit_bytes': address_limit,
              'rss_poll_seconds': 0.05, 'peak_rss_bytes': peak_rss,
              'peak_tree_processes': peak_processes, 'peak_process_rss_by_command': command_peaks, 'observed_pids': sorted(known_pids)}
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text(json.dumps(record, indent=2) + '\n')
    if reason:
        print(f'Resource supervisor: {reason}; peak RSS {peak_rss}; report {report}', flush=True)
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cpus', type=int, required=True)
    parser.add_argument('--memory-mib', type=int, required=True)
    parser.add_argument('--virtual-mib', type=int, required=True)
    parser.add_argument('--timeout', type=float, default=0)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if min(args.cpus, args.memory_mib, args.virtual_mib) < 1 or args.timeout < 0:
        parser.error('Limits must be positive; zero timeout means no additional deadline.')
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command:
        parser.error('A command is required.')
    raise SystemExit(run(command, args.cpus, args.memory_mib, args.virtual_mib, args.timeout, args.report))


if __name__ == '__main__':
    main()
