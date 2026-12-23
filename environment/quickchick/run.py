#!/usr/bin/env python3
"""Serial Rocq regression runner; only compile immutable input copies."""
import argparse
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
STATE = ROOT / "_opam-testing-theorems"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


HARNESS_SHA = sha(Path(__file__))


def mapped_plugins(pid):
    result = set()
    try:
        for line in Path(f"/proc/{pid}/maps").read_text().splitlines():
            if "quickchick" in line.lower() and ".cmxs" in line:
                # /proc/maps appends this marker after unlink; it is not a
                # filename. Preserve the original path for captured identities.
                result.add(line.split(maxsplit=5)[-1].removesuffix(" (deleted)"))
        for child in Path(f"/proc/{pid}/task/{pid}/children").read_text().split():
            result.update(mapped_plugins(int(child)))
    except (FileNotFoundError, ProcessLookupError):
        pass
    return result


def invoke(directory, label, argv, timeout):
    log = directory / (label + ".log")
    command = argv
    resources = directory / (label + ".resources.json")
    environment = dict(os.environ, QC_RESOURCE_REPORT=str(resources), QC_RESOURCE_TIMEOUT=str(timeout))
    # Each invocation must enter the supervisor even if this runner was itself
    # launched from a limited shell.
    environment.pop("QC_RESOURCE_ACTIVE", None)
    start = time.monotonic()
    invocation_identity = {"env_sha256": sha(ROOT / "environment/env.sh"),
                           "resource_supervisor_sha256": sha(ROOT / "environment/quickchick/resources.py")}
    mapped = set()
    mapped_hashes = {}
    with log.open("w") as stream:
        process = subprocess.Popen(command, cwd=directory, env=environment, stdout=stream, stderr=subprocess.STDOUT)
        while process.poll() is None:
            observed = mapped_plugins(process.pid)
            mapped.update(observed)
            # Installers may remove a build plugin immediately after its last
            # compiler exits. Capture bytes while the mapping is observable,
            # rather than reopening a removed temporary file after completion.
            for path in observed - mapped_hashes.keys():
                try:
                    mapped_hashes[path] = sha(Path(path))
                except FileNotFoundError:
                    pass
            time.sleep(0.02)
        code = process.returncode
    record = {"argv": command, "returncode": code, "seconds": time.monotonic() - start,
              "output_sha256": sha(log), "mapped_plugins": dict(sorted(mapped_hashes.items())),
              "unhashed_mapped_plugins": sorted(mapped - mapped_hashes.keys()),
              "identity_complete": not (mapped - mapped_hashes.keys())}
    record["resources"] = json.loads(resources.read_text())
    record["invocation_identity"] = invocation_identity
    (directory / (label + ".json")).write_text(json.dumps(record, indent=2) + "\n")
    return record


def main():
    # Keep the lightweight monitor/hashing process on the same CPUs as the
    # child supervisor, so overhead cannot add a third busy CPU.
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:int(os.environ.get("QC_CPU_LIMIT", "2"))])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="+", type=Path, help="Compile in dependency order")
    parser.add_argument("--engine", choices=["current", "baseline"], default="current")
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--namespace", default="Followup", help="Logical name for immutable input copies")
    parser.add_argument("--coqc-arg", action="append", default=[], help="Additional compiler argument, e.g. --coqc-arg=-bt")
    parser.add_argument("--expect-tests", action="append", default=[], metavar="STEM:COUNT",
                        help="Require COUNT successful QuickChick invocations in this case")
    parser.add_argument("--expect-failure", action="append", default=[], metavar="STEM")
    parser.add_argument("--no-kernel", action="store_true", help="Use only for failed baseline diagnosis")
    parser.add_argument("--kernel-batch", action="store_true",
                        help="Check all successful modules together, sharing dependency checking")
    args = parser.parse_args()
    if args.no_kernel and args.kernel_batch:
        parser.error("--no-kernel and --kernel-batch are mutually exclusive")
    expected_tests = {}
    for requirement in args.expect_tests:
        name, count = requirement.rsplit(":", 1)
        expected_tests[name] = int(count)
    unknown = (set(expected_tests) | set(args.expect_failure)) - {p.stem for p in args.cases}
    if unknown:
        parser.error("Expectation names are not supplied cases: " + ", ".join(sorted(unknown)))
    parent = STATE / "engine-extension/runs"
    parent.mkdir(parents=True, exist_ok=True)
    with (STATE / "engine-extension/coq.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        directory = parent / (stamp + "-" + args.engine)
        directory.mkdir()
        inputs = {}
        for source in args.cases:
            source = source.resolve()
            if source.name in inputs:
                raise SystemExit("Duplicate input basename: " + source.name)
            shutil.copy2(source, directory / source.name)
            inputs[source.name] = {"path": str(source), "sha256": sha(source)}
        action = "qc3" if args.engine == "current" else "qc3-baseline"
        env = ["bash", str(ROOT / "environment/env.sh"), action]
        source_root = STATE / "sources" / ("qc3-engine" if args.engine == "current" else "qc3-baseline")
        versions = invoke(directory, "versions", env + ["coqc", "--version"], args.timeout)
        compiler = invoke(directory, "ocaml-version", env + ["ocamlc", "-version"], args.timeout)
        engine_identity = {
            "source_root": str(source_root),
            "theories": {str(p.relative_to(source_root)): sha(p)
                         for p in sorted((source_root / "_build/default/src").glob("*.vo"))},
            "plugins": {str(p.relative_to(source_root)): sha(p)
                        for p in sorted((source_root / "_build").rglob("*.cmxs"))},
            "versions": versions,
            "compiler": compiler,
        }
        patch_manifest = source_root / ".engine-patches.json"
        if patch_manifest.exists():
            engine_identity["patches"] = json.loads(patch_manifest.read_text())
        source_manifest = source_root / ".engine-source.json"
        if source_manifest.exists():
            engine_identity["source_files"] = json.loads(source_manifest.read_text())
        records = []
        kernel_pending = []
        kernel_batch = None
        passed = versions["returncode"] == 0 and compiler["returncode"] == 0
        for source in args.cases:
            entry = invoke(directory, source.stem, env + ["coqc", "-q", *args.coqc_arg, "-Q", str(directory), args.namespace, source.name], args.timeout)
            expected_failure = source.stem in args.expect_failure
            # A timeout/crash is never evidence of a semantic rejection.
            ok = entry["returncode"] == 1 if expected_failure else entry["returncode"] == 0
            output = (directory / (source.stem + ".log")).read_text()
            resource_failure = entry["resources"]["termination_reason"] is not None or bool(
                re.search(r"out of memory|cannot allocate memory|MemoryError|std::bad_alloc", output, re.I))
            ok = ok and not resource_failure and entry["identity_complete"]
            runtime_failure = bool(re.search(r"\*{3}\s+(?:Failed|Gave up)", output))
            successful_tests = len(re.findall(r"\+{3} Passed \d+ tests? \(\d+ discards\)", output))
            entry.update(runtime_failure=runtime_failure, resource_failure=resource_failure,
                         successful_test_invocations=successful_tests)
            if not expected_failure:
                ok = ok and not runtime_failure
                if source.stem in expected_tests:
                    entry["expected_test_invocations"] = expected_tests[source.stem]
                    ok = ok and successful_tests == expected_tests[source.stem]
            if not expected_failure and ok and not args.no_kernel:
                if args.kernel_batch:
                    kernel_pending.append((source.stem, entry))
                else:
                    kernel = invoke(directory, source.stem + ".kernel", env + ["coqchk", "-silent", "-Q", str(directory), args.namespace, args.namespace + "." + source.stem], args.timeout)
                    ok = ok and kernel["returncode"] == 0
                    entry["kernel"] = kernel
            entry.update(case=source.name, expected_failure=expected_failure, expectation_met=ok)
            records.append(entry)
            passed = passed and ok
            print(f"{source.stem}: rc={entry['returncode']}, expected={'failure' if expected_failure else 'success'}, ok={ok}", flush=True)
        if kernel_pending:
            modules = [args.namespace + "." + name for name, _ in kernel_pending]
            kernel_batch = invoke(directory, "kernel-batch", env +
                ["coqchk", "-silent", "-Q", str(directory), args.namespace, *modules], args.timeout)
            kernel_ok = (kernel_batch["returncode"] == 0 and
                         kernel_batch["resources"]["termination_reason"] is None)
            for _, entry in kernel_pending:
                entry["kernel_batch_record"] = "kernel-batch.json"
                entry["expectation_met"] = entry["expectation_met"] and kernel_ok
            passed = passed and kernel_ok
            print(f"kernel-batch: modules={len(modules)}, rc={kernel_batch['returncode']}, ok={kernel_ok}", flush=True)
        artifacts = {p.name: sha(p) for p in directory.iterdir() if p.suffix in [".vo", ".vos", ".vok", ".glob"]}
        harness_changed = HARNESS_SHA != sha(Path(__file__))
        passed = passed and not harness_changed
        manifest = {"inputs": inputs, "engine": args.engine, "namespace": args.namespace,
                    "env_sha256": versions["invocation_identity"]["env_sha256"],
                    "harness_sha256": HARNESS_SHA,
                    "harness_changed_during_run": harness_changed,
                    "resource_supervisor_sha256": sha(ROOT / "environment/quickchick/resources.py"),
                    "engine_identity": engine_identity,
                    "records": records, "kernel_batch": kernel_batch,
                    "artifacts": artifacts, "expectations_met": passed}
        (directory / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
        print(directory)
        raise SystemExit(0 if passed else 1)


if __name__ == "__main__":
    main()
