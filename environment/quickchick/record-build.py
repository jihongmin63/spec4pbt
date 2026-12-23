#!/usr/bin/env python3
"""Record the actual isolated compiler, source, plugins and compiled theories."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    root, source, prefix = map(Path, sys.argv[1:])
    parent = root / "_opam-testing-theorems/engine-extension/builds"
    parent.mkdir(parents=True, exist_ok=True)
    stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    versions = {}
    for command in (["coqc", "--version"], ["ocamlc", "-version"], ["dune", "--version"]):
        binary = prefix / "bin" / command[0]
        versions[command[0]] = {
            "path": str(binary), "sha256": sha(binary),
            "version": subprocess.check_output([str(binary), *command[1:]], text=True, timeout=15).strip(),
        }
    record = {
        "source": str(source), "toolchain": versions,
        "env_sha256": sha(root / "environment/env.sh"),
        "resource_supervisor_sha256": sha(root / "environment/quickchick/resources.py"),
        "resource_report": os.environ.get("QC_RESOURCE_REPORT"),
        "patches": json.loads((source / ".engine-patches.json").read_text()),
        "source_files": json.loads((source / ".engine-source.json").read_text()),
        "theories": {str(p.relative_to(source)): sha(p)
                     for p in sorted((source / "_build/default/src").glob("*.vo"))},
        "plugins": {str(p.relative_to(source)): sha(p)
                    for p in sorted((source / "_build").rglob("*.cmxs"))},
    }
    target = parent / (stamp + ".json")
    target.write_text(json.dumps(record, indent=2) + "\n")
    print(f"Build identity: {target}")


if __name__ == "__main__":
    main()
