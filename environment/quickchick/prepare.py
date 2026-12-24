#!/usr/bin/env python3
"""Apply versioned engine patches to the verified source; retain previous builds."""
import datetime
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_identity(destination):
    """Exclude generated artifacts; never silently reuse an edited source tree."""
    return {str(p.relative_to(destination)): sha(p)
            for p in sorted(destination.rglob("*"))
            if p.is_file() and not p.is_symlink()
            and not any(part in ("_build", ".git") for part in p.relative_to(destination).parts)
            and p.name not in (".engine-patches.json", ".engine-source.json")}


def main():
    archive, expected, destination, *options = sys.argv[1:]
    if options not in ([], ["--baseline"]):
        raise SystemExit("Expected ARCHIVE SHA256 DESTINATION [--baseline]")
    archive, destination = Path(archive), Path(destination)
    if sha(archive) != expected:
        raise SystemExit("QC3 archive digest mismatch")
    patches = [] if options else sorted((Path(__file__).parent / "patches").glob("*.patch"))
    overlays = [] if options else [(p, "src/" + p.name) for p in sorted((Path(__file__).parent / "theories").glob("*.v"))]
    if not options:
        plugin = Path(__file__).parent / "plugin"
        overlays += [(p, "plugin/" + p.name)
                     for pattern in ("*.ml", "*.mli") for p in sorted(plugin.glob(pattern))]
    manifest = {"archive": expected, "patches": {p.name: sha(p) for p in patches},
                "overlays": {name: sha(p) for p, name in overlays}}
    stamp = destination / ".engine-patches.json"
    identity = destination / ".engine-source.json"
    if stamp.exists() and json.loads(stamp.read_text()) == manifest:
        if identity.exists() and json.loads(identity.read_text()) == source_identity(destination):
            print(f"Prepared source unchanged: {destination}")
            return
        print(f"Source identity changed or absent; preserving and reconstructing: {destination}")
    previous = None
    if destination.exists():
        tag = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        previous = destination.with_name(destination.name + ".preserved-" + tag)
        destination.rename(previous)
    destination.mkdir(parents=True)
    with tarfile.open(archive) as tar:
        # The archive hash identifies a trusted, inspected source archive.
        for member in tar.getmembers():
            parts = Path(member.name).parts[1:]
            if not parts:
                continue
            if ".." in parts or member.islnk() or (member.issym() and
                    (Path(member.linkname).is_absolute() or ".." in Path(member.linkname).parts)):
                raise SystemExit(f"Unsafe archive member: {member.name}")
            member.name = str(Path(*parts))
            tar.extract(member, destination)
    for patch in patches:
        subprocess.run(["patch", "--batch", "--fuzz=0", "-p1", "-i", str(patch.resolve())],
                       cwd=destination, check=True)
    for source, name in overlays:
        shutil.copy2(source, destination / name)
    # Preserve the former build independently, then let Dune validate cached
    # targets against the new source digests. Never share writable hardlinks.
    if previous is not None and (previous / "_build").is_dir():
        subprocess.run(["cp", "-a", "--reflink=auto", str(previous / "_build"),
                        str(destination / "_build")], check=True)
    stamp.write_text(json.dumps(manifest, indent=2) + "\n")
    identity.write_text(json.dumps(source_identity(destination), indent=2) + "\n")
    print(f"Prepared {len(patches)} engine patches: {destination}")


if __name__ == "__main__":
    main()
