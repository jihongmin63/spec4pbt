#!/usr/bin/env python3
"""Audit printed assumptions, recording explicitly designated legacy baselines."""
import argparse
import hashlib
import json
from pathlib import Path
import re

RNG = {"RandomSeed", "newRandomSeed", "randomSplit", "randomSplitAssumption",
       "randomRNat", "randomRNatCorrect"}
RNG_NAMES = {prefix + name for prefix in ("", "RandomQC.", "QuickChick.RandomQC.")
             for name in RNG}

PRIMITIVE_RNG = {"N": {"randomRN", "randomRNCorrect"},
                 "Z": {"randomRInt", "randomRIntCorrect"}}


def primitive_opt_ins(values):
    result = {}
    for value in values:
        module, sep, kinds = value.partition(":")
        kinds = kinds.split(",")
        if not sep or not module or any(k not in PRIMITIVE_RNG for k in kinds):
            raise ValueError("Expected MODULE:N,Z (only N and Z are permitted)")
        result.setdefault(module, set()).update(kinds)
    return result


def printed_assumptions(contents):
    # Rocq's pr_assumptionset prints each axiom name and " :" on one
    # line, with type continuations indented by its hov 2 box. Stop at the
    # next top-level output; a later Print body is not part of this block.
    # Names may use all Coq identifier characters, including Unicode and '.
    names = set()
    # The break after a long reference name can precede these native unsafe
    # annotations. Detect the complete annotation even across that break.
    unsafe = [" ".join(annotation.split()) for annotation in re.findall(
        r"^\S+[ \t\n]+(?:is assumed to be|relies on)[^\n]+", contents, re.M)]
    active = False
    seen = False
    count = 0
    for line in contents.splitlines():
        if line == "Axioms:":
            if active and not seen:
                unsafe.append("unparsed empty axiom block")
            active, seen = True, False
            count += 1
            continue
        if line == "Theory:":
            unsafe.append("nondefault kernel theory")
        if not active:
            continue
        header = re.match(r"^([^\s:]+)[ \t]*:", line)
        if header:
            names.add(header.group(1))
            seen = True
        elif re.match(r"^\S+ (?:is assumed to be|relies on) ", line):
            unsafe.append(line)
            seen = True
        elif line and not line[0].isspace():
            if not seen:
                unsafe.append("unparsed axiom block: " + line)
            active = False
    if active and not seen:
        unsafe.append("unparsed empty axiom block")
    return sorted(names), count, sorted(set(unsafe))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--baseline-module", action="append", default=[])
    parser.add_argument("--require-module", action="append", default=[])
    parser.add_argument("--allow-primitive-rng", action="append", default=[], metavar="MODULE:N,Z")
    args = parser.parse_args()
    if set(args.baseline_module) - {"Smoke"}:
        parser.error("--baseline-module is restricted to Smoke")
    try:
        opt_ins = primitive_opt_ins(args.allow_primitive_rng)
    except ValueError as error:
        parser.error(str(error))
    records = []
    for path in sorted(args.directory.glob("*.log")):
        contents = path.read_text()
        names, blocks, unsafe = printed_assumptions(contents)
        closed = contents.count("Closed under the global context")
        if not blocks and not closed and not unsafe:
            continue
        baseline = path.stem in args.baseline_module
        primitives = opt_ins.get(path.stem, set())
        allowed = RNG_NAMES | {prefix + name for kind in primitives
            for name in PRIMITIVE_RNG[kind]
            for prefix in ("", "RandomQC.", "QuickChick.RandomQC.")}
        unexpected = [name for name in names if name not in allowed] + unsafe
        records.append({"module": path.stem, "printed_blocks": blocks, "closed_blocks": closed,
                        "log_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                        "assumptions": names, "unsafe_features": unsafe, "legacy_baseline": baseline,
                        "primitive_rng_opt_in": sorted(primitives), "unexpected": unexpected})
    missing = sorted((set(args.require_module) | set(opt_ins)) - {r["module"] for r in records})
    passed = bool(records) and not missing and all(
        r["legacy_baseline"] or not r["unexpected"] for r in records)
    report = {"auditor_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "rng_allowlist": sorted(RNG_NAMES), "records": records,
              "missing_modules": missing, "expectations_met": passed}
    (args.directory / "assumptions.json").write_text(json.dumps(report, indent=2) + "\n")
    if missing:
        print("FAIL: no printed assumptions for " + ", ".join(missing))
    for r in records:
        if r["unexpected"] and not r["legacy_baseline"]:
            print(f"FAIL: {r['module']}: {', '.join(r['unexpected'])}")
    print(f"{'PASS' if passed else 'FAIL'}: {sum(not r['legacy_baseline'] for r in records)} printed certificate/theory modules; "
          f"{sum(r['legacy_baseline'] for r in records)} explicit legacy baselines")
    raise SystemExit(0 if passed else 1)

if __name__ == "__main__":
    main()
