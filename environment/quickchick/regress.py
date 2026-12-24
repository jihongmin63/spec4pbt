#!/usr/bin/env python3
"""Run the fixed engine regression matrix, kernel checks, and execution traces."""
import argparse
import datetime
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASES = ("UniformSet UniformPoly IntegratedGenericInput IntegratedGenericTupleDerive "
    "GenericType MutualDependentModes ProofDag CumulativeProviderUniverse TelescopeLet MutualPremiseLet ArityLet "
    "SourceOrder SourceOrderRuntime SourceOrderTheorem SourceOrderTraceIdentity ParameterizedResultOutput ParameterizedResultOutputRuntime "
    "RigidComputedResult RigidComputedContinuation EmptyPolymorphicEvidence ConstantAliasScrutinee DeepConstantPattern SharedComputedResult EvaluatedComputedResult LargeFamilySplit AliasedCaseParameter WideDataOutput ReturnedDataWitness OpenWitnessTransport "
    "ProbeEq ProbeSetApply ProbePolyMap ProbeMutualWide ProbeCallExistential ProbeLetPremise "
    "ActionUnmatchedEq LogicalHeadIdentity GlobalReferenceIdentity RecursiveReferenceIdentity RecursiveModeIdentity DerivedEnumCoverage NegationDependencies CaseMotivePreservation CaseMotiveControls ComputedViewSetUniverses BinderFreshness EqualityTempFreshness ConstructorConstantField ProducerPatternFields ShadowBinderScopes RepeatedConstructorInputs RepeatedTypeWitnesses ExistentialTypeFields PolySccResult ComputedIndexedPayload ComputedIndexedPayloadRuntime EvenLarge MutualLarge LargeRuntime AliasInstances ExplicitFunctionSupport RigidTypeIndexAlias "
    "RigidValueEquality PrimitiveProjectionParams SrcDefArity PublicCommandRollback CheckerEnumContracts "
    "MutualFuelZeroBase BacktrackPairZeroWeight BacktrackPairZeroWeightRuntime "
    "NativeEqualitySchedule AliasWithoutDictionary NestedContainerEquality DerivedDataDictionaryReuse SpecializedProducerRequirement RecursiveProvider CompositeRecursiveProvider CompositeClosedProvider EqualityPublicationSequence FamilySupportContracts ContainerOnlyBase FiniteContainerBases NestedFamilyContainers SoundnessContracts DiscriminatedTypeOutput AnchorActualDerive").split()
TESTS = {"ComputedIndexedPayloadRuntime": 1, "SourceOrderRuntime": 5, "LargeRuntime": 2, "ParameterizedResultOutputRuntime": 2,
         "RigidValueEquality": 1, "BacktrackPairZeroWeightRuntime": 1}
REJECTIONS = ("DiscriminatedTypeOutput", "AnchorActualDerive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=int, default=120,
                        help="Explicit seconds per compiler/kernel invocation")
    levels = parser.add_mutually_exclusive_group()
    levels.add_argument("--soundness", action="store_true",
                        help="Derive Level 1 certificates in ignored copies of the fixed fixtures")
    levels.add_argument("--correctness", action="store_true",
                        help="Check Level 2 dictionary/coverage contracts in ignored fixture copies")
    args = parser.parse_args()
    cases = list(CASES)
    rejections = list(REJECTIONS)
    if args.correctness:
        cases[cases.index("SoundnessContracts")] = "CompletenessContracts"
        cases += ["PlainDataCompleteness", "ComputedActionUniverse", "PrimitiveCompleteness", "HedbergCheckerCompleteness", "HigherProviderCompleteness", "PremiseTransportCompleteness", "SizedWeightCompleteness", "IndexedWeightCompleteness", "RepeatedBaseCompleteness", "LogicalProviderParameter", "ComputedGuardCase", "NegativeCompleteLoop", "ZeroWeightCompleteness", "FunctionIndexCompleteness"]
        rejections += ["AliasInstances", "ExplicitFunctionSupport", "DerivedEnumCoverage", "NegativeCompleteLoop",
                       "ZeroWeightCompleteness", "FunctionIndexCompleteness"]
    fixture_directory = HERE / "tests"
    if args.soundness or args.correctness:
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        fixture_directory = ROOT / ("_opam-testing-theorems/engine-extension/" +
            ("correctness-inputs" if args.correctness else "soundness-inputs")) / stamp
        fixture_directory.mkdir(parents=True)
        for case in cases:
            text = (HERE / "tests" / (case + ".v")).read_text()
            if case not in ("SoundnessContracts", "CompletenessContracts", "NegativeCompleteLoop",
                            "ZeroWeightCompleteness", "FunctionIndexCompleteness"):
                level = "Correctness" if args.correctness else "Soundness"
                text = text.replace("Derive Explain Generator", f"Derive Explain (Generator, {level})")
                text = text.replace("Derive Generator", f"Derive (Generator, {level})")
            (fixture_directory / (case + ".v")).write_text(text)
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:int(os.environ.get("QC_CPU_LIMIT", "2"))])
    env = dict(os.environ, QC_SOURCE_ORDER_TRACE="1", QC_SOURCE_ORDER_RUNTIME_TRACE="1")
    command = [sys.executable, str(HERE / "run.py"), "--timeout", str(args.timeout), "--kernel-batch"]
    for case, count in TESTS.items():
        command += ["--expect-tests", f"{case}:{count}"]
    for case in rejections:
        command += ["--expect-failure", case]
    command += [str(fixture_directory / (case + ".v")) for case in cases]
    directory = None
    process = subprocess.Popen(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
    for line in process.stdout:
        print(line, end="", flush=True)
        possible = Path(line.strip())
        if possible.is_absolute() and possible.parent == ROOT / "_opam-testing-theorems/engine-extension/runs":
            directory = possible
    code = process.wait()
    if directory is None:
        raise SystemExit(code or "Regression runner did not produce an evidence directory")
    validations = [
        ("source-order", ["check_source_order_trace.py", "SourceOrder.log", "SourceOrderRuntime.log"]),
    ]
    records = []
    for label, arguments in validations:
        validator, *arguments = arguments
        argv = [sys.executable, str(HERE / "tests" / validator)] + [
            str(directory / argument) if argument.endswith(".log") else argument
            for argument in arguments]
        result = subprocess.run(argv, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        (directory / (label + ".validation.log")).write_text(result.stdout)
        records.append({"label": label, "argv": argv, "returncode": result.returncode})
        print(result.stdout, end="", flush=True)
    diagnostics = {}
    for case in REJECTIONS:
        output = (directory / (case + ".log")).read_text()
        diagnostics[case] = "Type" in output and any(word in output.lower()
            for word in ("index", "type-sorted", "uip")) and "Anomaly" not in output
    if args.correctness:
        expected_diagnostics = {
            "AliasInstances": ("missing exact dictionary contract", "GenSizedSupport"),
            "ExplicitFunctionSupport": ("missing exact dictionary contract", "GenSizedSupport"),
            "DerivedEnumCoverage": ("unsupported Level 2 dependency", "D_Enum/ME"),
            "NegativeCompleteLoop": ("missing exact dictionary contract", "DecOptCompleteNeg"),
            "ZeroWeightCompleteness": ("zero-weight branch", "coverage"),
            "FunctionIndexCompleteness": ("UIP/Hedberg boundary", "Dec_Eq"),
        }
        for case, phrases in expected_diagnostics.items():
            output = (directory / (case + ".log")).read_text()
            diagnostics[case] = all(phrase in output for phrase in phrases) and "Anomaly" not in output
    dependent_traces = {case: "[source-order" in (directory / (case + ".log")).read_text()
                        for case in ("ProbeSetApply", "ProbeCallExistential", "ProbeMutualWide")}
    passed = all(diagnostics.values()) and all(dependent_traces.values()) and code == 0 and all(record["returncode"] == 0 for record in records)
    (directory / "regression.json").write_text(json.dumps({
        "cases": cases, "proof_level": "Correctness" if args.correctness else "Soundness" if args.soundness else "None", "compiler_matrix_returncode": code,
        "trace_validations": records, "boundary_diagnostics": diagnostics,
        "dependent_traces": dependent_traces, "expectations_met": passed,
    }, indent=2) + "\n")
    print(directory)
    raise SystemExit(0 if passed else 1)


if __name__ == "__main__":
    main()
