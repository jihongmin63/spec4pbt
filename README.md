# spec4pbt

Property-based testing from formal specifications, with Coq-checked predicate
reformulations and QuickChick-derived input generators.

The central question is how to turn a specification's input constraints into a
useful generator without changing which inputs satisfy them. A developer or
agent proposes a new predicate, proves it equivalent to the previous one, and
asks QuickChick to derive a generator. Saved inputs can then be replayed against
an external implementation or evaluated against the specification.

```text
SpecTec specification + property declaration
  → Coq execution relations + fixed input predicate
  → candidate predicates + equivalence proofs
  → generator derivation + saved inputs
  → implementation replay / specification debug
```

## Branches

`main` is the shared Coq/QuickChick workflow and the default starting point.
Experiments and generator development live on separate branches.

| Branch | Purpose |
| --- | --- |
| [main](https://github.com/jihongmin63/spec4pbt/tree/main) | SpecTec AL-to-Coq translation, predicate reformulation, equivalence checking, generation, and replay/debug. |
| [experiment/translation-validation-with-program-ok](https://github.com/jihongmin63/spec4pbt/tree/experiment/translation-validation-with-program-ok) | Reconstruct and kernel-check proofs of concrete P4 `Program_ok` executions from execution traces. |
| [feat/patched-quickchick](https://github.com/jihongmin63/spec4pbt/tree/feat/patched-quickchick) | Work in progress on QuickChick patches and generator derivation for general inductive relations. |
| [experiment/cedar](https://github.com/jihongmin63/spec4pbt/tree/experiment/cedar) | Cedar predicate reformulation experiments, independent input validation, and generation measurements. |
| [legacy/p4-spectec-based](https://github.com/jihongmin63/spec4pbt/tree/legacy/p4-spectec-based) | Earlier Lean-based P4/SpecTec translation and testing foundation. |
| [legacy/pbt-experiments](https://github.com/jihongmin63/spec4pbt/tree/legacy/pbt-experiments) | Earlier Lean-based P4/Wasm properties, generators, and implementation adapters. |
| [legacy/wasm-spec-experiments](https://github.com/jihongmin63/spec4pbt/tree/legacy/wasm-spec-experiments) | Earlier Lean-based Wasm specification and generator experiments. |

The Program_ok and patched-QuickChick branches build on `main`. Cedar has its
own experimental history. The `legacy/` branches preserve the earlier approach;
the Coq workflow is independent and should not be merged wholesale into them.
Branch-specific tools and QuickChick patches are not automatically available on
`main`. The instructions below describe `main`.

## Setup

The environment is pinned in [environment/env.sh](environment/env.sh) and
[environment/opam-switch.export](environment/opam-switch.export).

| Component | Version or source |
| --- | --- |
| Coq | 8.20.0 |
| OCaml for Coq and QuickChick | 4.14.2 |
| QuickChick | Official *Testing Theorems* artifact fork, pinned by source archive SHA-256 |
| OCaml for the SpecTec frontend | 5.1.1, in a separate switch |

Use Linux with Python 3.11+, opam, Git, make, C build tools, GMP, pkg-config,
Perl, and network access. Install the pinned fork rather than stock QuickChick
2.2.0; the derivation workflows depend on the artifact version.

```sh
git clone --branch main https://github.com/jihongmin63/spec4pbt.git
cd spec4pbt
bash environment/env.sh setup
```

Before setting up the frontend, restore its pinned P4-SpecTec source snapshot
following [the profile instructions](translator/profiles/README.md). The snapshot
must be extracted from commit `2730cfd9e74048bb5439da0f8afcef124079a064` into
`_opam-testing-theorems/sources/p4-spectec/`. Both P4 and Wasm use this frontend;
the Wasm specification sources are already tracked in the repository.

```sh
bash environment/env.sh setup-frontend
bash environment/env.sh check
```

The wrapper keeps OPAMROOT, both switches, build files, and logs under this
checkout's `_opam-testing-theorems/`. It initializes its own opam root; no global
switch selection is needed. `JOBS=1` is the default build parallelism. Use the
same wrapper for interactive Coq and individual files:

```sh
bash environment/env.sh coqtop
bash environment/env.sh coqc MyExperiment.v
```

## Try the workflow

Run these commands from the repository root after setup. Start a new property
context from the shared demo's declaration. This preserves existing examples and
avoids mixing historical `nat`-based Coq files with the current `N` translation.
Keep the shell variable for the following commands; the directory and its
evidence remain on disk.

```sh
mkdir -p _opam-testing-theorems/examples
property_dir=$(mktemp -d "$PWD/_opam-testing-theorems/examples/shared-demo.XXXXXXXX")
cp properties/unified_property_demo/Property.spectec "$property_dir/Property.spectec"

python3 -B -m scripts.property.cli "$property_dir" prepare \
  --spec specification/shared_property_demo/Specification.toml
python3 -B scripts/check.py "$property_dir"
```

`prepare` creates the fixed `Original.v`, the initial `v001` candidate, and its
equivalence proof. `check.py` verifies the complete candidate sequence. The demo
uses shared [specification](specification/shared_property_demo/Specification.toml)
and [adapter](adapters/shared_demo_actual/Adapter.toml) manifests.

First compare a concrete input against the implementation and specification:

```sh
python3 -B -m scripts.property.cli "$property_dir" replay \
  --implementation adapters/shared_demo_actual/Adapter.toml \
  --input-json '{"x":{"type":"nat","value":"7"}}'
python3 -B -m scripts.property.cli "$property_dir" replay \
  --implementation adapters/shared_demo_reference/Adapter.toml \
  --input-json '{"x":{"type":"nat","value":"7"}}'
python3 -B -m scripts.property.cli "$property_dir" debug \
  --input-json '{"x":{"type":"nat","value":"7"}}'
```

For `x = 7`, the actual adapter returns a value that fails the goal; the reference
adapter and specification debug pass. Read `status_counts` and `results.json`
in the reported result directory: successful command execution does not mean
that the property passed. The wire type remains `"nat"` even though its Coq
representation is `N`.

To derive a generator and save inputs from a candidate:

```sh
python3 -B -m scripts.property.cli "$property_dir" sample \
  --candidate v001 --count 12 --size 16 --seed 7
```

Generation checks the selected candidate's equivalence prefix before derivation.
An equivalent predicate may still be unsuitable for the pinned QuickChick
engine; reformulation is the experimental step. A derivation failure is distinct
from an input that fails the tested property. On successful sampling, use the
`samples_file` path from the reported JSON with `replay` or `debug`:

```sh
python3 -B -m scripts.property.cli "$property_dir" replay \
  --implementation adapters/shared_demo_actual/Adapter.toml \
  --samples-file /path/from/sample-report/samples.json
```

Generation and debug need no implementation adapter. The same saved inputs can
be replayed against another compatible adapter.

## Define and reformulate a property

The shared demo's [Property.spectec](properties/unified_property_demo/Property.spectec)
declares generated inputs, a goal, and ordered conditions:

```spectec
property [external_result]:
  (x : nat)
  c = $(x + 4)
  -- External: x b u
  -- B: b c
```

Only `x` is generated. The conditions define the input predicate; `b`, `u`, and
`c` are witnesses. The goal is evaluated during replay/debug. One property and
one line of typed input binders are supported per file.

```text
properties/<name>/
├── Property.spectec
├── Original.v
├── candidates/
│   ├── v001/{Candidate,Equivalence}.v
│   └── v002/{Candidate,Equivalence}.v
└── .runs/                         # ignored context, publications, and evidence
```

Keep the selected specification and `Original.v` fixed. Each `Equivalence.v`
proves a theorem named `equivalent` against the immediately preceding predicate:
Original → v001 → v002 → … . Candidate numbers start at 1 and are consecutive.
Proofs must close without extra axioms or admissions. Write candidates as
inductive predicates suitable for derivation; do not author `Generator.v`.

```sh
# Check every candidate's equivalence proof.
python3 -B scripts/check.py "$property_dir"

# Check only the selected prefix and derive without sampling.
python3 -B scripts/run.py "$property_dir" --candidate v001 --derive-only
```

Later incomplete candidates do not block an earlier selected prefix.
`Specification.toml` selects an ID, ordered source files, and a translation
profile. `Adapter.toml` references that ID and supplies external commands,
`conversion = "json-v1"`, and zero-based `observed_outputs`. Manifest paths are
relative to the manifest. Property authors need neither a search configuration
JSON nor a per-property TOML file for this workflow.

Negated judgments work in goals and conditions when the relation has no output
positions and all arguments are bound. Output-producing calls can be composed
inside zero-output helpers. Native-valid `otherwise` rules are supported;
iteration and higher-order callback observation still have restrictions reported
with source locations.

## What is checked

| Stage | Evidence and scope |
| --- | --- |
| Predicate reformulation | Coq checks the exact equivalence statement and the complete selected chain, with closed assumptions. |
| Generator derivation and sampling | QuickChick derives and runs a generator. Generator soundness/completeness proofs are outside the `main` experiment's scope. |
| Implementation replay | Records outcomes for concrete inputs, with specification, property, candidate, and implementation identities. |
| Translation | Coq compilation and native regression tests check supported execution behavior; they do not establish a general translator semantic-equivalence theorem. |
| Program_ok branch | Reconstructs proofs of concrete executions against a fixed translated P4 bundle and checks them with Coq, including `coqchk`. |

Sampling is neither a proof of generator correctness/completeness nor a proof of
implementation correctness. `no_generation` means no input was produced; it is
not a counterexample. The pinned QuickChick fork still fails universe registration
for some polymorphic generated terms, so successful translation does not imply
successful generator derivation.

## Repository and evidence

| Location | Contents |
| --- | --- |
| [specification/](specification/) | Shared source specifications and manifests; regenerated Coq outputs are ignored. |
| [properties/](properties/) | Property declarations, fixed originals, and candidate/proof sequences. |
| [adapters/](adapters/) | Reusable implementation manifests and bindings. |
| [scripts/property/](scripts/property/) | Preparation, generation, replay/debug, provenance checks, and native bridge sources. |
| [translator/](translator/) | AL-to-Coq backend, Coq support, pinned profiles, and translator regressions. |
| [environment/](environment/) | Environment wrapper, dependency pins, and compatibility checks. |
| `<property>/.runs/` | Fixed context, generated Coq publications, samples, and execution evidence. |
| `_opam-testing-theorems/` | Local installations, builds, archives, and verification logs. |

`.runs/` is durable local state. It binds saved inputs to their original context;
changed identities require a new context and fresh samples. Preserve old
publications, logs, installations, and `_opam-popl18/` if present.

Historical fixed examples retain their recorded numeric interface. Reuse them
with their matching evidence, or start a new context from `Property.spectec` as
above. Do not pair an old `nat` Original with a current `N` translation.
The older explicit Pre/Goal interface remains in `scripts/property/legacy.py`.

## Concrete P4 Program_ok proofs

The eval API v2 proof workflow validates the unmodified P4 translation against a
concrete `Success`, `Unmatch`, or `Error case_error`, with exact initial and final fresh states.
These derivations do not assert that successful results are impossible.
Every accepted proof has closed assumptions and passes `coqchk Replay.GoalCheck`.
Use one job for these commands:

```bash
export JOBS=1 OPAMJOBS=1 PYTHONDONTWRITEBYTECODE=1
python3 -B -m scripts.property.program_proof prepare-translation
# Set TRANS to the reported translation directory.
python3 -B -m scripts.property.program_proof from-p4 --translation "$TRANS" \
  --input scripts/tests/fixtures/program_proof/constant.p4 --case constant
# Set REPLAY to a collected case's evidence directory.
python3 -B -m scripts.property.program_proof from-replay --translation "$TRANS" \
  --replay-evidence "$REPLAY" --case replay
```

`from-p4` snapshots preprocessor dependencies (repeat `--include` in lookup order),
compares independent baseline and recording executions, and reconstructs the Coq
proof. `from-replay` checks sealed input and trace hashes before constructing a new
proof. Evidence stays under `_opam-testing-theorems/checks/`; immutable compiled
specifications are shared under `_opam-testing-theorems/program-proof-spec/<key>/`,
and native probes under `_opam-testing-theorems/program-proof-probe/<key>/`.

Run `JOBS=1 python3 -B -m unittest -v scripts.tests.test_program_proof` for the
regressions. `JOBS=1 python3 -B scripts/tests/program_proof_full.py --translation
"$TRANS"` proves `basic_routing-bmv2.p4` (fresh 0 → 46), `enum_alias.p4` (0 → 0), and a real P4 rejection.
The full runner accepts `--basic-input`, `--include`, and optional `--reject-input`.

## Translation and maintenance

```sh
# Translate and compile a complete pinned specification (p4 or wasm).
python3 -B scripts/translate.py --profile wasm --check

# Check without updating the generated publication.
python3 -B scripts/translate.py --profile wasm --check --no-publish

# After environment or compatibility-example changes:
bash environment/env.sh check

# After property infrastructure changes; accepts module/class/test prefixes.
python3 -B scripts/tests/parallel.py -j 1

# Individual translator suites can run sequentially during measurements.
python3 -B translator/tests/check.py --suite frontend

# This starts 11 jobs internally; run only with sufficient CPU/memory headroom.
python3 -B translator/tests/check.py --suite all
```

The translator compiles ignored copies before publishing generated `.v` files.
It emits direct `Generated/InductiveRelations_*.v` execution relations, exported
through `Spec.v`. Public source names are preserved. Each callable has one
`R_eval` relation carrying inputs, remaining paths, saved success, initial
`FreshState`, `EvalResult`, and final `FreshState`. Calls begin with
`R_eval inputs (R_paths tt) None initial result final`; `R` remains the public
wrapper, with `R_eval_path` and iteration helpers retaining individual steps.
`Action` is the result type of builtin functions.

Generated data uses `type_T`, source-spelled variants such as `type_T_K`,
`type_T_make`, and `type_T_load_FIELD`. Variant helpers end in `_load` and
`_variant_rank`; casts use `cast_from_..._to_...`. Callable references use
`Ref_f` and `Call_f`. Local binders retain readable source names. Coq keywords
and invalid identifier characters are escaped deterministically.

New `PropertyPlan.json` publications use `execution_api_version: 2`. Property
predicates bind each initial path list through `R_paths tt = paths`, then call
`R_eval` with `paths` and `None`; these controls are not property inputs.
Create a new publication for the new contract and preserve fixed old snapshots.
The pinned QuickChick fork fails on some generator derivations over the new
path-equality and recursive eval premises. Those engine integration checks
remain incomplete; a closed predicate equivalence proof does not imply
successful generator derivation.

Relations and ordinary functions follow `det=true`: keep the first successful
value, scan remaining branches, and report a second success as nondeterminism
even when the values agree. Every visited branch passes on its final fresh
count, including branches that unmatch. Tables and internal alternatives retain
their first-success policy. External calls need an explicit Coq model through
`--extern-coq` and `--extern`; an unbound external has no execution evidence.

Source `nat` maps to Coq `N`, and source `int` to `Z`. List indices, printing
depth, execution counters, and QuickChick size/fuel remain Coq `nat`. Generic
types use `Type` with cumulative datatypes and `ValueOps`; execution predicates
use monomorphic universe contexts. Closed datatype groups use `Type@{Set}` to
avoid unnecessary universe parameters.
