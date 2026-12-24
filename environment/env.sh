#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
state="$root/_opam-testing-theorems"
coq_switch="$state/coq-switch"
frontend_switch="$state/frontend-switch"
qc3_switch="$state/qc3-switch"
qc3_commit=a68275d96ad173c859a30a5d730a6ef0b399477d
qc3_archive="$state/sources/qc3-a68275d9.tar.gz"
qc3_archive_sha=9247a5f9a69947517bd627cf63bf2b45939aa44bc68a18d981c50bcede88b2f4
qc3_source="$state/sources/qc3-engine"
context="$state/sources/testing-theorems-artifact-context"
archive="$state/sources/testing-theorems-artifact-context.tar.gz"
archive_sha=876e30bf41477f9a90077e3876df08555c77b624b35e11508500f4ae01e7035a
frontend_source="$state/sources/p4-spectec"
action=${1:-coqtop}
if [[ $# -gt 0 ]]; then shift; fi
# Limit only processes launched by this worktree. All children inherit the CPU
# affinity and hard per-process address-space cap; aggregate RSS is monitored.
export QC_CPU_LIMIT=${QC_CPU_LIMIT:-2}
export QC_MEMORY_MIB=${QC_MEMORY_MIB:-12288}
export QC_VIRTUAL_MIB=${QC_VIRTUAL_MIB:-12288}
if [[ ${QC_RESOURCE_ACTIVE:-0} != 1 ]]; then
  case "$action" in
    qc3|qc3-baseline|setup-qc3|build-qc3|build-qc3-baseline|check|setup|coqc|coqtop|coqchk|coqdep)
      mkdir -p "$state/engine-extension/resources"
      resource_report=${QC_RESOURCE_REPORT:-$(mktemp "$state/engine-extension/resources/${action}.XXXXXXXX.json")}
      export QC_RESOURCE_REPORT="$resource_report"
      exec python3 "$root/environment/quickchick/resources.py" \
        --cpus "$QC_CPU_LIMIT" --memory-mib "$QC_MEMORY_MIB" --virtual-mib "$QC_VIRTUAL_MIB" \
        --timeout "${QC_RESOURCE_TIMEOUT:-0}" --report "$resource_report" -- \
        bash "$root/environment/env.sh" "$action" "$@"
      ;;
  esac
fi
# Resolve compiler resources from this worktree, including relocated installations.
runtime_prefix="$coq_switch/_opam"
if [[ "$action" == frontend || "$action" == setup-frontend ]]; then
  runtime_prefix="$frontend_switch/_opam"
fi
case "$action" in
  qc3|qc3-baseline|setup-qc3|build-qc3|build-qc3-baseline) runtime_prefix="$qc3_switch/_opam" ;;
esac
# An empty switch must still be able to bootstrap its compiler and findlib.
unset OCAMLLIB OCAMLFIND_CONF
if [[ -d "$runtime_prefix/lib/ocaml" ]]; then
  export OCAMLLIB="$runtime_prefix/lib/ocaml"
fi
if [[ -f "$runtime_prefix/lib/findlib.conf" ]]; then
  export OCAMLFIND_CONF="$runtime_prefix/lib/findlib.conf"
fi
# All opam state, including initialization and temporary/cache files, is local.
export OPAMROOT="$state/opam-root" OPAMLOGS="$state/logs/opam"
export TMPDIR="$state/tmp" XDG_CACHE_HOME="$state/cache"
export JOBS="${JOBS:-1}"
export OPAMJOBS="$JOBS"
unset OPAMSWITCH OPAM_SWITCH_PREFIX
mkdir -p "$OPAMROOT" "$OPAMLOGS" "$TMPDIR" "$XDG_CACHE_HOME" "$state/sources" "$state/build" "$state/logs"
opam_root() { local command=$1; shift; opam "$command" --root="$OPAMROOT" "$@"; }
opam_coq() { local command=$1; shift; opam "$command" --root="$OPAMROOT" --switch="$coq_switch" "$@"; }
opam_frontend() { local command=$1; shift; opam "$command" --root="$OPAMROOT" --switch="$frontend_switch" "$@"; }
opam_qc3() { local command=$1; shift; opam "$command" --root="$OPAMROOT" --switch="$qc3_switch" "$@"; }
qc3_runtime() {
  [[ -x "$runtime_prefix/bin/coqc" ]] || { echo 'Run setup-qc3 first.' >&2; exit 1; }
  # Rocq's default major-heap slack is 200%. Collect sooner under this
  # worktree's fixed memory cap, retaining its 32M-word nursery and best-fit
  # allocator. An explicitly supplied policy (including empty) takes priority.
  export OCAMLRUNPARAM="${OCAMLRUNPARAM-s=32M,o=50,a=2}"
  export PATH="$runtime_prefix/bin:$PATH" OPAM_SWITCH_PREFIX="$runtime_prefix"
  export OCAMLLIB="$runtime_prefix/lib/ocaml" OCAMLFIND_CONF="$runtime_prefix/lib/findlib.conf"
  export COQLIB="$runtime_prefix/lib/coq" ROCQLIB="$runtime_prefix/lib/coq"
  export ROCQRUNTIMELIB="$runtime_prefix/lib/rocq-runtime"
  unset COQCORELIB
  export CAML_LD_LIBRARY_PATH="$runtime_prefix/lib/stublibs"
  unset COQPATH ROCQPATH
}
initialize_root() {
  if [[ ! -f "$OPAMROOT/config" ]]; then
    # Container kernels may forbid user namespaces. Disable sandboxing ONLY in
    # this dedicated root; the calling environment controls command isolation.
    opam_root init --bare --no-setup --disable-shell-hook --disable-sandboxing --yes
  fi
}
start_log() {
  local log
  log=$(mktemp "$state/logs/${action}.XXXXXXXX.log")
  exec > >(tee "$log") 2>&1
  printf 'Log: %s\nOPAMROOT: %s\nCoq switch: %s\nFrontend switch: %s\n' "$log" "$OPAMROOT" "$coq_switch" "$frontend_switch"
}
require_coq() {
  if [[ ! -x "$coq_switch/_opam/bin/coqc" ]]; then
    echo 'Run bash environment/env.sh setup first.' >&2; exit 1
  fi
}
case "$action" in
  setup-qc3)
    start_log
    mkdir -p "$state/engine-extension"
    exec 8>"$state/engine-extension/coq.lock"
    flock 8
    initialize_root
    if [[ ! -f "$qc3_archive" ]]; then
      curl --fail --location --retry 3 "https://api.github.com/repos/QuickChick/QuickChick/tarball/$qc3_commit" -o "$qc3_archive.partial"
      printf '%s  %s\n' "$qc3_archive_sha" "$qc3_archive.partial" | sha256sum --check
      mv "$qc3_archive.partial" "$qc3_archive"
    fi
    printf '%s  %s\n' "$qc3_archive_sha" "$qc3_archive" | sha256sum --check
    if ! opam_root repository list --all --short | grep -qx rocq-released; then
      opam_root repository add rocq-released https://rocq-prover.org/opam/released --dont-select --yes
    fi
    if [[ ! -d "$qc3_switch/_opam" ]]; then
      opam_root switch create "$qc3_switch" --empty --repos=rocq-released,default --no-switch --yes
    fi
    # Imports build Rocq theories as well as OCaml packages. Keep both the
    # package scheduler and its per-package jobs variable serial for coqc.
    opam_qc3 switch import "$root/environment/quickchick/opam-switch.export" --yes --jobs=1
    if [[ ! -d "$qc3_source" ]]; then
      mkdir -p "$qc3_source"
      tar -xzf "$qc3_archive" --strip-components=1 -C "$qc3_source"
    fi
    flock -u 8
    exec 8>&-
    exec bash "$root/environment/env.sh" build-qc3
    ;;
  build-qc3|build-qc3-baseline)
    start_log
    mkdir -p "$state/engine-extension"
    exec 9>"$state/engine-extension/coq.lock"
    flock 9
    printf '%s  %s\n' "$qc3_archive_sha" "$qc3_archive" | sha256sum --check
    qc3_runtime
    export OCAMLPATH="$runtime_prefix/lib"
    # Engine patches are applied to a fresh, hash-checked source by prepare.py.
    prepare_options=()
    if [[ "$action" == build-qc3-baseline ]]; then
      qc3_source="$state/sources/qc3-baseline"
      prepare_options=(--baseline)
    fi
    python3 "$root/environment/quickchick/prepare.py" "$qc3_archive" "$qc3_archive_sha" "$qc3_source" "${prepare_options[@]}"
    cd "$qc3_source"
    # Plugin compilation may use two jobs. Rocq compilation stays serial.
    timeout --kill-after=10s 600s dune build -j "$OPAMJOBS" \
      _build/install/default/lib/coq-quickchick/plugin/quickchick_plugin.cmxs \
      _build/install/default/lib/coq-quickchick/legacy/quickchick_legacy_plugin.cmxs
    timeout --kill-after=10s 1800s dune build -j 1 src/QuickChick.vo
    python3 "$root/environment/quickchick/record-build.py" "$root" "$qc3_source" "$runtime_prefix"
    ;;
  qc3|qc3-baseline)
    printf '%s  %s\n' "$qc3_archive_sha" "$qc3_archive" | sha256sum --check --status
    qc3_runtime
    if [[ "$action" == qc3-baseline ]]; then qc3_source="$state/sources/qc3-baseline"; fi
    # Dune's local package META resolves this engine, not the installed stock plugin.
    qc3_findlib="$qc3_source/_build/install/default/lib"
    if [[ "$action" == qc3-baseline && ! -f "$qc3_source/.engine-patches.json" ]]; then
      qc3_findlib="$state/sources/qc3-baseline-findlib"
    fi
    export OCAMLPATH="$qc3_findlib:$runtime_prefix/lib"
    qc3_command=${1:-coqtop}
    if [[ $# -gt 0 ]]; then shift; fi
    case "$qc3_command" in
      coqc|coqtop|coqdep)
        exec "$runtime_prefix/bin/$qc3_command" -I "$qc3_findlib" -R "$qc3_source/_build/default/src" QuickChick "$@" ;;
      coqchk)
        exec "$runtime_prefix/bin/coqchk" -R "$qc3_source/_build/default/src" QuickChick "$@" ;;
      *) exec "$qc3_command" "$@" ;;
    esac
    ;;
  setup)
    start_log
    mkdir -p "$state/engine-extension"
    exec 9>"$state/engine-extension/coq.lock"
    flock 9
    initialize_root
    if [[ ! -f "$archive" ]]; then
      # Stream the small source member before the 2 GB Docker image, then
      # verify its independently recorded digest before extraction.
      python3 - "$archive" <<'PY'
import pathlib, shutil, sys, tarfile, urllib.request
url = 'https://zenodo.org/records/22087774/files/testing-theorems-final-submission.tar.gz?download=1'
destination = pathlib.Path(sys.argv[1])
partial = destination.with_suffix('.partial')
try:
    with urllib.request.urlopen(url, timeout=120) as response, tarfile.open(fileobj=response, mode='r|gz') as outer:
        for member in outer:
            if member.name.endswith('/testing-theorems-artifact-context.tar.gz'):
                with outer.extractfile(member) as source, partial.open('wb') as target:
                    shutil.copyfileobj(source, target)
                partial.replace(destination)
                break
        else:
            raise SystemExit('Official artifact has no source context archive')
finally:
    partial.unlink(missing_ok=True)
PY
    fi
    printf '%s  %s\n' "$archive_sha" "$archive" | sha256sum --check
    if [[ ! -d "$context" ]]; then tar -xzf "$archive" -C "$state/sources"; fi
    if ! opam_root repository list --all --short | grep -qx rocq-released; then
      opam_root repository add rocq-released https://rocq-prover.org/opam/released --dont-select --yes
    fi
    if [[ ! -d "$coq_switch/_opam" ]]; then
      opam_root switch create "$coq_switch" --empty --repos=rocq-released,default --no-switch --yes
    fi
    # The imported Coq theories and artifact plugin compile under the same
    # serial Coq policy; ordinary plugin-only builds still use JOBS (default 1).
    opam_coq switch import "$root/environment/opam-switch.export" --yes --jobs=1
    # Match the official Dockerfile: paper examples are checked explicitly.
    while IFS= read -r -d '' dune_file; do
      mv "$dune_file" "$dune_file.artifact-disabled"
    done < <(find "$context/QuickChick/examples/paper-tests" -name dune -print0)
    opam_coq pin add coq-quickchick.dev "$context/QuickChick" --no-action --yes
    opam_coq install coq-quickchick --yes --jobs=1
    coq_version=$(opam_coq exec --set-switch -- coqc --version)
    printf '%s\n' "$coq_version"
    grep -F 'version 8.20.0' <<< "$coq_version"
    [[ $(opam_coq exec --set-switch -- ocamlc -version) == 4.14.2 ]]
    ;;
  setup-frontend)
    start_log
    initialize_root
    if [[ ! -f "$frontend_source/dune-project" ]]; then
      echo "Pinned frontend source missing: $frontend_source/dune-project" >&2; exit 1
    fi
    if [[ ! -d "$frontend_switch/_opam" ]]; then
      opam_root switch create "$frontend_switch" ocaml-base-compiler.5.1.1 --repos=default --no-switch --yes --jobs="$OPAMJOBS"
    fi
    if [[ ! -x "$frontend_switch/_opam/bin/dune" ]]; then
      opam_frontend install dune.3.21.1 --yes --jobs="$OPAMJOBS"
    fi
    # This pinned revision generates its opam file from dune-project. Generate
    # only that metadata in a fresh build directory, preserving source inputs.
    dependencies=$(mktemp -d "$state/build/frontend-dependencies.XXXXXXXX")
    cp "$frontend_source/dune-project" "$dependencies/"
    opam_frontend exec --set-switch -- dune build --root "$dependencies" -j "$OPAMJOBS" p4spectec.opam
    opam_frontend install "$dependencies/p4spectec.opam" --deps-only --yes --jobs="$OPAMJOBS"
    opam_frontend switch export "$dependencies/installed.export" --full
    frontend_version=$(opam_frontend exec --set-switch -- ocamlc -version)
    printf '%s\n' "$frontend_version"
    [[ "$frontend_version" == 5.1.1 ]]
    ;;
  frontend)
    if [[ ! -x "$frontend_switch/_opam/bin/ocamlc" ]]; then
      echo 'Run bash environment/env.sh setup-frontend first.' >&2; exit 1
    fi
    exec opam exec --root="$OPAMROOT" --switch="$frontend_switch" --set-switch -- "$@"
    ;;
  check)
    start_log
    mkdir -p "$state/engine-extension"
    exec 9>"$state/engine-extension/coq.lock"
    flock 9
    require_coq
    mkdir -p "$state/checks"
    run=$(mktemp -d "$state/checks/verification.XXXXXXXX")
    cp "$root"/environment/checks/*.v "$run/"
    cd "$run"
    opam_coq exec --set-switch -- coqc --version > versions.log
    grep -F 'version 8.20.0' versions.log
    coq_ocaml_version=$(opam_coq exec --set-switch -- ocamlc -version)
    printf '%s\n' "$coq_ocaml_version" >> versions.log
    [[ "$coq_ocaml_version" == 4.14.2 ]]
    opam_coq list --installed --columns=name,version >> versions.log
    for file in *.v; do
      if ! opam_coq exec --set-switch -- timeout --kill-after=5s "${COQ_TIMEOUT:-300}s" coqc "$file" > "${file%.v}.log" 2>&1; then
        tail -n 60 "${file%.v}.log" >&2; exit 1
      fi
      # QuickChick counterexamples do not necessarily make coqc exit nonzero.
      if ! grep -F '+++ Passed 10000 tests (0 discards)' "${file%.v}.log"; then
        tail -n 60 "${file%.v}.log" >&2; exit 1
      fi
      opam_coq exec --set-switch -- timeout --kill-after=5s "${COQ_TIMEOUT:-300}s" coqchk -silent "${file%.v}" > "${file%.v}.kernel.log" 2>&1
    done
    printf 'Verified derivation, execution, and kernel checks: %s\n' "$run"
    ;;
  *)
    case "$action" in
      coqc|coqtop|coqchk|coqdep)
        mkdir -p "$state/engine-extension"
        exec 9>"$state/engine-extension/coq.lock"
        flock 9 ;;
    esac
    require_coq
    exec opam exec --root="$OPAMROOT" --switch="$coq_switch" --set-switch -- "$action" "$@"
    ;;
esac
