#!/usr/bin/env python3
"""Check deterministic scans against closed Coq proofs and the pinned interpreter."""
from pathlib import Path
import argparse
import importlib.util
import json
import re
import shutil
import subprocess
import os
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
FIXTURES = Path(__file__).resolve().parent


def automation(source, boundaries=False):
    relations = {}
    current = None
    for path in sorted((source / 'Generated').glob('InductiveRelations_*.v')):
        for line in path.read_text().splitlines():
            match = re.match(r'(?:(?:Monomorphic )?Inductive|with) (\w+) :', line)
            if match:
                current = match[1]
                relations[current] = []
            match = re.match(r"\| ([A-Za-z_][A-Za-z0-9_']*_case_\d+) :", line)
            if match and current:
                relations[current].append(match[1])
    text = ('From Coq Require Import String List.\n'
            'From ALCoq Require Import Execution Values.\n'
            'From P4Spec Require Import Spec.\n'
            'Ltac replay := first [solve [reflexivity] | lazymatch goal with\n')
    if boundaries:
        text += ('| |- callback_model _ _ _ _ => unfold callback_model; '
                 'eexists (Error (InternalErr (Nondeterminism _ _))); '
                 'split; [replay | reflexivity]\n')
    for name, constructors in relations.items():
        if constructors:
            text += '| |- context [' + name + '] => first ['
            text += ' | '.join('solve [eapply ' + c + '; replay]' for c in constructors)
            text += ']\n'
    if boundaries:
        for name in ['returned_miss_model', 'returned_abort_model', 'thrown_miss_model', 'host_model']:
            text += f'| |- {name} _ _ _ => unfold {name}; split; reflexivity\n'
        text += '| |- echo_model _ _ _ _ _ _ => unfold echo_model; split; reflexivity\n'
    text += 'end].\n'
    text += ('Ltac relation_head T := lazymatch T with | ?F ?X => relation_head F | _ => T end.\n'
             'Ltac invert_relation R := match goal with H : ?T |- _ => '
             'let head := relation_head T in constr_eq head R; inversion H; clear H; subst end.\n')
    text += 'Ltac invert_generated := first [' + ' | '.join(
        'invert_relation ' + name for name in relations) + '].\n'
    return text


def run(backend, frontend, directory):
    state = (ROOT / '_opam-testing-theorems').resolve()
    backend, frontend, directory = [p.resolve() for p in (backend, frontend, directory)]
    if not all(p.is_relative_to(state) for p in (backend, frontend, directory)):
        raise ValueError('backend, frontend and evidence must be target-owned')
    if directory.exists() and any(directory.iterdir()):
        raise ValueError('evidence directory must be new or empty')
    directory.mkdir(parents=True, exist_ok=True)
    report = {'status': 'failed', 'commands': [], 'cases': {}}

    def execute(argv, log):
        command = list(map(str, argv))
        with log.open('w') as stream:
            result = subprocess.run(command, cwd=directory, stdout=stream, stderr=subprocess.STDOUT)
        report['commands'].append({'argv': command, 'log': str(log), 'returncode': result.returncode})
        if result.returncode:
            raise RuntimeError(f'{log}: exit {result.returncode}\n{log.read_text()[-6000:]}')

    spec = importlib.util.spec_from_file_location('determinism_translate', ROOT / 'scripts/translate.py')
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)

    def case(name, proof, generated=False):
        target = directory / name
        target.mkdir(exist_ok=True)
        source = target / 'spec'
        bindings = []
        if name == 'boundaries':
            bindings = ['--extern-coq', FIXTURES / 'BoundaryModels.v']
            for function, model in [
                ('echo', 'echo_model'), ('returned_miss', 'returned_miss_model'),
                ('returned_abort', 'returned_abort_model'), ('thrown_miss', 'thrown_miss_model'),
                ('host_throw', 'host_model'),
                ('callback_extern', '(callback_model (inner_eval (inner_paths tt) None))'),
                ('callback_input', '(fun input => callback_model (inner_input_eval input (inner_input_paths tt) None))'),
            ]:
                bindings += ['--extern', f'{function}={model}']
        if not generated:
            execute([backend, *bindings, '--profile', 'p4', '--input', FIXTURES / f'{name}.watsup',
                     '--output', source, '--manifest', target / 'manifest.json'], target / 'generate.log')
        compiled = {'commands': []}
        try:
            driver.compile_generated(source, 'p4', target, compiled)
        finally:
            report['commands'].extend(compiled['commands'])
        coq = ['bash', ROOT / 'environment/env.sh', 'coqc', '-q',
               '-Q', target / 'support', 'ALCoq', '-Q', source, 'P4Spec']
        (source / 'Automation.v').write_text(automation(source, name == 'boundaries'))
        execute([*coq, source / 'Automation.v'], target / 'automation.log')
        shutil.copy2(FIXTURES / proof, source / proof)
        proof_log = target / 'proof.log'
        execute([*coq, source / proof], proof_log)
        assumptions = proof_log.read_text()
        expected = (FIXTURES / proof).read_text().count('Print Assumptions ')
        if not expected or assumptions.count('Closed under the global context') != expected:
            raise RuntimeError(f'{name}: not every checked theorem is closed\n{assumptions}')
        report['cases'][name] = {'status': 'passed', 'closed_theorems': expected, 'proof': str(source / proof)}

    try:
        # Keep the pinned interpreter untouched; only add a harness in a private
        # build copy. Public failure traces identify nondeterminism explicitly.
        native_source = directory / 'native-source'
        shutil.copytree(frontend, native_source, ignore=shutil.ignore_patterns('_build', '.git', '_opam'))
        harness = native_source / 'p4spec/determinism_tests'
        harness.mkdir()
        for path in (ROOT / 'translator/src').glob('*.ml'):
            if path.name != 'main.ml':
                shutil.copy2(path, harness / path.name)
        shutil.copy2(FIXTURES / 'native.ml', harness / 'native.ml')
        (harness / 'dune').write_text('(executable (name native) '
            '(libraries pass lang domain util diagnostic yojson unix runtime interface interp backend_sim))\n')
        execute(['bash', ROOT / 'environment/env.sh', 'frontend', 'dune', 'build',
                 '--root', native_source, '-j', os.environ.get('JOBS', '1'), 'p4spec/determinism_tests/native.exe'], directory / 'native-build.log')
        native = native_source / '_build/default/p4spec/determinism_tests/native.exe'
        table = directory / 'table/spec'
        execute([native, FIXTURES / 'policies.watsup', table], directory / 'native-policies.log')
        execute([native, FIXTURES / 'boundaries.watsup', table], directory / 'native-boundaries.log')
        report['native'] = 'passed'
        case('fresh_det', 'FreshDet.v')
        case('policies', 'Policies.v')
        case('table', 'Policies.v', generated=True)
        case('boundaries', 'Boundaries.v')
        report['status'] = 'passed'
    finally:
        (directory / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
        print(f'determinism evidence: {directory}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend', type=Path, required=True)
    parser.add_argument('--frontend-build', type=Path, required=True)
    parser.add_argument('--run-dir', type=Path, required=True)
    args = parser.parse_args()
    run(args.backend, args.frontend_build, args.run_dir)
