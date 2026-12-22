"""Turn a checked execution trace into kernel-checkable Coq proof sources."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import hashlib
import json
import re
import shutil

from .evidence import CaseBundle, ReplayEvent


class IncompleteProofError(ValueError):
    """The current proof reconstruction does not cover this trace shape."""


@dataclass(frozen=True)
class ProofSources:
    sources: tuple[Path, ...]
    proof_modules: tuple[Path, ...]
    theorem_name: str
    source_sha256: dict[str, str]
    dependency_unit: str
    paths_unit: str
    fixture_goal: bool = False


def _quote(value: str) -> str:
    return '"' + value.replace('"', '""') + '"'


def _par(value: str) -> str:
    return '(' + value + ')'


def _state(value: int) -> str:
    return '{| next_fresh := ' + str(value) + ' |}'


def _constructors(rows: list[str]) -> list[str]:
    names = [re.match(r"\| ([A-Za-z_][A-Za-z0-9_']*) :", row) for row in rows]
    if any(name is None for name in names):
        raise ValueError('malformed constructor metadata')
    return [name[1] for name in names]


def _scan_roles(rows: list[str]) -> dict[str, str]:
    """Classify actual constructor declarations, independent of numbering."""
    result: dict[str, str] = {}
    for declaration, name in zip(rows, _constructors(rows)):
        if ' ([]) (Some (' in declaration:
            role = 'terminal_saved'
        elif ' ([]) (None)' in declaration:
            role = 'terminal_empty'
        elif 'Nondeterminism ' in declaration:
            role = 'second_success'
        elif ' (Unmatch)' in declaration:
            role = 'unmatch'
        elif ' (Error ' in declaration:
            role = 'error'
        elif ' (Success ' in declaration:
            role = 'first_success'
        else:
            raise IncompleteProofError(f'unsupported scan constructor: {name}')
        if role in result:
            raise ValueError(f'ambiguous scan role: {role}')
        result[role] = name
    expected = {'terminal_saved', 'terminal_empty', 'unmatch', 'error', 'first_success'}
    if not expected.issubset(result):
        raise IncompleteProofError(f'missing scan roles: {expected - result.keys()}')
    return result


RELATION_SUFFIX = re.compile(r"(.+)(?:_eval_path|_eval|_path_\d+_(?:after_call|iteration)_\d+)\Z")


def _family(relations: dict[str, list[str]]) -> dict[str, list[str]]:
    family: dict[str, list[str]] = defaultdict(list)
    for name in relations:
        if name == 'Apply':
            continue
        match = RELATION_SUFFIX.fullmatch(name)
        if match is None:
            raise ValueError(f'unsupported eval API v2 relation: {name}')
        family[match[1]].append(name)
    return family


def _tactics(relations: dict[str, list[str]], branches: list[dict],
             generated_files: list[Path], head: str) -> str:
    loaded = '\n'.join(path.read_text() for path in generated_files)
    loaded_names = set(re.findall(
        r"^(?:(?:Monomorphic )?Inductive|with) ([A-Za-z_][A-Za-z0-9_']*) :", loaded, re.M))
    family = _family(relations)
    helper_branches = {row['helper']: row for row in branches}
    if len(helper_branches) != len(branches):
        raise ValueError('ambiguous branch helper')
    body = [head +
        '#[universes(polymorphic)] Lemma replay_result_eq {A} (P : A -> Prop) x y : P x -> x = y -> P y. '
        'Proof. intros H E; subst; exact H. Qed.\n'
        'Ltac replay_missing deps := fail 0.\n']
    references = _constructors(relations['Apply']) if 'Apply' in loaded_names else []
    if references:
        body.append('Ltac replay_reference deps := first [' +
                    ' | '.join('solve [eapply ' + name + '; deps]' for name in references) + '].\n')
    else:
        body.append('Ltac replay_reference deps := fail 0.\n')
    tactics: dict[str, str] = {}
    for target, names in family.items():
        fragments = ['Ltac replay_' + target +
                     ' deps := first [solve [reflexivity] | solve [deps] | lazymatch goal with\n']
        for name in names:
            constructors = _constructors(relations[name])
            if not constructors:
                continue
            if name.endswith('_eval_path'):
                grouped: dict[str, list[str]] = defaultdict(list)
                for declaration, constructor in zip(relations[name], constructors):
                    helpers = re.findall(r"(?<![A-Za-z0-9_'])([A-Za-z_][A-Za-z0-9_']*_path_\d+_id) tt = path_id_\d+",
                                         declaration)
                    if len(helpers) != 1 or helpers[0] not in helper_branches:
                        raise ValueError(f'branch helper ambiguity: {name}/{constructor}')
                    grouped[helper_branches[helpers[0]]['id']].append(constructor)
                fragments.append('| |- context [' + name +
                                 '] => lazymatch goal with |- _ ?b _ _ _ => '
                                 'let b := eval hnf in b in lazymatch b with\n')
                for branch_id, candidates in grouped.items():
                    fragments.append('| {| path_name := ' + _quote(branch_id) +
                                     '; path_location := _ |} => first [' +
                                     ' | '.join('solve [eapply ' + constructor +
                                              '; replay_' + target + ' deps]' for constructor in candidates) +
                                     ']\n')
                fragments.append('end end\n')
            else:
                fragments.append('| |- context [' + name + '] => first [' +
                                 ' | '.join('solve [eapply ' + constructor +
                                          '; replay_' + target + ' deps]' for constructor in constructors) +
                                 ']\n')
        if references:
            fragments.append('| |- Apply _ _ _ _ _ _ _ => replay_reference deps\n')
        fragments.append('| |- _ => replay_missing deps\nend].\n')
        tactics[target] = ''.join(fragments)
    for target in family:
        if target + '_eval' in loaded_names:
            body.append(tactics[target])
    body.append('Ltac replay_missing deps ::= lazymatch goal with\n' +
                '\n'.join('| |- context [' + target + '_eval] => replay_' + target + ' deps'
                          for target in family if target + '_eval' in loaded_names) +
                '\nend.\n')
    return ''.join(body)


def emit_case(case: CaseBundle, run: Path, *, concrete_stable: bool = False,
              replace_existing: bool = False,
              fixture_goal: bool = False) -> ProofSources:
    run = run.resolve()
    if run != case.run.resolve():
        raise ValueError('proof run does not match case run')
    if not fixture_goal and case.goal.entry_relation != 'Program_ok_eval':
        raise ValueError('public proof goal must be Program_ok')
    if fixture_goal and (not case.events or case.events[0].kind not in ('rel', 'func') or
                         case.events[0].target + '_eval' != case.goal.entry_relation):
        raise ValueError('fixture goal must match its root eval event')
    metadata = json.loads(case.translation.metadata_path.read_text())
    relations = {row['name']: row['constructors'] for row in metadata['relations']}
    for event in case.events:
        if any(re.search(r'@UnboundExternal\b', row)
               for row in relations.get(event.target + '_eval', ())):
            raise IncompleteProofError('unbound external callable: ' + event.target)
    out = run / 'proof'
    if replace_existing:
        if not out.is_dir():
            raise ValueError('no existing proof to replace')
        shutil.rmtree(out)
    out.mkdir(exist_ok=False)
    for source, name in [(case.trace_data, 'TraceData.v'),
                         (case.case_data, 'CaseData.v')]:
        expected = case.trace_sha256 if name == 'TraceData.v' else case.case_sha256
        if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
            raise ValueError(f'collected data hash changed: {source}')
        shutil.copy2(source, out / name)
        if hashlib.sha256((out / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f'collected data changed during proof copy: {source}')
    events = case.events
    by_id = {event.id: event for event in events}
    children: dict[int, list[int]] = defaultdict(list)
    for event in events:
        children[event.parent].append(event.id)
    branches = {(row['call'], row['id'], row['location']): row
                for row in metadata['branches']}
    if len(branches) != len(metadata['branches']):
        raise ValueError('ambiguous trace branch identifier')
    base_name = case.goal.entry_relation.removesuffix('_eval')
    all_generated = sorted((case.translation.spec_dir / 'Generated').glob('InductiveRelations_*.v'))
    dependency_file = next((path for path in all_generated if re.search(
        rf"^(?:(?:Monomorphic )?Inductive|with) {re.escape(case.goal.entry_relation)} :",
        path.read_text(), re.M)), None)
    paths_file = next((path for path in all_generated if re.search(
        rf"^Definition {re.escape(base_name)}_paths\b", path.read_text(), re.M)), None)
    if paths_file is None:
        raise ValueError(f'initial paths helper is absent from translation: {base_name}')
    if dependency_file is None:
        raise ValueError('Program_ok relation is absent from translation')
    generated_files = [path for path in sorted(
        (case.translation.spec_dir / 'Generated').glob('InductiveRelations_*.v'))
        if path.stem <= dependency_file.stem]
    base = ['Types_0000', 'Casts', 'References', 'Calls', 'ExternalModels']
    base = [name for name in base if (case.translation.spec_dir / 'Generated' / (name + '.v')).exists()]
    head = ('From Coq Require Import String List ZArith NArith.\n'
            'From ALCoq Require Import Execution Values.\n'
            'From P4Spec.Generated Require Import ' + ' '.join(base +
                 [path.stem for path in generated_files]) + '.\n'
            'From Replay Require Import TraceData.\n'
            'Import ListNotations. Open Scope string_scope.\n')
    (out / 'ReplayTactics.v').write_text(_tactics(relations, metadata['branches'],
                                                generated_files, head))
    memo: dict[str, str] = {}
    proofs: list[str] = []
    event_proof: dict[int, str | None] = {}
    manifest: list[dict] = []

    # Cached calls have no body trace. Preserve a state-polymorphic original
    # lemma and its dependencies so a later cached call can reuse it even on a
    # concrete retry at a different fresh state.
    cached = {(event.target, event.args, event.outcome) for event in events
              if event.kind.startswith('cache-hit')}
    cache_general: set[int] = set()
    for event in events:
        if event.before == event.after and (
                event.parent in cache_general or
                (event.kind in ('rel', 'func') and
                 (event.target, event.args, event.outcome) in cached)):
            cache_general.add(event.id)

    def emit_event(event_id: int) -> str | None:
        if event_id in event_proof:
            return event_proof[event_id]
        event = by_id[event_id]
        if event.kind.startswith('cache-hit'):
            event_proof[event_id] = None
            return None
        dependencies = [event_proof[child] for child in children[event_id]
                        if not by_id[child].kind.startswith('cache-hit')]
        dependencies = list(dict.fromkeys(name for name in dependencies if name))
        args = list(event.args)
        target = event.target
        relation = target + '_eval'
        if event.kind in ('rel', 'func'):
            args += [target + '_paths tt', 'None']
        elif event.kind in ('rule', 'clause'):
            relation = target + '_eval_path'
            branch = branches.get((target, event.source, event.location))
            if branch is None:
                raise ValueError(f'branch missing: event {event_id}/{event.source}')
            args.append('{| path_name := ' + _quote(branch['id']) +
                        '; path_location := ' + _quote(branch['location']) + ' |}')
        general = event.before == event.after and (not concrete_stable or event_id in cache_general)
        start = 'st' if general else _state(event.before)
        final = 'st' if general else _state(event.after)
        statement = relation + ' ' + ' '.join(map(_par,
            args + [start, event.outcome, final]))
        key = ('forall st, ' if general else '') + statement
        if key in memo:
            event_proof[event_id] = memo[key]
            return memo[key]
        name = 'replay_' + str(event_id)
        memo[key] = name
        event_proof[event_id] = name
        tactic = ('first [' + ' | '.join('eapply ' + dependency
                  for dependency in dependencies) + ']') if dependencies else 'fail 0'
        steps = 'replay_' + target + ' ltac:(' + tactic + ').'
        branch_children = [by_id[child] for child in children[event_id]
                           if by_id[child].kind in ('rule', 'clause')]
        if event.outcome.startswith('Success ') or (
                not branch_children and event.outcome.startswith('Error ')):
            binder, result = ('v', 'Success v') if event.outcome.startswith('Success ') else ('e', 'Error e')
            predicate = '(fun ' + binder + ' => ' + relation + ' ' + ' '.join(map(_par,
                args + [start, result, final])) + ')'
            steps = ('eapply (replay_result_eq ' + predicate + '). { ' +
                     steps + ' } reflexivity.')
        if event.kind in ('rel', 'func') and branch_children:
            if target + '_eval_path' not in relations:
                raise IncompleteProofError(f'branching callable has no path relation: {target}')
            scan = _scan_roles(relations[target + '_eval'])
            steps = ''
            saved = False
            for branch_event in branch_children:
                branch = branches[target, branch_event.source, branch_event.location]
                if branch['otherwise']:
                    steps += ('eapply ' + scan['terminal_empty'] +
                              '; try reflexivity. eapply ' +
                              str(event_proof[branch_event.id]) + '. ')
                    break
                outcome = branch_event.outcome
                role = ('unmatch' if outcome == 'Unmatch' else
                        'error' if outcome.startswith('Error') else
                        'second_success' if saved else 'first_success')
                if role not in scan:
                    raise IncompleteProofError(f'missing {role} scan constructor: {target}')
                steps += ('eapply ' + scan[role] + '; try reflexivity. { eapply ' +
                          str(event_proof[branch_event.id]) + '. } ')
                if role in ('error', 'second_success') or (
                        role == 'first_success' and 'second_success' not in scan):
                    break
                saved = saved or outcome.startswith('Success')
            else:
                steps += ('eapply ' + scan['terminal_saved' if saved else 'terminal_empty'] +
                          '; try reflexivity.')
        proof = ('Lemma ' + name + ' : ' + key + '.\nProof. ' +
                 ('intro st. ' if general else '') + steps + ' Qed.\n')
        proofs.append(proof)
        manifest.append(dict(id=event_id, name=name, general=general,
                             target=target, kind=event.kind, children=dependencies))
        return name

    # Push reversed children so their completed proofs enter memo in the same
    # left-to-right order as the former recursive traversal.
    pending = [(events[0].id, False)]
    while pending:
        event_id, ready = pending.pop()
        if event_id in event_proof:
            continue
        if ready or by_id[event_id].kind.startswith('cache-hit'):
            emit_event(event_id)
        else:
            pending.append((event_id, True))
            pending.extend((child, False) for child in reversed(children[event_id]))
    root = event_proof[events[0].id]
    if root is None or not proofs:
        raise ValueError('replay has no root proof')
    chunks: list[Path] = []
    for index, offset in enumerate(range(0, len(proofs), 1000)):
        header = head + 'From Replay Require Import ReplayTactics.\n'
        if index:
            header += f'From Replay Require Export Proofs_{index-1:04d}.\n'
        path = out / f'Proofs_{index:04d}.v'
        path.write_text(header + '\n'.join(proofs[offset:offset+1000]))
        chunks.append(path)
    goal = case.goal
    if fixture_goal or goal.outcome_kind != 'Success':
        imports = ''
        proof = 'eapply ' + root + '.'
    else:
        root_branch = next((by_id[child] for child in children[events[0].id]
                            if by_id[child].kind == 'rule'), None)
        if root_branch is None:
            raise ValueError('Program_ok root has no rule branch')
        subcalls: list[str] = []
        for target in ('flatten_p4program', 'empty_typingContext', 'Decls_ok'):
            matches = [by_id[child] for child in children[root_branch.id]
                       if by_id[child].target == target and by_id[child].kind in ('rel', 'func')]
            if len(matches) != 1 or event_proof.get(matches[0].id) is None:
                raise IncompleteProofError(f'Program_ok subcall missing or ambiguous: {target}')
            subcalls.append(str(event_proof[matches[0].id]))
        imports = 'From ProgramProofSupport Require Import ProgramComposition.\n'
        proof = ('eapply program_ok_compose; [' +
                 ' | '.join('eapply ' + name for name in subcalls) + '].')
    program = ('From Coq Require Import String List ZArith NArith.\n'
               'From ALCoq Require Import Execution.\n'
               'From P4Spec.Generated Require Import ' + ' '.join(dict.fromkeys(
                   [paths_file.stem, dependency_file.stem])) + '.\n'
               + imports +
               'From Replay Require Import TraceData CaseData ' + chunks[-1].stem + '.\n'
               'Open Scope string_scope.\n'
               'Theorem ' + goal.theorem_name + ' :\n ' + goal.entry_relation +
               (' ' + goal.input_term if goal.input_term else '') +
               ' (' + base_name + '_paths tt) None ' + _state(goal.initial_fresh) +
               '\n ' + goal.outcome_term() + ' ' + _state(goal.final_fresh) +
               '.\nProof. ' + proof + ' Qed.\n'
               'Print Assumptions ' + goal.theorem_name + '.\n')
    final = out / 'ProgramProof.v'
    final.write_text(program)
    ordered = tuple([out / 'TraceData.v', out / 'CaseData.v',
                     out / 'ReplayTactics.v', *chunks, final])
    hashes = {path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in ordered}
    (run / 'proof-manifest.json').write_text(json.dumps({
        'root': root, 'lemmas': manifest, 'dependency_unit': dependency_file.stem,
        'paths_unit': paths_file.stem,
        'theorem': 'Replay.ProgramProof.' + goal.theorem_name,
        'source_sha256': hashes,
    }, indent=2) + '\n')
    return ProofSources(ordered, tuple(chunks),
                        'Replay.ProgramProof.' + goal.theorem_name,
                        hashes, dependency_file.stem, paths_file.stem, fixture_goal)
