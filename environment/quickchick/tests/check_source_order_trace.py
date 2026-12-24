#!/usr/bin/env python3
"""Check an actual SourceOrder.v compilation log; sampling is not involved."""
import re
import sys
from collections import defaultdict
from pathlib import Path

EXPECTED = {
    ('width_ordered', 'Gen'): [('produce', 'Wide'), ('check', 'Narrow')],
    ('width_ordered', 'Check'): [('check', 'Wide'), ('check', 'Narrow')],
    ('interleave_ordered', 'Gen'): [('produce', 'A'), ('produce', 'B'), ('check', 'C')],
    ('interleave_ordered', 'Check'): [('check', 'A'), ('check', 'B'), ('check', 'C')],
    ('eager_ordered', 'Gen'): [('produce', 'A'), ('check', 'Ready'), ('check', 'C')],
    ('duplicate_ordered', 'Gen'): [('produce', 'A'), ('check', 'A')],
    ('child_inner', 'Gen'): [('produce', 'Wide'), ('check', 'Narrow')],
    ('child_inner', 'Check'): [('check', 'Wide'), ('check', 'Narrow')],
}
PATTERN = re.compile(
    r'\[source-order\] constructor=(\S+) mode=(\S+) ordinal=(-?\d+) '
    r'operation=premise-(produce|check) (.*)')

TYPED = re.compile(
    r'\[typed-source-order(?P<kind>-emit|-exec)?\] '
    r'constructor=(?P<constructor>\S+) mode=(?P<mode>\S+) '
    r'ordinal=(?P<ordinal>-?\d+) operation=premise-(?P<operation>produce|check) '
    r'relation=(?P<relation>\S+)')


def canonical(text):
    """Retain all fields while comparing typed Gen and legacy Check traces."""
    def replace(match):
        kind = match['kind'] or ''
        index = 'step' if kind else 'ordinal'
        operation = match['operation'] if kind else 'premise-' + match['operation']
        return (f"[source-order{kind}] constructor={match['constructor']} "
                f"mode={match['mode']} {index}={match['ordinal']} "
                f"operation={operation} relation={match['relation']}")
    return TYPED.sub(replace, text)

def mentions_relation(body, relation):
    return (re.search(r"\b" + re.escape(relation) + r"\b", body) or
            re.search(r"\b(?:GenSizedSuchThat|EnumSizedSuchThat|GenSized|EnumSized|DecOpt)_"
                      r"(?:\w*_)?" + re.escape(relation) +
                      r"_(?:[IO]+(?:_(?:raw|sized)\d*)?\b|_(?:raw|sized)\d*\b|(?=[^\w]|$))", body))

def check(text):
    text = canonical(text)
    batches = defaultdict(list)
    for line in text.splitlines():
        match = PATTERN.search(line)
        if not match:
            continue
        constructor, mode, ordinal, operation, body = match.groups()
        key = (constructor.rsplit('.', 1)[-1], mode)
        if key not in EXPECTED:
            continue
        ordinal = int(ordinal)
        if ordinal == 0:
            batches[key].append([])
        assert batches[key], f'{key}: trace starts at ordinal {ordinal}'
        batches[key][-1].append((ordinal, operation, body))
    for key, expected in EXPECTED.items():
        assert batches[key], f'{key}: missing source-order trace'
        for batch in batches[key]:
            assert len(batch) == len(expected), f'{key}: lost or repeated premise: {batch}'
            for ordinal, ((got, operation, body), (wanted_operation, relation)) in enumerate(zip(batch, expected)):
                assert got == ordinal, f'{key}: expected ordinal {ordinal}, got {got}'
                assert operation == wanted_operation, f'{key}[{ordinal}]: {operation} != {wanted_operation}'
                assert mentions_relation(body, relation), f'{key}[{ordinal}]: missing relation {relation}: {body}'
    return sum(map(len, batches.values()))

EVENT = re.compile(
    r'\[source-order-(emit|exec)\] constructor=(\S+) mode=(\S+) step=(-?\d+) '
    r'operation=(\S+) (.*)')

def events(text, kind):
    text = canonical(text)
    batches = defaultdict(list)
    for line in text.splitlines():
        match = EVENT.search(line)
        if not match or match.group(1) != kind:
            continue
        _, constructor, mode, index, operation, body = match.groups()
        key = (constructor.rsplit('.', 1)[-1], mode)
        if key not in EXPECTED:
            continue
        index = int(index)
        if index == 0:
            batches[key].append([])
        assert batches[key], f'{kind} {key}: missing start of execution'
        batches[key][-1].append((index, operation, body))
    return batches

def check_execution(plan_text, runtime_text):
    # The fixed fixtures have only successful constructors and no synthetic
    # prelude steps. Their emitted indices map directly to premise ordinals.
    # Short prefixes are allowed for general short-circuit/fuel behavior, but
    # every selected fixture must also have one observed complete execution.
    check(plan_text)
    emitted = events(plan_text, 'emit')
    executed = events(runtime_text, 'exec')
    for key, expected in EXPECTED.items():
        assert emitted[key], f'{key}: missing final-emission mapping'
        for batch in emitted[key]:
            assert len(batch) == len(expected), f'{key}: emission changed premise count'
            for i, ((index, operation, body), (wanted, relation)) in enumerate(zip(batch, expected)):
                assert index == i and operation == wanted, f'{key}: emission differs at {i}'
                assert mentions_relation(body, relation), f'{key}: emitted wrong relation at {i}'
        assert executed[key], f'{key}: no actual execution observed'
        complete = False
        for batch in executed[key]:
            assert len(batch) <= len(expected), f'{key}: execution repeated a premise'
            for i, (index, operation, body) in enumerate(batch):
                wanted, relation = expected[i]
                assert index == i and operation == wanted, f'{key}: execution order differs at {i}'
                assert mentions_relation(body, relation), f'{key}: executed wrong relation at {i}'
                assert any(batch[:i+1] == candidate[:i+1] for candidate in emitted[key]), f'{key}: execution was not a prefix of an emitted plan'
            complete |= len(batch) == len(expected)
        assert complete, f'{key}: no complete execution observed'
    return sum(map(len, executed.values()))

if __name__ == '__main__':
    if len(sys.argv) not in (2, 3):
        raise SystemExit('usage: check_source_order_trace.py SOURCEORDER_COQC_LOG [RUNTIME_COQC_LOG]')
    plan = Path(sys.argv[1]).read_text()
    if len(sys.argv) == 3:
        count = check_execution(plan, Path(sys.argv[2]).read_text())
        print(f'PASS: {count} actual constructor/mode executions match emitted source-order plans')
    else:
        count = check(plan)
        print(f'PASS: {count} constructor/mode traces preserve source premise order')
