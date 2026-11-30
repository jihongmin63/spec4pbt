"""Advisory source observations, never an adoption/rejection gate.

Reports textual predecessor references and fields closed relative to constructor
binders. Does not infer the generator's probability, semantic redundancy, helper
constraints or complete name resolution. Actual schedules remain separate.
"""
import argparse
import json
from pathlib import Path
import re
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.cedar.syntax import code_only, candidate_commands, split_top, GateError

TOKEN = re.compile(r'\s+|\(\*|"(?:[^"]|"")*"|[A-Za-z_][\w.\x27]*|->|:=|[^\s]')
FIELDS = ('ets', 'acts', 'rs', 'e', 'es', 'ty', 'expr')


def tokens(text):
    result, depth = [], 0
    i = 0
    while i < len(text):
        if text[i:i+2] == '(*':
            depth += 1; i += 2
        elif depth and text[i:i+2] == '*)':
            depth -= 1; i += 2
        elif depth:
            i += 1
        else:
            m = TOKEN.match(text, i)
            if not m:
                raise ValueError('unrecognized token')
            if not m[0].isspace():
                result.append(m[0])
            i = m.end()
    if depth:
        raise ValueError('unclosed comment')
    return result


def atoms(ts):
    out, i = [], 0
    while i < len(ts):
        start = i
        if ts[i] in ('(', '[', '{'):
            stack = [ts[i]]; i += 1
            while i < len(ts) and stack:
                if ts[i] in ('(', '[', '{'): stack.append(ts[i])
                elif ts[i] in (')', ']', '}'):
                    if (stack.pop(), ts[i]) not in {('(', ')'), ('[', ']'), ('{', '}')}:
                        raise ValueError('mismatched delimiters')
                i += 1
            if stack: raise ValueError('unclosed delimiter')
        else:
            i += 1
        out.append(ts[start:i])
    return out


def observe(source):
    masked = code_only(source)
    refs = sorted(set(re.findall(r'\b(?:Property\.candidates\.v\d+\.Candidate\.\w+|Original\.predicate)\b', masked)))
    report = {'mode': 'advisory', 'source_parse': 'textual, not Coq name resolution',
              'predecessor_references': refs, 'constructors': [], 'limitations':
              ['unqualified aliases and helper-imposed fixed fields require elaboration/schedule review',
               'closed means no constructor binder occurs syntactically; no semantic or probability claim']}
    for command in candidate_commands(masked):
        if not command.startswith('Inductive '): continue
        # Masked strings have no separators, while original command tokenization
        # retains strings. Closedness can be decided on masked tokens alone.
        parts = command.split(':=', 1)
        if len(parts) != 2: continue
        for c in split_top(parts[1], '|'):
            m = re.match(r"\s*([\w']+)\s*:\s*(.*)", c, re.S)
            if not m: continue
            name, body = m.groups()
            bound = set()
            if re.match(r'forall\s', body):
                pieces = split_top(body[len('forall'):], ',')
                binder_text = pieces[0]
                # Data binder types are excluded; this also supports grouped binders.
                binder_tokens = tokens(binder_text)
                if binder_tokens and binder_tokens[0] != '(' and ':' in binder_tokens:
                    binder_tokens = binder_tokens[:binder_tokens.index(':')]
                for group in atoms(binder_tokens):
                    if group[0] == '(':
                        prefix = group[1:group.index(':')] if ':' in group else group[1:-1]
                    else: prefix = group
                    bound.update(t for t in prefix if re.fullmatch(r"[A-Za-z_][\w']*", t))
                body = ','.join(pieces[1:])
            result = split_top(body, '->')[-1]
            ts = tokens(result)
            item = {'constructor': name, 'bound_names': sorted(bound), 'closed_fields': [],
                    'input_pattern': 'unobserved'}
            if 'Original.mkInput' in ts or 'mkInput' in ts:
                at = ts.index('Original.mkInput') if 'Original.mkInput' in ts else ts.index('mkInput')
                try:
                    args = atoms(ts[at+1:-1] if ts[-1:] == [')'] and ts[:1] != ['Original.mkInput'] else ts[at+1:])
                    if len(args) == 7:
                        item['input_pattern'] = 'seven_fields'
                        item['closed_fields'] = [field for field, term in zip(FIELDS, args) if not set(term) & bound]
                except ValueError:
                    item['input_pattern'] = 'partial'
            report['constructors'].append(item)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('sources', type=Path, nargs='+')
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    if a.output.exists(): p.error('output exists')
    result = {}
    for path in a.sources:
        try: result[str(path)] = observe(path.read_text())
        except (GateError, ValueError) as error:
            result[str(path)] = {'mode': 'advisory', 'status': 'partial', 'error': str(error)}
    a.output.parent.mkdir(parents=True, exist_ok=True)
    with a.output.open('x') as f: json.dump(result, f, indent=2); f.write('\n')

if __name__ == '__main__': main()
