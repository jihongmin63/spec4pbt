#!/usr/bin/env python3
"""Read-only observations of the pinned scheduler's printed/extracted output.

This is a deliberately small reader for the engine's OCaml extraction templates,
not an OCaml interpreter or a candidate acceptance check. Orders are local to a
constructor alternative; unsupported shapes are reported as partial observations.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import sys

IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
REL_GEN = re.compile(r'genSizedSuchThat_(.+)_([IO]+)\Z')
REL_CHECK = re.compile(r'decOpt_(.+)_([IO]+)\Z')
COMBINATORS = {'bindOpt': 3, 'bindGen': 2,
               'forAllMaybeChecker': 3, 'forAllChecker': 3}
TYPE_GEN = re.compile(r'(?:gen(?:List|Nat|Bool|Sized|Cedar|String|Pair|Option|Z)\w*|arbitrary|arbitrarySized)\Z')


@dataclass(frozen=True)
class Token:
    value: str
    start: int
    end: int
    line: int


class Code:
    def __init__(self, text: str):
        self.text, self.tokens, self.pairs = text, [], {}
        i, line, stack = 0, 1, []
        while i < len(text):
            start, start_line = i, line
            if text.startswith('(*', i):
                depth, i = 1, i + 2
                while i < len(text) and depth:
                    if text.startswith('(*', i): depth, i = depth + 1, i + 2
                    elif text.startswith('*)', i): depth, i = depth - 1, i + 2
                    else: i += 1
                if depth: raise ValueError('Unterminated OCaml comment')
                line += text[start:i].count('\n')
                continue
            if text[i].isspace():
                line += text[i] == '\n'
                i += 1
                continue
            char = re.match(r"'(?:[^'\\\n]|\\(?:[0-9]{3}|x[0-9a-fA-F]{2}|.))'", text[i:])
            if text[i] == '"':
                i += 1
                while i < len(text) and text[i] != '"':
                    i += 2 if text[i] == '\\' else 1
                if i >= len(text): raise ValueError('Unterminated OCaml string')
                i += 1
            elif char:
                i += len(char.group())
            elif match := IDENT.match(text, i):
                i = match.end()
            elif text[i:i+2] in ('->', '::', ':=', '[|', '|]'):
                i += 2
            else:
                i += 1
            value = text[start:i]
            index = len(self.tokens)
            if value in ('(', '[', '{', '[|'):
                stack.append((value, index))
            elif value in (')', ']', '}', '|]'):
                expected = {')': '(', ']': '[', '}': '{', '|]': '[|'}[value]
                if not stack or stack[-1][0] != expected:
                    raise ValueError('Unbalanced OCaml delimiters')
                _, opening = stack.pop()
                self.pairs[opening] = index
            self.tokens.append(Token(value, start, i, start_line))
            line += text[start:i].count('\n')
        if stack: raise ValueError('Truncated OCaml extraction: unclosed delimiter')

    def values(self, a, b):
        return [t.value for t in self.tokens[a:b]]

    def raw(self, a, b):
        if a >= b: return ''
        return re.sub(r'\s+', ' ', self.text[self.tokens[a].start:self.tokens[b-1].end]).strip()

    def unwrap(self, a, b):
        while a < b and self.tokens[a].value == '(' and self.pairs.get(a) == b-1:
            a, b = a+1, b-1
        return a, b

    def atom(self, a, b):
        if a >= b: raise ValueError('Missing extracted function argument')
        end = self.pairs.get(a, a) + 1
        if end > b: raise ValueError('Argument escapes selected function')
        return (a, end), end

    def top(self, a, b, value):
        found = []
        while a < b:
            if self.tokens[a].value == value: found.append(a)
            a = self.pairs.get(a, a) + 1
        return found

    def function(self, name):
        starts = []
        for i, t in enumerate(self.tokens[:-2]):
            if t.value not in ('let', 'and') or (t.start and self.text[t.start-1] != '\n'): continue
            j = i+1 + (self.tokens[i+1].value == 'rec')
            starts.append((i, self.tokens[j].value))
        found = [(a, starts[k+1][0] if k+1 < len(starts) else len(self.tokens))
                 for k,(a,n) in enumerate(starts) if n == name]
        if len(found) != 1: raise ValueError(f'Expected one extracted function {name!r}; found {len(found)}')
        return found[0]


def _unknown(unknowns, code, a, b, reason):
    unknowns.append({'line': code.tokens[a].line if a < b else None,
                     'reason': reason, 'expression': code.raw(a,b)[:300]})


def _callback(code, a, b):
    a,b = code.unwrap(a,b)
    arrows = code.top(a,b,'->')
    if a >= b or code.tokens[a].value != 'fun' or not arrows:
        raise ValueError('Unsupported generator continuation')
    arrow = arrows[0]
    if arrow + 1 >= b:
        raise ValueError('Empty generator continuation')
    outputs = [v for v in code.values(a+1,arrow)
               if IDENT.fullmatch(v) and v != '_' and not v[0].isupper()]
    return outputs, (arrow+1,b)


def _list_items(code, a, b):
    a,b = code.unwrap(a,b)
    if code.values(a,b) == ['[',']']: return []
    separators = code.top(a,b,'::')
    if not separators: raise ValueError('Unsupported backtrack alternative list')
    split = separators[0]
    return [(a,split)] + _list_items(code,split+1,b)


def _branches(code, a, b, unknowns):
    branches, covered = [], -1
    for i in range(a,b):
        if code.tokens[i].value != 'backtrack' or i <= covered: continue
        try:
            (lo,hi), _ = code.atom(i+1,b)
            items = _list_items(code,lo,hi)
            covered = hi-1
            for number,(start,end) in enumerate(items,1):
                start,end = code.unwrap(start,end)
                commas = code.top(start,end,',')
                if len(commas) != 1: raise ValueError('Unsupported weighted alternative')
                comma = commas[0]
                left,right = code.unwrap(comma+1,end)
                if code.tokens[left].value != 'thunkGen':
                    raise ValueError('Unsupported unthunked alternative')
                _,body = _callback(code,left+1,right)
                branches.append((f'backtrack:{code.tokens[i].line}/{number}',
                                 code.raw(start,comma), *body))
        except ValueError as error:
            _unknown(unknowns,code,i,b,str(error))
    if branches:
        for i in range(a,b):
            if (code.tokens[i].value in COMBINATORS or
                    code.tokens[i].value.startswith('decOpt_')) and not any(
                    lo <= i < hi for _,_,lo,hi in branches):
                _unknown(unknowns,code,i,min(i+12,b),
                         'Work outside backtrack alternatives is not expanded')
    return branches or [('body',None,a,b)]


def _producer(code,a,b):
    a,b = code.unwrap(a,b)
    if code.values(a,min(a+1,b)) == ['Obj.magic']:
        a,b = code.unwrap(a+1,b)
    head = code.tokens[a].value if a < b else ''
    if match := REL_GEN.fullmatch(head):
        return 'generate_relation',match.group(1),head
    # Extraction can rename recursive relation functions with numeric suffixes.
    # Do not let the generic genSized type pattern swallow these unknown names.
    if head.startswith('genSizedSuchThat_'):
        return 'generate_unknown',None,head
    if TYPE_GEN.fullmatch(head): return 'generate_type',None,head
    return 'generate_unknown',None,head


def _pattern_vars(code,a,b):
    return list(dict.fromkeys(v for v in code.values(a,b)
                if IDENT.fullmatch(v) and v != '_' and not v[0].isupper()
                and v not in ('let','rec','fun','in','size')))


def _fields(code,a,b,unknowns):
    fields = {}
    for i in range(a,b):
        if code.tokens[i].value != '{': continue
        end = code.pairs[i]
        if end >= b: continue
        # Input fields are observations only from a returned Some record.
        if 'returnGen' not in code.values(max(a,i-3),i) or 'Some' not in code.values(max(a,i-3),i):
            continue
        cuts = [i] + code.top(i+1,end,';') + [end]
        for left,right in zip(cuts,cuts[1:]):
            part = code.values(left+1,min(left+3,right))
            if len(part)!=2 or part[1]!='=' or not IDENT.fullmatch(part[0]):
                _unknown(unknowns,code,left+1,right,'Unsupported input record field')
                continue
            value = code.raw(left+3,right)
            if part[0] in fields and fields[part[0]] != value:
                _unknown(unknowns,code,left+1,right,'Conditional input field has several values')
                fields[part[0]] = None
            elif part[0] not in fields:
                fields[part[0]] = value
    return fields


def _events(code,a,b,unknowns):
    events, known = [], []
    for i in range(a,b):
        token = code.tokens[i]
        if token.value in COMBINATORS:
            try:
                args, j = [], i+1
                for _ in range(COMBINATORS[token.value]):
                    arg,j = code.atom(j,b); args.append(arg)
                outputs,_ = _callback(code,*args[-1])
                kind,relation,producer = _producer(code,*args[-2])
                event = {'kind':kind,'outputs':outputs,'producer':producer,
                         'expression':code.raw(*args[-2]),'line':token.line}
                if relation: event['relation'] = relation
                if kind == 'generate_unknown':
                    _unknown(unknowns,code,*args[-2],'Unknown generator: mode not inferred')
                events.append(event); known.extend(v for v in outputs if v not in known)
            except ValueError as error:
                _unknown(unknowns,code,i,min(i+15,b),str(error))
        elif token.value == 'let':
            # Destructuring bindings such as let MkSchema (ets0, acts0) = s in ...
            eqs = code.top(i+1,b,'=')
            if not eqs: continue
            eq = eqs[0]
            pattern = code.values(i+1,eq)
            if not pattern: continue
            ins = code.top(eq+1,b,'in')
            if not ins: continue
            end = ins[0]
            if len(pattern) == 1 and IDENT.fullmatch(pattern[0]) and pattern[0][0].islower():
                name = pattern[0]
                _unknown(unknowns,code,i,end,'Ordinary value binding: alias scope not inferred')
                events.append({'kind':'bind_value','outputs':[name],
                               'expression':code.raw(i+1,end),'line':token.line})
                if name in known: known.remove(name)
                continue
            if not (pattern[0][0].isupper() or pattern[0]=='('): continue
            outputs = _pattern_vars(code,i+1,eq)
            events.append({'kind':'unpack','outputs':outputs,'expression':code.raw(i+1,end),'line':token.line})
            known.extend(v for v in outputs if v not in known)
        elif token.value == 'match':
            # The scrutinee ends at the first unparenthesized `with`.
            limit = min([b] + [closing for opening,closing in code.pairs.items()
                              if opening < i < closing])
            withs = code.top(i+1,limit,'with')
            if not withs:
                _unknown(unknowns,code,i,limit,'Incomplete match expression')
                continue
            end = withs[0]
            arrows = code.top(end+1,limit,'->')
            if not arrows or arrows[-1]+1 >= limit:
                _unknown(unknowns,code,i,limit,'Incomplete match alternatives')
                continue
            lo,hi = code.unwrap(i+1,end)
            check = REL_CHECK.fullmatch(code.tokens[lo].value) if lo < hi else None
            if check:
                refs = set(code.values(lo+1,hi))
                events.append({'kind':'check','outputs':[],'relation':check.group(1),
                               'variables':[v for v in known if v in refs],
                               'expression':code.raw(lo,hi),'line':token.line})
            elif hi-lo == 1 and code.tokens[lo].value in known:
                # A data pattern only binds names; it does not generate a new value.
                bars = code.top(end+1,b,'|')
                for bar in bars:
                    arrows=code.top(bar+1,b,'->')
                    if not arrows: continue
                    arrow=arrows[0]
                    outputs=_pattern_vars(code,bar+1,arrow)
                    if outputs:
                        events.append({'kind':'unpack','outputs':outputs,
                            'expression':code.raw(lo,hi)+' as '+code.raw(bar+1,arrow),
                            'line':code.tokens[bar].line})
                        known.extend(v for v in outputs if v not in known)
    return sorted(events,key=lambda e:e['line'])


def _conditional_paths(code, a, b, unknowns):
    """Avoid claiming a straight schedule when alternatives have separate work."""
    def has_work(left, right):
        return any(t.value in COMBINATORS or REL_CHECK.fullmatch(t.value)
                   for t in code.tokens[left:right])

    for i in range(a, b):
        word = code.tokens[i].value
        if word not in ('if', 'match', 'backtrack'):
            continue
        end = min([b] + [closing for opening, closing in code.pairs.items()
                         if opening < i < closing])
        regions = []
        if word == 'if':
            thens, elses = code.top(i+1, end, 'then'), code.top(i+1, end, 'else')
            if thens and elses:
                regions = [(thens[0]+1, elses[0]), (elses[0]+1, end)]
        elif word == 'match':
            withs = code.top(i+1, end, 'with')
            if withs:
                start = withs[0]+1
                bars = code.top(start, end, '|')
                if start < end and (not bars or bars[0] != start):
                    bars.insert(0,start)
                regions = list(zip(bars, bars[1:] + [end]))
        else:
            _unknown(unknowns, code, i, end, 'Nested backtrack: alternatives not expanded')
        if sum(has_work(left, right) for left, right in regions) > 1:
            _unknown(unknowns, code, i, end,
                     'Several conditional paths: source order is not execution order')


def _variables(events, fields):
    variables = {}
    for number, event in enumerate(events, 1):
        for name in event.get('outputs', []):
            item = variables.setdefault(name, {'generation': event['kind'],
                'steps': [], 'checks': [], 'input_fields': []})
            if item['steps']:
                item['generation'] = 'ambiguous_binding'
                item['checks'] = []
            item['steps'].append(number)
        for name in event.get('variables', []):
            if name in variables and variables[name]['generation'] not in ('ambiguous_binding', 'bind_value'):
                variables[name]['steps'].append(number)
                variables[name]['checks'].append(event['relation'])
    for field, value in fields.items():
        if value in variables and variables[value]['generation'] not in ('ambiguous_binding', 'bind_value'):
            variables[value]['input_fields'].append(field)
    return variables


def _theorem(log):
    headers = list(re.finditer(r'^Theorem Schedule:\s*$',log,re.M))
    if len(headers) != 1: raise ValueError('Expected exactly one theorem schedule')
    start = headers[0].end()
    end = log.find('=> check conclusion:',start)
    if end < 0: raise ValueError('Truncated theorem schedule')
    body = log[start:end].strip()
    if not body.startswith('do '): raise ValueError('Unsupported theorem schedule header')
    steps=[]
    for raw in body[3:].split(';'):
        raw=' '.join(raw.split())
        if not raw: continue
        if '<-G' in raw:
            left,right=map(str.strip,raw.split('<-G',1))
            outputs=re.findall(r"(?:\(|,)\s*([A-Za-z_][\w']*)\s*:",left)
            typed=bool(outputs)
            if not outputs and IDENT.fullmatch(left):outputs=[left]
            relation=re.match(r'\(\s*([A-Za-z_][\w.]*)',right)
            step={'kind':'generate_relation' if typed else 'generate_type',
                  'outputs':outputs,'expression':right}
            if typed and relation:step['relation']=relation.group(1)
        elif raw.startswith('check '):step={'kind':'check','expression':raw[6:]}
        elif raw.startswith('match '):step={'kind':'unpack','expression':raw}
        else:step={'kind':'unknown','expression':raw}
        steps.append(step)
    return {'steps':steps,'raw':body,'line':log.count('\n',0,headers[0].start())+1}


def summarize(log: str, extracted: str, function: str = 'theorem') -> dict:
    theorem=_theorem(log)
    code=Code(extracted)
    a,b=code.function(function)
    unknowns=[]
    branches=[]
    for name,weight,lo,hi in _branches(code,a,b,unknowns):
        found = _events(code,lo,hi,unknowns)
        fields = _fields(code,lo,hi,unknowns)
        _conditional_paths(code,lo,hi,unknowns)
        if not found and 'returnGen' not in code.values(lo,hi):
            _unknown(unknowns,code,lo,hi,'Unrecognized extracted body')
        branches.append({'id':name,'weight':weight,'order':'source_order',
                         'events':found, 'input_fields':fields,
                         'variables':_variables(found,fields)})
    for step in theorem['steps']:
        if step['kind']=='unknown':unknowns.append({'reason':'Unknown printed schedule step','expression':step['expression']})
    return {'schema_version':1,'status':'partial' if unknowns else 'observed',
            'function':function,'theorem':theorem,'branches':branches,'unknowns':unknowns,
            'limits':['Static observations, not a runtime trace or an acceptance decision.',
                      'Events are in source order within each alternative; checks and patterns guard later calls.',
                      'Called relation bodies are not expanded; select their function to inspect them.']}


def render(report):
    def short(text):
        return text if len(text) <= 160 else text[:157] + '...'

    lines=[f"Function: {report['function']} ({report['status']})",'Theorem schedule:']
    for i,step in enumerate(report['theorem']['steps'],1):
        lines.append(f"  {i}. {step['kind']} {', '.join(step.get('outputs',[]))}: {short(step['expression'])}")
    for branch in report['branches']:
        lines.append(f"Alternative {branch['id']} (weight {branch['weight']}; source order):")
        for i,event in enumerate(branch['events'],1):
            names=event.get('outputs') or event.get('variables',[])
            description = event.get('relation', short(event['expression']))
            lines.append(f"  {i}. {event['kind']} {', '.join(names)}: {description} [OCaml line {event['line']}]")
        for field,value in branch['input_fields'].items():lines.append(f"  Input.{field} = {short(str(value))}")
        for name, variable in branch['variables'].items():
            fields = ', '.join(variable['input_fields'])
            checks = ', '.join(variable['checks']) or 'none observed'
            lines.append(f"  Variable {name}{' (Input.'+fields+')' if fields else ''}: {variable['generation']}; checked by {checks}")
    for unknown in report['unknowns']:lines.append(f"Unknown: {unknown['reason']}: {unknown['expression']}")
    lines.extend(report['limits'])
    return '\n'.join(lines)+'\n'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scheduler-log',type=Path,required=True)
    parser.add_argument('--extracted',type=Path,required=True)
    parser.add_argument('--function',default='theorem')
    parser.add_argument('--format',choices=('text','json'),default='text')
    args=parser.parse_args()
    try:
        log=args.scheduler_log.read_text()
        extracted=args.extracted.read_text()
        report=summarize(log,extracted,args.function)
        report['sources']={label:{'path':str(path.resolve()),'sha256':hashlib.sha256(text.encode()).hexdigest()}
            for label,path,text in [('scheduler_log',args.scheduler_log,log),('extracted',args.extracted,extracted)]}
        print(json.dumps(report,indent=2) if args.format=='json' else render(report),end='\n' if args.format=='json' else '')
        return 0
    except (OSError,ValueError) as error:
        print(f'schedule: {error}',file=sys.stderr)
        return 2


if __name__=='__main__':
    raise SystemExit(main())
