"""Compare concrete replay data across the source-nat representation migration.

This is an oracle comparison, never a proof or a translation identity check.
Only decimal nat/N literals are identified; strings, constructors, signed
integers, type annotations and final fresh state must still agree exactly.
"""
from __future__ import annotations

import re

# Strings are atomic (Coq escapes quotes by doubling them). No substitution
# happens inside a string. Whitespace is irrelevant outside strings.
TOKEN = re.compile(r'"(?:[^"]|"")*"|[0-9]+%(?:nat|N)\b|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|\S')


def case_terms(source: str) -> dict[str, tuple[str, ...]]:
    terms = {}
    for line in source.splitlines():
        if not line.startswith('Definition '):
            continue
        match = re.fullmatch(r'Definition (case_input|case_expected|case_final)\s*:(.*)\.', line)
        if match is None or match[1] in terms:
            raise ValueError('unexpected or duplicate concrete case definition')
        tokens = TOKEN.findall(match[2])
        terms[match[1]] = tuple(
            re.sub(r'%(?:nat|N)$', '%source_nat', token)
            if re.fullmatch(r'[0-9]+%(?:nat|N)', token) else token
            for token in tokens)
    if set(terms) != {'case_input', 'case_expected', 'case_final'}:
        raise ValueError('missing concrete case definition')
    return terms
