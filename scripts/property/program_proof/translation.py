"""Prepare a fresh, checked P4 translation without changing any publication."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import sys

from scripts import translate
from . import evidence
from .native import IncompleteError
from .verify import run_command


def prepare(run: Path, timeout: int = 1800) -> evidence.TranslationBundle:
    root = evidence.ROOT
    files = [root / 'environment/env.sh', root / 'environment/opam-switch.export',
             *sorted((root / 'translator/src').iterdir()),
             *sorted((root / 'translator/coq').rglob('*.v')),
             root / 'translator/profiles/p4.json', root / 'scripts/translate.py']
    hashes = {str(p.relative_to(root)): evidence._sha256(p) for p in files if p.is_file()}
    log = run / 'logs/prepare-translation.log'
    result = run_command([sys.executable, '-B', str(root / 'scripts/translate.py'),
                          '--profile', 'p4', '--check', '--no-publish'], root, log, timeout)
    if result.timed_out or result.returncode:
        raise IncompleteError(f'fresh translation did not complete: {log}')
    paths = [line.removeprefix('Coq source evidence: ') for line in log.read_text().splitlines()
             if line.startswith('Coq source evidence: ')]
    if len(paths) != 1:
        raise ValueError('translation command did not identify exactly one evidence bundle')
    checked = Path(paths[0]).resolve().parent
    if not checked.is_relative_to(evidence.STATE.resolve()):
        raise ValueError('translation evidence is not target-owned')
    manifest = evidence._json(checked / 'manifest.json')
    if manifest['status'] != 'checked' or not manifest['coq_compiled']:
        raise ValueError('translation compilation is incomplete')
    backend_manifest = evidence._json(checked / 'backend-manifest.json')
    translate.verify_generation(checked / 'spec', backend_manifest, 'p4')
    for name, digest in hashes.items():
        evidence._checked(root / name, digest)
    for row in manifest['backend_sources']:
        if hashes['translator/src/' + row['path']] != row['sha256']:
            raise ValueError('compiled backend differs from current translator')
    for row in manifest['runtime_sources']:
        if hashes[row['path']] != row['sha256']:
            raise ValueError('compiled runtime differs from current translator')
    for name in ('spec', 'support'):
        shutil.copytree(checked / name, run / name,
                        ignore=shutil.ignore_patterns('*.glob', '.*.aux'))
    shutil.copy2(checked / 'backend-manifest.json', run / 'translation.json')
    backend = Path(manifest['build_root']) / '_build/default/p4spec/al_to_coq/main.exe'
    source = {'schema_version': 1, 'kind': 'fresh-checked-translation',
              'checked_translation': str(checked),
              'checked_manifest_sha256': evidence._sha256(checked / 'manifest.json'),
              'input_sources': backend_manifest['inputs'],
              'backend': {'path': str(backend), 'sha256': evidence._sha256(backend)},
              'environment_sha256': {k: v for k, v in hashes.items() if k.startswith('environment/')},
              'translator_sha256': {k: v for k, v in hashes.items() if not k.startswith('environment/')}}
    (run / 'source-provenance.json').write_text(json.dumps(source, indent=2) + '\n')
    sources = {str(path.relative_to(run)): evidence._sha256(path)
               for name in ('spec', 'support') for path in sorted((run / name).rglob('*.v'))}
    (run / 'proof-source-manifest.json').write_text(json.dumps({'source_sha256': sources}, indent=2) + '\n')
    return evidence.load_translation(run)
