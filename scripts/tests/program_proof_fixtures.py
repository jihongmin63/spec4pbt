"""Create current program-proof fixtures under ignored state; never rewrite old ones."""
from __future__ import annotations

import json
from pathlib import Path

from scripts.property.program_proof import evidence, native, translation
from translator.tests.determinism import run as determinism


def prepare(translation_path: Path | None = None) -> Path:
    parent = evidence.create_run(evidence.STATE / 'checks', 'fixtures')
    if translation_path is None:
        bundle = translation.prepare(evidence.create_run(evidence.STATE / 'checks', 'translation'))
    else:
        bundle = evidence.load_translation(translation_path)
    constant_run = evidence.create_run(parent, 'constant')
    native.collect_case(bundle, evidence.ROOT / 'scripts/tests/fixtures/program_proof/constant.p4',
                        (), 'constant', constant_run, 600)
    backend = Path(bundle.backend['path'])
    profile = json.loads((evidence.ROOT / 'translator/profiles/p4.json').read_text())
    directory = parent / 'determinism'
    determinism.run(backend, evidence.ROOT / profile['frontend']['source_root'], directory)
    index = parent / 'fixtures.json'
    index.write_text(json.dumps({'translation': str(bundle.root), 'constant': str(constant_run),
                                'determinism': str(directory)}, indent=2) + '\n')
    return index


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--translation', type=Path)
    args = parser.parse_args()
    print(prepare(args.translation))
