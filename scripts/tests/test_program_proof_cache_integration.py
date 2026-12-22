"""Collection must reject a damaged shared probe before running a case."""
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

from scripts.property.program_proof import evidence, native, shared_probe


class ProbeCollectionTests(unittest.TestCase):
    def test_damaged_shared_probe_fails_before_execution_or_rebuild(self):
        bundle = SimpleNamespace(inputs=())
        def damaged(*args, **kwargs):
            raise ValueError('shared probe object hash mismatch')
        with tempfile.TemporaryDirectory(dir=evidence.STATE / 'checks') as temp:
            with patch.object(shared_probe, 'ensure', side_effect=damaged), patch.object(
                    native, '_checked_run', side_effect=AssertionError('private rebuild attempted')):
                error = None
                try:
                    native.collect_case(bundle, evidence.ROOT / 'scripts/tests/fixtures/program_proof/constant.p4',
                                        (), 'cache_integrity', Path(temp), 30)
                except Exception as caught:
                    error = caught
                self.assertIsInstance(error, ValueError, repr(error))
                self.assertIn('shared probe object hash mismatch', str(error))

    def test_failed_shared_probe_build_reports_incomplete(self):
        with tempfile.TemporaryDirectory(dir=evidence.STATE / 'checks') as temp:
            with patch.object(shared_probe, 'ensure', side_effect=shared_probe.CompilationError('build failed')):
                error = None
                try:
                    native.collect_case(SimpleNamespace(inputs=()),
                                        evidence.ROOT / 'scripts/tests/fixtures/program_proof/constant.p4',
                                        (), 'cache_build', Path(temp), 30)
                except Exception as caught:
                    error = caught
                self.assertIsInstance(error, native.IncompleteError, repr(error))
                self.assertIn('build failed', str(error))
