"""The trace audit accepts fresh helper identities and still enforces relation/order."""
import unittest
import check_source_order_trace as trace


class SourceOrderTraceTests(unittest.TestCase):
    def test_helper_identity(self):
        for name in ('GenSizedSuchThat_Wide_OO', 'GenSizedSuchThat_Wide_OO_sized',
                     'GenSizedSuchThat_Wide_OO_sized12', 'DecOpt_Module_Wide_II_raw3',
                     'EnumSized_Wide_', 'EnumSized_Wide__raw0'):
            self.assertTrue(trace.mentions_relation('Def(' + name + ' x)', 'Wide'), name)

    def test_wrong_identity_is_rejected(self):
        for name in ('GenSizedSuchThat_WideWrong_OO_sized',
                     'GenSizedSuchThat_Wide_OO_unknown',
                     'DecOpt_Wide_II_sizedX', 'GenSizedSuchThat_Wider_OO'):
            self.assertFalse(trace.mentions_relation('Def(' + name + ' x)', 'Wide'), name)

    def test_runtime_still_matches_the_emitted_plan(self):
        planned, runtime = [], []
        for (constructor, mode), expected in trace.EXPECTED.items():
            for index, (operation, relation) in enumerate(expected):
                body = 'Def(GenSizedSuchThat_' + relation + '_O_sized0 x)'
                planned.append(f'[source-order] constructor={constructor} mode={mode} '
                               f'ordinal={index} operation=premise-{operation} {body}')
                event = f'constructor={constructor} mode={mode} step={index} operation={operation} {body}'
                planned.append('[source-order-emit] ' + event)
                runtime.append('[source-order-exec] ' + event)
        self.assertEqual(trace.check_execution('\n'.join(planned), '\n'.join(runtime)), len(trace.EXPECTED))
        wrong = '\n'.join(runtime).replace('Wide_O_sized0', 'Wrong_O_sized0', 1)
        with self.assertRaises(AssertionError):
            trace.check_execution('\n'.join(planned), wrong)
        wrong = '\n'.join(runtime).replace('step=0', 'step=1', 1)
        with self.assertRaises(AssertionError):
            trace.check_execution('\n'.join(planned), wrong)


if __name__ == '__main__':
    unittest.main()
