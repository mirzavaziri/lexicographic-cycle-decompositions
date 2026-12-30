import contextlib
import io
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import lexicographic_cycle_decompositions as L  # noqa: E402


class KnownValues(unittest.TestCase):
    def test_walecki(self):
        for k in range(1, 6):
            pieces = [set(L.cycle_edges(c)) for c in L.walecki(k)]
            self.assertTrue(L.is_decomposition(L.complete(2 * k + 1), pieces))

    def test_absorption_counts(self):
        # C5[K3]: m r + s = 3 + 1; C4[K3]: 3 + 1 + 1 (n even, s odd); K5[bowtie]: 5*2 + 2
        self.assertEqual(L.run_absorption(list(range(5)), [list(range(5))], 3, [[0, 1, 2]], [(0, 1)])[1:3], (4, 4))
        self.assertEqual(L.run_absorption(list(range(4)), [list(range(4))], 3, [[0, 1, 2]], [(0, 1)])[1:3], (5, 5))
        ok, count, want, maxdeg, _, _ = L.run_absorption(list(range(5)), L.walecki(2), 5, [[0, 1, 2], [0, 3, 4]],
                                                         [(0, 1), (0, 3)])
        self.assertTrue(ok)
        self.assertEqual((count, want, maxdeg // 2), (12, 12, 12))

    def test_latin_squares(self):
        self.assertEqual([len(L.latin_squares(m)) for m in (2, 3, 4)], [2, 12, 576])

    def test_m4_table(self):
        self.assertTrue(L.layered_ok(L.m4_table(), 4, {0: (0, 1, 0)}))

    def test_complete_mappings(self):
        for m in (5, 8, 12, 16, 20):
            pis, j, a, b, _ = L.single_absorption_perms(m)
            self.assertTrue(L.layered_ok(pis, m, {j: (a, b, a)}))


class QuickRun(unittest.TestCase):
    def test_quick(self):
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertTrue(L.main(quick=True))


if __name__ == '__main__':
    unittest.main()
