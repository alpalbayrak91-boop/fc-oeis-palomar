"""COI=0 Independent Referee Audit for BLG-OM-17804D44 (faruki985310).

Verifies:
  1. Exact rational geometry (fractions.Fraction) for SquarePacking 11-squares
     (Walter Trump 1979 witness, Pythagorean triple 7100520^2 + 5996569^2 = 9293881^2).
  2. Shearer (1983) ODE (d+1)f(d) + d(d-1)f'(d) = 1, monotonicity of f', and
     asymptotic threshold k >= ceil(exp(2 + 2/eps)) + 4 for Erdos #165.
  3. Static invariants on audited Lean files when present in the workspace.
"""
import math
import pathlib
import re
import unittest
from fractions import Fraction

M_Z = 9293881
D_Z = 1837844633097581889896396035930910000000
SD_Z = 7125478021468505184007078728571156266440
TARGET_SIDE = Fraction(3877084, 1000000)

SQUARES11 = [
    (9293881, 0, 0, 0),
    (9293881, 0, 5287633388370923294110682692640246266440, 0),
    (9293881, 0, 3735525694002201460572424474818534520107, 5287633388370923294110682692640246266440),
    (9293881, 0, 0, 5287633388370923294110682692640246266440),
    (9293881, 0, 1837844633097581889896396035930910000000, 5287633388370923294110682692640246266440),
    (9293881, 0, 0, 3449788755273341404214286656709336266440),
    (7100520, 5996569, 2229052670790810026736981417265468964800, 1374616327744717568615458000885592816000),
    (7100520, 5996569, 3492311604897883918653141707906778964800, 2727208783479259631155499251125382816000),
    (7100520, 5996569, 3449787158965575543842975735410633684800, 0),
    (7100520, 5996569, 4713046093072649435759136026051943684800, 1352592455734542062540041250239790000000),
    (7100520, 5996569, 5721365727131829024623592111833956266440, 3007057798911232202873348406481418468800),
]

SEP_AXES = [(1, 0), (0, 1), (7100520, 5996569), (-5996569, 7100520)]


def corners_exact(sq):
    cn, sn, txn, tyn = sq
    c = Fraction(cn, M_Z)
    s = Fraction(sn, M_Z)
    tx = Fraction(txn, D_Z)
    ty = Fraction(tyn, D_Z)
    return [(c * x - s * y + tx, s * x + c * y + ty) for x in (0, 1) for y in (0, 1)]


def shearer_f(d: float) -> float:
    if d == 0:
        return 1.0
    if abs(d - 1.0) < 1e-12:
        return 0.5
    return (d * math.log(d) - d + 1.0) / ((d - 1.0) ** 2)


def shearer_g(d: float) -> float:
    if abs(d - 1.0) < 1e-12:
        return -1.0 / 6.0
    return (-(d + 1.0) * math.log(d) + 2.0 * (d - 1.0)) / ((d - 1.0) ** 3)


class TestBlgOm17804d44Coi0Audit(unittest.TestCase):
    def test_sq11_exact_geometry(self):
        self.assertEqual(Fraction(SD_Z, D_Z), TARGET_SIDE)
        self.assertEqual(7100520 ** 2 + 5996569 ** 2, M_Z ** 2)
        for cn, sn, _, _ in SQUARES11:
            self.assertEqual(cn * cn + sn * sn, M_Z * M_Z)
        for sq in SQUARES11:
            for x, y in corners_exact(sq):
                self.assertGreaterEqual(x, Fraction(0))
                self.assertLessEqual(x, TARGET_SIDE)
                self.assertGreaterEqual(y, Fraction(0))
                self.assertLessEqual(y, TARGET_SIDE)
        for i in range(11):
            ci = corners_exact(SQUARES11[i])
            for j in range(i + 1, 11):
                cj = corners_exact(SQUARES11[j])
                ok = any(
                    max(min(ax * x + ay * y for x, y in cj) - max(ax * x + ay * y for x, y in ci),
                        min(ax * x + ay * y for x, y in ci) - max(ax * x + ay * y for x, y in cj)) >= 0
                    for ax, ay in SEP_AXES
                )
                self.assertTrue(ok, f"Pair ({i}, {j}) not separated")

    def test_erdos165_shearer_ode_and_threshold(self):
        prev_g = None
        for k in range(1, 500):
            d = k * 0.1
            f = shearer_f(d)
            g = shearer_g(d)
            self.assertAlmostEqual((d + 1.0) * f + d * (d - 1.0) * g, 1.0, places=9)
            self.assertLess(g, 0.0)
            if prev_g is not None:
                self.assertGreaterEqual(g, prev_g - 1e-12)
            prev_g = g
        for eps in (1.0, 0.5, 0.25, 0.1, 0.05):
            k0 = math.ceil(math.exp(2.0 + 2.0 / eps)) + 4
            n = math.floor((1.0 + eps) * (k0 ** 2) / math.log(k0))
            self.assertGreater(n * shearer_f(k0 - 1), k0 - 1)

    def test_lean_static_invariants_if_present(self):
        here = pathlib.Path(__file__).resolve()
        candidates = [here.parent.parent / "formal", here.parent.parent.parent.parent / "formal"]
        formal_dir = next((d for d in candidates if d.is_dir()), None)
        if formal_dir is None:
            self.skipTest("formal/ directory not present in isolated checkout")
        for name in ("SquarePacking_11Squares_UpstreamExact_20261211.lean", "Erdos165_ShearerUpper_20261210.lean", "FcSquarePackingFourBounds.lean"):
            p = formal_dir / name
            if not p.exists():
                continue
            s = p.read_text(encoding="utf-8")
            self.assertEqual(s.count(chr(36)), 0, f"ASCII 36 in {name}")
            no_block = re.sub(r"/-.*?-/", "", s, flags=re.S)
            no_comm = "\n".join(l.split("--")[0] for l in no_block.splitlines())
            for kw in ("sorry", "axiom", "native_decide", "ofReduceBool", "unsafe", "implemented_by", "admit"):
                self.assertEqual(len(re.findall(r"\b" + kw + r"\b", no_comm)), 0, f"{kw} in {name}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
