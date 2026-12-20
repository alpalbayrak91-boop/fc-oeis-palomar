# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Neon COI=0 verification tests for dual-approved OEIS-51744-087055-1 and OEIS-95053-A7FE90-5."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
HAKEM = ROOT / "oeis_hakem"

EXPECTED_MIN_ALPHA_34 = [
    0, 0, 1, 1, 2, 2, 3, 3, 4, 5, 5, 5, 6, 6, 7, 8, 8,
    9, 9, 10, 10, 10, 11, 11, 12, 13, 13, 13, 13, 14, 15, 15, 16, 16,
]
EXPECTED_FMOD_14 = [0, 0, 4, 6, 5, 6, 6, 6, 6, 7, 7, 8, 7, 7]


def _parse_bfile(path: pathlib.Path) -> list[int]:
    out: list[int] = []
    for ln in path.read_text(encoding="utf-8").splitlines():
        s = ln.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        out.append(int(parts[1]))
    return out


class TestNeonCoi0Oeis51744And95053(unittest.TestCase):
    def test_bfiles_exact_terms_and_hygiene(self) -> None:
        b1 = HAKEM / "b_OEIS_51744_087055_1_n1_34_carbon_faruki985310.txt"
        b2 = HAKEM / "b_OEIS_95053_A7FE90_5_n1_14_carbon_faruki985310.txt"
        self.assertEqual(_parse_bfile(b1), EXPECTED_MIN_ALPHA_34)
        self.assertEqual(_parse_bfile(b2), EXPECTED_FMOD_14)
        for p in (
            b1,
            b2,
            HAKEM / "ModularRadoBurnsideAndFoxKleitman139Carbon.lean",
            HAKEM / "carbon_coi0_verify_oeis_95053_minalpha139_faruki985310.py",
            HAKEM / "oeis_51744_95053_ikili_onayli_yayin_paketi_alchengtang7.md",
        ):
            self.assertEqual(p.read_bytes().count(36), 0, f"ASCII-36 in {p.name}")

    def test_carbon_verifier_passes_under_python_O(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-O", str(HAKEM / "carbon_coi0_verify_oeis_95053_minalpha139_faruki985310.py")],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=15,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)


if __name__ == "__main__":
    unittest.main(verbosity=2)
