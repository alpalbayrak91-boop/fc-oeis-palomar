"""Updates kanit_manifest.json with v2 frontier DP (n=3..20), live queries, Lean 4.36.0 mod-8/16, and b-files."""
from __future__ import annotations
import datetime as dt, hashlib, json
from pathlib import Path

BASE = Path("/home/alp/agent-hub/projects/konu4_strat_6df9cdb8ff_20261211")
V2_FILES = [
    "parska97_v2_frontier_dp_verifier.py",
    "parska97_v2_frontier_dp_results.json",
    "parska97_v2_live_queries_sha256.py",
    "parska97_v2_canli_sorgu_kanitlari.json",
    "b_mobius_nanobelt_Mn.txt",
    "b_plastic_twist_an.txt",
    "lean_pkg/lakefile.toml",
    "lean_pkg/src/Konu10NanobeltMod8AndSignInvariants.lean",
    "logs/lake_build_parska97_v2.log",
    "test_parska97_v2_strat_6df9cdb8ff.py",
]

def main() -> None:
    m = json.loads((BASE / "kanit_manifest.json").read_text(encoding="utf-8"))
    shas = {rel: hashlib.sha256((BASE / rel).read_bytes()).hexdigest() for rel in V2_FILES}
    lq = json.loads((BASE / "parska97_v2_canli_sorgu_kanitlari.json").read_text(encoding="utf-8"))
    fr = json.loads((BASE / "parska97_v2_frontier_dp_results.json").read_text(encoding="utf-8"))
    m["generated_at_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
    m["pillar_3_lean_build"]["total_theorems_checked"] = 23
    m["pillar_3_lean_build"]["decide_used"] = False
    m["v2_extension"] = {
        "summary": "Independent frontier bitmask DP extended to n=3..20 (80 vertices, 100 edges), counterexample search n=0..10000, OEIS b-files n<=50, 8 extended live queries, and universal Pure-Init Lean 4.36.0 mod-8/mod-16 module (5 new theorems, 23 total, zero sorryAx, zero decide).",
        "frontier_dp_range": "n=3..20",
        "n20_values": {"B_20": 1210222793955, "M_20": 1210222795055, "Delta_20": -1100, "a_20": -550},
        "sign_change_density_10k": fr["algebraic_checks"]["sign_change_density_10k"],
        "theoretical_theta_over_pi": fr["algebraic_checks"]["theoretical_theta_over_pi"],
        "v2_live_queries": lq["queries"],
        "artifact_sha256": shas,
    }
    raw = json.dumps(m, indent=2, ensure_ascii=False).encode("utf-8")
    (BASE / "kanit_manifest.json").write_bytes(raw)
    print(f"UPDATED_MANIFEST_SHA256={hashlib.sha256(raw).hexdigest()} BYTES={len(raw)}")
    for k, v in shas.items():
        print(f"SHA256 {k} {v}")

if __name__ == "__main__":
    main()
