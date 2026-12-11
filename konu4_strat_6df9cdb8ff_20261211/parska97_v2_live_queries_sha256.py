"""Live OEIS/arXiv/OpenAlex v2 evidence collector for STRAT-6DF9CDB8FF (parska97)."""
from __future__ import annotations
import datetime as dt, hashlib, json, urllib.request, xml.etree.ElementTree as ET
from pathlib import Path

UA = "AlpLab-STRAT-6DF9CDB8FF-Verifier/2.1 (mailto:alplab@example.org)"
OUT = Path("/home/alp/agent-hub/projects/konu4_strat_6df9cdb8ff_20261211")
QUERIES = [
    ("oeis_Bn_n3_12", "oeis", "https://oeis.org/search?q=62,265,1055,4210,16931,68105,273734,1100103&fmt=json"),
    ("oeis_Mn_n3_12", "oeis", "https://oeis.org/search?q=66,255,1043,4222,16957,68095,273684,1100099&fmt=json"),
    ("oeis_an_n1_12", "oeis", "https://oeis.org/search?q=1,-3,-2,5,6,-6,-13,5,25,2,-43,-22&fmt=json"),
    ("oeis_A275907_control", "oeis", "https://oeis.org/search?q=id:A275907&fmt=json"),
    ("arxiv_mobius_nanobelt_mm", "arxiv", "https://export.arxiv.org/api/query?search_query=all:mobius+AND+all:nanobelt+AND+all:matching&max_results=5"),
    ("arxiv_2506_08687", "arxiv", "https://export.arxiv.org/api/query?id_list=2506.08687"),
    ("openalex_mobius_cyclopolyacene_mm", "openalex", "https://api.openalex.org/works?search=mobius%20cyclopolyacene%20maximal%20matching&per-page=5"),
    ("openalex_plastic_number_matching", "openalex", "https://api.openalex.org/works?search=plastic%20number%20maximal%20matching%20mobius&per-page=5"),
]

def main() -> None:
    recs = []
    for name, src, url in QUERIES:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        ts = dt.datetime.now(dt.timezone.utc).isoformat()
        with urllib.request.urlopen(req, timeout=30) as r:
            raw = r.read()
            sha = hashlib.sha256(raw).hexdigest()
            rec = {"name": name, "source": src, "url": url, "http_status": r.status, "timestamp_utc": ts, "bytes": len(raw), "response_sha256": sha}
            if src == "oeis":
                obj = json.loads(raw.decode("utf-8"))
                rec["match_count"] = 0 if obj is None else (len(obj) if isinstance(obj, list) else len(obj.get("results") or []))
            elif src == "arxiv":
                root = ET.fromstring(raw)
                rec["entry_count"] = len(root.findall("atom:entry", {"atom": "http://www.w3.org/2005/Atom"}))
            elif src == "openalex":
                rec["meta_count"] = json.loads(raw.decode("utf-8")).get("meta", {}).get("count", 0)
            recs.append(rec)
            print(f"[OK] {name}: HTTP {r.status}, {len(raw)} B, sha256={sha[:16]}...")
    payload = {"paket_kodu": "STRAT-6DF9CDB8FF", "hesap": "parska97", "version": "v2_extended_queries", "generated_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(), "query_count": len(recs), "all_have_sha256": all(len(x["response_sha256"]) == 64 for x in recs), "queries": recs}
    raw = json.dumps(payload, indent=2, ensure_ascii=False).encode("utf-8")
    p = OUT / "parska97_v2_canli_sorgu_kanitlari.json"
    p.write_bytes(raw)
    print(f"Wrote {p} ({len(raw)} B), sha256={hashlib.sha256(raw).hexdigest()}")

if __name__ == "__main__":
    main()
