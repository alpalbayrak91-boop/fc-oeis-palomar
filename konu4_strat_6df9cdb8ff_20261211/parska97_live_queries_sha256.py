"""
Live OEIS, arXiv, and OpenAlex evidence collector for STRAT-6DF9CDB8FF.
Records URL, HTTP status, UTC timestamp, response size, and SHA-256 for every query.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

USER_AGENT = "AlpLab-STRAT-6DF9CDB8FF-Verifier/2.0 (mailto:alplab@example.org)"

QUERIES = [
    ("oeis_cylindrical_Bn", "oeis", "https://oeis.org/search?q=62,265,1055,4210,16931&fmt=json"),
    ("oeis_mobius_Mn", "oeis", "https://oeis.org/search?q=66,255,1043,4222,16957&fmt=json"),
    ("oeis_antisym_an", "oeis", "https://oeis.org/search?q=1,-3,-2,5,6,-6,-13,5,25&fmt=json"),
    ("oeis_A275907_control", "oeis", "https://oeis.org/search?q=id:A275907&fmt=json"),
    (
        "arxiv_nanobelt_mm",
        "arxiv",
        "https://export.arxiv.org/api/query?search_query=all:nanobelt+AND+all:%22maximal+matching%22&max_results=5",
    ),
    (
        "arxiv_cyclopolyacene_mm",
        "arxiv",
        "https://export.arxiv.org/api/query?search_query=all:cyclopolyacene+AND+all:%22maximal+matching%22&max_results=5",
    ),
    ("arxiv_2506_08687", "arxiv", "https://export.arxiv.org/api/query?id_list=2506.08687"),
    ("arxiv_1511_00590", "arxiv", "https://export.arxiv.org/api/query?id_list=1511.00590"),
    (
        "openalex_carbon_nanobelt_mm",
        "openalex",
        "https://api.openalex.org/works?search=carbon%20nanobelt%20maximal%20matching&per-page=5",
    ),
    (
        "openalex_mobius_hexagonal_ring_mm",
        "openalex",
        "https://api.openalex.org/works?search=mobius%20hexagonal%20ring%20maximal%20matching&per-page=5",
    ),
]


def fetch_url(url: str) -> tuple[int, bytes, str]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    ts = dt.datetime.now(dt.timezone.utc).isoformat()
    with urllib.request.urlopen(req, timeout=30) as resp:
        raw = resp.read()
        return resp.status, raw, ts


def summarize_payload(source: str, raw: bytes) -> dict:
    if source == "oeis":
        obj = json.loads(raw.decode("utf-8"))
        if obj is None:
            return {"count": 0, "ids": []}
        if isinstance(obj, list):
            return {"count": len(obj), "ids": [f"A{x.get('number', 0):06d}" for x in obj[:5]]}
        if isinstance(obj, dict):
            results = obj.get("results") or []
            return {
                "count": obj.get("count", len(results)),
                "ids": [f"A{x.get('number', 0):06d}" for x in results[:5]],
            }
        return {"count": 0, "ids": []}
    if source == "arxiv":
        root = ET.fromstring(raw)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        entries = root.findall("atom:entry", ns)
        items = []
        for e in entries:
            eid = (e.findtext("atom:id", default="", namespaces=ns) or "").strip()
            title = " ".join((e.findtext("atom:title", default="", namespaces=ns) or "").split())
            pub = (e.findtext("atom:published", default="", namespaces=ns) or "").strip()
            items.append({"id": eid, "title": title, "published": pub})
        return {"entry_count": len(items), "entries": items}
    if source == "openalex":
        obj = json.loads(raw.decode("utf-8"))
        meta = obj.get("meta", {})
        works = obj.get("results", [])
        top = []
        for w in works[:5]:
            top.append(
                {
                    "id": w.get("id"),
                    "doi": w.get("doi"),
                    "title": w.get("title"),
                    "publication_date": w.get("publication_date"),
                }
            )
        return {"count": meta.get("count", len(works)), "top_works": top}
    return {}


def main() -> None:
    out_dir = Path("/home/alp/agent-hub/projects/konu4_strat_6df9cdb8ff_20261211")
    records = []
    for name, source, url in QUERIES:
        status, raw, ts = fetch_url(url)
        sha = hashlib.sha256(raw).hexdigest()
        summary = summarize_payload(source, raw)
        records.append(
            {
                "name": name,
                "source": source,
                "url": url,
                "http_status": status,
                "timestamp_utc": ts,
                "bytes": len(raw),
                "response_sha256": sha,
                "summary": summary,
            }
        )
        print(f"[OK] {name}: HTTP {status}, {len(raw)} B, sha256={sha[:16]}...")

    payload = {
        "paket_kodu": "STRAT-6DF9CDB8FF",
        "hesap": "parska97",
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "query_count": len(records),
        "all_have_sha256": all(bool(r.get("response_sha256")) for r in records),
        "queries": records,
    }
    out_path = out_dir / "parska97_canli_sorgu_kanitlari.json"
    out_bytes = json.dumps(payload, indent=2, ensure_ascii=False).encode("utf-8")
    out_path.write_bytes(out_bytes)
    print(f"Wrote {out_path} ({len(out_bytes)} B), sha256={hashlib.sha256(out_bytes).hexdigest()}")


if __name__ == "__main__":
    main()
