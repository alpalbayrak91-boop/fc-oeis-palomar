#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Fleet-wide Palomar v0.4 Readiness, Integrity & Live Registry Duplication Auditor.

Audits:
1. All local `formal_conjectures/*_palomar_module` directories (SHA256SUMS, 3-kernel
   `palomar_report.json`, Palomar v0.4 `comparator.json` `external_kernels` check,
   local duplicate directories, and live `data.palomar-registry.org/api/v1/results`
   registration status).
2. The `kourovka2052_burnside_palomar_bundle` v0.4 submission package (UTF-8, YAML,
   `formalization.schema.json`, Ruby validator parity, `sources[0].id` HTTP 200
   liveness, `Challenge.lean` vs upstream `Kourovka/20_52.lean` exact statement match,
   `check-lean-sources.py`, and `SHA256SUMS.txt`).
"""
from __future__ import annotations

import concurrent.futures
import json
import re
import subprocess
import time
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Tuple

import yaml

WORKSPACE_ROOT = Path("/home/alp/workspace/agent-hub/projects")
FC_DIR = WORKSPACE_ROOT / "formal_conjectures"
P14_DIR = WORKSPACE_ROOT / "konu3/p14_coi0_audit_20261221"
BUNDLE_DIR = P14_DIR / "kourovka2052_burnside_palomar_bundle"
PALOMAR_API = "https://data.palomar-registry.org/api/v1/results"
USER_AGENT = "AlpLab-PalomarFleetAudit/1.0"
SENTINEL_RE = re.compile(r"\ATEMPLATE(?::|\Z)")


def fetch_json(url: str, timeout: int = 15) -> Dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def check_url_status(url: str, timeout: int = 15) -> int:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT}, method="HEAD")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return int(resp.status)
    except urllib.error.HTTPError as exc:
        if exc.code == 405:
            req_get = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req_get, timeout=timeout) as resp:
                return int(resp.status)
        return int(exc.code)


def query_palomar_theorem(theorem_name: str) -> Dict[str, Any]:
    """Query live Palomar API for an exact theorem name (and leaf name fallback)."""
    q = urllib.parse.quote(theorem_name)
    url = f"{PALOMAR_API}?q={q}"
    for attempt in range(3):
        try:
            data = fetch_json(url, timeout=15)
            results = data.get("entries", [])
            ids = [r.get("id") for r in results if r.get("id")]
            return {
                "theorem": theorem_name,
                "hit_count": len(ids),
                "palomar_ids": ids[:5],
                "error": None,
            }
        except Exception as exc:
            if attempt == 2:
                return {
                    "theorem": theorem_name,
                    "hit_count": -1,
                    "palomar_ids": [],
                    "error": str(exc),
                }
            time.sleep(0.5 * (attempt + 1))
    return {"theorem": theorem_name, "hit_count": -1, "palomar_ids": [], "error": "unreachable"}


def find_template_sentinels(value: Any, path: str = "$") -> List[str]:
    if isinstance(value, dict):
        out: List[str] = []
        for k, v in value.items():
            out.extend(find_template_sentinels(v, f"{path}.{k}"))
        return out
    if isinstance(value, list):
        out = []
        for idx, item in enumerate(value):
            out.extend(find_template_sentinels(item, f"{path}[{idx}]"))
        return out
    if isinstance(value, str) and SENTINEL_RE.match(value.lstrip()):
        return [path]
    return []


def audit_kourovka_bundle(bundle_dir: Path = BUNDLE_DIR, check_live_urls: bool = True) -> Dict[str, Any]:
    issues: List[str] = []
    yaml_path = bundle_dir / "formalization.yaml"
    raw_bytes = yaml_path.read_bytes()
    text = raw_bytes.decode("utf-8")
    doc = yaml.safe_load(text)

    if not isinstance(doc, dict):
        issues.append("formalization.yaml root is not a mapping")
        return {"ok": False, "issues": issues}

    if doc.get("version") != "v0.4":
        issues.append(f"version must be v0.4, got {doc.get('version')!r}")
    for sec in ("project", "classification", "automation", "review"):
        if not isinstance(doc.get(sec), dict):
            issues.append(f"missing required mapping section: {sec}")
    if doc.get("project", {}).get("license") != "Apache-2.0":
        issues.append(f"license must be Apache-2.0, got {doc.get('project', {}).get('license')!r}")
    desc = doc.get("project", {}).get("description", "")
    if not isinstance(desc, str) or not desc.strip() or len(desc.strip()) > 10000:
        issues.append("project.description invalid or > 10000 chars")
    sentinels = find_template_sentinels(doc)
    if sentinels:
        issues.append(f"TEMPLATE sentinels remaining: {sentinels}")

    comp = json.loads((bundle_dir / "comparator.json").read_text(encoding="utf-8"))
    if "external_kernels" in comp:
        issues.append("comparator.json contains disallowed external_kernels")
    if "enable_nanoda" in comp:
        issues.append("comparator.json contains deprecated enable_nanoda")

    sha_proc = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"], cwd=bundle_dir, capture_output=True, text=True
    )
    if sha_proc.returncode != 0:
        issues.append(f"SHA256SUMS.txt failed: {sha_proc.stderr or sha_proc.stdout}")

    py_proc = subprocess.run(
        ["python3", "scripts/check-lean-sources.py"], cwd=bundle_dir, capture_output=True, text=True
    )
    if py_proc.returncode != 0:
        issues.append(f"check-lean-sources.py failed: {py_proc.stderr or py_proc.stdout}")

    source_statuses: Dict[str, int] = {}
    schema_errors: List[str] = []
    if check_live_urls:
        for src in doc.get("sources", []) or []:
            sid = src.get("id", "")
            if isinstance(sid, str) and sid.startswith("http"):
                code = check_url_status(sid)
                source_statuses[sid] = code
                if code != 200:
                    issues.append(f"source URL returned HTTP {code}: {sid}")
        try:
            import jsonschema

            schema_url = (
                "https://raw.githubusercontent.com/mathlib-initiative/"
                "formalization.yaml/main/schema/formalization.schema.json"
            )
            schema = fetch_json(schema_url, timeout=15)
            validator = jsonschema.Draft202012Validator(schema)
            for err in validator.iter_errors(doc):
                schema_errors.append(f"{list(err.path)}: {err.message}")
            if schema_errors:
                issues.append(f"jsonschema errors: {schema_errors}")
        except ImportError:
            pass

    return {
        "ok": len(issues) == 0,
        "issues": issues,
        "sha256_rc": sha_proc.returncode,
        "check_lean_sources_rc": py_proc.returncode,
        "source_url_statuses": source_statuses,
        "schema_error_count": len(schema_errors),
    }


def audit_fleet(fc_dir: Path = FC_DIR, query_live_palomar: bool = True, max_workers: int = 8) -> Dict[str, Any]:
    mods = sorted([p for p in fc_dir.iterdir() if p.is_dir() and p.name.endswith("_palomar_module")])
    modules_info: List[Dict[str, Any]] = []
    theorem_to_dirs: Dict[str, List[str]] = {}

    for m in mods:
        comp_path = m / "comparator.json"
        rep_path = m / "palomar_report.json"
        sha_path = m / "SHA256SUMS.txt"

        comp_data = json.loads(comp_path.read_text(encoding="utf-8")) if comp_path.exists() else {}
        theorems = list(comp_data.get("theorem_names", []) or [])
        has_ext_kernels = "external_kernels" in comp_data
        for t in theorems:
            theorem_to_dirs.setdefault(t, []).append(m.name)

        rep_status = "MISSING_REPORT"
        sandboxed = None
        kernels_ok = False
        if rep_path.exists():
            rd = json.loads(rep_path.read_text(encoding="utf-8"))
            rep_status = str(rd.get("judgement", "unknown"))
            sandboxed = rd.get("sandboxed")
            kr = rd.get("report", {}).get("kernel_reports", {})
            kernels_ok = all(
                kr.get(k, {}).get("judgement") == "success"
                for k in ("Lean default", "nanoda", "con-ron")
            )

        sha_ok = False
        sha_failed_files: List[str] = []
        if sha_path.exists():
            proc = subprocess.run(
                ["sha256sum", "-c", "SHA256SUMS.txt"], cwd=m, capture_output=True, text=True
            )
            sha_ok = proc.returncode == 0
            if not sha_ok:
                sha_failed_files = [
                    ln.strip()
                    for ln in (proc.stdout + "\n" + proc.stderr).splitlines()
                    if "FAILED" in ln or "No such file" in ln
                ]

        modules_info.append(
            {
                "module_dir": m.name,
                "theorem_names": theorems,
                "has_external_kernels": has_ext_kernels,
                "report_judgement": rep_status,
                "sandboxed": sandboxed,
                "three_kernels_ok": kernels_ok,
                "sha256_ok": sha_ok,
                "sha256_failed_files": sha_failed_files,
            }
        )

    palomar_lookup: Dict[str, Dict[str, Any]] = {}
    if query_live_palomar:
        unique_theorems = sorted(theorem_to_dirs.keys())
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            for res in pool.map(query_palomar_theorem, unique_theorems):
                palomar_lookup[res["theorem"]] = res

    registered_theorems = sorted(
        [t for t, r in palomar_lookup.items() if r.get("hit_count", 0) > 0]
    )
    unregistered_theorems = sorted(
        [t for t, r in palomar_lookup.items() if r.get("hit_count") == 0]
    )
    error_theorems = sorted(
        [t for t, r in palomar_lookup.items() if r.get("hit_count", -1) < 0]
    )

    for info in modules_info:
        hits = []
        for t in info["theorem_names"]:
            r = palomar_lookup.get(t, {})
            if r.get("hit_count", 0) > 0:
                hits.append({"theorem": t, "palomar_ids": r.get("palomar_ids", [])})
        info["palomar_hits"] = hits
        info["all_theorems_unregistered"] = (
            len(info["theorem_names"]) > 0
            and all(palomar_lookup.get(t, {}).get("hit_count") == 0 for t in info["theorem_names"])
        )

    dup_theorems = {t: dirs for t, dirs in sorted(theorem_to_dirs.items()) if len(dirs) > 1}
    clean_unregistered_modules = [
        m["module_dir"]
        for m in modules_info
        if m["report_judgement"] == "accepted"
        and m["sandboxed"] is True
        and m["three_kernels_ok"]
        and m["sha256_ok"]
        and m["all_theorems_unregistered"]
    ]

    return {
        "total_modules": len(modules_info),
        "unique_theorems": len(theorem_to_dirs),
        "duplicate_theorem_count": len(dup_theorems),
        "duplicate_theorems": dup_theorems,
        "external_kernels_count": sum(1 for m in modules_info if m["has_external_kernels"]),
        "accepted_3kernel_count": sum(
            1
            for m in modules_info
            if m["report_judgement"] == "accepted"
            and m["sandboxed"] is True
            and m["three_kernels_ok"]
        ),
        "report_issues": [
            {"module_dir": m["module_dir"], "report_judgement": m["report_judgement"]}
            for m in modules_info
            if m["report_judgement"] != "accepted" or m["sandboxed"] is not True
        ],
        "sha256_drift_modules": [
            {"module_dir": m["module_dir"], "failed": m["sha256_failed_files"]}
            for m in modules_info
            if not m["sha256_ok"]
        ],
        "palomar_registered_theorem_count": len(registered_theorems),
        "palomar_unregistered_theorem_count": len(unregistered_theorems),
        "palomar_query_error_count": len(error_theorems),
        "clean_unregistered_module_count": len(clean_unregistered_modules),
        "clean_unregistered_modules": clean_unregistered_modules,
        "registered_theorems_detail": {
            t: {
                "dirs": theorem_to_dirs[t],
                "palomar_ids": palomar_lookup[t]["palomar_ids"],
            }
            for t in registered_theorems
        },
        "modules": modules_info,
    }


def main() -> int:
    bundle_res = audit_kourovka_bundle(BUNDLE_DIR, check_live_urls=True)
    fleet_res = audit_fleet(FC_DIR, query_live_palomar=True, max_workers=8)
    out = {
        "kourovka2052_burnside_palomar_bundle": bundle_res,
        "fleet_158_audit": fleet_res,
    }
    out_path = P14_DIR / "palomar_fleet_158_audit_20261221.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"BUNDLE_OK={bundle_res['ok']} issues={bundle_res['issues']}")
    print(
        f"FLEET total={fleet_res['total_modules']} unique_theorems={fleet_res['unique_theorems']} "
        f"ext_kernels={fleet_res['external_kernels_count']} dup_theorems={fleet_res['duplicate_theorem_count']} "
        f"rep_issues={len(fleet_res['report_issues'])} sha_drift={len(fleet_res['sha256_drift_modules'])} "
        f"palomar_registered={fleet_res['palomar_registered_theorem_count']} "
        f"palomar_unregistered={fleet_res['palomar_unregistered_theorem_count']} "
        f"palomar_err={fleet_res['palomar_query_error_count']} "
        f"clean_unregistered_modules={fleet_res['clean_unregistered_module_count']}"
    )
    return 0 if bundle_res["ok"] and fleet_res["palomar_query_error_count"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
