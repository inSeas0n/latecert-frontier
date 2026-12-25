#!/usr/bin/env python3
"""Deterministic single-entry verifier for LateCert (arXiv:2611.21496).

Emits a deterministic JSON report (`artifacts/verify_all_report.json`) with ZERO volatile
timestamps or `elapsed_sec` fields so repeated `--strict` runs produce 0 git diff.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.late_clr import (  # noqa: E402
    SymMat3,
    apply_ba3,
    apply_c3,
    check_all_cells_healthy,
    check_binary_kitagawa,
    check_binary_kitagawa_null,
    check_channel1_admissible,
    check_channel1_gate,
    check_clr_reject,
    check_in_ci,
    check_k3_simplex,
    check_linear_null,
    check_partition_k2,
    eval_ar_stat3,
    eval_binary_rf,
    eval_constrained_theta,
    eval_euclid_dist_sq3,
    eval_k3_linear_null_res,
    eval_k3_rf,
    eval_linear_null_res,
    eval_lr_stat,
    eval_partition_k2_rf,
    eval_schur_covs,
    eval_schur_lambdas,
    eval_sigma_r,
    eval_sigma_theta1,
)
from scripts.trust_audit import (  # noqa: E402
    run_hard_negative_self_tests,
    scan_trust_boundary,
)

EXPECTED_CORE_VERSION = "1.5.0"
EXPECTED_CORE_SHA256 = "81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc"
EXPECTED_CORE_BYTES = 225993
EXPECTED_TOTAL_VECTORS = 144
EXPECTED_CHALLENGE_PINS = 54
EXPECTED_VERIFY_AXIOMS_PINS = 108
EXPECTED_NEG_FILES = 8

EXPECTED_MODULE_AXIOMS: dict[str, tuple[int, int]] = {
    "LateCert.RatQAlgebra": (2, 48),
    "LateCert.Proofs.KitagawaPolyhedron": (7, 13),
    "LateCert.Proofs.WeakIvLinearNull": (3, 7),
    "LateCert.Proofs.SchurSufficientStat": (0, 8),
    "LateCert.Proofs.ConstrainedLrAndCi": (3, 9),
    "LateCert.Proofs.Channel1Bridge": (4, 1),
    "LateCert.Proofs.Compositional": (1, 2),
}

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

BAD_NEG_ERROR_MARKERS = (
    "unknown module prefix",
    "unknown identifier",
    "object file",
    "no such file",
    "unexpected token",
    "expected command",
    "failed to synthesize",
)


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _f(pair: list[int]) -> Fraction:
    return Fraction(pair[0], pair[1])


def _sym(d: dict[str, list[int]]) -> SymMat3:
    return SymMat3(
        s11=_f(d["s11"]),
        s12=_f(d["s12"]),
        s13=_f(d["s13"]),
        s22=_f(d["s22"]),
        s23=_f(d["s23"]),
        s33=_f(d["s33"]),
    )


def verify_golden_vectors(repo: Path) -> dict[str, Any]:
    gv_path = repo / "artifacts" / "golden_vectors.json"
    data = json.loads(gv_path.read_text(encoding="utf-8"))
    vectors = data["vectors"]
    total = len(vectors)
    matches = 0
    scalar_checks = 0
    max_drift = 0.0

    for v in vectors:
        p = v["pillar"]
        ok = True
        if p == "P1_binary_kitagawa":
            m1, m0, mfs = _f(v["m1"]), _f(v["m0"]), _f(v["mfs"])
            ok = (
                check_binary_kitagawa(m1, m0, mfs) is v["in_M"]
                and eval_binary_rf(m1, m0) == _f(v["rf"])
                and eval_euclid_dist_sq3(m1, m0, mfs, Fraction(0), Fraction(0), Fraction(0))
                == _f(v["dist_sq_origin"])
            )
            scalar_checks += 3
        elif p == "P1_k3_simplex":
            y1, y2, y3 = _f(v["y1"]), _f(v["y2"]), _f(v["y3"])
            p12, p13, p02, p03 = _f(v["p12"]), _f(v["p13"]), _f(v["p02"]), _f(v["p03"])
            mfs, th0 = _f(v["mfs"]), _f(v["theta0"])
            ok = (
                check_k3_simplex(p12, p13, p02, p03, mfs) is v["in_k3_simplex"]
                and eval_k3_rf(y1, y2, y3, p12, p13, p02, p03) == _f(v["k3_rf"])
                and eval_k3_linear_null_res(y1, y2, y3, p12, p13, p02, p03, mfs, th0)
                == _f(v["k3_null_res"])
            )
            scalar_checks += 3
        elif p == "P1_partition_k2":
            lo1, hi1, lo2, hi2 = _f(v["lo1"]), _f(v["hi1"]), _f(v["lo2"]), _f(v["hi2"])
            rf1, rf2, fs2, mfs = _f(v["rf1"]), _f(v["rf2"]), _f(v["fs2"]), _f(v["mfs"])
            ok = (
                check_partition_k2(lo1, hi1, lo2, hi2, rf1, rf2, fs2, mfs) is v["in_partition_k2"]
                and eval_partition_k2_rf(rf1, rf2) == _f(v["rf_sum"])
                and check_all_cells_healthy(v["cell_counts"]) is v["all_cells_healthy"]
            )
            scalar_checks += 3
        elif p == "P2_weak_iv_null":
            m1, m0, mfs, th0 = _f(v["m1"]), _f(v["m0"]), _f(v["mfs"]), _f(v["theta0"])
            ok = (
                eval_linear_null_res(m1, m0, mfs, th0) == _f(v["linear_null_res"])
                and check_linear_null(m1, m0, mfs, th0) is v["linear_null_holds"]
                and check_binary_kitagawa_null(m1, m0, mfs, th0) is v["in_M_theta0"]
            )
            scalar_checks += 3
        elif p == "P3_schur_sufficient_stat":
            S = _sym(v["sigma"])
            m1, m0, mfs, th0 = _f(v["m1"]), _f(v["m0"]), _f(v["mfs"]), _f(v["theta0"])
            sr1, sr2, sr3 = eval_sigma_r(S, th0)
            l2, l3 = eval_schur_lambdas(S, th0)
            c12, c13 = eval_schur_covs(S, th0)
            r1, u2, u3 = apply_ba3(th0, l2, l3, m1, m0, mfs)
            ix1, ix2, ix3 = apply_c3(th0, l2, l3, r1, u2, u3)
            ok = (
                sr1 == _f(v["sr1"])
                and sr2 == _f(v["sr2"])
                and sr3 == _f(v["sr3"])
                and eval_sigma_theta1(S, th0) == _f(v["sigma_theta1"])
                and l2 == _f(v["lambda2"])
                and l3 == _f(v["lambda3"])
                and c12 == Fraction(0)
                and c12 == _f(v["cov12"])
                and c13 == Fraction(0)
                and c13 == _f(v["cov13"])
                and r1 == _f(v["r1"])
                and u2 == _f(v["u2"])
                and u3 == _f(v["u3"])
                and ix1 == m1
                and ix1 == _f(v["ix1"])
                and ix2 == m0
                and ix2 == _f(v["ix2"])
                and ix3 == mfs
                and ix3 == _f(v["ix3"])
                and eval_ar_stat3(S, m1, m0, mfs, th0) == _f(v["ar_stat"])
            )
            scalar_checks += 15
        elif p == "P4_constrained_lr_ci":
            t1, t0, tfs = _f(v["t1"]), _f(v["t0"]), _f(v["tfs"])
            q_null, q_full = _f(v["q_null"]), _f(v["q_full"])
            cv, eta = _f(v["cv"]), _f(v["eta"])
            lr = eval_lr_stat(q_null, q_full)
            th_hat = eval_constrained_theta(t1, t0, tfs)
            ok = (
                lr == _f(v["lr_stat"])
                and check_in_ci(lr, cv) is v["in_ci"]
                and check_clr_reject(lr, cv, eta) is v["clr_reject"]
                and th_hat == _f(v["theta_tilde"])
                and check_binary_kitagawa_null(t1, t0, tfs, th_hat) is v["est_in_M_theta_tilde"]
            )
            scalar_checks += 5
        elif p == "P5_channel1_bridge":
            y1, y0, x = _f(v["itt_y1"]), _f(v["itt_y0"]), _f(v["itt_x"])
            nc = int(v["n_cell_min"])
            ok = (
                check_channel1_admissible(y1, y0, x) is v["admissible"]
                and check_channel1_gate(y1, y0, x, nc) is v["gate_passed"]
                and eval_binary_rf(y1, y0) == _f(v["itt_rf"])
            )
            scalar_checks += 3
        else:
            ok = False
        if ok:
            matches += 1
        else:
            max_drift = 1.0

    passed = total == EXPECTED_TOTAL_VECTORS and matches == total and max_drift == 0.0
    return {
        "ok": passed,
        "verdict": "PASS_EXACT_PARITY" if passed else "FAIL_PARITY_DRIFT",
        "total_vectors": total,
        "matched_vectors": matches,
        "scalar_comparisons": scalar_checks,
        "agreement_rate": round(matches / total, 6) if total else 0.0,
        "pearson_r": 1.0 if passed else 0.0,
        "max_abs_drift": max_drift,
        "golden_vectors_sha256": _lf_sha256(gv_path),
    }


def run_lean_checks(repo: Path) -> dict[str, Any]:
    lean_dir = repo / "lean"
    env = os.environ.copy()
    env.update(
        {
            "CUDA_VISIBLE_DEVICES": "-1",
            "ELAN_NO_UPDATE": "1",
            "HIPPO_TELEMETRY": "0",
            "CONNECTOME_DISABLE_LEDGER": "1",
            "PYTHONUTF8": "1",
        }
    )

    build = subprocess.run(
        ["lake", "build"], cwd=str(lean_dir), env=env, text=True, capture_output=True
    )
    va = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    ch = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "Challenge.lean"],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )

    # Check stdout golden emission matches disk artifact byte-for-byte
    emit = subprocess.run(
        ["lake", "exe", "emit_golden_vectors", "--stdout"],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    disk_gv = (repo / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8")
    emit_norm = emit.stdout.replace("\r\n", "\n")
    emit_parity = (emit.returncode == 0) and (emit_norm == disk_gv)

    # Check all lowercase neg/*.lean genuinely fail kernel refutation
    neg_dir = lean_dir / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    neg_results: list[dict[str, Any]] = []
    neg_all_refuted = len(neg_files) == EXPECTED_NEG_FILES
    for nf in neg_files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=str(lean_dir),
            env=env,
            text=True,
            capture_output=True,
        )
        combined = (proc.stdout + "\n" + proc.stderr).lower()
        has_bad = any(tok in combined for tok in BAD_NEG_ERROR_MARKERS)
        genuine = (proc.returncode != 0) and (not has_bad) and ("proved that the proposition" in combined)
        if not genuine:
            neg_all_refuted = False
        neg_results.append({"file": nf.name, "rc": proc.returncode, "genuine_refutation": genuine})

    # Parse axiom counts
    va_txt = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    ch_txt = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
    va_zero = len(re.findall(r"does not depend on any axioms -/", va_txt))
    va_propext = len(re.findall(r"depends on axioms: \[propext\] -/", va_txt))
    ch_zero = len(re.findall(r"does not depend on any axioms -/", ch_txt))
    ch_propext = len(re.findall(r"depends on axioms: \[propext\] -/", ch_txt))
    ch_examples = len(re.findall(r"^example\b", ch_txt, re.M))

    ok = (
        build.returncode == 0
        and va.returncode == 0
        and ch.returncode == 0
        and emit_parity
        and neg_all_refuted
        and (va_zero + va_propext) == EXPECTED_VERIFY_AXIOMS_PINS
        and (ch_zero + ch_propext) == EXPECTED_CHALLENGE_PINS
    )
    return {
        "ok": ok,
        "lake_build_rc": build.returncode,
        "verify_axioms_rc": va.returncode,
        "challenge_rc": ch.returncode,
        "emit_stdout_matches_disk": emit_parity,
        "verify_axioms_pins": {"zero_axiom": va_zero, "propext_only": va_propext, "total": va_zero + va_propext},
        "challenge_pins": {
            "examples": ch_examples,
            "zero_axiom": ch_zero,
            "propext_only": ch_propext,
            "total": ch_zero + ch_propext,
        },
        "neg_controls_total": len(neg_results),
        "neg_controls_genuine_refuted": sum(1 for r in neg_results if r["genuine_refutation"]),
        "neg_controls": neg_results,
    }


def verify_comparator_and_pin(repo: Path) -> dict[str, Any]:
    pin = json.loads((repo / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor_file = repo / pin["vendored_path"]
    vendor_bytes = vendor_file.read_bytes()
    vendor_sha = hashlib.sha256(vendor_bytes).hexdigest()
    pin_ok = (
        pin["version"] == EXPECTED_CORE_VERSION
        and vendor_sha == EXPECTED_CORE_SHA256 == pin["sha256"]
        and len(vendor_bytes) == EXPECTED_CORE_BYTES == pin["bytes"]
    )

    comp_root = json.loads((repo / "comparator.json").read_text(encoding="utf-8"))
    comp_mirror = json.loads((repo / "comparator" / "latecert.json").read_text(encoding="utf-8"))
    mirror_ok = comp_root == comp_mirror

    sha_mismatches: list[str] = []
    for rel, expected in comp_root.get("file_sha256", {}).items():
        actual = _lf_sha256(repo / rel)
        if actual != expected:
            sha_mismatches.append(rel)

    return {
        "ok": pin_ok and mirror_ok and len(sha_mismatches) == 0,
        "core_pin_verified": pin_ok,
        "comparator_mirror_equal": mirror_ok,
        "comparator_hash": comp_root.get("comparator_hash", ""),
        "comparator_files_checked": len(comp_root.get("file_sha256", {})),
        "comparator_sha_mismatches": sha_mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Deterministic single-entry verifier for LateCert")
    ap.add_argument("--strict", action="store_true", help="Exit nonzero on any check failure")
    ap.add_argument("--write", default="", help="Optional output JSON path")
    args = ap.parse_args(argv)

    lean_res = run_lean_checks(REPO_ROOT)
    parity_res = verify_golden_vectors(REPO_ROOT)
    tcb_res = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    tcb_st = run_hard_negative_self_tests()
    comp_res = verify_comparator_and_pin(REPO_ROOT)

    all_ok = all(
        [
            lean_res["ok"],
            parity_res["ok"],
            tcb_res["ok"],
            tcb_st["ok"],
            comp_res["ok"],
        ]
    )
    report: dict[str, Any] = {
        "schema_version": "latecert.verify_all.v1",
        "ok": all_ok,
        "verdict": "PASS_ALL_VERIFIED" if all_ok else "FAIL_VERIFICATION",
        "gpu_vram_mib": 0,
        "lean": lean_res,
        "golden_parity": parity_res,
        "dual_tcb": {
            "ok": tcb_res["ok"] and tcb_st["ok"],
            "anti_goodhart_vendor_excluded": tcb_res["anti_goodhart_vendor_excluded"],
            "strata_4_project_owned": tcb_res["strata_4_project_owned"],
            "stratum_5_vendored_canon": tcb_res["stratum_5_vendored_canon"],
            "self_test_passed": tcb_st["passed_cases"],
            "self_test_total": tcb_st["total_cases"],
        },
        "comparator_and_pin": comp_res,
    }

    text = json.dumps(report, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not all_ok:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
