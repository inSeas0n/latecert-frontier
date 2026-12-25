#!/usr/bin/env python3
"""Comprehensive verification suite for LateCert (arXiv:2611.21496).

Verifies:
  1. 144/144 Lean-emitted golden vectors bit-exact against `python/late_clr.py` (`fractions.Fraction`)
  2. Verbatim `ConstellationCore v1.5.0` vendor pin (`artifacts/constellation_core_pin.json`)
  3. Anti-Goodhart Dual-TCB boundary (`<= 5.0%` ex-vendor) & 6/6 `trust_audit.py` self-tests
  4. Exact `#guard_msgs` axiom pins (0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`) & per-module splits
  5. Exact Schur matrix inverses (`C*B*A = I_3`, `B*A*C = I_3`), zero-MC 4-QP CLR test, & CI containment
  6. Lowercase `lean/neg/neg_*.lean` NTFS case-sensitive naming & zero workstation-path leaks
"""

from __future__ import annotations

import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

from python.late_clr import (
    SymMat3,
    apply_ba3,
    apply_c3,
    build_schur_matrices_exact,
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
    clr_confidence_set_binary,
    clr_test_binary,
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
    norm_cdf,
    norm_ppf,
    solve_binary_qp_exact,
    solve_binary_qp_float,
)
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

REPO_ROOT = Path(__file__).resolve().parent.parent

EXPECTED_MODULE_AXIOMS: dict[str, tuple[int, int]] = {
    "LateCert.RatQAlgebra": (2, 48),
    "LateCert.Proofs.KitagawaPolyhedron": (7, 13),
    "LateCert.Proofs.WeakIvLinearNull": (3, 7),
    "LateCert.Proofs.SchurSufficientStat": (0, 8),
    "LateCert.Proofs.ConstrainedLrAndCi": (3, 9),
    "LateCert.Proofs.Channel1Bridge": (4, 1),
    "LateCert.Proofs.Compositional": (1, 2),
}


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


def test_144_golden_vectors_bit_exact_parity() -> None:
    """Every Lean-emitted golden vector must match `python/late_clr.py` with 0.0 exact Fraction drift."""
    gv_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    data = json.loads(gv_path.read_text(encoding="utf-8"))
    vectors = data["vectors"]
    assert data["total_vectors"] == len(vectors)
    assert len(vectors) >= 128
    assert len(vectors) == 144

    checked = 0
    scalar_checks = 0
    for v in vectors:
        pillar = v["pillar"]
        if pillar == "P1_binary_kitagawa":
            m1, m0, mfs = _f(v["m1"]), _f(v["m0"]), _f(v["mfs"])
            assert check_binary_kitagawa(m1, m0, mfs) is v["in_M"]
            assert eval_binary_rf(m1, m0) == _f(v["rf"])
            assert eval_euclid_dist_sq3(
                m1, m0, mfs, Fraction(0), Fraction(0), Fraction(0)
            ) == _f(v["dist_sq_origin"])
            scalar_checks += 3
        elif pillar == "P1_k3_simplex":
            y1, y2, y3 = _f(v["y1"]), _f(v["y2"]), _f(v["y3"])
            p12, p13, p02, p03 = _f(v["p12"]), _f(v["p13"]), _f(v["p02"]), _f(v["p03"])
            mfs, th0 = _f(v["mfs"]), _f(v["theta0"])
            assert check_k3_simplex(p12, p13, p02, p03, mfs) is v["in_k3_simplex"]
            assert eval_k3_rf(y1, y2, y3, p12, p13, p02, p03) == _f(v["k3_rf"])
            assert eval_k3_linear_null_res(y1, y2, y3, p12, p13, p02, p03, mfs, th0) == _f(
                v["k3_null_res"]
            )
            scalar_checks += 3
        elif pillar == "P1_partition_k2":
            lo1, hi1, lo2, hi2 = _f(v["lo1"]), _f(v["hi1"]), _f(v["lo2"]), _f(v["hi2"])
            rf1, rf2, fs2, mfs = _f(v["rf1"]), _f(v["rf2"]), _f(v["fs2"]), _f(v["mfs"])
            assert check_partition_k2(lo1, hi1, lo2, hi2, rf1, rf2, fs2, mfs) is v["in_partition_k2"]
            assert eval_partition_k2_rf(rf1, rf2) == _f(v["rf_sum"])
            assert check_all_cells_healthy(v["cell_counts"]) is v["all_cells_healthy"]
            scalar_checks += 3
        elif pillar == "P2_weak_iv_null":
            m1, m0, mfs, th0 = _f(v["m1"]), _f(v["m0"]), _f(v["mfs"]), _f(v["theta0"])
            assert eval_linear_null_res(m1, m0, mfs, th0) == _f(v["linear_null_res"])
            assert check_linear_null(m1, m0, mfs, th0) is v["linear_null_holds"]
            assert check_binary_kitagawa_null(m1, m0, mfs, th0) is v["in_M_theta0"]
            scalar_checks += 3
        elif pillar == "P3_schur_sufficient_stat":
            S = _sym(v["sigma"])
            m1, m0, mfs, th0 = _f(v["m1"]), _f(v["m0"]), _f(v["mfs"]), _f(v["theta0"])
            sr1, sr2, sr3 = eval_sigma_r(S, th0)
            assert sr1 == _f(v["sr1"])
            assert sr2 == _f(v["sr2"])
            assert sr3 == _f(v["sr3"])
            assert eval_sigma_theta1(S, th0) == _f(v["sigma_theta1"])
            l2, l3 = eval_schur_lambdas(S, th0)
            assert l2 == _f(v["lambda2"])
            assert l3 == _f(v["lambda3"])
            c12, c13 = eval_schur_covs(S, th0)
            assert c12 == Fraction(0) and c12 == _f(v["cov12"])
            assert c13 == Fraction(0) and c13 == _f(v["cov13"])
            r1, u2, u3 = apply_ba3(th0, l2, l3, m1, m0, mfs)
            assert r1 == _f(v["r1"]) and u2 == _f(v["u2"]) and u3 == _f(v["u3"])
            ix1, ix2, ix3 = apply_c3(th0, l2, l3, r1, u2, u3)
            assert ix1 == m1 and ix1 == _f(v["ix1"])
            assert ix2 == m0 and ix2 == _f(v["ix2"])
            assert ix3 == mfs and ix3 == _f(v["ix3"])
            assert eval_ar_stat3(S, m1, m0, mfs, th0) == _f(v["ar_stat"])
            scalar_checks += 15
        elif pillar == "P4_constrained_lr_ci":
            t1, t0, tfs = _f(v["t1"]), _f(v["t0"]), _f(v["tfs"])
            q_null, q_full = _f(v["q_null"]), _f(v["q_full"])
            cv, eta = _f(v["cv"]), _f(v["eta"])
            lr = eval_lr_stat(q_null, q_full)
            assert lr == _f(v["lr_stat"])
            assert check_in_ci(lr, cv) is v["in_ci"]
            assert check_clr_reject(lr, cv, eta) is v["clr_reject"]
            th_hat = eval_constrained_theta(t1, t0, tfs)
            assert th_hat == _f(v["theta_tilde"])
            assert check_binary_kitagawa_null(t1, t0, tfs, th_hat) is v["est_in_M_theta_tilde"]
            scalar_checks += 5
        elif pillar == "P5_channel1_bridge":
            y1, y0, x = _f(v["itt_y1"]), _f(v["itt_y0"]), _f(v["itt_x"])
            nc = int(v["n_cell_min"])
            assert check_channel1_admissible(y1, y0, x) is v["admissible"]
            assert check_channel1_gate(y1, y0, x, nc) is v["gate_passed"]
            assert eval_binary_rf(y1, y0) == _f(v["itt_rf"])
            scalar_checks += 3
        else:
            raise AssertionError(f"Unexpected pillar {pillar}")
        checked += 1

    assert checked == 144
    assert scalar_checks == 744


def test_constellation_core_v150_pin_integrity() -> None:
    """Verify vendored ConstellationCoreSingle.lean v1.5.0 matches artifacts/constellation_core_pin.json."""
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor_path = REPO_ROOT / pin["vendored_path"]
    raw = vendor_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    assert pin["version"] == "1.5.0"
    assert actual_sha == pin["sha256"]
    assert actual_sha == "81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc"
    assert len(raw) == pin["bytes"] == 225993


def test_dual_tcb_boundary_and_self_tests() -> None:
    """Enforce Tier-1 SecuritySpec <= 5.0% ex-vendor and 6/6 anti-Goodhart scanner self-tests."""
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["ok"] is True
    assert rep["passed"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0
    strata = rep["strata_4_project_owned"]
    assert strata["tier1_ratio"] <= 0.05
    assert (
        strata["tier1_spec_loc"]
        + strata["tier2_model_loc"]
        + strata["disjoint_proof_lean_loc"]
        + strata["safe_host_python_loc"]
        == strata["total_project_owned_loc"]
    )
    assert (
        strata["total_project_owned_loc"]
        + rep["stratum_5_vendored_canon"]["vendored_canon_loc"]
        == rep["stratum_5_vendored_canon"]["full_repo_loc"]
    )

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["anti_goodhart_vendor_excluded"] is True
    assert st["passed_cases"] == st["total_cases"] == 6


def test_lean_axiom_pins_and_neg_naming() -> None:
    """Verify VerifyAxioms & Challenge pins stay <= {propext} with 0 Classical.choice/Quot.sound."""
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    ch_txt = (REPO_ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")

    for label, txt in (("VerifyAxioms", va_txt), ("Challenge", ch_txt)):
        info_lines = [ln for ln in txt.splitlines() if ln.strip().startswith("/-- info:")]
        assert len(info_lines) > 0, f"{label} missing #guard_msgs info pins"
        for ln in info_lines:
            assert "Classical.choice" not in ln
            assert "Quot.sound" not in ln
            assert "sorryAx" not in ln
            assert "Lean.ofReduceBool" not in ln
            assert "Lean.trustCompiler" not in ln

    # Lock exact per-module zero-axiom / propext splits
    counts: dict[str, list[int]] = {m: [0, 0] for m in EXPECTED_MODULE_AXIOMS}
    for m in re.finditer(
        r"/-- info: '([A-Za-z0-9_.']+)' (does not depend on any axioms|depends on axioms: \[propext\]) -/",
        va_txt,
    ):
        fqn, status = m.group(1), m.group(2)
        mod = fqn.rsplit(".", 1)[0]
        assert mod in counts, f"Unexpected module {mod}"
        if status.startswith("does not"):
            counts[mod][0] += 1
        else:
            counts[mod][1] += 1
    for mod, (exp_z, exp_p) in EXPECTED_MODULE_AXIOMS.items():
        assert tuple(counts[mod]) == (exp_z, exp_p), f"Axiom split drift on {mod}"

    # Case-sensitive NTFS check: zero uppercase Neg*.lean files
    neg_dir = REPO_ROOT / "lean" / "neg"
    neg_files = sorted(p.name for p in neg_dir.glob("*.lean"))
    assert len(neg_files) == 8
    assert [n for n in neg_files if n.startswith("Neg")] == []
    assert all(n.startswith("neg_") for n in neg_files)


def test_schur_matrix_inverse_and_clr_engine_invariants() -> None:
    """Verify exact 3x3 matrix inverse C*B*A = B*A*C = I_3, normal quantile accuracy, and CI containment."""
    S = SymMat3(
        Fraction(2), Fraction(1, 2), Fraction(1, 4), Fraction(2), Fraction(1, 3), Fraction(3, 2)
    )
    for th0 in (Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(2)):
        A, B, C = build_schur_matrices_exact(S, th0)
        # Compute BA and C*BA and BA*C
        ba = [[sum((B[i][k] * A[k][j] for k in range(3)), Fraction(0)) for j in range(3)] for i in range(3)]
        cba = [[sum((C[i][k] * ba[k][j] for k in range(3)), Fraction(0)) for j in range(3)] for i in range(3)]
        bac = [[sum((ba[i][k] * C[k][j] for k in range(3)), Fraction(0)) for j in range(3)] for i in range(3)]
        eye = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
        assert cba == eye
        assert bac == eye

    # Normal CDF / PPF roundtrip accuracy
    for p in (1e-4, 0.01, 0.025, 0.05, 0.25, 0.5, 0.75, 0.95, 0.975, 0.9999):
        assert abs(norm_cdf(norm_ppf(p)) - p) < 1e-13

    # Exact Fraction QP vs float64 QP agreement
    mu_q = (Fraction(7, 20), Fraction(1, 20), Fraction(2, 5))
    m_ex, q_ex = solve_binary_qp_exact(mu_q, S, theta0=Fraction(1, 2))
    m_fl, q_fl = solve_binary_qp_float([float(x) for x in mu_q], S.as_float_matrix(), theta0=0.5)
    assert abs(q_fl - float(q_ex)) < 1e-11
    for i in range(3):
        assert abs(m_fl[i] - float(m_ex[i])) < 1e-11

    # Constrained estimator theta_tilde is ALWAYS inside the 95% CLR confidence set (LT08)
    sigma_emp = [[0.005, 0.0008, 0.0004], [0.0008, 0.005, 0.0004], [0.0004, 0.0004, 0.006]]
    for mu in ((0.30, 0.10, 0.50), (0.20, 0.20, 0.20), (0.40, 0.10, 0.20), (0.05, 0.00, 0.08)):
        cs = clr_confidence_set_binary(mu, sigma_emp, alpha=0.05)
        assert cs["contains_theta_tilde"] is True
        assert cs["max_qp_per_eval"] <= 4
        assert cs["simulation_draws"] == 0
        res_hat = clr_test_binary(mu, sigma_emp, cs["theta_tilde"], alpha=0.05)
        assert res_hat.reject is False
        assert res_hat.lr_stat <= 1e-8

    # Appendix A Table 2 narrow-gap regression test (M1): catches [0.0030, 0.0220] gap missed by coarse grid
    sigma_gap = [[0.0040, 0.0, 0.25], [0.0, 0.000925, 0.0], [0.25, 0.0, 20.0]]
    cs_gap = clr_confidence_set_binary((0.10, 0.0, 0.0), sigma_gap, alpha=0.05, tol=1e-4)
    assert len(cs_gap["intervals"]) == 2
    assert cs_gap["intervals"][0][1] < 0.01 < cs_gap["intervals"][1][0]
    assert cs_gap["contains_theta_tilde"] is True
    assert "ar_ci" in cs_gap and "g_region" in cs_gap


def test_zero_workstation_path_leaks_and_report_theorem_lock() -> None:
    """Confirm zero host paths across tracked text files and 100% theorem-name parity in docs/REPORT.md."""
    leak_re = re.compile(
        r"(?:[A-Za-z]:[/\\](?:Users|Antigravity)" + r"|AppData[/\\]Local[/\\]Temp)"
    )
    skip_dirs = {".git", ".lake", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file() or any(part in skip_dirs for part in p.parts):
            continue
        if p.suffix.lower() in {".lean", ".py", ".md", ".json", ".yaml", ".yml", ".toml", ".txt", ".cff", ".svg"}:
            txt = p.read_text(encoding="utf-8")
            assert "\r\n" not in txt, f"CRLF detected in {p.relative_to(REPO_ROOT)}"
            assert not leak_re.search(txt), f"Workstation path leak in {p.relative_to(REPO_ROOT)}"

    report_path = REPO_ROOT / "docs" / "REPORT.md"
    if report_path.exists():
        va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
        pinned = set(re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", va_txt))
        short_pinned = {fqn.rsplit(".", 1)[-1] for fqn in pinned}
        rep_txt = report_path.read_text(encoding="utf-8")
        for m in re.finditer(r"`(LateCert\.Proofs\.[A-Za-z0-9_]+\.[A-Za-z0-9_']+|LateCert\.RatQAlgebra\.[A-Za-z0-9_']+)`", rep_txt):
            assert m.group(1) in pinned, f"Stale/unknown theorem FQN in docs/REPORT.md: {m.group(1)}"
        for m in re.finditer(r"`((?:thm1_|sec222_|sec224_|sec24_|sec25_|eq7_|eq10_|eq12_|eq13_14_|eq15_|lemma1_|channel1_|witness_W[123]_|latecert_)[A-Za-z0-9_']+)`", rep_txt):
            assert m.group(1) in short_pinned, f"Stale/unknown theorem name in docs/REPORT.md: {m.group(1)}"


def test_sealed_receipts_and_comparator_parity() -> None:
    """Verify comparator mirror parity, deterministic verify_all receipt, and Channel-1 read-only receipt."""
    comp_root = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_sub = json.loads((REPO_ROOT / "comparator" / "latecert.json").read_text(encoding="utf-8"))
    assert comp_root == comp_sub
    assert comp_root["solution_module"] == "LateCert"
    assert comp_root["challenge_module"] == "Challenge"
    assert len(comp_root["theorem_names"]) == 54
    for rel, exp_sha in comp_root["file_sha256"].items():
        actual = hashlib.sha256((REPO_ROOT / rel).read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        assert actual == exp_sha, f"comparator file_sha256 drift on {rel}"

    ch1 = json.loads((REPO_ROOT / "artifacts" / "channel1_late_audit.json").read_text(encoding="utf-8"))
    assert ch1["ok"] is True
    assert ch1["read_only_mode"] == "sqlite_uri_mode_ro"
    assert ch1["zero_external_writes"] is True
    assert ch1["gpu_vram_mib"] == 0

    va_rep_path = REPO_ROOT / "artifacts" / "verify_all_report.json"
    if va_rep_path.exists():
        va_rep = json.loads(va_rep_path.read_text(encoding="utf-8"))
        assert va_rep["ok"] is True
        assert "elapsed_sec" not in va_rep
        assert va_rep["golden_parity"]["total_vectors"] == 144

    tb_path = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    if tb_path.exists():
        tb = json.loads(tb_path.read_text(encoding="utf-8"))
        live = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
        assert tb["strata_4_project_owned"] == live["strata_4_project_owned"]
        assert tb["stratum_5_vendored_canon"] == live["stratum_5_vendored_canon"]

