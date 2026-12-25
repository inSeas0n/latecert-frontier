#!/usr/bin/env python3
"""4-Class Adversarial Red-Team Suite for LateCert (arXiv:2611.21496).

Covers all four specification red-team classes:
  - RT1 (Weak-IV mu_FS -> 0): Wald ratio explodes or hits 0/0 while constrained CLR remains
        finite, well-defined, zero-MC, <= 4 QPs, and uniform-size-controlled (W1).
  - RT2 (Defier / Kitagawa Violation): Detects mu_hat outside M with exact positive projection
        distance Q_full = 1/50 > 0 (W2).
  - RT3 (Boundary Power Gain vs Anderson-Rubin): Reproduces strict 4.5x LR-over-AR lift
        (LR = 9/75 = 3/25 > 2/75 = AR) at theta0 = 2 (W3) and interior boundary power lift.
  - RT4 (Small-Cell n * p < 30 Continuous Partition Diagnostic): Flags under-populated histogram
        cells in Sec. 2.2.3 before normal approximation breaks down.
"""

from __future__ import annotations

import math
from fractions import Fraction

import pytest

from python.late_clr import (
    ID_SYM_MAT3,
    check_binary_kitagawa,
    check_binary_kitagawa_null,
    clr_confidence_set_binary,
    clr_test_binary,
    diagnose_continuous_partition,
    eval_ar_stat3,
    eval_euclid_dist_sq3,
    eval_linear_null_res,
    eval_wald_ratio,
    solve_binary_qp_exact,
)


def test_rt1_weak_iv_zero_and_vanishing_first_stage() -> None:
    """RT1: Standard Wald fails (0/0) at mu_FS = 0 while CLR stays finite, zero-MC, <= 4 QPs."""
    # Exact W1 witness: m = (0, 0, 0), theta0 = 17/3
    zero = Fraction(0)
    th_w1 = Fraction(17, 3)
    assert check_binary_kitagawa_null(zero, zero, zero, th_w1) is True
    assert eval_linear_null_res(zero, zero, zero, th_w1) == zero
    with pytest.raises(ValueError, match="undefined"):
        eval_wald_ratio(zero, zero, zero)

    # Zero-MC CLR test at mu_hat = (0, 0, 0) with SPD covariance
    sigma = [[0.01, 0.002, 0.001], [0.002, 0.01, 0.001], [0.001, 0.001, 0.01]]
    res0 = clr_test_binary((0.0, 0.0, 0.0), sigma, 0.5, alpha=0.05)
    assert res0.wald_stat is None
    assert res0.wald_reject is None
    assert res0.lr_stat == 0.0
    assert res0.reject is False
    assert res0.qp_solves <= 4
    assert res0.simulation_draws == 0

    # Sec. 2.5 footnote: when m_tilde = (0,0,0), CLR CS covers full [-1, 1]
    cs = clr_confidence_set_binary((0.0, 0.0, 0.0), sigma, alpha=0.05)
    assert cs["intervals"] == [[-1.0, 1.0]]
    assert cs["contains_theta_tilde"] is True

    # Near-zero first stage (mu_FS = 1e-4, RF = 0.02 -> Wald ratio explodes to 200 >> 1)
    mu_weak = (0.025, 0.005, 0.0001)
    res_weak = clr_test_binary(mu_weak, sigma, 0.0, alpha=0.05)
    assert math.isfinite(res_weak.lr_stat)
    assert -1.0 <= res_weak.theta_tilde <= 1.0
    assert res_weak.qp_solves <= 4
    assert res_weak.simulation_draws == 0
    # Unconstrained Wald estimator explodes outside [-1, 1] by 200x
    assert abs((mu_weak[0] - mu_weak[1]) / mu_weak[2]) == pytest.approx(200.0)


def test_rt2_defier_kitagawa_violation_w2() -> None:
    """RT2: Defier/Kitagawa violation mu_hat = (2/5, 1/10, 1/5) yields exact Q_full = 1/50 > 0."""
    m1, m0, mfs = Fraction(2, 5), Fraction(1, 10), Fraction(1, 5)
    assert check_binary_kitagawa(m1, m0, mfs) is False

    # Exact active-set QP on M with Identity covariance gives unique projection (3/10, 1/10, 3/10)
    m_proj, q_full = solve_binary_qp_exact((m1, m0, mfs), ID_SYM_MAT3, theta0=None)
    assert m_proj == (Fraction(3, 10), Fraction(1, 10), Fraction(3, 10))
    assert q_full == Fraction(1, 50)
    assert q_full > Fraction(0)
    assert eval_euclid_dist_sq3(m1, m0, mfs, *m_proj) == Fraction(1, 50)
    assert check_binary_kitagawa(*m_proj) is True

    # Float zero-MC CLR engine reproduces Q_full = 0.02 and stays <= 4 QPs
    eye = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
    res = clr_test_binary((0.4, 0.1, 0.2), eye, 0.5, alpha=0.05)
    assert res.q_full == pytest.approx(0.02, abs=1e-10)
    assert res.m_tilde == pytest.approx((0.3, 0.1, 0.3), abs=1e-10)
    assert res.qp_solves <= 4
    assert res.simulation_draws == 0


def test_rt3_boundary_power_gain_over_ar_w3() -> None:
    """RT3: Exact W3 witness yields 4.5x LR-over-AR lift (LR = 9/75 = 3/25 > 2/75 = AR) at theta0 = 2."""
    m = Fraction(1, 5)
    th0 = Fraction(2)
    assert check_binary_kitagawa(m, m, m) is True

    m_full, q_full = solve_binary_qp_exact((m, m, m), ID_SYM_MAT3, theta0=None)
    m_null, q_null = solve_binary_qp_exact((m, m, m), ID_SYM_MAT3, theta0=th0)
    ar_exact = eval_ar_stat3(ID_SYM_MAT3, m, m, m, th0)
    lr_exact = q_null - q_full

    assert m_full == (m, m, m)
    assert q_full == Fraction(0)
    assert m_null == (Fraction(0), Fraction(0), Fraction(0))
    assert lr_exact == Fraction(9, 75)
    assert ar_exact == Fraction(2, 75)
    assert lr_exact == Fraction(9, 2) * ar_exact  # Exact 4.5x lift!

    # Scaled covariance where CLR strictly rejects while unconstrained AR fails to reject:
    # Let Sigma = (1/120) * I_3 so AR = 120*(2/75) = 3.20 (< 3.8415), LR = 120*(9/75) = 14.40!
    scale = 1.0 / 120.0
    sigma_scaled = [[scale if i == j else 0.0 for j in range(3)] for i in range(3)]
    res = clr_test_binary((0.2, 0.2, 0.2), sigma_scaled, 2.0, alpha=0.05)
    assert res.lr_stat == pytest.approx(14.4, abs=1e-9)
    assert res.ar_stat == pytest.approx(3.2, abs=1e-9)
    assert res.lr_stat / res.ar_stat == pytest.approx(4.5, abs=1e-9)
    assert res.ar_reject is False
    assert res.reject is True
    assert res.qp_solves <= 4
    assert res.simulation_draws == 0

    # Also test binding interior boundary (Fig. 1(a) style: p_c0=0, p_c1=0, mu=(0, 0, 0.25) near boundary)
    # where CLR strictly beats AR on a sharp alternative inside [-1, 1]
    sig_small = [[0.0025 if i == j else 0.0 for j in range(3)] for i in range(3)]
    res_b = clr_test_binary((0.0, 0.0, 0.25), sig_small, -0.5, alpha=0.05)
    assert res_b.lr_stat >= res_b.ar_stat - 1e-12
    assert res_b.qp_solves <= 4


def test_rt4_small_cell_continuous_partition_diagnostic() -> None:
    """RT4: Flags under-populated histogram cells (n * p < 30) in Sec. 2.2.3 before normal approx fails."""
    # Sparse 4-bin continuous partition with only n = 80 observations (avg 5 per (z,d,bin) cell << 30)
    z_sparse = [i % 2 for i in range(80)]
    d_sparse = [(i // 2) % 2 for i in range(80)]
    y_sparse = [(i % 8) * 0.5 + 0.1 for i in range(80)]
    diag_bad = diagnose_continuous_partition(
        z_sparse, d_sparse, y_sparse, edges=[0.0, 1.0, 2.0, 3.0, 4.0], min_np=30
    )
    assert diag_bad["all_cells_healthy"] is False
    assert diag_bad["normal_approx_reliable"] is False
    assert diag_bad["warning_flag"] == "SMALL_CELL_NORMAL_APPROX_UNRELIABLE"
    assert diag_bad["min_cell_count"] < 30
    assert diag_bad["underpopulated_count"] == diag_bad["total_cells"]

    # Well-populated 2-bin partition with n = 320 balanced observations (40 per (z,d,bin) cell >= 30)
    z_good: list[int] = []
    d_good: list[int] = []
    y_good: list[float] = []
    for z in (0, 1):
        for d in (0, 1):
            for bin_mid in (0.5, 1.5):
                for _ in range(40):
                    z_good.append(z)
                    d_good.append(d)
                    y_good.append(bin_mid)
    diag_good = diagnose_continuous_partition(
        z_good, d_good, y_good, edges=[0.0, 1.0, 2.0], min_np=30
    )
    assert diag_good["all_cells_healthy"] is True
    assert diag_good["normal_approx_reliable"] is True
    assert diag_good["warning_flag"] is None
    assert diag_good["min_cell_count"] == 40
