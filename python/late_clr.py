"""LateCert Zero-MC At-Most-4-QP CLR Inference Engine & Exact Rational Kitagawa Oracle.

Implements Xavier D'Haultfoeuille, Yagan Hazard & Philipp Ketz (arXiv:2611.21496, 2026-11-16),
"Never too LATE: Exploiting restrictions for inference on the Local Average Treatment Effect":
  - Exact `fractions.Fraction` Kitagawa polyhedron checks (binary, K=3 simplex, K=2 partition)
    matching `lean/EmitGoldenVectors.lean` bit-for-bit.
  - Exact Schur-complement matrices A(theta0), B(theta0), C(theta0) = [B(theta0) A(theta0)]^{-1}
    for binary (L=3) and general finite-K / partitioned (L=2K-1, L=4K-1) designs.
  - Exact active-set convex QP solver on M and M(theta0) (zero Monte Carlo, exact global optimum
    over all polytope faces in both exact `Fraction` and float64).
  - Exact Sec. 2.4 zero-MC at-most-4-QP CLR test, Appendix A closed-form G & bisection confidence
    set inversion, constrained modified-Wald estimator theta_tilde, and Sec. 2.2.3 n*p >= 30
    small-cell continuous partition diagnostics.

Zero external dependencies (Python stdlib only), strictly 0 B GPU.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

# ---------------------------------------------------------------------------
# 1. Exact Rational (`fractions.Fraction`) Mirrors of Lean 4.37.0 Tier-2 Specs
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SymMat3:
    """Symmetric 3x3 covariance matrix over exact `Fraction` entries."""

    s11: Fraction
    s12: Fraction
    s13: Fraction
    s22: Fraction
    s23: Fraction
    s33: Fraction

    def as_matrix(self) -> list[list[Fraction]]:
        return [
            [self.s11, self.s12, self.s13],
            [self.s12, self.s22, self.s23],
            [self.s13, self.s23, self.s33],
        ]

    def as_float_matrix(self) -> list[list[float]]:
        return [[float(x) for x in row] for row in self.as_matrix()]


ID_SYM_MAT3 = SymMat3(
    Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(1)
)


def to_frac(val: Fraction | int | str | tuple[int, int]) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, tuple):
        return Fraction(val[0], val[1])
    return Fraction(val)


def frac_to_pair(q: Fraction) -> list[int]:
    return [q.numerator, q.denominator]


def check_binary_kitagawa(m1: Fraction, m0: Fraction, mfs: Fraction) -> bool:
    """P1 (Thm. 1, Sec. 2.2.1): 0 <= m1 <= mfs <= 1 and 0 <= m0 <= mfs <= 1."""
    return (
        Fraction(0) <= m1 <= mfs <= Fraction(1)
        and Fraction(0) <= m0 <= mfs
    )


def eval_binary_rf(m1: Fraction, m0: Fraction) -> Fraction:
    return m1 - m0


def check_k3_simplex(
    p12: Fraction, p13: Fraction, p02: Fraction, p03: Fraction, mfs: Fraction
) -> bool:
    """P1 (Sec. 2.2.2): Finite K=3 outcome simplex polyhedron M."""
    return (
        Fraction(0) <= p12
        and Fraction(0) <= p13
        and p12 + p13 <= mfs
        and Fraction(0) <= p02
        and Fraction(0) <= p03
        and p02 + p03 <= mfs
        and mfs <= Fraction(1)
    )


def eval_k3_rf(
    y1: Fraction,
    y2: Fraction,
    y3: Fraction,
    p12: Fraction,
    p13: Fraction,
    p02: Fraction,
    p03: Fraction,
) -> Fraction:
    d2 = y2 - y1
    d3 = y3 - y1
    return (d2 * p12 + d3 * p13) - (d2 * p02 + d3 * p03)


def check_partition_k2(
    lo1: Fraction,
    hi1: Fraction,
    lo2: Fraction,
    hi2: Fraction,
    rf1: Fraction,
    rf2: Fraction,
    fs2: Fraction,
    mfs: Fraction,
) -> bool:
    """P1 (Eqs. 13-14): Two-bin continuous partitioned outcome constraints."""
    fs1 = mfs - fs2
    return (
        lo1 <= hi1 <= lo2 <= hi2
        and Fraction(0) <= fs2 <= mfs
        and lo1 * fs1 <= rf1 <= hi1 * fs1
        and lo2 * fs2 <= rf2 <= hi2 * fs2
    )


def eval_partition_k2_rf(rf1: Fraction, rf2: Fraction) -> Fraction:
    return rf1 + rf2


def eval_euclid_dist_sq3(
    a1: Fraction,
    a2: Fraction,
    a3: Fraction,
    b1: Fraction,
    b2: Fraction,
    b3: Fraction,
) -> Fraction:
    return (a1 - b1) ** 2 + (a2 - b2) ** 2 + (a3 - b3) ** 2


def check_small_cell_healthy(n_cell: int) -> bool:
    return n_cell >= 30


def check_all_cells_healthy(counts: Sequence[int]) -> bool:
    return all(check_small_cell_healthy(c) for c in counts)


def eval_linear_null_res(
    m1: Fraction, m0: Fraction, mfs: Fraction, theta0: Fraction
) -> Fraction:
    """P2 (Eq. 7): R(theta0)' m = m1 - m0 - theta0 * mfs."""
    return (m1 - m0) - theta0 * mfs


def check_linear_null(
    m1: Fraction, m0: Fraction, mfs: Fraction, theta0: Fraction
) -> bool:
    return eval_linear_null_res(m1, m0, mfs, theta0) == Fraction(0)


def check_binary_kitagawa_null(
    m1: Fraction, m0: Fraction, mfs: Fraction, theta0: Fraction
) -> bool:
    return check_binary_kitagawa(m1, m0, mfs) and check_linear_null(m1, m0, mfs, theta0)


def eval_wald_ratio(m1: Fraction, m0: Fraction, mfs: Fraction) -> Fraction:
    if mfs <= Fraction(0):
        raise ValueError("Wald ratio undefined for mfs <= 0")
    return (m1 - m0) / mfs


def eval_k3_linear_null_res(
    y1: Fraction,
    y2: Fraction,
    y3: Fraction,
    p12: Fraction,
    p13: Fraction,
    p02: Fraction,
    p03: Fraction,
    mfs: Fraction,
    theta0: Fraction,
) -> Fraction:
    return eval_k3_rf(y1, y2, y3, p12, p13, p02, p03) - theta0 * mfs


def eval_partition_k2_linear_null_res(
    rf1_1: Fraction,
    rf1_2: Fraction,
    rf0_1: Fraction,
    rf0_2: Fraction,
    mfs: Fraction,
    theta0: Fraction,
) -> Fraction:
    return ((rf1_1 + rf1_2) - (rf0_1 + rf0_2)) - theta0 * mfs


def eval_sigma_r(S: SymMat3, theta0: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    sr1 = S.s11 - S.s12 - theta0 * S.s13
    sr2 = S.s12 - S.s22 - theta0 * S.s23
    sr3 = S.s13 - S.s23 - theta0 * S.s33
    return sr1, sr2, sr3


def eval_sigma_theta1(S: SymMat3, theta0: Fraction) -> Fraction:
    sr1, sr2, sr3 = eval_sigma_r(S, theta0)
    return sr1 - sr2 - theta0 * sr3


def eval_schur_lambdas(S: SymMat3, theta0: Fraction) -> tuple[Fraction, Fraction]:
    _, sr2, sr3 = eval_sigma_r(S, theta0)
    sig1 = eval_sigma_theta1(S, theta0)
    if sig1 <= Fraction(0):
        raise ValueError("Sigma_{theta0, 1} must be strictly positive")
    return sr2 / sig1, sr3 / sig1


def eval_schur_covs(S: SymMat3, theta0: Fraction) -> tuple[Fraction, Fraction]:
    _, sr2, sr3 = eval_sigma_r(S, theta0)
    sig1 = eval_sigma_theta1(S, theta0)
    l2, l3 = eval_schur_lambdas(S, theta0)
    return sr2 - l2 * sig1, sr3 - l3 * sig1


def apply_ba3(
    theta0: Fraction,
    l2: Fraction,
    l3: Fraction,
    x1: Fraction,
    x2: Fraction,
    x3: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    r1 = eval_linear_null_res(x1, x2, x3, theta0)
    r2 = x2 - l2 * r1
    r3 = x3 - l3 * r1
    return r1, r2, r3


def apply_c3(
    theta0: Fraction,
    l2: Fraction,
    l3: Fraction,
    r1: Fraction,
    r2: Fraction,
    r3: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    x2 = r2 + l2 * r1
    x3 = r3 + l3 * r1
    x1 = r1 + x2 + theta0 * x3
    return x1, x2, x3


def build_schur_matrices_exact(
    S: SymMat3, theta0: Fraction
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """Return exact rational (A(theta0), B(theta0), C(theta0)) per Lemma 1."""
    l2, l3 = eval_schur_lambdas(S, theta0)
    A = [
        [Fraction(1), Fraction(-1), -theta0],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    B = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [-l2, Fraction(1), Fraction(0)],
        [-l3, Fraction(0), Fraction(1)],
    ]
    C = [
        [Fraction(1) + l2 + theta0 * l3, Fraction(1), theta0],
        [l2, Fraction(1), Fraction(0)],
        [l3, Fraction(0), Fraction(1)],
    ]
    return A, B, C


def eval_ar_stat3(
    S: SymMat3, m1: Fraction, m0: Fraction, mfs: Fraction, theta0: Fraction
) -> Fraction:
    sig1 = eval_sigma_theta1(S, theta0)
    if sig1 <= Fraction(0):
        raise ValueError("Sigma_{theta0, 1} must be strictly positive")
    res = eval_linear_null_res(m1, m0, mfs, theta0)
    return (res * res) / sig1


def eval_lr_stat(q_null: Fraction, q_full: Fraction) -> Fraction:
    return q_null - q_full


def check_in_ci(lr: Fraction, cv: Fraction) -> bool:
    return lr <= cv


def check_clr_reject(lr: Fraction, cv: Fraction, eta: Fraction) -> bool:
    return cv < lr and eta < lr


def eval_constrained_theta(t1: Fraction, t0: Fraction, tfs: Fraction) -> Fraction:
    return eval_wald_ratio(t1, t0, tfs)


def check_channel1_admissible(
    itt_y1: Fraction, itt_y0: Fraction, itt_x: Fraction
) -> bool:
    return (
        Fraction(0) < itt_x <= Fraction(1)
        and Fraction(0) <= itt_y1 <= itt_x
        and Fraction(0) <= itt_y0 <= itt_x
    )


def check_channel1_gate(
    itt_y1: Fraction, itt_y0: Fraction, itt_x: Fraction, n_cell_min: int
) -> bool:
    return check_channel1_admissible(itt_y1, itt_y0, itt_x) and check_small_cell_healthy(
        n_cell_min
    )


# ---------------------------------------------------------------------------
# 2. Small Exact Linear Algebra & Exact Active-Set Convex QP Solver (M & M(th0))
# ---------------------------------------------------------------------------


def _solve_linear_exact(
    mat: list[list[Fraction]], rhs: list[Fraction]
) -> list[Fraction] | None:
    """Exact Gaussian elimination over `Fraction`. Returns None if singular."""
    n = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= p
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _check_spd_3x3_exact(S: SymMat3) -> None:
    """Verify 3x3 symmetric positive definiteness via Sylvester leading principal minors."""
    m1 = S.s11
    m2 = S.s11 * S.s22 - S.s12 * S.s12
    m3 = (
        S.s11 * (S.s22 * S.s33 - S.s23 * S.s23)
        - S.s12 * (S.s12 * S.s33 - S.s23 * S.s13)
        + S.s13 * (S.s12 * S.s23 - S.s22 * S.s13)
    )
    if not (m1 > 0 and m2 > 0 and m3 > 0):
        raise ValueError("Covariance matrix Sigma must be strictly positive definite")


def _invert_3x3_exact(S: SymMat3) -> list[list[Fraction]]:
    _check_spd_3x3_exact(S)
    m = S.as_matrix()
    cols: list[list[Fraction]] = []
    for k in range(3):
        e = [Fraction(1 if i == k else 0) for i in range(3)]
        sol = _solve_linear_exact(m, e)
        if sol is None:
            raise ValueError("Covariance matrix Sigma is singular")
        cols.append(sol)
    return [[cols[j][i] for j in range(3)] for i in range(3)]


def _quad_form_exact(
    diff: Sequence[Fraction], precision: list[list[Fraction]]
) -> Fraction:
    total = Fraction(0)
    for i in range(3):
        for j in range(3):
            total += diff[i] * precision[i][j] * diff[j]
    return total


def _solve_linear_float(
    mat: list[list[float]], rhs: list[float], tol: float = 1e-13
) -> list[float] | None:
    """Partial-pivoting Gaussian elimination over float64. Returns None if singular."""
    n = len(rhs)
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) <= tol:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        p = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= p
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                factor = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _is_spd_3x3_float(sigma: Sequence[Sequence[float]], rel_tol: float = 1e-12) -> bool:
    """Scale-invariant Sylvester SPD test (normalized by trace/3)."""
    s11, s12, s13 = float(sigma[0][0]), float(sigma[0][1]), float(sigma[0][2])
    s21, s22, s23 = float(sigma[1][0]), float(sigma[1][1]), float(sigma[1][2])
    s31, s32, s33 = float(sigma[2][0]), float(sigma[2][1]), float(sigma[2][2])
    scale = (s11 + s22 + s33) / 3.0
    if scale <= 0.0:
        return False
    if (
        abs(s12 - s21) > 1e-9 * scale
        or abs(s13 - s31) > 1e-9 * scale
        or abs(s23 - s32) > 1e-9 * scale
    ):
        return False
    m1 = s11 / scale
    m2 = (s11 * s22 - s12 * s12) / (scale * scale)
    m3 = (
        s11 * (s22 * s33 - s23 * s23)
        - s12 * (s12 * s33 - s23 * s13)
        + s13 * (s12 * s23 - s22 * s13)
    ) / (scale**3)
    return m1 > rel_tol and m2 > rel_tol and m3 > rel_tol


def _invert_3x3_float(sigma: Sequence[Sequence[float]]) -> list[list[float]]:
    if not _is_spd_3x3_float(sigma):
        raise ValueError("Covariance matrix Sigma must be symmetric positive definite")
    m = [[float(x) for x in row] for row in sigma]
    cols: list[list[float]] = []
    for k in range(3):
        e = [1.0 if i == k else 0.0 for i in range(3)]
        sol = _solve_linear_float(m, e)
        if sol is None:
            raise ValueError("Covariance matrix Sigma is singular")
        cols.append(sol)
    return [[cols[j][i] for j in range(3)] for i in range(3)]


def _quad_form_float(
    diff: Sequence[float], precision: list[list[float]]
) -> float:
    return sum(
        diff[i] * precision[i][j] * diff[j] for i in range(3) for j in range(3)
    )


def _in_binary_M_float(m: Sequence[float], tol: float = 1e-11) -> bool:
    m1, m0, mfs = m
    return (
        -tol <= m1 <= mfs + tol
        and -tol <= m0 <= mfs + tol
        and mfs <= 1.0 + tol
        and mfs >= -tol
    )


# 5 facet constraints of binary Kitagawa polyhedron M: a^T m = b
_BINARY_FACETS_EXACT: list[tuple[tuple[Fraction, Fraction, Fraction], Fraction]] = [
    ((Fraction(1), Fraction(0), Fraction(0)), Fraction(0)),  # m1 = 0
    ((Fraction(1), Fraction(0), Fraction(-1)), Fraction(0)),  # m1 = mfs
    ((Fraction(0), Fraction(1), Fraction(0)), Fraction(0)),  # m0 = 0
    ((Fraction(0), Fraction(1), Fraction(-1)), Fraction(0)),  # m0 = mfs
    ((Fraction(0), Fraction(0), Fraction(1)), Fraction(1)),  # mfs = 1
]

_BINARY_FACETS_FLOAT: list[tuple[tuple[float, float, float], float]] = [
    ((1.0, 0.0, 0.0), 0.0),
    ((1.0, 0.0, -1.0), 0.0),
    ((0.0, 1.0, 0.0), 0.0),
    ((0.0, 1.0, -1.0), 0.0),
    ((0.0, 0.0, 1.0), 1.0),
]


def solve_binary_qp_exact(
    mu_hat: tuple[Fraction, Fraction, Fraction],
    S: SymMat3,
    theta0: Fraction | None = None,
) -> tuple[tuple[Fraction, Fraction, Fraction], Fraction]:
    """Exact global QP minimizer over M (theta0=None) or M(theta0) in exact `Fraction`.

    Enumerates every active face of the compact 3D polytope M (or polygon M(theta0)) via exact
    KKT equality systems, guaranteeing the true global optimum with zero numerical drift.
    """
    prec = _invert_3x3_exact(S)
    # Short-circuit: when theta0 is outside [-1, 1], M(theta0) = {(0, 0, 0)} (Pillar 2 theorem).
    if theta0 is not None and (theta0 > Fraction(1) or theta0 < Fraction(-1)):
        m_zero = (Fraction(0), Fraction(0), Fraction(0))
        diff = [mu_hat[i] - m_zero[i] for i in range(3)]
        return m_zero, _quad_form_exact(diff, prec)

    base_eqs: list[tuple[tuple[Fraction, Fraction, Fraction], Fraction]] = []
    if theta0 is not None:
        base_eqs.append(((Fraction(1), Fraction(-1), -theta0), Fraction(0)))

    best_m: tuple[Fraction, Fraction, Fraction] | None = None
    best_q: Fraction | None = None

    max_k = 3 - len(base_eqs)
    pmu: list[Fraction] = [
        sum((prec[i][j] * mu_hat[j] for j in range(3)), Fraction(0)) for i in range(3)
    ]

    for k in range(max_k + 1):
        for subset in itertools.combinations(_BINARY_FACETS_EXACT, k):
            eqs = base_eqs + list(subset)
            n_eq = len(eqs)
            if n_eq == 0:
                cand = mu_hat
            else:
                dim = 3 + n_eq
                kkt = [[Fraction(0)] * dim for _ in range(dim)]
                rhs = [Fraction(0)] * dim
                for i in range(3):
                    for j in range(3):
                        kkt[i][j] = prec[i][j]
                    rhs[i] = pmu[i]
                for r_idx, (a_vec, b_val) in enumerate(eqs):
                    for j in range(3):
                        kkt[j][3 + r_idx] = a_vec[j]
                        kkt[3 + r_idx][j] = a_vec[j]
                    rhs[3 + r_idx] = b_val
                sol = _solve_linear_exact(kkt, rhs)
                if sol is None:
                    continue
                cand = (sol[0], sol[1], sol[2])

            if not check_binary_kitagawa(cand[0], cand[1], cand[2]):
                continue
            if theta0 is not None and not check_linear_null(
                cand[0], cand[1], cand[2], theta0
            ):
                continue

            diff = [mu_hat[i] - cand[i] for i in range(3)]
            q_val = _quad_form_exact(diff, prec)
            if best_q is None or q_val < best_q:
                best_q = q_val
                best_m = cand

    assert best_m is not None and best_q is not None
    return best_m, best_q


def solve_binary_qp_float(
    mu_hat: Sequence[float],
    sigma: Sequence[Sequence[float]],
    theta0: float | None = None,
    precision: list[list[float]] | None = None,
) -> tuple[tuple[float, float, float], float]:
    """Exact face-enumeration convex QP solver over M or M(theta0) in float64."""
    prec = precision if precision is not None else _invert_3x3_float(sigma)
    mu = (float(mu_hat[0]), float(mu_hat[1]), float(mu_hat[2]))

    if theta0 is not None and (theta0 > 1.0 + 1e-12 or theta0 < -1.0 - 1e-12):
        return (0.0, 0.0, 0.0), max(0.0, _quad_form_float(mu, prec))

    base_eqs: list[tuple[tuple[float, float, float], float]] = []
    if theta0 is not None:
        base_eqs.append(((1.0, -1.0, -float(theta0)), 0.0))

    pmu = [sum(prec[i][j] * mu[j] for j in range(3)) for i in range(3)]
    best_m: tuple[float, float, float] | None = None
    best_q = float("inf")
    max_k = 3 - len(base_eqs)

    for k in range(max_k + 1):
        for subset in itertools.combinations(_BINARY_FACETS_FLOAT, k):
            eqs = base_eqs + list(subset)
            n_eq = len(eqs)
            if n_eq == 0:
                cand = mu
            else:
                dim = 3 + n_eq
                kkt = [[0.0] * dim for _ in range(dim)]
                rhs = [0.0] * dim
                for i in range(3):
                    for j in range(3):
                        kkt[i][j] = prec[i][j]
                    rhs[i] = pmu[i]
                for r_idx, (a_vec, b_val) in enumerate(eqs):
                    for j in range(3):
                        kkt[j][3 + r_idx] = a_vec[j]
                        kkt[3 + r_idx][j] = a_vec[j]
                    rhs[3 + r_idx] = b_val
                sol = _solve_linear_float(kkt, rhs)
                if sol is None:
                    continue
                cand = (sol[0], sol[1], sol[2])

            if not _in_binary_M_float(cand):
                continue
            if theta0 is not None:
                res = (cand[0] - cand[1]) - float(theta0) * cand[2]
                if abs(res) > 1e-9:
                    continue

            diff = (mu[0] - cand[0], mu[1] - cand[1], mu[2] - cand[2])
            q_val = max(0.0, _quad_form_float(diff, prec))
            if q_val < best_q:
                best_q = q_val
                best_m = cand

    if best_m is None:
        # Origin (0,0,0) is always in M and M(theta0) (Pillar 2 theorem).
        return (0.0, 0.0, 0.0), max(0.0, _quad_form_float(mu, prec))
    return best_m, best_q


# ---------------------------------------------------------------------------
# 3. Standard Normal CDF & Machine-Precision Quantile Inversion (Pure Stdlib)
# ---------------------------------------------------------------------------


def norm_cdf(z: float) -> float:
    return 0.5 * math.erfc(-z / math.sqrt(2.0))


def norm_ppf(p: float) -> float:
    """Inverse standard normal CDF Phi^{-1}(p) to ~1e-15 accuracy (Acklam + Newton)."""
    if not (0.0 < p < 1.0):
        raise ValueError(f"p must lie strictly in (0, 1), got {p}")

    a = (
        -3.969683028665376e01,
        2.209460984245205e02,
        -2.759285104469687e02,
        1.383577518672690e02,
        -3.066479806614716e01,
        2.506628277459239e00,
    )
    b = (
        -5.447609879822406e01,
        1.615858368580409e02,
        -1.556989798598866e02,
        6.680131188771972e01,
        -1.328068155288572e01,
    )
    c = (
        -7.784894002430293e-03,
        -3.223964580411365e-01,
        -2.400758277161838e00,
        -2.549732539343734e00,
        4.374664141464968e00,
        2.938163982698783e00,
    )
    d = (
        7.784695709041462e-03,
        3.224671290700398e-01,
        2.445134137142996e00,
        3.754408661907416e00,
    )
    p_low = 0.02425
    p_high = 1.0 - p_low

    if p < p_low:
        q = math.sqrt(-2.0 * math.log(p))
        x = (
            (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5])
            / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)
        )
    elif p <= p_high:
        q = p - 0.5
        r = q * q
        x = (
            (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5])
            * q
            / (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1.0)
        )
    else:
        q = math.sqrt(-2.0 * math.log(1.0 - p))
        x = -(
            (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5])
            / ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1.0)
        )

    # 2 Newton refinements against exact erfc-based norm_cdf
    inv_sqrt_2pi = 1.0 / math.sqrt(2.0 * math.pi)
    for _ in range(2):
        err = norm_cdf(x) - p
        pdf = inv_sqrt_2pi * math.exp(-0.5 * x * x)
        if pdf > 0.0:
            x -= err / pdf
    return x


# ---------------------------------------------------------------------------
# 4. Zero-MC At-Most-4-QP CLR Test & Appendix A Confidence Set (Sec. 2.4-2.5)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ClrTestResult:
    theta0: float
    alpha: float
    eta: float
    lr_stat: float
    q_null: float
    q_full: float
    ar_stat: float
    ar_reject: bool
    wald_stat: float | None
    wald_reject: bool | None
    theta_tilde: float
    m_tilde: tuple[float, float, float]
    m_null: tuple[float, float, float]
    z_hat: float
    q_quantile: float | None
    clr_at_q: float | None
    reject: bool
    qp_solves: int
    simulation_draws: int
    decision_branch: str


def _schur_reconstruct_binary(
    mu_hat: Sequence[float],
    sigma: Sequence[Sequence[float]],
    theta0: float,
    z_val: float,
) -> tuple[tuple[float, float, float], float, float]:
    """Compute C(theta0) * (sqrt(Sigma_{theta0,1}) * z_val, U(theta0)) per Lemma 1."""
    s11, s12, s13 = sigma[0]
    _, s22, s23 = sigma[1]
    _, _, s33 = sigma[2]
    sr1 = s11 - s12 - theta0 * s13
    sr2 = s12 - s22 - theta0 * s23
    sr3 = s13 - s23 - theta0 * s33
    sig1 = sr1 - sr2 - theta0 * sr3
    if sig1 <= 0.0:
        raise ValueError("R(theta0)' Sigma R(theta0) must be strictly positive")
    l2 = sr2 / sig1
    l3 = sr3 / sig1
    r1_hat = (mu_hat[0] - mu_hat[1]) - theta0 * mu_hat[2]
    u2 = mu_hat[1] - l2 * r1_hat
    u3 = mu_hat[2] - l3 * r1_hat
    sd1 = math.sqrt(sig1)
    r1_new = sd1 * z_val
    x2 = u2 + l2 * r1_new
    x3 = u3 + l3 * r1_new
    x1 = r1_new + x2 + theta0 * x3
    return (x1, x2, x3), sig1, r1_hat / sd1


def clr_test_binary(
    mu_hat: Sequence[float],
    sigma: Sequence[Sequence[float]],
    theta0: float,
    *,
    alpha: float = 0.05,
    eta: float = 0.0,
) -> ClrTestResult:
    """Exact Zero-MC At-Most-4-QP CLR test (arXiv:2611.21496 Sec. 2.4 Proposition 3).

    Solves strictly 2 QPs (early accept) or 4 QPs (tail comparison), ZERO Monte Carlo draws.
    """
    if not (0.0 < alpha < 0.5):
        raise ValueError("Sec. 2.4 exact zero-MC algorithm requires 0 < alpha < 0.5")
    if eta < 0.0:
        raise ValueError("eta must be non-negative")

    prec = _invert_3x3_float(sigma)
    m_tilde, q_full = solve_binary_qp_float(mu_hat, sigma, theta0=None, precision=prec)
    m_null, q_null = solve_binary_qp_float(mu_hat, sigma, theta0=theta0, precision=prec)
    qp_solves = 2

    lr_stat = max(0.0, q_null - q_full)
    theta_tilde = (
        (m_tilde[0] - m_tilde[1]) / m_tilde[2] if m_tilde[2] > 1e-12 else 0.0
    )

    _, sig1, z_hat = _schur_reconstruct_binary(mu_hat, sigma, theta0, 0.0)
    ar_stat = z_hat * z_hat
    chi2_crit = norm_ppf(1.0 - alpha / 2.0) ** 2
    ar_reject = ar_stat > chi2_crit

    # Standard unconstrained Wald statistic (undefined/degenerate when mu_fs == 0)
    mu_rf_hat = mu_hat[0] - mu_hat[1]
    mu_fs_hat = mu_hat[2]
    wald_stat: float | None
    wald_reject: bool | None
    if abs(mu_fs_hat) <= 1e-12:
        wald_stat = None
        wald_reject = None
    else:
        th_wald = mu_rf_hat / mu_fs_hat
        # Delta-method gradient g = (1/mfs, -1/mfs, -mrf/mfs^2)
        g = (1.0 / mu_fs_hat, -1.0 / mu_fs_hat, -mu_rf_hat / (mu_fs_hat * mu_fs_hat))
        var_w = sum(g[i] * sigma[i][j] * g[j] for i in range(3) for j in range(3))
        if var_w <= 1e-18:
            wald_stat = None
            wald_reject = None
        else:
            wald_stat = ((th_wald - theta0) ** 2) / var_w
            wald_reject = wald_stat > chi2_crit

    # Step 1: LR <= eta (or numerical tie at 0) -> accept H0
    if lr_stat <= max(eta, 1e-12) or m_tilde[2] <= 1e-12:
        return ClrTestResult(
            theta0=theta0,
            alpha=alpha,
            eta=eta,
            lr_stat=lr_stat,
            q_null=q_null,
            q_full=q_full,
            ar_stat=ar_stat,
            ar_reject=ar_reject,
            wald_stat=wald_stat,
            wald_reject=wald_reject,
            theta_tilde=theta_tilde,
            m_tilde=m_tilde,
            m_null=m_null,
            z_hat=z_hat,
            q_quantile=None,
            clr_at_q=None,
            reject=False,
            qp_solves=qp_solves,
            simulation_draws=0,
            decision_branch="step1_lr_le_eta_accept",
        )

    # Step 2a / 2b: Determine tail via sign(theta_tilde - theta0)
    if theta_tilde > theta0:
        tail = 1.0 - norm_cdf(z_hat)
        if tail >= alpha:
            return ClrTestResult(
                theta0=theta0,
                alpha=alpha,
                eta=eta,
                lr_stat=lr_stat,
                q_null=q_null,
                q_full=q_full,
                ar_stat=ar_stat,
                ar_reject=ar_reject,
                wald_stat=wald_stat,
                wald_reject=wald_reject,
                theta_tilde=theta_tilde,
                m_tilde=m_tilde,
                m_null=m_null,
                z_hat=z_hat,
                q_quantile=None,
                clr_at_q=None,
                reject=False,
                qp_solves=qp_solves,
                simulation_draws=0,
                decision_branch="step2a_right_tail_ge_alpha_accept",
            )
        p_rem = max(1e-15, alpha - tail)
        q_val = norm_ppf(p_rem)
        branch = "step3_from_2a"
    else:
        tail = norm_cdf(z_hat)
        if tail >= alpha:
            return ClrTestResult(
                theta0=theta0,
                alpha=alpha,
                eta=eta,
                lr_stat=lr_stat,
                q_null=q_null,
                q_full=q_full,
                ar_stat=ar_stat,
                ar_reject=ar_reject,
                wald_stat=wald_stat,
                wald_reject=wald_reject,
                theta_tilde=theta_tilde,
                m_tilde=m_tilde,
                m_null=m_null,
                z_hat=z_hat,
                q_quantile=None,
                clr_at_q=None,
                reject=False,
                qp_solves=qp_solves,
                simulation_draws=0,
                decision_branch="step2b_left_tail_ge_alpha_accept",
            )
        p_rem = max(1e-15, alpha - tail)
        q_val = -norm_ppf(p_rem)
        branch = "step3_from_2b"

    # Step 3: Evaluate CLR_n(theta0, q) using QPs #3 and #4
    mu_q, _, _ = _schur_reconstruct_binary(mu_hat, sigma, theta0, q_val)
    _, q_full_q = solve_binary_qp_float(mu_q, sigma, theta0=None, precision=prec)
    _, q_null_q = solve_binary_qp_float(mu_q, sigma, theta0=theta0, precision=prec)
    qp_solves += 2
    clr_q = max(0.0, q_null_q - q_full_q)
    reject = clr_q < lr_stat - 1e-12

    return ClrTestResult(
        theta0=theta0,
        alpha=alpha,
        eta=eta,
        lr_stat=lr_stat,
        q_null=q_null,
        q_full=q_full,
        ar_stat=ar_stat,
        ar_reject=ar_reject,
        wald_stat=wald_stat,
        wald_reject=wald_reject,
        theta_tilde=theta_tilde,
        m_tilde=m_tilde,
        m_null=m_null,
        z_hat=z_hat,
        q_quantile=q_val,
        clr_at_q=clr_q,
        reject=reject,
        qp_solves=qp_solves,
        simulation_draws=0,
        decision_branch=f"{branch}_{'reject' if reject else 'accept'}",
    )


def _intersect_with_theta(
    raw_intervals: list[tuple[float, float]], lo: float = -1.0, hi: float = 1.0
) -> list[tuple[float, float]]:
    out: list[tuple[float, float]] = []
    for a, b in raw_intervals:
        ca = max(lo, a)
        cb = min(hi, b)
        if ca <= cb + 1e-12:
            out.append((ca, cb))
    # Merge touching/overlapping intervals
    out.sort()
    merged: list[tuple[float, float]] = []
    for a, b in out:
        if merged and a <= merged[-1][1] + 1e-12:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        else:
            merged.append((a, b))
    return merged


def _closed_form_g_table2(
    mu_hat: Sequence[float],
    sigma: Sequence[Sequence[float]],
    theta_tilde: float,
    k_val: float,
) -> tuple[list[tuple[float, float]], list[tuple[float, float]]]:
    """Appendix A Table 2 closed-form characterization of G = Theta \\ (J_+ U J_-) and AR acceptance set."""
    mu_rf = float(mu_hat[0]) - float(mu_hat[1])
    mu_fs = float(mu_hat[2])
    s11, s12, s13 = float(sigma[0][0]), float(sigma[0][1]), float(sigma[0][2])
    s22, s23, s33 = float(sigma[1][1]), float(sigma[1][2]), float(sigma[2][2])
    v0 = s11 - 2.0 * s12 + s22
    v01 = s13 - s23
    v1 = s33

    k2 = k_val * k_val
    A = mu_fs * mu_fs - k2 * v1
    B = 2.0 * (k2 * v01 - mu_rf * mu_fs)
    C = mu_rf * mu_rf - k2 * v0
    delta = B * B - 4.0 * A * C
    H = v1 * mu_rf - v01 * mu_fs
    inf = float("inf")

    if abs(A) > 1e-14:
        if A > 0.0:
            sq = math.sqrt(max(0.0, delta))
            r1 = (-B - sq) / (2.0 * A)
            r2 = (-B + sq) / (2.0 * A)
            ar_raw = [(r1, r2)]
            if mu_fs > 0.0:
                g_raw = [(min(r1, theta_tilde), max(r2, theta_tilde))]
            else:
                g_raw = [(-inf, min(r2, theta_tilde)), (max(r1, theta_tilde), inf)]
        elif delta > 0.0:
            sq = math.sqrt(delta)
            center = -B / (2.0 * A)
            half = sq / (2.0 * abs(A))
            r1 = center - half
            r2 = center + half
            ar_raw = [(-inf, r1), (r2, inf)]
            if H > 0.0:
                g_raw = [(-inf, r1), (min(r2, max(r1, theta_tilde)), inf)]
            elif H < 0.0:
                g_raw = [(-inf, max(r1, min(r2, theta_tilde))), (r2, inf)]
            else:
                g_raw = [(-inf, inf)]
        else:
            ar_raw = [(-inf, inf)]
            g_raw = [(-inf, inf)]
    elif abs(B) > 1e-14:
        tau = -C / B
        if B > 0.0:
            ar_raw = [(-inf, tau)]
            if mu_fs < 0.0:
                g_raw = [(-inf, tau), (max(tau, theta_tilde), inf)]
            else:
                g_raw = [(-inf, max(tau, theta_tilde))]
        else:
            ar_raw = [(tau, inf)]
            if mu_fs > 0.0:
                g_raw = [(min(tau, theta_tilde), inf)]
            else:
                g_raw = [(-inf, min(tau, theta_tilde)), (tau, inf)]
    else:
        ar_raw = [(-inf, inf)]
        g_raw = [(-inf, inf)]

    return _intersect_with_theta(g_raw, -1.0, 1.0), _intersect_with_theta(ar_raw, -1.0, 1.0)


def clr_confidence_set_binary(
    mu_hat: Sequence[float],
    sigma: Sequence[Sequence[float]],
    *,
    alpha: float = 0.05,
    eta: float = 0.0,
    tol: float = 1e-4,
    grid_points: int = 81,
) -> dict[str, Any]:
    """Invert the zero-MC CLR test over Theta = [-1, 1] using Appendix A Table 2 + dyadic/bisection.

    Implements D'Haultfoeuille, Hazard & Ketz (arXiv:2611.21496v1) Appendix A:
      1. Computes exact closed-form G = Theta \\ (J_+ U J_-) from Table 2 (guaranteed subset of CS).
      2. If G = [a, b], bisects [-1, a] and [b, 1] directly.
      3. If G = [-1, c] U [d, 1], runs Appendix A's dyadic search inside (c, d) down to mesh `tol`
         to locate a rejecting point theta* (catching arbitrarily narrow rejection gaps) and bisects
         [c, theta*] and [theta*, d].
      4. Also returns the exact closed-form level-(1-alpha) unconstrained AR acceptance set on [-1, 1].
    """
    _ = grid_points  # Kept for API backwards-compatibility; Appendix A uses exact Table 2 + dyadic.
    prec = _invert_3x3_float(sigma)
    m_tilde, q_full = solve_binary_qp_float(mu_hat, sigma, theta0=None, precision=prec)

    # Exact unconstrained level-(1-alpha) AR acceptance set on [-1, 1]
    k_ar = norm_ppf(1.0 - alpha / 2.0)
    _, ar_set = _closed_form_g_table2(mu_hat, sigma, 0.0, k_ar)

    if m_tilde[2] <= 1e-12:
        # Sec. 2.5 footnote: when m_tilde_FS = 0, CS = Theta = [-1, 1]
        return {
            "theta_tilde": 0.0,
            "m_tilde": list(m_tilde),
            "q_full": q_full,
            "g_region": [[-1.0, 1.0]],
            "ar_ci": [[round(a, 6), round(b, 6)] for a, b in ar_set],
            "intervals": [[-1.0, 1.0]],
            "total_length": 2.0,
            "contains_theta_tilde": True,
            "max_qp_per_eval": 2,
            "simulation_draws": 0,
        }

    theta_tilde = max(-1.0, min(1.0, (m_tilde[0] - m_tilde[1]) / m_tilde[2]))
    k_2alpha = norm_ppf(1.0 - alpha)
    g_intervals, _ = _closed_form_g_table2(mu_hat, sigma, theta_tilde, k_2alpha)
    max_qps = 2

    def _clr_accepts(th: float) -> bool:
        nonlocal max_qps
        res = clr_test_binary(mu_hat, sigma, th, alpha=alpha, eta=eta)
        max_qps = max(max_qps, res.qp_solves)
        return not res.reject

    def _bisect_edge(lo: float, hi: float, lo_acc: bool) -> float:
        a, b = lo, hi
        while b - a > tol:
            mid = 0.5 * (a + b)
            if _clr_accepts(mid) == lo_acc:
                a = mid
            else:
                b = mid
        return a if lo_acc else b

    intervals: list[list[float]] = []
    if len(g_intervals) == 1:
        a, b = g_intervals[0]
        if a <= -1.0 + 1e-12 or _clr_accepts(-1.0):
            a_prime = -1.0
        else:
            a_prime = _bisect_edge(-1.0, a, lo_acc=False)
        if b >= 1.0 - 1e-12 or _clr_accepts(1.0):
            b_prime = 1.0
        else:
            b_prime = _bisect_edge(b, 1.0, lo_acc=True)
        intervals.append([round(a_prime, 6), round(b_prime, 6)])
    elif len(g_intervals) == 2:
        (lo1, c), (d, hi2) = g_intervals[0], g_intervals[1]
        # Appendix A dyadic search inside (c, d)
        theta_star: float | None = None
        i = 1
        while (d - c) / (2**i) >= tol and i <= 24:
            denom = 2**i
            for j in range(1, (2 ** (i - 1)) + 1):
                cand = c + ((2 * j - 1) / denom) * (d - c)
                if not _clr_accepts(cand):
                    theta_star = cand
                    break
            if theta_star is not None:
                break
            i += 1

        if theta_star is None:
            intervals.append([round(lo1, 6), round(hi2, 6)])
        else:
            c_prime = _bisect_edge(c, theta_star, lo_acc=True)
            d_prime = _bisect_edge(theta_star, d, lo_acc=False)
            intervals.append([round(lo1, 6), round(c_prime, 6)])
            intervals.append([round(d_prime, 6), round(hi2, 6)])
    else:
        intervals.append([-1.0, 1.0])

    total_len = sum(hi - lo for lo, hi in intervals)
    contains_est = any(lo - tol <= theta_tilde <= hi + tol for lo, hi in intervals)
    return {
        "theta_tilde": round(theta_tilde, 6),
        "m_tilde": [round(x, 6) for x in m_tilde],
        "q_full": round(q_full, 8),
        "g_region": [[round(a, 6), round(b, 6)] for a, b in g_intervals],
        "ar_ci": [[round(a, 6), round(b, 6)] for a, b in ar_set],
        "intervals": intervals,
        "total_length": round(total_len, 6),
        "contains_theta_tilde": contains_est,
        "max_qp_per_eval": max_qps,
        "simulation_draws": 0,
    }


# ---------------------------------------------------------------------------
# 5. Empirical Binary IV Moment + Influence-Function Variance Estimator (Sec. 2.3)
# ---------------------------------------------------------------------------


def estimate_binary_iv_moments(
    z_vals: Sequence[int], d_vals: Sequence[int], y_vals: Sequence[int]
) -> dict[str, Any]:
    """Estimate binary LATE moment vector mu_hat and asymptotic covariance Sigma = Sigma_hat*/n (Sec. 2.3)."""
    n = len(z_vals)
    if n == 0 or len(d_vals) != n or len(y_vals) != n:
        raise ValueError("z, d, y must have equal positive length")

    n1 = sum(1 for z in z_vals if z == 1)
    n0 = n - n1
    if n1 == 0 or n0 == 0:
        raise ValueError("Binary instrument Z must have Var(Z) > 0")

    p_z = n1 / n
    # W_i = (D_i Y_i, -(1 - D_i) Y_i, D_i) so E[W|Z=1] - E[W|Z=0] = (mu_RF^1, mu_RF^0, mu_FS)
    w_rows = [
        (float(d * y), -float((1 - d) * y), float(d))
        for d, y in zip(d_vals, y_vals, strict=True)
    ]

    mean_w1 = [
        sum(w[k] for w, z in zip(w_rows, z_vals, strict=True) if z == 1) / n1 for k in range(3)
    ]
    mean_w0 = [
        sum(w[k] for w, z in zip(w_rows, z_vals, strict=True) if z == 0) / n0 for k in range(3)
    ]
    mu_hat = (
        mean_w1[0] - mean_w0[0],
        mean_w1[1] - mean_w0[1],
        mean_w1[2] - mean_w0[2],
    )

    # Exact rational plug-in vector
    frac_w1 = [
        Fraction(sum(int(w[k]) for w, z in zip(w_rows, z_vals, strict=True) if z == 1), n1)
        for k in range(3)
    ]
    frac_w0 = [
        Fraction(sum(int(w[k]) for w, z in zip(w_rows, z_vals, strict=True) if z == 0), n0)
        for k in range(3)
    ]
    mu_hat_exact = (
        frac_w1[0] - frac_w0[0],
        frac_w1[1] - frac_w0[1],
        frac_w1[2] - frac_w0[2],
    )

    # Influence function psi_hat (Sec. 2.3)
    psis: list[tuple[float, float, float]] = []
    for w, z in zip(w_rows, z_vals, strict=True):
        if z == 1:
            psis.append(
                (
                    (w[0] - mean_w1[0]) / p_z,
                    (w[1] - mean_w1[1]) / p_z,
                    (w[2] - mean_w1[2]) / p_z,
                )
            )
        else:
            psis.append(
                (
                    -(w[0] - mean_w0[0]) / (1.0 - p_z),
                    -(w[1] - mean_w0[1]) / (1.0 - p_z),
                    -(w[2] - mean_w0[2]) / (1.0 - p_z),
                )
            )

    sigma_star = [[0.0] * 3 for _ in range(3)]
    for psi in psis:
        for i in range(3):
            for j in range(3):
                sigma_star[i][j] += psi[i] * psi[j]
    sigma = [[sigma_star[i][j] / (n * n) for j in range(3)] for i in range(3)]

    # Cell counts for (z, d, y)
    cell_counts: dict[str, int] = {}
    for z in (0, 1):
        for d in (0, 1):
            for y in (0, 1):
                cell_counts[f"z{z}_d{d}_y{y}"] = sum(
                    1
                    for zi, di, yi in zip(z_vals, d_vals, y_vals, strict=True)
                    if zi == z and di == d and yi == y
                )

    # Scale-invariant Sylvester positive-definiteness check on sigma
    det3 = (
        sigma[0][0] * (sigma[1][1] * sigma[2][2] - sigma[1][2] * sigma[2][1])
        - sigma[0][1] * (sigma[1][0] * sigma[2][2] - sigma[1][2] * sigma[2][0])
        + sigma[0][2] * (sigma[1][0] * sigma[2][1] - sigma[1][1] * sigma[2][0])
    )
    sigma_spd = _is_spd_3x3_float(sigma)

    return {
        "n": n,
        "n1": n1,
        "n0": n0,
        "p_z": p_z,
        "mu_hat": mu_hat,
        "mu_hat_exact": mu_hat_exact,
        "sigma": sigma,
        "sigma_spd": sigma_spd,
        "det_sigma": det3,
        "cell_counts": cell_counts,
        "min_cell_count": min(cell_counts.values()),
    }


def diagnose_continuous_partition(
    z_vals: Sequence[int],
    d_vals: Sequence[int],
    y_vals: Sequence[float],
    edges: Sequence[float],
    *,
    min_np: int = 30,
) -> dict[str, Any]:
    """Sec. 2.2.3 continuous partition diagnostic flagging small cells (n * p < 30) and out-of-range y."""
    n = len(y_vals)
    if len(edges) < 3 or any(edges[i] >= edges[i + 1] for i in range(len(edges) - 1)):
        raise ValueError("edges must be strictly increasing with at least 2 bins (len >= 3)")
    out_of_range_count = sum(1 for y in y_vals if y < edges[0] or y > edges[-1])
    k_bins = len(edges) - 1
    cells: list[dict[str, Any]] = []
    underpopulated: list[dict[str, Any]] = []

    for z in (0, 1):
        n_z = sum(1 for zi in z_vals if zi == z)
        for d in (0, 1):
            for b in range(k_bins):
                lo, hi = edges[b], edges[b + 1]
                if b == k_bins - 1:
                    cnt = sum(
                        1
                        for zi, di, yi in zip(z_vals, d_vals, y_vals, strict=True)
                        if zi == z and di == d and lo <= yi <= hi
                    )
                else:
                    cnt = sum(
                        1
                        for zi, di, yi in zip(z_vals, d_vals, y_vals, strict=True)
                        if zi == z and di == d and lo <= yi < hi
                    )
                p_hat = (cnt / n_z) if n_z > 0 else 0.0
                expected_np = n_z * p_hat
                expected_n1mp = n_z * (1.0 - p_hat)
                healthy = cnt >= min_np and expected_n1mp >= min_np
                rec = {
                    "z": z,
                    "d": d,
                    "bin": b,
                    "range": [lo, hi],
                    "count": cnt,
                    "n_z": n_z,
                    "p_hat": round(p_hat, 6),
                    "np_estimate": round(expected_np, 3),
                    "n_one_minus_p": round(expected_n1mp, 3),
                    "healthy": healthy,
                }
                cells.append(rec)
                if not healthy:
                    underpopulated.append(rec)

    min_count = min(c["count"] for c in cells)
    warning_flag: str | None = None
    if out_of_range_count > 0:
        warning_flag = "OUT_OF_RANGE_OUTCOMES_DETECTED"
    elif len(underpopulated) > 0:
        warning_flag = "SMALL_CELL_NORMAL_APPROX_UNRELIABLE"
    return {
        "n": n,
        "k_bins": k_bins,
        "min_np_threshold": min_np,
        "out_of_range_count": out_of_range_count,
        "total_cells": len(cells),
        "min_cell_count": min_count,
        "underpopulated_count": len(underpopulated),
        "all_cells_healthy": len(underpopulated) == 0 and out_of_range_count == 0,
        "normal_approx_reliable": len(underpopulated) == 0 and out_of_range_count == 0,
        "warning_flag": warning_flag,
        "underpopulated_cells": underpopulated,
    }
