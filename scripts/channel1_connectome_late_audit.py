#!/usr/bin/env python3
"""Read-only Channel-1 Connectome v10 Pillar 10B IV/LATE Polyhedral Audit.

Inspects `%LOCALAPPDATA%\\connectome\\ev_calibration.sqlite` strictly read-only (`?mode=ro`,
zero database writes, zero GPU memory) to certify binary IV/LATE telemetry cohorts against
Kitagawa's (2015) polyhedron M, the zero-MC 4-QP CLR test (arXiv:2611.21496), and the
Sec. 2.2.3 small-cell (n * p >= 30) normal-approximation floor.

Emits a fully redacted JSON receipt containing ZERO local workstation paths, usernames,
or internal plan identifiers. Prints to stdout by default; pass `--write <path>` to save.
"""

from __future__ import annotations

import argparse
import json
import os
import sqlite3
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.late_clr import (  # noqa: E402
    ID_SYM_MAT3,
    check_binary_kitagawa,
    check_channel1_admissible,
    check_small_cell_healthy,
    clr_confidence_set_binary,
    clr_test_binary,
    estimate_binary_iv_moments,
    eval_wald_ratio,
    frac_to_pair,
    solve_binary_qp_exact,
)


def _default_ev_db_path() -> Path:
    local_app = os.environ.get("LOCALAPPDATA", "")
    return Path(local_app) / "connectome" / "ev_calibration.sqlite"


def _audit_cohort(
    cohort_label: str,
    rows: list[tuple[float, float, float, int]],
    *,
    z_threshold: float,
    d_threshold: float,
) -> dict[str, Any]:
    """Audit one cohort of `(predicted_p, predicted_ev, shrinkage_mult, realized_outcome)` rows."""
    n = len(rows)
    if n == 0:
        return {"cohort": cohort_label, "n": 0, "status": "EMPTY_COHORT"}

    # Binary encouragement Z: high ex-ante predicted probability (>= z_threshold)
    # Binary treatment D: non-trivial budget/EV commitment (predicted_ev >= d_threshold)
    # Binary outcome Y: realized_outcome == 1
    z_vals = [1 if r[0] >= z_threshold else 0 for r in rows]
    d_vals = [1 if r[1] >= d_threshold else 0 for r in rows]
    y_vals = [1 if int(r[3]) == 1 else 0 for r in rows]

    n1 = sum(z_vals)
    n0 = n - n1
    if n1 == 0 or n0 == 0:
        return {
            "cohort": cohort_label,
            "n": n,
            "n_z1": n1,
            "n_z0": n0,
            "status": "DEGENERATE_INSTRUMENT_ZERO_VAR",
            "small_cell_healthy": False,
        }

    est = estimate_binary_iv_moments(z_vals, d_vals, y_vals)
    m1_q, m0_q, mfs_q = est["mu_hat_exact"]
    in_M = check_binary_kitagawa(m1_q, m0_q, mfs_q)
    admissible = check_channel1_admissible(m1_q, m0_q, mfs_q)
    small_cell_ok = check_small_cell_healthy(est["min_cell_count"])

    # Exact rational Euclidean projection distance onto M (identity metric diagnostic)
    m_proj_q, q_euclid_q = solve_binary_qp_exact((m1_q, m0_q, mfs_q), ID_SYM_MAT3, theta0=None)
    wald_exact: list[int] | None = (
        frac_to_pair(eval_wald_ratio(m1_q, m0_q, mfs_q)) if mfs_q > Fraction(0) else None
    )
    constrained_late_exact: list[int] | None = (
        frac_to_pair(eval_wald_ratio(m_proj_q[0], m_proj_q[1], m_proj_q[2]))
        if m_proj_q[2] > Fraction(0)
        else None
    )

    clr_zero_summary: dict[str, Any] | None = None
    clr_ci: dict[str, Any] | None = None
    if est["sigma_spd"]:
        res0 = clr_test_binary(est["mu_hat"], est["sigma"], 0.0, alpha=0.05, eta=0.0)
        clr_zero_summary = {
            "theta0": 0.0,
            "lr_stat": round(res0.lr_stat, 6),
            "ar_stat": round(res0.ar_stat, 6),
            "theta_tilde": round(res0.theta_tilde, 6),
            "reject_at_0_05": res0.reject,
            "qp_solves": res0.qp_solves,
            "simulation_draws": res0.simulation_draws,
            "decision_branch": res0.decision_branch,
        }
        clr_ci = clr_confidence_set_binary(
            est["mu_hat"], est["sigma"], alpha=0.05, eta=0.0, tol=1e-3, grid_points=41
        )
    else:
        clr_zero_summary = {
            "status": "SINGULAR_SAMPLE_COVARIANCE_REGULARIZATION_REQUIRED",
            "det_sigma": est["det_sigma"],
        }

    status = "CERTIFIED_POLYHEDRAL_AND_CELL_HEALTHY"
    if not in_M:
        status = "KITAGAWA_BOUNDARY_PROJECTION_ACTIVE"
    elif not small_cell_ok:
        status = "POLYHEDRAL_VALID_SMALL_CELL_WARNING"
    if not est["sigma_spd"]:
        status = f"{status}_SINGULAR_SIGMA"

    return {
        "cohort": cohort_label,
        "n": n,
        "n_z1": n1,
        "n_z0": n0,
        "z_threshold": z_threshold,
        "d_threshold": d_threshold,
        "mu_hat_exact": {
            "m_rf1": frac_to_pair(m1_q),
            "m_rf0": frac_to_pair(m0_q),
            "m_fs": frac_to_pair(mfs_q),
        },
        "mu_hat_float": [round(x, 6) for x in est["mu_hat"]],
        "in_kitagawa_polyhedron_M": in_M,
        "channel1_admissible": admissible,
        "euclid_proj_M_exact": {
            "m_rf1": frac_to_pair(m_proj_q[0]),
            "m_rf0": frac_to_pair(m_proj_q[1]),
            "m_fs": frac_to_pair(m_proj_q[2]),
            "q_dist_sq": frac_to_pair(q_euclid_q),
        },
        "wald_late_exact": wald_exact,
        "constrained_late_exact": constrained_late_exact,
        "min_cell_count": est["min_cell_count"],
        "small_cell_threshold": 30,
        "small_cell_healthy": small_cell_ok,
        "sigma_spd": est["sigma_spd"],
        "clr_null_zero": clr_zero_summary,
        "clr_ci_95": clr_ci,
        "status": status,
    }


def run_channel1_audit(db_path: Path | None = None) -> dict[str, Any]:
    target = db_path if db_path is not None else _default_ev_db_path()
    if not target.exists():
        return {
            "schema_version": "latecert.channel1_audit.v1",
            "ok": False,
            "read_only_mode": "sqlite_uri_mode_ro",
            "gpu_vram_mib": 0,
            "source_redacted": "connectome/ev_calibration.sqlite",
            "error": "ev_calibration_sqlite_not_found",
        }

    uri = f"file:{target.as_posix()}?mode=ro"
    conn = sqlite3.connect(uri, uri=True)
    try:
        cur = conn.cursor()
        all_rows = cur.execute(
            """
            SELECT domain, predicted_p, predicted_ev, shrinkage_mult, realized_outcome
            FROM ev_predictions
            WHERE resolved_utc IS NOT NULL
              AND realized_outcome IS NOT NULL
              AND predicted_p IS NOT NULL
              AND predicted_ev IS NOT NULL
            ORDER BY prediction_id
            """
        ).fetchall()
    finally:
        conn.close()

    by_domain: dict[str, list[tuple[float, float, float, int]]] = {}
    pooled: list[tuple[float, float, float, int]] = []
    for dom, pred_p, pred_ev, shrink, outcome in all_rows:
        rec = (float(pred_p), float(pred_ev), float(shrink or 1.0), int(outcome))
        pooled.append(rec)
        by_domain.setdefault(str(dom), []).append(rec)

    cohorts: list[dict[str, Any]] = []
    cohorts.append(
        _audit_cohort("pooled_all_resolved", pooled, z_threshold=0.65, d_threshold=2.0)
    )
    for dom in sorted(by_domain):
        dom_rows = by_domain[dom]
        ps = sorted(r[0] for r in dom_rows)
        evs = sorted(r[1] for r in dom_rows)
        z_med = ps[len(ps) // 2]
        d_med = evs[len(evs) // 2]
        cohorts.append(
            _audit_cohort(
                f"domain_{dom}", dom_rows, z_threshold=round(z_med, 6), d_threshold=round(d_med, 6)
            )
        )

    return {
        "schema_version": "latecert.channel1_audit.v1",
        "ok": True,
        "read_only_mode": "sqlite_uri_mode_ro",
        "zero_external_writes": True,
        "gpu_vram_mib": 0,
        "source_redacted": "connectome/ev_calibration.sqlite",
        "decision_spine_anchor": "Decision Spine v10 Pillar 10B (binary IV/LATE)",
        "total_resolved_rows": len(pooled),
        "domains_audited": len(by_domain),
        "cohorts": cohorts,
        "epistemic_note": (
            "All cohorts with min_cell_count < 30 are explicitly flagged under Sec. 2.2.3 "
            "small-cell diagnostics so normal-approximation CLR CIs are never overstated on "
            "sparse telemetry strata."
        ),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Read-only Channel-1 Connectome IV/LATE audit (arXiv:2611.21496)"
    )
    ap.add_argument("--db", default="", help="Optional explicit SQLite path (opened strictly ?mode=ro)")
    ap.add_argument("--write", default="", help="Optional output JSON path (LF-normalized)")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    db_path = Path(args.db) if args.db else None
    report = run_channel1_audit(db_path)
    text = json.dumps(report, indent=2 if args.pretty else None) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if report.get("ok") else 2


if __name__ == "__main__":
    raise SystemExit(main())
