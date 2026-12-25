/-
  EmitGoldenVectors — Deterministic Lean-to-Python Golden Vector Generator (144 Exact RatQ Vectors)
  Consumes vendored `ConstellationCore.WireJson` (`jObj`, `jField`, `jArr`, `jStr`, `jInt`, `jNat`, `jBool`)
  and evaluates the verified Tier-2 executable models across all 5 pillars (binary, K=3 simplex,
  K=2 continuous partition, weak-IV linear null, Schur A/B/C/AR, LR/CI/CLR, Channel-1 cohorts).
  Pure-Init Lean 4.37.0 (0 Mathlib, single trailing LF, honors `--stdout` deterministically).
-/
import LateCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open LateCert.Spec
open LateCert.RatQAlgebra

private def lcJRatQ (q : RatQ) : String :=
  jArr [jInt q.num, jNat q.den]

private def lcJNatList (xs : List Nat) : String :=
  jArr (xs.map jNat)

private def lcJSymMat3 (S : SymMat3) : String :=
  jObj
    [ jField "s11" (lcJRatQ S.s11)
    , jField "s12" (lcJRatQ S.s12)
    , jField "s13" (lcJRatQ S.s13)
    , jField "s22" (lcJRatQ S.s22)
    , jField "s23" (lcJRatQ S.s23)
    , jField "s33" (lcJRatQ S.s33)
    ]

/-! ### 1. Pillar 1a: Binary Kitagawa Polyhedron M (32 vectors) -/

private def p1BinVec (id : String) (m1 m0 mfs : RatQ) : String :=
  let inM := checkBinaryKitagawa m1 m0 mfs
  let rf := evalBinaryRf m1 m0
  let distOrigin := evalEuclidDistSq3 m1 m0 mfs RatQ.zero RatQ.zero RatQ.zero
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P1_binary_kitagawa")
    , jField "m1" (lcJRatQ m1)
    , jField "m0" (lcJRatQ m0)
    , jField "mfs" (lcJRatQ mfs)
    , jField "in_M" (jBool inM)
    , jField "rf" (lcJRatQ rf)
    , jField "dist_sq_origin" (lcJRatQ distOrigin)
    ]

private def p1BinVectors : List String :=
  [ p1BinVec "p1b_01" (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1)
  , p1BinVec "p1b_02" (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 1 2)
  , p1BinVec "p1b_03" (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2)
  , p1BinVec "p1b_04" (lcMkRatQ 1 1) (lcMkRatQ 0 1) (lcMkRatQ 1 1)
  , p1BinVec "p1b_05" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1)
  , p1BinVec "p1b_06" (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1)
  , p1BinVec "p1b_07" (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5)
  , p1BinVec "p1b_08" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10)
  , p1BinVec "p1b_09" (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5)
  , p1BinVec "p1b_10" (lcMkRatQ 1 10) (lcMkRatQ 2 5) (lcMkRatQ 1 5)
  , p1BinVec "p1b_11" (lcMkRatQ (-1) 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2)
  , p1BinVec "p1b_12" (lcMkRatQ 1 10) (lcMkRatQ (-1) 10) (lcMkRatQ 1 2)
  , p1BinVec "p1b_13" (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 11 10)
  , p1BinVec "p1b_14" (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ (-1) 20)
  , p1BinVec "p1b_15" (lcMkRatQ 1 100) (lcMkRatQ 0 1) (lcMkRatQ 1 50)
  , p1BinVec "p1b_16" (lcMkRatQ 3 50) (lcMkRatQ 1 50) (lcMkRatQ 1 10)
  , p1BinVec "p1b_17" (lcMkRatQ 7 20) (lcMkRatQ 3 20) (lcMkRatQ 2 5)
  , p1BinVec "p1b_18" (lcMkRatQ 9 20) (lcMkRatQ 1 20) (lcMkRatQ 1 2)
  , p1BinVec "p1b_19" (lcMkRatQ 11 20) (lcMkRatQ 9 20) (lcMkRatQ 3 5)
  , p1BinVec "p1b_20" (lcMkRatQ 7 10) (lcMkRatQ 3 10) (lcMkRatQ 4 5)
  , p1BinVec "p1b_21" (lcMkRatQ 17 20) (lcMkRatQ 13 20) (lcMkRatQ 9 10)
  , p1BinVec "p1b_22" (lcMkRatQ 19 20) (lcMkRatQ 1 20) (lcMkRatQ 1 1)
  , p1BinVec "p1b_23" (lcMkRatQ 3 4) (lcMkRatQ 1 4) (lcMkRatQ 7 10)
  , p1BinVec "p1b_24" (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 7 10)
  , p1BinVec "p1b_25" (lcMkRatQ 1 3) (lcMkRatQ 1 6) (lcMkRatQ 1 2)
  , p1BinVec "p1b_26" (lcMkRatQ 2 3) (lcMkRatQ 1 3) (lcMkRatQ 5 6)
  , p1BinVec "p1b_27" (lcMkRatQ 1 7) (lcMkRatQ 2 7) (lcMkRatQ 3 7)
  , p1BinVec "p1b_28" (lcMkRatQ 4 7) (lcMkRatQ 2 7) (lcMkRatQ 5 7)
  , p1BinVec "p1b_29" (lcMkRatQ 6 7) (lcMkRatQ 5 7) (lcMkRatQ 5 7)
  , p1BinVec "p1b_30" (lcMkRatQ 43 644) (lcMkRatQ 0 1) (lcMkRatQ 43 644)
  , p1BinVec "p1b_31" (lcMkRatQ 4 23) (lcMkRatQ (-34) 161) (lcMkRatQ (-13) 322)
  , p1BinVec "p1b_32" (lcMkRatQ 5 12) (lcMkRatQ 7 12) (lcMkRatQ 11 12)
  ]

/-! ### 2. Pillar 1b: Finite `K = 3` Simplex Polyhedron (20 vectors) -/

private def p1K3Vec (id : String) (y1 y2 y3 p12 p13 p02 p03 mfs theta0 : RatQ) : String :=
  let ok := checkK3Simplex p12 p13 p02 p03 mfs
  let rf := evalK3Rf y1 y2 y3 p12 p13 p02 p03
  let res := evalK3LinearNullRes y1 y2 y3 p12 p13 p02 p03 mfs theta0
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P1_k3_simplex")
    , jField "y1" (lcJRatQ y1)
    , jField "y2" (lcJRatQ y2)
    , jField "y3" (lcJRatQ y3)
    , jField "p12" (lcJRatQ p12)
    , jField "p13" (lcJRatQ p13)
    , jField "p02" (lcJRatQ p02)
    , jField "p03" (lcJRatQ p03)
    , jField "mfs" (lcJRatQ mfs)
    , jField "theta0" (lcJRatQ theta0)
    , jField "in_k3_simplex" (jBool ok)
    , jField "k3_rf" (lcJRatQ rf)
    , jField "k3_null_res" (lcJRatQ res)
    ]

private def p1K3Vectors : List String :=
  [ p1K3Vec "p1k3_01" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 1 10) (lcMkRatQ 1 5) (lcMkRatQ 1 20) (lcMkRatQ 1 20) (lcMkRatQ 1 2) (lcMkRatQ 7 10)
  , p1K3Vec "p1k3_02" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 2 1)
  , p1K3Vec "p1k3_03" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ (-2) 1)
  , p1K3Vec "p1k3_04" (lcMkRatQ (-1) 1) (lcMkRatQ 0 1) (lcMkRatQ 3 1) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 1 1)
  , p1K3Vec "p1k3_05" (lcMkRatQ 1 2) (lcMkRatQ 3 2) (lcMkRatQ 7 2) (lcMkRatQ 1 4) (lcMkRatQ 1 4) (lcMkRatQ 1 8) (lcMkRatQ 1 8) (lcMkRatQ 3 5) (lcMkRatQ 5 6)
  , p1K3Vec "p1k3_06" (lcMkRatQ 0 1) (lcMkRatQ 2 1) (lcMkRatQ 5 1) (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 1 1)
  , p1K3Vec "p1k3_07" (lcMkRatQ 0 1) (lcMkRatQ 2 1) (lcMkRatQ 5 1) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 1 2) (lcMkRatQ (-1) 1)
  , p1K3Vec "p1k3_08" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 4 1) (lcMkRatQ (-1) 10) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 0 1)
  , p1K3Vec "p1k3_09" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 4 1) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ (-1) 10) (lcMkRatQ 1 2) (lcMkRatQ 0 1)
  , p1K3Vec "p1k3_10" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 4 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 11 10) (lcMkRatQ 0 1)
  , p1K3Vec "p1k3_11" (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 1) (lcMkRatQ 1 6) (lcMkRatQ 1 6) (lcMkRatQ 1 12) (lcMkRatQ 1 12) (lcMkRatQ 1 3) (lcMkRatQ 3 8)
  , p1K3Vec "p1k3_12" (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 3 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 5 2)
  , p1K3Vec "p1k3_13" (lcMkRatQ (-2) 1) (lcMkRatQ 1 1) (lcMkRatQ 4 1) (lcMkRatQ 1 10) (lcMkRatQ 2 10) (lcMkRatQ 2 10) (lcMkRatQ 1 10) (lcMkRatQ 2 5) (lcMkRatQ 3 4)
  , p1K3Vec "p1k3_14" (lcMkRatQ 0 1) (lcMkRatQ 3 1) (lcMkRatQ 10 1) (lcMkRatQ 1 8) (lcMkRatQ 1 8) (lcMkRatQ 1 4) (lcMkRatQ 0 1) (lcMkRatQ 1 4) (lcMkRatQ 7 2)
  , p1K3Vec "p1k3_15" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 5 1) (lcMkRatQ 1 20) (lcMkRatQ 3 20) (lcMkRatQ 1 20) (lcMkRatQ 1 20) (lcMkRatQ 1 5) (lcMkRatQ 5 2)
  , p1K3Vec "p1k3_16" (lcMkRatQ 2 1) (lcMkRatQ 5 1) (lcMkRatQ 9 1) (lcMkRatQ 3 10) (lcMkRatQ 3 10) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 7 10) (lcMkRatQ 10 7)
  , p1K3Vec "p1k3_17" (lcMkRatQ 0 1) (lcMkRatQ 1 3) (lcMkRatQ 1 1) (lcMkRatQ 1 5) (lcMkRatQ 2 5) (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 4 5) (lcMkRatQ 1 6)
  , p1K3Vec "p1k3_18" (lcMkRatQ (-5) 1) (lcMkRatQ 0 1) (lcMkRatQ 5 1) (lcMkRatQ 1 4) (lcMkRatQ 1 4) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ (-5) 2)
  , p1K3Vec "p1k3_19" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 1 3) (lcMkRatQ 1 3) (lcMkRatQ 1 3) (lcMkRatQ 1 3) (lcMkRatQ 1 1) (lcMkRatQ 0 1)
  , p1K3Vec "p1k3_20" (lcMkRatQ 0 1) (lcMkRatQ 1 4) (lcMkRatQ 1 1) (lcMkRatQ 2 5) (lcMkRatQ 3 5) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 7 10)
  ]

/-! ### 3. Pillar 1c: Continuous `K = 2` Partition & Small-Cell Diagnostic (20 vectors) -/

private def p1PartVec (id : String) (lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs : RatQ)
    (counts : List Nat) : String :=
  let ok := checkPartitionK2 lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs
  let rfSum := evalPartitionK2Rf rf1 rf2
  let cellsOk := checkAllCellsHealthy counts
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P1_partition_k2")
    , jField "lo1" (lcJRatQ lo1)
    , jField "hi1" (lcJRatQ hi1)
    , jField "lo2" (lcJRatQ lo2)
    , jField "hi2" (lcJRatQ hi2)
    , jField "rf1" (lcJRatQ rf1)
    , jField "rf2" (lcJRatQ rf2)
    , jField "fs2" (lcJRatQ fs2)
    , jField "mfs" (lcJRatQ mfs)
    , jField "cell_counts" (lcJNatList counts)
    , jField "in_partition_k2" (jBool ok)
    , jField "rf_sum" (lcJRatQ rfSum)
    , jField "all_cells_healthy" (jBool cellsOk)
    ]

private def p1PartVectors : List String :=
  [ p1PartVec "p1p_01" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 1 5) (lcMkRatQ 3 10) (lcMkRatQ 1 5) (lcMkRatQ 1 2) [30, 35, 40, 45]
  , p1PartVec "p1p_02" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 3 4) (lcMkRatQ 1 2) (lcMkRatQ 1 5) (lcMkRatQ 1 2) [30, 35, 40, 45]
  , p1PartVec "p1p_03" (lcMkRatQ (-2) 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 2 1) (lcMkRatQ (-1) 5) (lcMkRatQ 1 5) (lcMkRatQ 1 4) (lcMkRatQ 1 2) [30, 30, 30, 30]
  , p1PartVec "p1p_04" (lcMkRatQ (-2) 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 2 1) (lcMkRatQ (-3) 5) (lcMkRatQ 1 5) (lcMkRatQ 1 4) (lcMkRatQ 1 2) [29, 30, 30, 30]
  , p1PartVec "p1p_05" (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 3 1) (lcMkRatQ 5 1) (lcMkRatQ 3 10) (lcMkRatQ 4 5) (lcMkRatQ 1 5) (lcMkRatQ 2 5) [50, 60, 70, 80]
  , p1PartVec "p1p_06" (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 3 1) (lcMkRatQ 5 1) (lcMkRatQ 3 10) (lcMkRatQ 6 5) (lcMkRatQ 1 5) (lcMkRatQ 2 5) [10, 60, 70, 80]
  , p1PartVec "p1p_07" (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 1 1) (lcMkRatQ 1 10) (lcMkRatQ 3 10) (lcMkRatQ 2 5) (lcMkRatQ 4 5) [31, 32, 33, 34]
  , p1PartVec "p1p_08" (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 1 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) [0, 30, 30, 30]
  , p1PartVec "p1p_09" (lcMkRatQ 2 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 3 1) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) [40, 40]
  , p1PartVec "p1p_10" (lcMkRatQ 0 1) (lcMkRatQ 2 1) (lcMkRatQ 1 1) (lcMkRatQ 3 1) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) [40, 40]
  , p1PartVec "p1p_11" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 4 1) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ (-1) 10) (lcMkRatQ 1 5) [40, 40]
  , p1PartVec "p1p_12" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 4 1) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 3 5) (lcMkRatQ 1 2) [40, 40]
  , p1PartVec "p1p_13" (lcMkRatQ (-1) 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 3 1) (lcMkRatQ 0 1) (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 3 5) [30]
  , p1PartVec "p1p_14" (lcMkRatQ (-1) 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 3 1) (lcMkRatQ (-2) 5) (lcMkRatQ 3 5) (lcMkRatQ 1 5) (lcMkRatQ 3 5) [29]
  , p1PartVec "p1p_15" (lcMkRatQ 0 1) (lcMkRatQ 5 1) (lcMkRatQ 5 1) (lcMkRatQ 10 1) (lcMkRatQ 1 1) (lcMkRatQ 3 1) (lcMkRatQ 2 5) (lcMkRatQ 4 5) [100, 120, 95, 88]
  , p1PartVec "p1p_16" (lcMkRatQ 0 1) (lcMkRatQ 5 1) (lcMkRatQ 5 1) (lcMkRatQ 10 1) (lcMkRatQ 2 1) (lcMkRatQ 4 1) (lcMkRatQ 2 5) (lcMkRatQ 4 5) [100, 12, 95, 88]
  , p1PartVec "p1p_17" (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 3 4) (lcMkRatQ 5 4) (lcMkRatQ 1 8) (lcMkRatQ 1 4) (lcMkRatQ 1 4) (lcMkRatQ 1 2) [35, 35, 35, 35]
  , p1PartVec "p1p_18" (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 3 4) (lcMkRatQ 5 4) (lcMkRatQ 1 16) (lcMkRatQ 5 16) (lcMkRatQ 1 4) (lcMkRatQ 1 2) [35, 35, 35, 35]
  , p1PartVec "p1p_19" (lcMkRatQ (-3) 2) (lcMkRatQ (-1) 2) (lcMkRatQ 1 2) (lcMkRatQ 3 2) (lcMkRatQ (-1) 4) (lcMkRatQ 1 4) (lcMkRatQ 1 4) (lcMkRatQ 1 2) [45, 50]
  , p1PartVec "p1p_20" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1) (lcMkRatQ 0 1) (lcMkRatQ 2 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) [30, 31, 32]
  ]

/-! ### 4. Pillar 2: Weak-IV Linear Null Equivalence & Origin Totality (24 vectors) -/

private def p2NullVec (id : String) (m1 m0 mfs theta0 : RatQ) : String :=
  let res := evalLinearNullRes m1 m0 mfs theta0
  let linOk := checkLinearNull m1 m0 mfs theta0
  let inMNull := checkBinaryKitagawaNull m1 m0 mfs theta0
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P2_weak_iv_null")
    , jField "m1" (lcJRatQ m1)
    , jField "m0" (lcJRatQ m0)
    , jField "mfs" (lcJRatQ mfs)
    , jField "theta0" (lcJRatQ theta0)
    , jField "linear_null_res" (lcJRatQ res)
    , jField "linear_null_holds" (jBool linOk)
    , jField "in_M_theta0" (jBool inMNull)
    ]

private def p2NullVectors : List String :=
  [ p2NullVec "p2_01" (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 17 3)
  , p2NullVec "p2_02" (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ (-99) 7)
  , p2NullVec "p2_03" (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1)
  , p2NullVec "p2_04" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 2 5)
  , p2NullVec "p2_05" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 1 2)
  , p2NullVec "p2_06" (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 2 1)
  , p2NullVec "p2_07" (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 0 1)
  , p2NullVec "p2_08" (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 1)
  , p2NullVec "p2_09" (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ (-1) 1)
  , p2NullVec "p2_10" (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 3 2)
  , p2NullVec "p2_11" (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ (-3) 2)
  , p2NullVec "p2_12" (lcMkRatQ 1 100) (lcMkRatQ 0 1) (lcMkRatQ 1 50) (lcMkRatQ 1 2)
  , p2NullVec "p2_13" (lcMkRatQ 1 1000) (lcMkRatQ 3 1000) (lcMkRatQ 1 250) (lcMkRatQ (-1) 2)
  , p2NullVec "p2_14" (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) (lcMkRatQ 3 2)
  , p2NullVec "p2_15" (lcMkRatQ 7 20) (lcMkRatQ 1 20) (lcMkRatQ 1 2) (lcMkRatQ 3 5)
  , p2NullVec "p2_16" (lcMkRatQ 1 20) (lcMkRatQ 7 20) (lcMkRatQ 1 2) (lcMkRatQ (-3) 5)
  , p2NullVec "p2_17" (lcMkRatQ 1 3) (lcMkRatQ 1 6) (lcMkRatQ 1 2) (lcMkRatQ 1 3)
  , p2NullVec "p2_18" (lcMkRatQ 5 12) (lcMkRatQ 1 12) (lcMkRatQ 2 3) (lcMkRatQ 1 2)
  , p2NullVec "p2_19" (lcMkRatQ 1 12) (lcMkRatQ 5 12) (lcMkRatQ 2 3) (lcMkRatQ (-1) 2)
  , p2NullVec "p2_20" (lcMkRatQ 3 4) (lcMkRatQ 1 4) (lcMkRatQ 1 1) (lcMkRatQ 1 2)
  , p2NullVec "p2_21" (lcMkRatQ 1 1) (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1)
  , p2NullVec "p2_22" (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ (-1) 1)
  , p2NullVec "p2_23" (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 9 10) (lcMkRatQ 0 1)
  , p2NullVec "p2_24" (lcMkRatQ 4 9) (lcMkRatQ 1 9) (lcMkRatQ 2 3) (lcMkRatQ 1 2)
  ]

/-! ### 5. Pillar 3: Schur Sufficient Statistic, Exact Inverse & AR Statistic (24 vectors) -/

private def p3SchurVec (id : String) (S : SymMat3) (m1 m0 mfs theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) : String :=
  let sr1 := evalSigmaR1 S theta0
  let sr2 := evalSigmaR2 S theta0
  let sr3 := evalSigmaR3 S theta0
  let sig1 := evalSigmaTheta1 S theta0
  let l2 := evalLambda2 S theta0 hpos
  let l3 := evalLambda3 S theta0 hpos
  let c12 := evalSchurCov12 S theta0 hpos
  let c13 := evalSchurCov13 S theta0 hpos
  let r := applyBA3 theta0 l2 l3 m1 m0 mfs
  let ix := applyC3 theta0 l2 l3 r.1 r.2.1 r.2.2
  let ar := evalArStat3 S m1 m0 mfs theta0 hpos
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P3_schur_sufficient_stat")
    , jField "sigma" (lcJSymMat3 S)
    , jField "m1" (lcJRatQ m1)
    , jField "m0" (lcJRatQ m0)
    , jField "mfs" (lcJRatQ mfs)
    , jField "theta0" (lcJRatQ theta0)
    , jField "sr1" (lcJRatQ sr1)
    , jField "sr2" (lcJRatQ sr2)
    , jField "sr3" (lcJRatQ sr3)
    , jField "sigma_theta1" (lcJRatQ sig1)
    , jField "lambda2" (lcJRatQ l2)
    , jField "lambda3" (lcJRatQ l3)
    , jField "cov12" (lcJRatQ c12)
    , jField "cov13" (lcJRatQ c13)
    , jField "r1" (lcJRatQ r.1)
    , jField "u2" (lcJRatQ r.2.1)
    , jField "u3" (lcJRatQ r.2.2)
    , jField "ix1" (lcJRatQ ix.1)
    , jField "ix2" (lcJRatQ ix.2.1)
    , jField "ix3" (lcJRatQ ix.2.2)
    , jField "ar_stat" (lcJRatQ ar)
    ]

private def lcSymI : SymMat3 :=
  ⟨RatQ.one, RatQ.zero, RatQ.zero, RatQ.one, RatQ.zero, RatQ.one⟩

private def lcSymCorrA : SymMat3 :=
  ⟨lcMkRatQ 2 1, lcMkRatQ 1 2, lcMkRatQ 1 4, lcMkRatQ 2 1, lcMkRatQ 1 3, lcMkRatQ 3 2⟩

private def lcSymCorrB : SymMat3 :=
  ⟨lcMkRatQ 5 4, lcMkRatQ (-1) 4, lcMkRatQ 1 5, lcMkRatQ 3 2, lcMkRatQ (-1) 5, lcMkRatQ 2 1⟩

private def lcSymDiag : SymMat3 :=
  ⟨lcMkRatQ 1 10, RatQ.zero, RatQ.zero, lcMkRatQ 1 5, RatQ.zero, lcMkRatQ 1 4⟩

private def p3SchurVectors : List String :=
  [ p3SchurVec "p3_01" lcSymI (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 2 1) (by decide)
  , p3SchurVec "p3_02" lcSymI (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 2 5) (by decide)
  , p3SchurVec "p3_03" lcSymI (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 0 1) (by decide)
  , p3SchurVec "p3_04" lcSymI (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ (-1) 1) (by decide)
  , p3SchurVec "p3_05" lcSymI (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 17 3) (by decide)
  , p3SchurVec "p3_06" lcSymI (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) (lcMkRatQ 1 1) (by decide)
  , p3SchurVec "p3_07" lcSymCorrA (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 0 1) (by decide)
  , p3SchurVec "p3_08" lcSymCorrA (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (by decide)
  , p3SchurVec "p3_09" lcSymCorrA (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 1 1) (by decide)
  , p3SchurVec "p3_10" lcSymCorrA (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ (-1) 1) (by decide)
  , p3SchurVec "p3_11" lcSymCorrA (lcMkRatQ 1 5) (lcMkRatQ 2 5) (lcMkRatQ 3 5) (lcMkRatQ (-1) 3) (by decide)
  , p3SchurVec "p3_12" lcSymCorrA (lcMkRatQ 7 10) (lcMkRatQ 1 10) (lcMkRatQ 4 5) (lcMkRatQ 3 4) (by decide)
  , p3SchurVec "p3_13" lcSymCorrB (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 3 5) (lcMkRatQ 1 3) (by decide)
  , p3SchurVec "p3_14" lcSymCorrB (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 3 5) (lcMkRatQ 0 1) (by decide)
  , p3SchurVec "p3_15" lcSymCorrB (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 3 5) (lcMkRatQ 1 1) (by decide)
  , p3SchurVec "p3_16" lcSymCorrB (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 3 5) (lcMkRatQ (-1) 2) (by decide)
  , p3SchurVec "p3_17" lcSymCorrB (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 4 5) (lcMkRatQ (-5) 8) (by decide)
  , p3SchurVec "p3_18" lcSymCorrB (lcMkRatQ 1 100) (lcMkRatQ 0 1) (lcMkRatQ 1 50) (lcMkRatQ 1 2) (by decide)
  , p3SchurVec "p3_19" lcSymDiag (lcMkRatQ 1 2) (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 1 3) (by decide)
  , p3SchurVec "p3_20" lcSymDiag (lcMkRatQ 1 2) (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 0 1) (by decide)
  , p3SchurVec "p3_21" lcSymDiag (lcMkRatQ 1 2) (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 1 1) (by decide)
  , p3SchurVec "p3_22" lcSymDiag (lcMkRatQ 1 2) (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ (-1) 1) (by decide)
  , p3SchurVec "p3_23" lcSymDiag (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 2 1) (by decide)
  , p3SchurVec "p3_24" lcSymDiag (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10) (lcMkRatQ 2 3) (by decide)
  ]

/-! ### 6. Pillar 4: Constrained LR, CI Containment & W3 AR Lift (12 vectors) -/

private def p4LrVec (id : String) (t1 t0 tfs qNull qFull cv eta : RatQ)
    (hpos : RatQ.lt RatQ.zero tfs) : String :=
  let lr := evalLrStat qNull qFull
  let inCi := checkInCi lr cv
  let rej := checkClrReject lr cv eta
  let thHat := evalConstrainedTheta t1 t0 tfs hpos
  let estInNull := checkBinaryKitagawaNull t1 t0 tfs thHat
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P4_constrained_lr_ci")
    , jField "t1" (lcJRatQ t1)
    , jField "t0" (lcJRatQ t0)
    , jField "tfs" (lcJRatQ tfs)
    , jField "q_null" (lcJRatQ qNull)
    , jField "q_full" (lcJRatQ qFull)
    , jField "cv" (lcJRatQ cv)
    , jField "eta" (lcJRatQ eta)
    , jField "lr_stat" (lcJRatQ lr)
    , jField "in_ci" (jBool inCi)
    , jField "clr_reject" (jBool rej)
    , jField "theta_tilde" (lcJRatQ thHat)
    , jField "est_in_M_theta_tilde" (jBool estInNull)
    ]

private def p4LrVectors : List String :=
  [ p4LrVec "p4_01" (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 9 75) (lcMkRatQ 0 1) (lcMkRatQ 2 75) (lcMkRatQ 0 1) (by decide)
  , p4LrVec "p4_02" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 384 100) (lcMkRatQ 0 1) (by decide)
  , p4LrVec "p4_03" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10) (lcMkRatQ 1 25) (lcMkRatQ 1 50) (lcMkRatQ 1 100) (lcMkRatQ 1 20) (by decide)
  , p4LrVec "p4_04" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10) (lcMkRatQ 5 1) (lcMkRatQ 1 50) (lcMkRatQ 384 100) (lcMkRatQ 1 1000) (by decide)
  , p4LrVec "p4_05" (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 4 1) (lcMkRatQ 0 1) (lcMkRatQ 4 1) (lcMkRatQ 0 1) (by decide)
  , p4LrVec "p4_06" (lcMkRatQ 0 1) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 41 10) (lcMkRatQ 0 1) (lcMkRatQ 4 1) (lcMkRatQ 0 1) (by decide)
  , p4LrVec "p4_07" (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 3 5) (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 0 1) (lcMkRatQ 0 1) (by decide)
  , p4LrVec "p4_08" (lcMkRatQ 1 10) (lcMkRatQ 3 10) (lcMkRatQ 4 5) (lcMkRatQ 10 1) (lcMkRatQ 2 1) (lcMkRatQ 7 1) (lcMkRatQ 9 1) (by decide)
  , p4LrVec "p4_09" (lcMkRatQ 1 10) (lcMkRatQ 3 10) (lcMkRatQ 4 5) (lcMkRatQ 10 1) (lcMkRatQ 2 1) (lcMkRatQ 7 1) (lcMkRatQ 1 10) (by decide)
  , p4LrVec "p4_10" (lcMkRatQ 7 10) (lcMkRatQ 1 10) (lcMkRatQ 4 5) (lcMkRatQ 3 2) (lcMkRatQ 1 2) (lcMkRatQ 2 1) (lcMkRatQ 0 1) (by decide)
  , p4LrVec "p4_11" (lcMkRatQ 1 1) (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 6 1) (lcMkRatQ 0 1) (lcMkRatQ 384 100) (lcMkRatQ 1 100) (by decide)
  , p4LrVec "p4_12" (lcMkRatQ 1 100) (lcMkRatQ 0 1) (lcMkRatQ 1 50) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 384 100) (lcMkRatQ 1 1000) (by decide)
  ]

/-! ### 7. Pillar 5: Channel-1 Connectome v10 Pillar 10B Bridge (12 vectors) -/

private def p5Ch1Vec (id : String) (ittY1 ittY0 ittX : RatQ) (nCellMin : Nat) : String :=
  let row : CohortIVRow := ⟨ittY1, ittY0, ittX, nCellMin⟩
  let adm := checkChannel1Admissible ittY1 ittY0 ittX
  let gate := checkChannel1Gate row
  let rf := evalBinaryRf ittY1 ittY0
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P5_channel1_bridge")
    , jField "itt_y1" (lcJRatQ ittY1)
    , jField "itt_y0" (lcJRatQ ittY0)
    , jField "itt_x" (lcJRatQ ittX)
    , jField "n_cell_min" (jNat nCellMin)
    , jField "admissible" (jBool adm)
    , jField "gate_passed" (jBool gate)
    , jField "itt_rf" (lcJRatQ rf)
    ]

private def p5Ch1Vectors : List String :=
  [ p5Ch1Vec "p5_01" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) 45
  , p5Ch1Vec "p5_02" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) 29
  , p5Ch1Vec "p5_03" (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) 30
  , p5Ch1Vec "p5_04" (lcMkRatQ 0 1) (lcMkRatQ 0 1) (lcMkRatQ 0 1) 50
  , p5Ch1Vec "p5_05" (lcMkRatQ 4 23) (lcMkRatQ (-34) 161) (lcMkRatQ (-13) 322) 0
  , p5Ch1Vec "p5_06" (lcMkRatQ 43 644) (lcMkRatQ 0 1) (lcMkRatQ 43 644) 35
  , p5Ch1Vec "p5_07" (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) 40
  , p5Ch1Vec "p5_08" (lcMkRatQ 1 4) (lcMkRatQ 3 4) (lcMkRatQ 4 5) 60
  , p5Ch1Vec "p5_09" (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 1 1) 30
  , p5Ch1Vec "p5_10" (lcMkRatQ 1 2) (lcMkRatQ 1 2) (lcMkRatQ 11 10) 40
  , p5Ch1Vec "p5_11" (lcMkRatQ 1 20) (lcMkRatQ 0 1) (lcMkRatQ 1 10) 12
  , p5Ch1Vec "p5_12" (lcMkRatQ 7 20) (lcMkRatQ 3 20) (lcMkRatQ 2 5) 32
  ]

private def allVectors : List String :=
  p1BinVectors ++ p1K3Vectors ++ p1PartVectors ++ p2NullVectors ++
  p3SchurVectors ++ p4LrVectors ++ p5Ch1Vectors

private def emitPayload : String :=
  jObj
    [ jField "schema_version" (jStr "latecert.golden_vectors.v1")
    , jField "lean_toolchain" (jStr "leanprover/lean4:v4.37.0")
    , jField "paper_id" (jStr "arXiv:2611.21496")
    , jField "total_vectors" (jNat allVectors.length)
    , jField "vectors" (jArr allVectors)
    ]

def main (args : List String) : IO Unit := do
  match args with
  | ["--stdout"] => IO.println emitPayload
  | [] => IO.println emitPayload
  | [outPath] =>
    IO.FS.writeFile outPath (emitPayload ++ "\n")
  | _ =>
    throw (IO.userError "Usage: emit_golden_vectors [--stdout | <output_path>]")
