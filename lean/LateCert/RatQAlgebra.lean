/-
  LateCert.RatQAlgebra — Constructive Ordered Rational Algebra Bridge over ConstellationCore.RatQ
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
  All helpers use the `lc*` prefix to avoid shadowing `ConstellationCoreSingle.lean`.
-/
import Vendor.ConstellationCoreSingle

namespace LateCert.RatQAlgebra

open ConstellationCore
open ConstellationCore.RatQ

/-- Construct a `RatQ` with positive denominator (defaults via `decide`). -/
def lcMkRatQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  ⟨n, d, hd⟩

/-! ### Core `Int` Rearrangement Lemmas -/

theorem lcInt_mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem lcInt_add_right_comm (a b c : Int) : a + b + c = a + c + b := by
  rw [Int.add_assoc, Int.add_comm b c, ← Int.add_assoc]

theorem lcInt_sub_nonneg_iff (a b : Int) : (0 : Int) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := Int.add_le_add_right h a
    rw [Int.zero_add, Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_le_add_right h (-a)
    rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
    exact h1

theorem lcInt_sub_eq_zero_iff (a b : Int) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a - b + b = 0 + b := congrArg (fun z => z + b) h
    rw [Int.sub_add_cancel, Int.zero_add] at h1
    exact h1
  · intro h
    rw [h, Int.sub_self]

theorem lcInt_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Int.add_le_add_right h (-a)
  rw [Int.add_right_neg] at h1
  have h2 := Int.add_le_add_left h1 (-b)
  rw [Int.add_zero, ← Int.add_assoc, Int.add_left_neg, Int.zero_add] at h2
  exact h2

theorem lcInt_neg_lt_neg {a b : Int} (h : a < b) : -b < -a := by
  have h1 := Int.add_lt_add_right h (-a)
  rw [Int.add_right_neg] at h1
  have h2 := Int.add_lt_add_left h1 (-b)
  rw [Int.add_zero, ← Int.add_assoc, Int.add_left_neg, Int.zero_add] at h2
  exact h2

/-! ### `RatQ` Equivalence, Congruence & Ring Identities -/

theorem lcRatQ_eqv_neg_congr {a b : RatQ} (h : RatQ.eqv a b) :
    RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem lcRatQ_eqv_add_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.add a c) (RatQ.add b d) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) =
       (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    rw [int_mul4 a.num (c.den : Int) (b.den : Int) (d.den : Int), hab]
    rw [int_mul4 b.num (d.den : Int) (a.den : Int) (c.den : Int), Int.mul_comm (d.den : Int) (c.den : Int)]
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    rw [Int.mul_comm (b.den : Int) (d.den : Int),
        int_mul4 c.num (a.den : Int) (d.den : Int) (b.den : Int), hcd]
    rw [Int.mul_comm (a.den : Int) (c.den : Int),
        int_mul4 d.num (b.den : Int) (c.den : Int) (a.den : Int),
        Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [h1, h2]

theorem lcRatQ_eqv_sub_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.sub a c) (RatQ.sub b d) :=
  lcRatQ_eqv_add_congr hab (lcRatQ_eqv_neg_congr hcd)

theorem lcRatQ_eqv_mul_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.mul a c) (RatQ.mul b d) := by
  show (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
       (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [int_mul4 a.num c.num (b.den : Int) (d.den : Int), hab, hcd]
  rw [int_mul4 b.num d.num (a.den : Int) (c.den : Int)]

theorem lcRatQ_le_of_eqv_left {a b c : RatQ} (he : RatQ.eqv a b) (h : RatQ.le a c) :
    RatQ.le b c :=
  RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm he)) h

theorem lcRatQ_le_of_eqv_right {a b c : RatQ} (he : RatQ.eqv b c) (h : RatQ.le a b) :
    RatQ.le a c :=
  RatQ.le_trans h (RatQ.le_of_eqv he)

theorem lcRatQ_lt_of_eqv_left {a b c : RatQ} (he : RatQ.eqv a b) (h : RatQ.lt a c) :
    RatQ.lt b c :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm he)) h

theorem lcRatQ_lt_of_eqv_right {a b c : RatQ} (he : RatQ.eqv b c) (h : RatQ.lt a b) :
    RatQ.lt a c :=
  RatQ.lt_of_lt_of_le h (RatQ.le_of_eqv he)

theorem lcRatQ_add_zero (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem lcRatQ_zero_add (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (lcRatQ_add_zero a)

theorem lcRatQ_add_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
       ((a.den * b.den * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den]
  apply congrArg (fun z => z * ((a.den * (b.den * c.den) : Nat) : Int))
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int)]
  rw [lcInt_mul_right_comm b.num (a.den : Int) (c.den : Int)]
  rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc c.num (b.den : Int) (a.den : Int)]
  rw [Int.add_assoc]

theorem lcRatQ_add_neg_self (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem lcRatQ_sub_self (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  lcRatQ_add_neg_self a

theorem lcRatQ_neg_neg (a : RatQ) : RatQ.eqv (RatQ.neg (RatQ.neg a)) a := by
  show (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem lcRatQ_neg_zero : RatQ.eqv (RatQ.neg RatQ.zero) RatQ.zero := rfl

theorem lcRatQ_neg_add (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  show (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
       ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem lcRatQ_mul_one (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem lcRatQ_one_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (lcRatQ_mul_one a)

theorem lcRatQ_mul_zero (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem lcRatQ_zero_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (lcRatQ_mul_zero a)

theorem lcRatQ_mul_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * ((a.den * b.den * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem lcRatQ_neg_mul (a b : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem lcRatQ_mul_neg (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem lcRatQ_mul_add (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
       ((a.den * b.den * (a.den * c.den) : Nat) : Int) =
       (a.num * b.num * ((a.den * c.den : Nat) : Int) +
        a.num * c.num * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun z => a.num * b.num * z)
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    rw [← Int.mul_assoc (c.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) (c.den : Int)]
    apply congrArg (fun z => (a.den : Int) * (c.den : Int) * z)
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)), Int.mul_assoc]
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg (fun z => a.num * c.num * z)
    rw [← Int.mul_assoc (b.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_comm (b.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) (b.den : Int)]
    apply congrArg (fun z => (a.den : Int) * (b.den : Int) * z)
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int)]
  rw [h1, h2]

theorem lcRatQ_add_mul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  have h1 := RatQ.mul_comm_eqv (RatQ.add a b) c
  have h2 := lcRatQ_mul_add c a b
  have h3 := lcRatQ_eqv_add_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

theorem lcRatQ_mul_sub (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) := by
  have h1 := lcRatQ_mul_add a b (RatQ.neg c)
  have h2 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.mul a b)) (lcRatQ_mul_neg a c)
  exact RatQ.eqv_trans h1 h2

theorem lcRatQ_sub_mul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) := by
  have h1 := lcRatQ_add_mul a (RatQ.neg b) c
  have h2 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.mul a c)) (lcRatQ_neg_mul b c)
  exact RatQ.eqv_trans h1 h2

theorem lcRatQ_add_sub_cancel (a b : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub a b) b) a := by
  have h1 := lcRatQ_add_assoc a (RatQ.neg b) b
  have h2 := RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg b) b) (lcRatQ_add_neg_self b)
  have h3 := lcRatQ_eqv_add_congr (RatQ.eqv_refl a) h2
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h3 (lcRatQ_add_zero a))

theorem lcRatQ_sub_add_cancel_right (a b : RatQ) :
    RatQ.eqv (RatQ.sub (RatQ.add a b) b) a := by
  have h1 := lcRatQ_add_assoc a b (RatQ.neg b)
  have h2 := lcRatQ_eqv_add_congr (RatQ.eqv_refl a) (lcRatQ_add_neg_self b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (lcRatQ_add_zero a))

/-! ### `RatQ` Order & Exact Division Laws -/

theorem lcRatQ_neg_le_neg {a b : RatQ} (h : RatQ.le a b) :
    RatQ.le (RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact lcInt_neg_le_neg h

theorem lcRatQ_sub_le_sub {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.le c d) :
    RatQ.le (RatQ.sub a d) (RatQ.sub b c) :=
  RatQ.add_le_add hab (lcRatQ_neg_le_neg hcd)

theorem lcRatQ_sub_nonneg_iff (a b : RatQ) :
    RatQ.le RatQ.zero (RatQ.sub b a) ↔ RatQ.le a b := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ b.num * (a.den : Int) + (-a.num) * (b.den : Int) ↔
       a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact lcInt_sub_nonneg_iff (a.num * (b.den : Int)) (b.num * (a.den : Int))

theorem lcRatQ_eqv_sub_zero_iff (a b : RatQ) :
    RatQ.eqv (RatQ.sub a b) RatQ.zero ↔ RatQ.eqv a b := by
  constructor
  · intro h
    have h1 : (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((1 : Nat) : Int) =
              0 * ((a.den * b.den : Nat) : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h1
    exact (lcInt_sub_eq_zero_iff _ _).mp h1
  · intro h
    show (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((1 : Nat) : Int) =
         0 * ((a.den * b.den : Nat) : Int)
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul, ← Int.sub_eq_add_neg]
    exact (lcInt_sub_eq_zero_iff _ _).mpr h

theorem lcRatQ_le_of_mul_le_mul_of_pos_right {a b c : RatQ}
    (h : RatQ.le (RatQ.mul a c) (RatQ.mul b c)) (hc : RatQ.lt RatQ.zero c) :
    RatQ.le a b := by
  have hcnum : (0 : Int) < c.num := RatQ.pos_num_of_zero_lt hc
  have hcf : (0 : Int) < c.num * (c.den : Int) :=
    int_mul_pos hcnum (RatQ.den_int_pos c)
  have h' : (a.num * c.num) * ((b.den : Int) * (c.den : Int)) ≤
            (b.num * c.num) * ((a.den : Int) * (c.den : Int)) := by
    have h0 : (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤
              (b.num * c.num) * ((a.den * c.den : Nat) : Int) := h
    rw [Int.natCast_mul, Int.natCast_mul] at h0
    exact h0
  rw [int_mul4 a.num c.num (b.den : Int) (c.den : Int),
      int_mul4 b.num c.num (a.den : Int) (c.den : Int)] at h'
  exact int_le_of_mul_le_mul_right h' hcf

theorem lcRatQ_divPos_mul_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbnum : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have htonat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show (a.num * (b.den : Int) * b.num) * (a.den : Int) =
       a.num * ((a.den * b.num.toNat * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, htonat]
  rw [Int.mul_assoc a.num (b.den : Int) b.num, Int.mul_comm (b.den : Int) b.num]
  rw [Int.mul_assoc a.num (b.num * (b.den : Int)) (a.den : Int)]
  rw [Int.mul_comm (b.num * (b.den : Int)) (a.den : Int)]
  rw [← Int.mul_assoc (a.den : Int) b.num (b.den : Int)]

theorem lcRatQ_mul_divPos_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul b (RatQ.divPos a b hb)) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv b (RatQ.divPos a b hb)) (lcRatQ_divPos_mul_cancel a b hb)

theorem lcRatQ_divPos_eqv_iff (a b t : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.divPos a b hb) t ↔ RatQ.eqv a (RatQ.mul t b) := by
  constructor
  · intro h
    have hmul := lcRatQ_eqv_mul_congr h (RatQ.eqv_refl b)
    exact RatQ.eqv_trans (RatQ.eqv_symm (lcRatQ_divPos_mul_cancel a b hb)) hmul
  · intro h
    have h1 : RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) (RatQ.mul t b) :=
      RatQ.eqv_trans (lcRatQ_divPos_mul_cancel a b hb) h
    exact RatQ.le_antisymm_eqv
      (lcRatQ_le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv h1) hb)
      (lcRatQ_le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv (RatQ.eqv_symm h1)) hb)

theorem lcRatQ_divPos_le_iff (a b t : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (RatQ.divPos a b hb) t ↔ RatQ.le a (RatQ.mul t b) := by
  have hbnn : RatQ.le RatQ.zero b := Int.le_of_lt hb
  constructor
  · intro h
    have hm := RatQ.mul_le_mul_of_nonneg_right h hbnn
    exact lcRatQ_le_of_eqv_left (lcRatQ_divPos_mul_cancel a b hb) hm
  · intro h
    have h' := lcRatQ_le_of_eqv_left (RatQ.eqv_symm (lcRatQ_divPos_mul_cancel a b hb)) h
    exact lcRatQ_le_of_mul_le_mul_of_pos_right h' hb

theorem lcRatQ_le_divPos_iff (a b t : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le t (RatQ.divPos a b hb) ↔ RatQ.le (RatQ.mul t b) a := by
  have hbnn : RatQ.le RatQ.zero b := Int.le_of_lt hb
  constructor
  · intro h
    have hm := RatQ.mul_le_mul_of_nonneg_right h hbnn
    exact lcRatQ_le_of_eqv_right (lcRatQ_divPos_mul_cancel a b hb) hm
  · intro h
    have h' := lcRatQ_le_of_eqv_right (RatQ.eqv_symm (lcRatQ_divPos_mul_cancel a b hb)) h
    exact lcRatQ_le_of_mul_le_mul_of_pos_right h' hb

theorem lcRatQ_divPos_nonneg {a b : RatQ} (ha : RatQ.le RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le RatQ.zero (RatQ.divPos a b hb) := by
  rw [lcRatQ_le_divPos_iff a b RatQ.zero hb]
  exact lcRatQ_le_of_eqv_left (RatQ.eqv_symm (lcRatQ_zero_mul b)) ha

theorem lcRatQ_neg_one_mul (a : RatQ) : RatQ.eqv (RatQ.mul (RatQ.neg RatQ.one) a) (RatQ.neg a) :=
  RatQ.eqv_trans (lcRatQ_neg_mul RatQ.one a) (lcRatQ_eqv_neg_congr (lcRatQ_one_mul a))

theorem lcRatQ_eqv_zero_of_mul_eqv_zero_right {a b : RatQ}
    (h : RatQ.eqv (RatQ.mul a b) RatQ.zero) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv a RatQ.zero := by
  have h1 : RatQ.eqv (RatQ.mul a b) (RatQ.mul RatQ.zero b) :=
    RatQ.eqv_trans h (RatQ.eqv_symm (lcRatQ_zero_mul b))
  exact RatQ.le_antisymm_eqv
    (lcRatQ_le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv h1) hb)
    (lcRatQ_le_of_mul_le_mul_of_pos_right (RatQ.le_of_eqv (RatQ.eqv_symm h1)) hb)

theorem lcRatQ_lt_le_false {a b : RatQ} (hlt : RatQ.lt a b) (hle : RatQ.le b a) : False := by
  have h1 : a.num * (b.den : Int) < b.num * (a.den : Int) := hlt
  have h2 : b.num * (a.den : Int) ≤ a.num * (b.den : Int) := hle
  exact Int.not_lt.mpr h2 h1

theorem lcRatQ_zero_of_mul_gt_self {c x : RatQ}
    (hc : RatQ.lt RatQ.one c) (hxnn : RatQ.le RatQ.zero x) (hle : RatQ.le (RatQ.mul c x) x) :
    RatQ.eqv x RatQ.zero := by
  cases Int.decLt (0 : Int) x.num with
  | isTrue hpos =>
    have hxpos : RatQ.lt RatQ.zero x := by
      show (0 : Int) * (x.den : Int) < x.num * ((1 : Nat) : Int)
      rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
      exact hpos
    have hle1 : RatQ.le (RatQ.mul c x) (RatQ.mul RatQ.one x) :=
      lcRatQ_le_of_eqv_right (RatQ.eqv_symm (lcRatQ_one_mul x)) hle
    have hcle1 : RatQ.le c RatQ.one := lcRatQ_le_of_mul_le_mul_of_pos_right hle1 hxpos
    exact False.elim (lcRatQ_lt_le_false hc hcle1)
  | isFalse hnotpos =>
    have hxle0 : x.num ≤ (0 : Int) := Int.not_lt.mp hnotpos
    have hxge0 : (0 : Int) ≤ x.num := (RatQ.zero_le_iff x).mp hxnn
    have hxeq0 : x.num = 0 := Int.le_antisymm hxle0 hxge0
    show x.num * ((1 : Nat) : Int) = 0 * (x.den : Int)
    rw [hxeq0, Int.zero_mul, Int.zero_mul]

end LateCert.RatQAlgebra
