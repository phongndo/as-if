import AsIf.Machine.Math32.Cases

/-!
Rules for `asif_mc_rto_add3`, which rounds a sum to an odd last bit before the last addition. Both
machines test the bits `0x7ffffffe` of the word at once, and compare with 0 in another way than C.
-/

namespace AsIf.Machine.Rto

open AsIf.MathCore

theorem low_mask (u : W64) :
    (u &&& 0x7ffffffe#64 == 0#64) = (lo u &&& 0x7ffffffe#32 == 0#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
    BitVec.toNat_and, BitVec.toNat_and, lo_toNat]
  have e := Nat.and_mod_two_pow (a := u.toNat) (b := 0x7ffffffe) (n := 32)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)),
    Nat.mod_eq_of_lt (show 0x7ffffffe < 2^32 by decide)] at e
  change u.toNat &&& 0x7ffffffe = 0 ↔ u.toNat % 2^32 &&& 0x7ffffffe = 0
  rw [e]

theorem split_abs (a : W) :
    a &&& 0x7fffffff#32 = a &&& 0x7ffffffe#32 ||| a &&& 1#32 := by
  rw [← BitVec.and_or_distrib_left]; rfl

/-- An even word is 0 or -0 if the other bits are 0. -/
theorem abs_even {a : W} (h : (a &&& 1#32 == 0#32) = true) :
    (a &&& 0x7fffffff#32 == 0#32) = (a &&& 0x7ffffffe#32 == 0#32) := by
  rw [split_abs, eq_of_beq h, BitVec.or_zero]

theorem even_and_abs (a : W) : (a &&& 1#32 == 0#32 && !(a &&& 0x7fffffff#32 == 0#32)) =
    (a &&& 1#32 == 0#32 && !(a &&& 0x7ffffffe#32 == 0#32)) := by
  cases h : a &&& 1#32 == 0#32 with
  | false => rfl
  | true => rw [abs_even h]

theorem gt_of_ge (a b : W) : (!feq a b && fle b a) = flt b a := by by_rank

theorem ge_of_ne {a b : W} (h : feq a b = false) : fle b a = flt b a := by
  rw [← gt_of_ge, h]; rfl

/-- x86-64 tests "no order" with a jump of its own. -/
theorem zero_number : isNaN32 0#32 = false := rfl

/-- x86-64 has a comparison as a mask, and tests one bit of its complement. -/
theorem mask_low (p : Bool) : ~~~(0#32 - bit p) &&& 1#32 = bit (!p) := by cases p <;> rfl

theorem beq_not (a b : Bool) : (a == !b) = !(a == b) := by cases a <;> cases b <;> rfl
theorem true_beq (a : Bool) : (true == a) = a := by cases a <;> rfl
theorem false_beq (a : Bool) : (false == a) = !a := by cases a <;> rfl

/-! ### An even word that is a NaN stays one if its last bit changes -/

theorem even_nan {a : W} (h : isNaN32 a = true) (e : (a &&& 1#32 == 0#32) = true) :
    isNaN32 (a + 1#32) = true ∧ isNaN32 (a - 1#32) = true := by
  have h : 0x7f800000 < a.toNat % 2^31 := of_decide_eq_true h
  have e := congrArg BitVec.toNat (eq_of_beq e)
  rw [BitVec.toNat_and, show (1#32).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0#32).toNat = 0 from rfl] at e
  have lt := a.isLt
  constructor
  · refine decide_eq_true ?_
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]; omega
  · refine decide_eq_true ?_
    rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl]; omega

theorem fadd_nan {a : W} (b : W) (h : isNaN32 a = true) : fadd b a = 0x7fc00000#32 := by
  rw [fadd_eq, see32_nan h, add_nan]; rfl
theorem fadd_nan' {a : W} (b : W) (h : isNaN32 a = true) : fadd a b = 0x7fc00000#32 := by
  rw [fadd_comm, fadd_nan b h]

variable {a : W} (b : W) (h : isNaN32 a = true) (e : (a &&& 1#32 == 0#32) = true)
include h e
theorem fadd_even_nan : fadd b (a + 1#32) = 0x7fc00000#32 := fadd_nan b (even_nan h e).1
theorem fadd_even_nan' : fadd (a + 1#32) b = 0x7fc00000#32 := by rw [fadd_comm, fadd_even_nan b h e]
theorem fadd_odd_nan : fadd b (a - 1#32) = 0x7fc00000#32 := fadd_nan b (even_nan h e).2
theorem fadd_odd_nan' : fadd (a - 1#32) b = 0x7fc00000#32 := by rw [fadd_comm, fadd_odd_nan b h e]
omit h e

/-! ### A comparison with the result of a computation with a NaN -/

theorem nan_left {a b : W} (h : isNaN32 a = true) :
    flt a b = false ∧ fle a b = false ∧ feq a b = false := by
  rw [isNaN32_rank, decide_eq_true_eq] at h
  simp [flt_rank, fle_rank, feq_rank, h]
theorem nan_right {a b : W} (h : isNaN32 b = true) :
    flt a b = false ∧ fle a b = false ∧ feq a b = false := by
  rw [isNaN32_rank, decide_eq_true_eq] at h
  simp only [flt_rank, fle_rank, feq_rank, h, decide_eq_false_iff_not]
  omega

open Lean Meta Cases in
def test (part : Expr → MetaM Expr) (e : Expr) : SimpM Simp.Step := do
  let #[a, b] := e.getAppArgs | return .continue
  if e.hasLooseBVars then return .continue
  let h ← if let some h ← nan? a then mkAppOptM ``nan_left #[a, b, h]
    else if let some h ← nan? b then mkAppOptM ``nan_right #[a, b, h]
    else return .continue
  return .done { expr := mkConst ``Bool.false, proof? := ← part h }

open Lean Meta Cases in
simproc_decl testFlt (flt _ _) := test fun h => mkAppM ``And.left #[h]
open Lean Meta Cases in
simproc_decl testFle (fle _ _) := test fun h => do mkAppM ``And.left #[← mkAppM ``And.right #[h]]
open Lean Meta Cases in
simproc_decl testFeq (feq _ _) := test fun h => do mkAppM ``And.right #[← mkAppM ``And.right #[h]]

end AsIf.Machine.Rto
