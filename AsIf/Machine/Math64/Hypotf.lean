import AsIf.Machine.Math64.HypotPublic

/-!
What the proofs of `as_if_hypotf_cr` on both machines share. The code reads the bits of the root
before it knows that it is no NaN. The machine can give any NaN there, and the result does not
depend on it: the exponent of each NaN takes the way of the special arguments. The contract is in
`Hypot.lean`.
-/

namespace AsIf.Machine.Math64.Hypotf

open AsIf.Machine.Sym AsIf.Math64 AsIf.Machine.Range

/-! ### The function -/

/-- The correction of the root `r`, where `d` is `r * r` without the larger square. -/
def step (r low d : W64) : W64 :=
  cond (r &&& 0xfffffff#64 == 0#64) (cond (dlt d low) (r + 1#64) (cond (dlt low d) (r - 1#64) r)) r

theorem number {x y : W} : let a := dmul (f2d x) (f2d x)
    let b := dmul (f2d y) (f2d y)
    let r := dsqrt (dadd a b)
    BitVec.ult r 0x7ff0000000000000#64 = true → as_if_hypotf_cr x y =
      d2f (step r (cond (dlt a b) a b) (dsub (dmul r r) (cond (dlt a b) b a))) := by
  intro a b r h
  have k : BitVec.ule 0x7ff0000000000000#64 r = false := by
    rw [BitVec.ult, decide_eq_true_iff] at h
    rw [BitVec.ule, decide_eq_false_iff_not]
    exact Nat.not_le.mpr h
  unfold as_if_hypotf_cr
  dsimp only
  change cond (BitVec.ule _ r) _ _ = _
  rw [k, Bool.cond_false]
  rfl

theorem special {x y : W}
    (h : BitVec.ult (dsqrt (dadd (dmul (f2d x) (f2d x)) (dmul (f2d y) (f2d y))))
      0x7ff0000000000000#64 = false) : as_if_hypotf_cr x y =
      cond (x &&& 0x7fffffff#32 == 0x7f800000#32) 0x7f800000#32
        (cond (y &&& 0x7fffffff#32 == 0x7f800000#32) 0x7f800000#32 (fadd x y)) := by
  have k : BitVec.ule 0x7ff0000000000000#64
      (dsqrt (dadd (dmul (f2d x) (f2d x)) (dmul (f2d y) (f2d y)))) = true := by
    rw [BitVec.ult, decide_eq_false_iff_not] at h
    rw [BitVec.ule, decide_eq_true_iff]
    exact Nat.not_lt.mp h
  unfold as_if_hypotf_cr
  dsimp only
  rw [k, Bool.cond_true]

variable {r low d u : W64}

theorem step_none (z : (r &&& 0xfffffff#64 == 0#64) = false) : step r low d = r := by
  unfold step; rw [z, Bool.cond_false]
theorem step_up (z : (r &&& 0xfffffff#64 == 0#64) = true) (p : dlt d low = true) :
    step r low d = r + 1#64 := by
  unfold step; rw [z, p, Bool.cond_true, Bool.cond_true]
theorem step_down (z : (r &&& 0xfffffff#64 == 0#64) = true) (p : dlt d low = false)
    (q : dlt low d = true) : step r low d = r - 1#64 := by
  unfold step; rw [z, p, q, Bool.cond_true, Bool.cond_false, Bool.cond_true]
theorem step_stay (z : (r &&& 0xfffffff#64 == 0#64) = true) (p : dlt d low = false)
    (q : dlt low d = false) : step r low d = r := by
  unfold step; rw [z, p, q, Bool.cond_true, Bool.cond_false, Bool.cond_false]

/-! ### The word of the machine -/

theorem nan_large {a : W64} (h : isNaN64 a = true) :
    BitVec.ult a 0x7ff0000000000000#64 = false := by
  have h : 0x7ff0000000000000 < a.toNat % 2^63 := of_decide_eq_true h
  rw [BitVec.ult, decide_eq_false_iff_not,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  omega

/-- On the way of the numbers the word is the root. -/
theorem same_number (s : Tag.d.Same u r) (h : BitVec.ult (u >>> 52) 0x7ff#64 = true) : u = r := by
  rcases s with s | ⟨n, -⟩
  · exact s
  · rw [Hypot.exponent_test, nan_large n] at h; cases h

theorem same_special (s : Tag.d.Same u r) (h : BitVec.ult (u >>> 52) 0x7ff#64 = false) :
    BitVec.ult r 0x7ff0000000000000#64 = false := by
  rcases s with rfl | ⟨-, n⟩
  · rwa [Hypot.exponent_test] at h
  · exact nan_large n

/-! ### The tests of the two machines -/

theorem and_mask (x : W) : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2^31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem infinite_x86 (x : W64) : (x &&& 0x7fffffff#64 == 0x7f800000#64) =
    (lo x &&& 0x7fffffff#32 == 0x7f800000#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, and_mask,
    lo_toNat, BitVec.toNat_and, show (0x7fffffff#64).toNat = 2^31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0x7f800000#64).toNat = 0x7f800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  omega
theorem infinite_arm (x : W) : (x <<< 1 == 0xff000000#32) =
    (x &&& 0x7fffffff#32 == 0x7f800000#32) := by
  have := x.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, and_mask,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (0xff000000#32).toNat = 0xff000000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  omega

theorem low_bits (u : W64) : (u <<< 36 == 0#64) = (u &&& 0xfffffff#64 == 0#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and,
    show (0xfffffff#64).toNat = 2^28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0#64).toNat = 0 from rfl]
  omega

/-- AArch64 sets the lowest bit. -/
theorem or_one {u : W64} (z : (u &&& 0xfffffff#64 == 0#64) = true) : u ||| 1#64 = u + 1#64 := by
  refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
  rw [show (1#64 : W64) = 0xfffffff#64 &&& 1#64 from rfl, ← BitVec.and_assoc, beq_iff_eq.mp z,
    BitVec.zero_and]

/-- "Below or equal, or no order", as x86 tests it after `ucomisd`. -/
theorem jump_x86 (a b : W64) : (!dle a b || !(dlt b a || dlt a b)) = !dlt a b := by
  have key : ∀ x w : Nat, (!decide (0 < x ∧ x ≤ w) || !(decide (0 < w ∧ w < x) ||
      decide (0 < x ∧ x < w))) = !decide (0 < x ∧ x < w) := by
    intro x w
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  exact key (Ordered.word Float64.F a.toNat) (Ordered.word Float64.F b.toNat)

theorem nan_word (a : W64) : isNaN64 a = decide (Ordered.word Float64.F a.toNat = 0) := by
  cases e : isNaN64 a with
  | true => exact (decide_eq_true (order_nan e)).symm
  | false => exact (decide_eq_false (Nat.ne_of_gt (order_pos e))).symm

/-- "Greater", as AArch64 tests it after `fcmp`. -/
theorem greater_arm (a b : W64) :
    (!deq a b && (dlt a b == (isNaN64 a || isNaN64 b))) = dlt b a := by
  have iff (p q : Prop) [Decidable p] [Decidable q] :
      (decide p == decide q) = decide (p ↔ q) := by
    by_cases a : p <;> by_cases b : q <;> simp [a, b]
  have key : ∀ x w : Nat, (!decide (0 < x ∧ x = w) && (decide (0 < x ∧ x < w) ==
      (decide (x = 0) || decide (w = 0)))) = decide (0 < w ∧ w < x) := by
    intro x w
    rw [← Bool.decide_or, iff, ← decide_not, ← Bool.decide_and, decide_eq_decide]
    omega
  rw [nan_word, nan_word]
  exact key (Ordered.word Float64.F a.toNat) (Ordered.word Float64.F b.toNat)

end AsIf.Machine.Math64.Hypotf
