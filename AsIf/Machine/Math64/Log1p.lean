import AsIf.Machine.Proof
import AsIf.Machine.Divisions
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.Log
import AsIf.Machine.Math64.LogExact
import AsIf.Math64.Source.Log1p

/-!
The contracts of the functions behind `as_if_log1p_cr`, for any registers, and what their proofs on
both machines share.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range PowerRound

/-- A finite number above -1, as `as_if_log1p_cr` tests it on the bits. The range is read from the
source: `AsIf/Math64` has no theorem that the operations of the functions behind it are defined. -/
def AboveMinusOne (x : W64) : Prop :=
  (dabs x).toNat < 0x7ff0000000000000 ∧ x.toNat < 0xbff0000000000000

/-- `asif_m64_log1p_dd(x)` for a finite number above -1. -/
def log1p_dd (c : Call) : Callee where
  call := c
  pre
    | [x] => AboveMinusOne x
    | _ => False
  f
    | 0, [x] => (asif_m64_log1p_dd x).hi
    | 1, [x] => (asif_m64_log1p_dd x).lo
    | _, _ => 0#64

/-- `asif_m64_log1p_guess(x)` for a finite number above -1. -/
def log1p_guess (c : Call) : Callee where
  call := c
  pre
    | [x] => AboveMinusOne x
    | _ => False
  f
    | 0, [x] => (asif_m64_log1p_guess x).c
    | 1, [x] => up (asif_m64_log1p_guess x).sure
    | _, _ => 0#64

/-- `asif_m64_log1p_near(minus, u, c)`. -/
noncomputable def log1p_near (c : Call) : Callee where
  call := c
  pre
    | [i, u, c] => Ends fun n => asif_m64_log1p_near n (lo i) u c
    | _ => False
  f
    | 0, [i, u, c] => limit fun n => asif_m64_log1p_near n (lo i) u c
    | _, _ => 0#64

/-! ### `log_dd` -/

/-- The significand and the exponent of the high part. -/
theorem fraction_range (a : W64) :
    2^52 ≤ ((a &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat ∧
      ((a &&& 0xfffffffffffff#64) + 0x10000000000000#64).toNat < 2^53 := by
  have f := Defined.fraction a
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

theorem log_dd_form (a b : W64) :
    let y := asif_m64_ln ⟨(a &&& 0xfffffffffffff#64) + 0x10000000000000#64, a >>> 52 + 51#64⟩
    let t := dadd (ddiv b a) y.lo
    asif_m64_log_dd ⟨a, b⟩ = ⟨dadd y.hi t, dsub t (dsub (dadd y.hi t) y.hi)⟩ := by
  dsimp only [asif_m64_log_dd, asif_m64_fast_two_sum]
  rw [dadd_comm (ddiv b a)]

/-! ### A difference with its operands exchanged -/

section
open Grid Format Fused

/-- The word of an exact sum. -/
def rounded (e : Exact) : W64 :=
  BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000 (e.scale Float64.F.q))

theorem scale_neg (e : Exact) (q : Nat) : e.neg.scale q = (e.scale q).neg := by
  cases e <;> simp only [Exact.scale, Exact.neg, Int.neg_mul]

/-- The sign of an exact sum goes through the rounding, for an operand of an addition. -/
theorem see_rounded_neg (e : Exact) : see (rounded e.neg) = (see (rounded e)).neg := by
  unfold rounded
  rw [scale_neg]
  generalize e.scale Float64.F.q = e
  have key : ∀ e : Exact, see (BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000 e)) =
      Fused.read Float64.F (write Float64.F .nearest 0x7ff8000000000000 e) := fun e => by
    have l : write Float64.F .nearest 0x7ff8000000000000 e < 2^64 :=
      write_bound (f := Float64.F) (by decide) .nearest e
    show Fused.read _ (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]
  rw [key, key]
  cases e with
  | nan => decide +kernel
  | infinity s => cases s <;> decide +kernel
  | finite v z =>
    show Fused.read _ (Float64.F.pack (negative (-v) !z)
        (magnitude _ .nearest (negative (-v) !z) (-v).natAbs)) =
      (Fused.read _ (Float64.F.pack (negative v z)
        (magnitude _ .nearest (negative v z) v.natAbs))).neg
    rw [negative_neg, Int.natAbs_neg, show magnitude Float64.F .nearest (!negative v z) v.natAbs =
      magnitude Float64.F .nearest (negative v z) v.natAbs from rfl]
    have b := Nat.lt_of_le_of_lt (magnitude_bound Float64.F .nearest (negative v z) v.natAbs)
      Float64.F.room
    rw [read_pack _ b, read_pack _ b]
    split
    · rfl
    · split
      · rfl
      · cases negative v z <;> simp [Exact.neg]

/-- The flag for the sign of a zero has no effect on another number. -/
theorem rounded_flag {v : Int} (h : v ≠ 0) (y z : Bool) :
    rounded (.finite v y) = rounded (.finite v z) := by
  have n : v * ((2^Float64.F.q : Nat) : Int) ≠ 0 :=
    Int.mul_ne_zero h (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide))))
  have e : ∀ t, negative (v * ((2^Float64.F.q : Nat) : Int)) t =
      decide (v * ((2^Float64.F.q : Nat) : Int) < 0) := fun t => by
    unfold negative
    rw [decide_eq_false n, Bool.false_and, Bool.or_false]
  unfold rounded Exact.scale write
  dsimp only
  rw [e y, e z]

/-- The two differences are opposite, or both are zeros, whose signs can be the same. -/
theorem exchanged (a b : Exact) :
    rounded (b.add .nearest a.neg) = rounded (a.add .nearest b.neg).neg ∨
      ∃ y z, b.add .nearest a.neg = .finite 0 y ∧ a.add .nearest b.neg = .finite 0 z := by
  cases a with
  | nan => cases b <;> exact .inl rfl
  | infinity s =>
    cases b with
    | nan => exact .inl rfl
    | infinity t => cases s <;> cases t <;> exact .inl rfl
    | finite w y => exact .inl rfl
  | finite v z =>
    cases b with
    | nan => exact .inl rfl
    | infinity t => exact .inl (by simp only [Exact.add, Exact.neg, Bool.not_not])
    | finite w y =>
      by_cases e : w = v
      · subst e
        exact .inr ⟨_, _, by simp only [Exact.add, Exact.neg, Int.add_right_neg]; rfl,
          by simp only [Exact.add, Exact.neg, Int.add_right_neg]; rfl⟩
      · refine .inl ?_
        simp only [Exact.add, Exact.neg]
        rw [show -(v + -w) = w + -v by omega]
        exact rounded_flag (by omega) ..

/-- `1 - (a - b)` is `(b - a) + 1`: the sum with 1 hides the sign of a zero. -/
theorem one_sub (a b : W64) :
    dsub 0x3ff0000000000000#64 (dsub a b) = dadd (dsub b a) 0x3ff0000000000000#64 := by
  have d (a b : W64) : dsub a b = rounded ((see a).add .nearest (see b).neg) := by
    rw [← see_neg]; rfl
  rcases exchanged (see a) (see b) with h | ⟨y, z, h0, h1⟩
  · have e : see (dneg (dsub a b)) = see (dsub b a) := by
      rw [see_neg, d a b, d b a, h, see_rounded_neg]
    exact (dadd_see _ e).2.trans (dadd_comm ..)
  · rw [d a b, d b a, h0, h1]
    cases y <;> cases z <;> decide +kernel

end

/-! ### `log1p_dd` -/

section
variable {x : W64}

theorem AboveMinusOne.key (h : AboveMinusOne x) : -0x3ff0000000000000 < key x ∧ key x < top := by
  obtain ⟨a, b⟩ := h
  rw [abs_toNat] at a
  change _ ∧ _ < (0x7ff0000000000000 : Int)
  rw [key_eq]
  split <;> omega

theorem AboveMinusOne.range (h : AboveMinusOne x) :
    In x (.num (-0x3fefffffffffffff) 0x7fefffffffffffff) := by
  have k := h.key
  change _ ∧ _ < (0x7ff0000000000000 : Int) at k
  refine .of_key (nan_iff.mpr ?_) (by omega) (by omega)
  change (-0x7ff0000000000000 : Int) ≤ _ ∧ _ ≤ (0x7ff0000000000000 : Int)
  omega

/-- What `normalize` and `ln` ask for, for a large number. -/
theorem AboveMinusOne.large (h : AboveMinusOne x) (l : dle 0x71f0000000000000#64 x = true) :
    (0 < x.toNat ∧ x.toNat < 9223372036854775808) ∧
    4503599627370496 ≤ (asif_m64_normalize x).m.toNat ∧
      (asif_m64_normalize x).m.toNat < 9007199254740992 := by
  obtain ⟨-, -, k⟩ := dle_key.mp l
  rw [show Range.key 0x71f0000000000000#64 = 0x71f0000000000000 from by decide +kernel,
    key_eq] at k
  have a := h.1
  rw [abs_toNat] at a
  split at k
  · omega
  · exact ⟨by omega, (Defined.normalize_of_positive (by omega) (by omega)).2⟩

theorem AboveMinusOne.sum (h : AboveMinusOne x) :
    isNaN64 (dadd x 0x3ff0000000000000#64) = false := by
  have := h.range
  num64_range

theorem log1p_large (s : dlt (x &&& 0x7fffffffffffffff#64) 0x3f80000000000000#64 = false)
    (l : dle 0x71f0000000000000#64 x = true) :
    asif_m64_log1p_dd x = asif_m64_ln (asif_m64_normalize x) := by
  unfold asif_m64_log1p_dd
  rw [show dlt (dabs x) _ = _ from s, l]
  rfl

theorem log1p_middle (s : dlt (x &&& 0x7fffffffffffffff#64) 0x3f80000000000000#64 = false)
    (l : dle 0x71f0000000000000#64 x = false) :
    let y := dadd x 0x3ff0000000000000#64
    let b := dadd y 0xbff0000000000000#64
    asif_m64_log1p_dd x =
      asif_m64_log_dd ⟨y, dadd (dsub x b) (dadd (dsub b y) 0x3ff0000000000000#64)⟩ := by
  unfold asif_m64_log1p_dd
  rw [show dlt (dabs x) _ = _ from s, l]
  simp only [Bool.cond_false, asif_m64_two_sum, one_sub]
  simp only [machine_float]

theorem log1p_small (s : dlt (x &&& 0x7fffffffffffffff#64) 0x3f80000000000000#64 = true) :
    let h := dmul x 0xbfe0000000000000#64
    let u := dadd h 0x3ff0000000000000#64
    let p := dmul x u
    let t := dfma x (dfma (dmul x x) (dfma (dmul (dmul x x) (dmul x x))
        (dfma (dmul x x) (dfma x 0xbfb999999999999a#64 0x3fbc71c71c71c71c#64)
          (dfma x 0xbfc0000000000000#64 0x3fc2492492492492#64))
        (dfma (dmul x x) (dfma x 0xbfc5555555555555#64 0x3fc999999999999a#64)
          (dfma x 0xbfd0000000000000#64 0x3fd5555555555555#64)))
      (dsub h (dadd u 0xbff0000000000000#64))) (dfma x u (dneg p))
    asif_m64_log1p_dd x = ⟨dadd p t, dsub t (dsub (dadd p t) p)⟩ := by
  unfold asif_m64_log1p_dd
  rw [show dlt (dabs x) _ = _ from s]
  simp only [Bool.cond_true, asif_m64_dd_norm, asif_m64_dd_mul_d, asif_m64_log1p_ratio,
    asif_m64_ln_tail, asif_m64_two_prod, asif_m64_fast_two_sum, dadd_half, half_dsub]
  simp only [machine_float]

end

/-- The condition "greater or equal" of AArch64 after `fcmp`. -/
theorem at_least (a b : W64) : (dlt a b == (isNaN64 a || isNaN64 b)) = dle b a := by
  rw [Bool.eq_iff_iff, dle_key]
  cases na : isNaN64 a with
  | true =>
    have : dlt a b = false := Bool.eq_false_iff.mpr fun h => by
      rw [(dlt_key.mp h).1] at na; cases na
    simp [this]
  | false =>
    cases nb : isNaN64 b with
    | true =>
      have : dlt a b = false := Bool.eq_false_iff.mpr fun h => by
        rw [(dlt_key.mp h).2.1] at nb; cases nb
      simp [this]
    | false =>
      have l : dlt a b = decide (Range.key a < Range.key b) := by
        rw [Bool.eq_iff_iff, dlt_key, decide_eq_true_eq]; simp only [na, nb, true_and]
      rw [l]
      simp only [Bool.or_false, beq_iff_eq, decide_eq_false_iff_not, true_and]
      omega

end AsIf.Machine.Math64
