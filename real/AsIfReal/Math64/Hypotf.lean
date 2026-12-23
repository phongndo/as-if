import AsIf.Math64.Hypotf
import AsIfReal.Math64.Fmaf

/-!
Correct rounding of `hypotf` of `kernels/math64/hypotf.h` for all 2⁶⁴ pairs of words.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.EFT.Lane

/-- The integer cuts of `Hypot.mag` are the cuts of the real square root, in any format. -/
theorem nearest_root (f : Format) (s : ℕ) :
    Nearest f (√((s:ℝ)/(2^f.q)^2)) (Hypot.mag f s) := by
  obtain ⟨le, cuts⟩ := Hypot.mag_correct f s
  refine ⟨le, fun i hi => (cuts i hi).trans ?_⟩
  have t := two_pow_pos f.q
  have square : cut f i ^ 2 = (midpoint4 f.n i : ℝ)/(4*(2^f.q)^2) := by
    unfold cut midpoint4
    rw [show (2:ℝ)^(f.q+1) = 2^f.q*2 from pow_succ _ _]
    push_cast
    generalize (2:ℝ)^f.q = u at t ⊢
    field_simp
    ring
  have c0 : 0 ≤ cut f i := by unfold cut; positivity
  have v0 : 0 ≤ (s:ℝ)/(2^f.q)^2 := by positivity
  have scale : (s:ℝ)/(2^f.q)^2 = ((4*s : ℕ) : ℝ)/(4*(2^f.q)^2) := by
    push_cast
    generalize (2:ℝ)^f.q = u at t ⊢
    field_simp
  have pos : (0:ℝ) < 4*(2^f.q)^2 := by positivity
  have lt : cut f i < √((s:ℝ)/(2^f.q)^2) ↔ midpoint4 f.n i < 4*s := by
    rw [Real.lt_sqrt c0, square, scale, div_lt_div_iff_of_pos_right pos, Nat.cast_lt]
  have eq : cut f i = √((s:ℝ)/(2^f.q)^2) ↔ midpoint4 f.n i = 4*s := by
    have e : cut f i = √((s:ℝ)/(2^f.q)^2) ↔ cut f i ^ 2 = (s:ℝ)/(2^f.q)^2 :=
      ⟨fun h => by rw [h, Real.sq_sqrt v0], fun h => by rw [← h, Real.sqrt_sq c0]⟩
    rw [e, square, scale, div_left_inj₀ pos.ne', Nat.cast_inj]
  rw [lt, eq]
  rfl

/-- **Every pair of words** gives the exact `hypot` that the vector kernels use. -/
theorem hypotf_eq_hypot (x y : W) : as_if_hypotf_cr x y =
    BitVec.ofNat 32 (Hypot.hypot .binary32 0x7fc00000 x.toNat y.toNat) := Hypotf.eq_hypot x y

theorem val_square (w : W) :
    (val w : ℝ)^2 = ((value Format.binary32.n (w.toNat % 2^31) ^ 2 : ℕ) : ℝ) := by
  unfold val EFT.signedVal
  dsimp only
  split
  · rw [Int.cast_neg, neg_sq, Int.cast_natCast, Nat.cast_pow]
    rfl
  · rw [Int.cast_natCast, Nat.cast_pow]
    rfl

/-- **`hypotf` is correctly rounded** for all finite `x` and `y`: the nearest binary32 number to
`√(x² + y²)`, ties to even, also for subnormal results. It is infinity when the root is at or above
the midpoint that follows the largest number. -/
theorem hypotf_correct {x y : W} (hx : finite x) (hy : finite y) :
    Nearest32 (√(real x ^ 2 + real y ^ 2)) (as_if_hypotf_cr x y) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary32.q := ⟨_, rfl⟩
  have r (w : W) : real w = (val w : ℝ)/2^q := by rw [hq]; rfl
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = value Format.binary32.n (x.toNat % 2^31) ^ 2 +
    value Format.binary32.n (y.toNat % 2^31) ^ 2 := ⟨_, rfl⟩
  have sum : real x ^ 2 + real y ^ 2 = (s:ℝ)/(2^q)^2 := by
    rw [r, r, div_pow, div_pow, ← add_div, val_square, val_square, ← Nat.cast_add, ← hs]
  have code : as_if_hypotf_cr x y = BitVec.ofNat 32 (Hypot.mag .binary32 s) := by
    rw [Hypotf.finite_eq hx hy, hs]
    rfl
  have near := nearest_root .binary32 s
  rw [← hq, ← sum] at near
  have e : (as_if_hypotf_cr x y).toNat = Hypot.mag .binary32 s := by
    rw [code, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt near.1 (by decide))
  unfold Nearest32
  rw [e]
  exact near

/-- Two zeros of any sign give `+0`. -/
theorem hypotf_zero {x y : W} (hx : x.toNat % 2^31 = 0) (hy : y.toNat % 2^31 = 0) :
    as_if_hypotf_cr x y = 0#32 := by
  rw [hypotf_eq_hypot]
  unfold Hypot.hypot
  change BitVec.ofNat 32 (if x.toNat % 2^31 = 0x7f800000 ∨ y.toNat % 2^31 = 0x7f800000 then _ else
    if 0x7f800000 < x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31 then _ else
      Hypot.mag .binary32 (value _ (x.toNat % 2^31) ^ 2 + value _ (y.toNat % 2^31) ^ 2)) = _
  have z : value Format.binary32.n 0 ^ 2 + value Format.binary32.n 0 ^ 2 = 0 := by simp [value]
  rw [hx, hy, ite_eq_right (by omega), ite_eq_right (by omega), z, Hypot.mag_zero]

/-- **Infinities and NaNs.** An infinity of either sign gives `+∞`, also next to a NaN. Otherwise a
NaN gives the NaN `0x7fc00000`. -/
theorem hypotf_special {x y : W} (h : ¬ (finite x ∧ finite y)) :
    as_if_hypotf_cr x y =
      if x.toNat % 2^31 = 0x7f800000 ∨ y.toNat % 2^31 = 0x7f800000 then 0x7f800000#32
      else 0x7fc00000#32 := by
  have h' : ¬ (x.toNat % 2^31 < 0x7f800000 ∧ y.toNat % 2^31 < 0x7f800000) := h
  rw [hypotf_eq_hypot]
  unfold Hypot.hypot
  change BitVec.ofNat 32 (if x.toNat % 2^31 = 0x7f800000 ∨ y.toNat % 2^31 = 0x7f800000 then _ else
    if 0x7f800000 < x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31 then _ else _) = _
  by_cases c : x.toNat % 2^31 = 0x7f800000 ∨ y.toNat % 2^31 = 0x7f800000
  · rw [ite_eq_left c, ite_eq_left c]
    rfl
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_left (by omega)]

end AsIfReal.Math64
