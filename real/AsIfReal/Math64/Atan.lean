import AsIfReal.Math64.ArcResult
import AsIf.Math64.Source.Atan

/-!
**`as_if_atan_cr` rounds `arctan x` correctly for every binary64 `x`**: `atan_correct` for the
finite ones but the zeros, `atan_zeros`, and `atan_special` for the infinities and NaNs, with
`atan_infinite` for the rounding of `π/2`.
-/

namespace AsIfReal.Math64.Atan
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineSign ArcResult
open TrigSide (angleOf)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-- The program for any guess and any last step: with unknown parts, Lean cannot try to evaluate
them. -/
def program (A : W64 → Sguess) (N : ℕ → W64 → W64 → W → W → W64 → Option W64) (fuel : ℕ)
    (x : W64) : Option W64 :=
  let u : W64 := dabs x
  let sign : W64 := x &&& 0x8000000000000000#64
  cond (BitVec.ule 0x4370000000000000#64 u)
    (cond (BitVec.ult 0x7ff0000000000000#64 u) (some (dadd x x))
      (some (sign ||| 0x3ff921fb54442d18#64))) <|
  cond (BitVec.ult u 0x3e40000000000000#64) (some x) <|
  let r : Sguess := A u
  cond (r.sure != 0#32) (some (sign ||| r.c)) <|
  match N fuel ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) 0x10000000000000#64
      (BitVec.setWidth 32 (u >>> 52) - 1023#32) 0#32 r.c with
  | none => none
  | some c => some (sign ||| c)

theorem program_eq (fuel : ℕ) (x : W64) : as_if_atan_cr fuel x =
    program (fun u => asif_m64_dd_near (asif_m64_atan_word u) 67#32) asif_m64_atan2_near fuel x :=
  rfl

variable {A : W64 → Sguess} {N : ℕ → W64 → W64 → W → W → W64 → Option W64} {fuel : ℕ}

theorem large_test (x : W64) : BitVec.ule 0x4370000000000000#64 (dabs x) = true ↔
    0x4370000000000000 ≤ x.toNat % 2^63 := by
  rw [BitVec.ule_iff_toNat_le, dabs_toNat]; rfl

theorem nan_test (x : W64) : BitVec.ult 0x7ff0000000000000#64 (dabs x) = true ↔
    0x7ff0000000000000 < x.toNat % 2^63 := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, dabs_toNat]; rfl

theorem small_test (x : W64) : BitVec.ult (dabs x) 0x3e40000000000000#64 = true ↔
    x.toNat % 2^63 < 0x3e40000000000000 := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, dabs_toNat]; rfl

theorem program_nan (h : 0x7ff0000000000000 < x.toNat % 2^63) :
    program A N fuel x = some 0x7ff8000000000000#64 := by
  simp only [program, (large_test x).mpr (by omega), (nan_test x).mpr h, Bool.cond_true,
    dadd_nan h]

theorem program_large (h : 0x4370000000000000 ≤ x.toNat % 2^63)
    (n : x.toNat % 2^63 ≤ 0x7ff0000000000000) :
    program A N fuel x = some ((x &&& 0x8000000000000000#64) ||| 0x3ff921fb54442d18#64) := by
  simp only [program, (large_test x).mpr h,
    Bool.eq_false_iff.mpr (mt (nan_test x).mp (not_lt.mpr n)), Bool.cond_true, Bool.cond_false]

theorem program_small (h : x.toNat % 2^63 < 0x3e40000000000000) :
    program A N fuel x = some x := by
  simp only [program, Bool.eq_false_iff.mpr (mt (large_test x).mp (by omega)),
    (small_test x).mpr h, Bool.cond_true, Bool.cond_false]

theorem program_middle {r : Sguess} {y : W64} (h : ¬ 0x4370000000000000 ≤ x.toNat % 2^63)
    (s : ¬ x.toNat % 2^63 < 0x3e40000000000000) (hr : A (dabs x) = r)
    (cases : (r.sure ≠ 0#32 ∧ y = r.c) ∨ (r.sure = 0#32 ∧
      N fuel ((dabs x &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) 0x10000000000000#64
        (BitVec.setWidth 32 (dabs x >>> 52) - 1023#32) 0#32 r.c = some y)) :
    program A N fuel x = some ((x &&& 0x8000000000000000#64) ||| y) := by
  simp only [program, Bool.eq_false_iff.mpr (mt (large_test x).mp h),
    Bool.eq_false_iff.mpr (mt (small_test x).mp s), Bool.cond_false, hr]
  rcases cases with ⟨c, e⟩ | ⟨c, e⟩
  · rw [bne_iff_ne.mpr c, Bool.cond_true, e]
  · rw [c, bne_self_eq_false, Bool.cond_false, e]

/-- Below `2^-27` the arctangent is closer to `x` than to the number before it. -/
theorem small {X : ℝ} (X0 : 0 < X) (X1 : X ≤ 1/2^27) :
    X * (1 - 0.9/2^54) ≤ arctan X ∧ arctan X ≤ X * (1 + 1/2^54) := by
  have k := abs_le.mp (Atan2.series_pos X0.le (X1.trans_lt (by norm_num)) 1)
  simp only [Atan2.ser, Finset.sum_range_succ, Finset.sum_range_zero] at k
  norm_num at k
  have c : X^3 ≤ X * (1/2^54) := by
    calc X^3 = X * X^2 := by ring
      _ ≤ X * (1/2^27)^2 := by gcongr
      _ = _ := by norm_num
  have up : arctan X ≤ X := by
    have := (abs_le.mp (Atan2.lipschitz X 0)).2
    rwa [arctan_zero, sub_zero, sub_zero, abs_of_pos X0] at this
  constructor
  · norm_num at c ⊢
    linarith [k.1]
  · refine up.trans ?_
    have : 0 ≤ X * (1/2^54) := by positivity
    linarith

/-- From `2^56` on the arctangent rounds to the word next to `π/2`. -/
theorem large {X : ℝ} (h : 2^56 ≤ X) : Nearest64 (arctan X) 0x3ff921fb54442d18#64 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) h
  have e := arctan_inv_of_pos X0
  have l := (abs_le.mp (Atan2.lipschitz X⁻¹ 0)).2
  have b : X⁻¹ ≤ 1/2^56 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) h
  rw [arctan_zero, sub_zero, sub_zero, abs_of_pos (inv_pos.mpr X0)] at l
  refine half_pi_near ?_ ((arctan_lt_pi_div_two X).le.trans ?_)
  · have : (1:ℝ)/2^56 ≤ 1.01/2^53 := by norm_num
    linarith
  · have : (0:ℝ) ≤ 1.01/2^55 := by positivity
    linarith

/-- The guess and the last step for `2^-27 ≤ X < 2^56`. -/
theorem middle {u : W64} (lo : 0x3e40000000000000 ≤ u.toNat) (hi : u.toNat < 0x4370000000000000) :
    let r := asif_m64_dd_near (asif_m64_atan_word u) 67#32
    ∃ n y, Nearest64 (arctan (real64 u)) y ∧ ((r.sure ≠ 0#32 ∧ y = r.c) ∨ (r.sure = 0#32 ∧
      ∀ fuel ≥ n, asif_m64_atan2_near fuel ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
        0x10000000000000#64 (BitVec.setWidth 32 (u >>> 52) - 1023#32) 0#32 r.c = some y)) := by
  have u63 : u.toNat < 2^63 := by omega
  have fu : finite u := by
    show u.toNat % 2^63 < 0x7ff0000000000000
    omega
  have um : u.toNat % 2^63 = u.toNat := Nat.mod_eq_of_lt u63
  have pos : |real64 u| = real64 u := by
    rw [abs_of_nonneg]; rw [real64_pos u63]; exact point_nonneg _
  have X0 : 1/2^27 ≤ real64 u := by
    have := power_le_abs (x := u) 996 (by norm_num) (by norm_num) (by omega)
    rw [pos] at this
    exact le_trans (by norm_num) this
  have X1 : real64 u ≤ 2^56 := by
    have := (abs_lt_power (x := u) 1079 (by norm_num) (by norm_num) (by omega)).le
    rw [pos] at this
    exact this.trans (by norm_num)
  have V0 : 1/2^100 ≤ arctan (real64 u) :=
    le_trans (le_trans (by norm_num) (AtanPoint.half_le (by positivity) (by norm_num)))
      (arctan_strictMono.monotone X0)
  have V2 : arctan (real64 u) < 2 := (arctan_lt_pi_div_two _).trans (by linarith [pi_lt_four])
  have right := guess_right (atan_word_spec fu (le_trans (by norm_num) X0) X1) V0 (by linarith)
  dsimp only
  generalize asif_m64_dd_near (asif_m64_atan_word u) 67#32 = r at right ⊢
  obtain ⟨sure, unsure⟩ := right
  by_cases s : r.sure = 0#32
  · obtain ⟨-, l, h⟩ := unsure s
    obtain ⟨m0, m1, val, en⟩ := fields u63 (by omega)
    generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
    generalize BitVec.setWidth 32 (u >>> 52) = e at *
    have kn : (e - 1023#32).toInt = ((u.toNat/2^52 : ℕ) : ℤ) - 1023 := by
      have c := BitVec.toInt_eq_toNat_cond (e - 1023#32)
      rw [BitVec.toNat_sub, show (1023#32 : W).toNat = 1023 from rfl, en] at c
      split at c <;> omega
    have angle : angleOf false ((m.toNat:ℝ) * 2^(e - 1023#32).toInt)
        (0x10000000000000#64 : W64).toNat = arctan (real64 u) := by
      show arctan _ = _
      congr 1
      rw [kn, val, show (0x10000000000000#64 : W64).toNat = 2^52 from rfl, Nat.cast_pow,
        Nat.cast_ofNat, mul_div_assoc, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
      congr 2
      push_cast
      ring
    have code := code_below 1024 (by norm_num) (by norm_num) l (V2.le.trans_eq (by norm_num))
    have cp : cut .binary64 r.c.toNat < π := by
      refine (cut_lt_point code).trans_le ?_
      rw [power_point (by norm_num) (by norm_num)]
      exact le_trans (by norm_num) pi_gt_three.le
    obtain ⟨y, near, -, n, all⟩ := atan2_near_spec (m := m) (d := 0x10000000000000#64) (c := r.c)
      (k := e - 1023#32) m0 m1 (by decide) (by decide) (by omega) (by omega) false
      (by rw [angle]; exact l) (by rw [angle]; exact h) cp
    rw [angle] at near
    exact ⟨n, y, near, .inr ⟨s, fun fuel hf => all fuel hf⟩⟩
  · exact ⟨0, r.c, sure s, .inl ⟨s, rfl⟩⟩

/-- **`as_if_atan_cr` returns the rounding of `arctan x`** for every finite `x` but the zeros, for
every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.atan_correct (fx : finite x) (nz : real64 x ≠ 0) :
    ∃ n y, Rounds64 (arctan (real64 x)) y ∧ ∀ fuel ≥ n, as_if_atan_cr fuel x = some y := by
  obtain ⟨m0, m1⟩ := magnitude_range fx nz
  have X0 := magnitude_pos m0
  simp only [program_eq]
  by_cases b : 0x4370000000000000 ≤ x.toNat % 2^63
  · refine ⟨0, _, odd_result arctan_neg (arctan_pos.mpr X0) (large ?_),
      fun _ _ => program_large b m1.le⟩
    exact le_trans (by norm_num) (power_le_abs 1079 (by norm_num) (by norm_num) (by omega))
  by_cases s : x.toNat % 2^63 < 0x3e40000000000000
  · have X1 : |real64 x| ≤ 1/2^27 :=
      (abs_lt_power 996 (by norm_num) (by norm_num) (by omega)).le.trans (by norm_num)
    obtain ⟨lo, up⟩ := small X0 X1
    exact ⟨0, x, self_result arctan_neg fx m0 lo up, fun _ _ => program_small s⟩
  · obtain ⟨n, y, near, cases⟩ := middle (u := dabs x) (by rw [dabs_toNat]; omega)
      (by rw [dabs_toNat]; omega)
    rw [real64_dabs] at near
    exact ⟨n, _, odd_result arctan_neg (arctan_pos.mpr X0) near, fun fuel hf =>
      program_middle b s rfl (cases.imp_right fun h => ⟨h.1, h.2 fuel hf⟩)⟩

/-- A zero gives itself: `arctan 0 = 0` and `arctan(-0) = -0`. -/
theorem _root_.AsIfReal.Math64.atan_zeros (fuel : ℕ) (h : real64 x = 0) :
    as_if_atan_cr fuel x = some x := by
  rw [program_eq]
  refine program_small ?_
  rcases zero_words h with e | e <;> rw [e] <;> decide

/-- The infinities give `π/2` and `-π/2` rounded. -/
theorem _root_.AsIfReal.Math64.atan_infinite (fuel : ℕ) :
    as_if_atan_cr fuel 0x7ff0000000000000#64 = some 0x3ff921fb54442d18#64 ∧
      as_if_atan_cr fuel 0xfff0000000000000#64 = some 0xbff921fb54442d18#64 ∧
        Rounds64 (π/2) 0x3ff921fb54442d18#64 ∧ Rounds64 (-(π/2)) 0xbff921fb54442d18#64 := by
  have near : Nearest64 (π/2) 0x3ff921fb54442d18#64 :=
    half_pi_near (sub_le_self _ (by positivity)) (le_add_of_nonneg_right (by positivity))
  refine ⟨?_, ?_, signed pi_div_two_pos near false, signed pi_div_two_pos near true⟩
  · rw [program_eq, program_large (by decide) (by decide)]; rfl
  · rw [program_eq, program_large (by decide) (by decide)]; rfl

/-- A NaN gives the NaN of the model. -/
theorem nan (fuel : ℕ) (h : 0x7ff0000000000000 < x.toNat % 2^63) :
    as_if_atan_cr fuel x = some 0x7ff8000000000000#64 := by
  rw [program_eq, program_nan h]

/-- The infinities give `π/2` and `-π/2` rounded, and a NaN gives the NaN of the model. -/
theorem _root_.AsIfReal.Math64.atan_special (fuel : ℕ) (h : ¬ finite x) :
    as_if_atan_cr fuel x = some (if x = 0x7ff0000000000000#64 then 0x3ff921fb54442d18#64
      else if x = 0xfff0000000000000#64 then 0xbff921fb54442d18#64
      else 0x7ff8000000000000#64) := by
  have h : ¬ x.toNat % 2^63 < 0x7ff0000000000000 := h
  by_cases p : x = 0x7ff0000000000000#64
  · rw [ite_eq_left p, p]; exact (atan_infinite fuel).1
  by_cases n : x = 0xfff0000000000000#64
  · rw [ite_eq_right p, ite_eq_left n, n]; exact (atan_infinite fuel).2.1
  rw [ite_eq_right p, ite_eq_right n]
  refine nan fuel ?_
  have p : x.toNat ≠ 0x7ff0000000000000 := fun e => p (BitVec.eq_of_toNat_eq e)
  have n : x.toNat ≠ 0xfff0000000000000 := fun e => n (BitVec.eq_of_toNat_eq e)
  have l := x.isLt
  omega

end AsIfReal.Math64.Atan
