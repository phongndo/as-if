import AsIfReal.Log1pDivCases
import AsIf.MathCore.Log1pDivAll
import AsIf.MathCore.Log1pDivTable

/-! Correct rounding of `as_if_log1p_div_xf_cr`: `log(1 + x)/x`, and 1 at 0. -/

namespace AsIfReal.Log1pDiv
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Softsign
open AsIf.Log1pDiv
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W} {E m : ℕ} {neg : Bool}

/-- The check of one result. -/
theorem right_correct {y : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) (side : x.toNat < 0xbf800000)
    (h : rightAt x y.toNat = true) : Nearest (quot (real x)) y := by
  have f := field_of lo hi side
  unfold rightAt at h
  rw [forceNat_eq, forceNat_eq, Bool.and_eq_true, forceNat_eq] at h
  rw [f.arg]
  refine point_nearest (make_makes _ _ _ _ _) h.2 ?_ f.dom
  rw [div_mul_cancel₀ _ (by positivity)]; push_cast; rfl

/-- One run: its sweep, and the inputs that it skips. -/
theorem run_correct {d : Run} (ok : d.Ok) (fit : d.fits = true) (f : Field x d.E d.neg m) (lo : d.r.lo ≤ m) (hi : (m : ℤ) < d.r.hi)
    (soft : x ∉ hardWords) : Nearest (quot (real x)) (outcome x) := by
  have lt := f.lt; have e1 := f.e1; have e2 := f.e2; have m1 := f.m1; have m2 := f.m2
  unfold Run.fits at fit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨sound, unit⟩, l0⟩, l1⟩, l2⟩, -⟩, -⟩, en⟩ := fit
  have unit := Nat.eq_of_beq_eq_true unit
  have side : x.toNat < 0xbf800000 := by
    have c := f.code; have s := f.side
    cases n : d.neg
    · rw [n, cond_f] at c; omega
    · rw [n, cond_t] at c; have := s n; omega
  obtain ⟨j, hj⟩ : ∃ j, j = ((m : ℤ) - d.r.lo).toNat := ⟨_, rfl⟩
  by_cases s : j ∈ d.r.skip
  · -- A listed input.
    have p := ok.2
    unfold Run.points at p
    rw [List.drop_zero, List.take_length] at p
    have p := List.all_eq_true.mp p j s
    rw [Bool.or_eq_true, decide_eq_true_eq, show d.r.lo.toNat + j = m by omega, ← f.word] at p
    have p := p.resolve_left (by omega)
    unfold pointOk at p
    rw [Bool.or_eq_true, List.contains_iff_mem] at p
    exact right_correct (by omega) (by omega) side (outcomeF_sound (p.resolve_left soft))
  · have far := span_far (make_makes d.E d.neg d.c d.r.n d.l) sound ok.1 (s := (m : ℤ)) lo hi (by rw [← hj]; exact s)
      (X := (m:ℝ)/2^(unitOf d.E)) (by rw [unit, div_mul_cancel₀ _ (by positivity)]; push_cast; rfl) f.dom
    obtain ⟨V, N, near⟩ := outcome_near f (show d.r.lo.toNat ≤ m by omega) (show m ≤ (d.r.hi-1).toNat by omega) en
    rw [← f.arg] at far
    exact nearest_of_far N near far.2

/-- The arithmetic outside the table. -/
theorem outcome_correct (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) (side : x.toNat < 0xbf800000)
    (soft : x ∉ hardWords) : Nearest (quot (real x)) (outcome x) := by
  have f := field_of lo hi side
  have e1 := f.e1; have e2 := f.e2; have s := f.side
  obtain ⟨d, ok, fit, eE, en, a, b⟩ : ∃ d : Run, d.Ok ∧ d.fits = true ∧ d.E = x.toNat % 2^31/2^23 ∧ d.neg = Nat.ble (2^31) x.toNat ∧
      d.r.lo ≤ ((2^23 + x.toNat % 2^23 : ℕ) : ℤ) ∧ ((2^23 + x.toNat % 2^23 : ℕ) : ℤ) < d.r.hi := by
    cases n : Nat.ble (2^31) x.toNat
    · obtain ⟨l, hl, d, hd, p⟩ := rows_spec above_rows e1 (by omega) f.m1 f.m2
      exact ⟨d, above_ok l hl d hd, p⟩
    · obtain ⟨l, hl, d, hd, p⟩ := rows_spec below_rows e1 (by have := s n; omega) f.m1 f.m2
      exact ⟨d, below_ok l hl d hd, p⟩
  rw [← eE, ← en] at f
  exact run_correct ok fit f a b soft

/-- Below `2^-25` the function rounds to 1. -/
theorem tiny_correct (h : x.toNat % 2^31 < 0x33000000) (x0 : real x ≠ 0) : Nearest (quot (real x)) 0x3f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) < 2^124 := by
    have := value_strict h
    rwa [show value AsIf.EFT.Lane.F.n 0x33000000 = 2^124 by decide +kernel] at this
  have size : |real x| = (value AsIf.EFT.Lane.F.n (x.toNat % 2^31) : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, abs_int]; congr 2; have := (val_code x).1; omega
  have hi : |real x| < 1/2^25 := by
    rw [size, div_lt_div_iff₀ T (by positivity)]
    have : (value AsIf.EFT.Lane.F.n (x.toNat % 2^31) : ℝ) < ((2^124 : ℕ) : ℝ) := Nat.cast_lt.mpr v
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    calc _ < (2:ℝ)^124*2^25 := by gcongr
      _ = _ := by norm_num
  have p := abs_lt.mp hi
  have x1 : -1 < real x := by have : (1:ℝ)/2^25 < 1 := by norm_num
                              linarith [p.1]
  refine nearest_one ?_ ?_
  · -- `log(1+x)/x` is at least `1/(1+x)` for positive `x`, and at least 1 for negative `x`.
    rcases lt_or_gt_of_ne x0 with n | q
    · have : 1 ≤ quot (real x) := by
        unfold quot; rw [le_div_iff_of_neg n]
        linarith [log_le_sub_one_of_pos (show 0 < 1 + real x by linarith)]
      have : (0:ℝ) < 1/2^25 := by positivity
      linarith
    · unfold quot
      rw [lt_div_iff₀ q]
      have a := one_sub_inv_le_log_of_pos (show 0 < 1 + real x by linarith)
      have ne : 1 + real x ≠ 0 := (show 0 < 1 + real x by linarith).ne'
      have e : 1 - (1 + real x)⁻¹ = real x/(1 + real x) := by field_simp; ring
      have : (1 - 1/2^25)*real x < real x/(1 + real x) := by
        rw [lt_div_iff₀ (by linarith)]
        have : (1 - 1/2^25)*(1 + real x) < 1 := by nlinarith [p.2]
        nlinarith
      linarith
  · rcases lt_or_gt_of_ne x0 with n | q
    · unfold quot
      rw [div_lt_iff_of_neg n]
      have a := one_sub_inv_le_log_of_pos (show 0 < 1 + real x by linarith)
      have ne : 1 + real x ≠ 0 := (show 0 < 1 + real x by linarith).ne'
      have e : 1 - (1 + real x)⁻¹ = real x/(1 + real x) := by field_simp; ring
      have : (1 + 1/2^24)*real x < real x/(1 + real x) := by
        rw [lt_div_iff₀ (by linarith)]
        have : 1 < (1 + 1/2^24)*(1 + real x) := by norm_num at p ⊢; linarith [p.1]
        nlinarith
      linarith
    · have : quot (real x) ≤ 1 := by
        unfold quot; rw [div_le_one q]
        linarith [log_le_sub_one_of_pos (show 0 < 1 + real x by linarith)]
      have : (0:ℝ) < 1/2^24 := by positivity
      linarith

/-- **`as_if_log1p_div_xf_cr` is correctly rounded** for every binary32 number above -1. -/
theorem _root_.AsIfReal.log1p_div_xf_correct {x : BitVec 32} (fx : finite x) (x0 : -1 < real x) :
    Nearest (if real x = 0 then 1 else log (1 + real x)/real x) (as_if_log1p_div_xf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have T : (0:ℝ) < 2^149 := by positivity
  have below : x.toNat < 0xbf800000 := by
    by_contra n
    have a : value AsIf.EFT.Lane.F.n 0x3f800000 ≤ value AsIf.EFT.Lane.F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x3f800000 = 2^149 by decide +kernel] at a
    have b := (val_code x).2.2 (by omega)
    have c := (val_code x).1
    have : (val x : ℝ) ≤ ((-2^149 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    unfold real at x0
    rw [lt_div_iff₀ T] at x0
    push_cast at this; linarith
  by_cases tiny : x.toNat % 2^31 < 0x33000000
  · rw [of_tiny tiny below]
    by_cases z : real x = 0
    · rw [ite_eq_left z]; exact nearest_one (by norm_num) (by norm_num)
    · rw [ite_eq_right z]; exact tiny_correct tiny z
  have ne : real x ≠ 0 := by
    have p := (field_of (by omega) f below).mag
    exact abs_pos.mp (by rw [p]; positivity)
  rw [ite_eq_right ne]
  by_cases hard : x ∈ hardWords
  · exact right_correct (by omega) f below (List.all_eq_true.mp entries_ok x hard)
  rw [of_ordinary (by omega) f below hard]
  exact outcome_correct (by omega) f below hard

/-- The other inputs: -1 gives infinity, numbers below -1 and minus infinity give the NaN `0x7fc00000`, infinity gives `+0`, and a NaN `x`
gives the NaN `x + x`. -/
theorem _root_.AsIfReal.log1p_div_xf_special :
    as_if_log1p_div_xf_cr 0xbf800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, 0xbf800000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_log1p_div_xf_cr x = 0x7fc00000#32) ∧
    as_if_log1p_div_xf_cr 0x7f800000#32 = 0x00000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_log1p_div_xf_cr x = fadd x x :=
  ⟨of_minus_one, fun _ h1 h2 => of_below h1 (by omega), of_infinity, fun _ h => of_nan h⟩

end AsIfReal.Log1pDiv
