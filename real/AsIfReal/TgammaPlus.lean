import AsIfReal.TgammaLoop
import AsIfReal.Expm1
import AsIf.MathCore.TgammaScale

/-!
`asif_tgamma_pos_df` between 1/2 and 43, and the rounding of a scaled pair.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg Softsign AsIfReal.Erf
open AsIfReal.Softplus (Rel rel_word)
open AsIfReal.Sigmoid1 (one_word zero_word)

set_option maxRecDepth 10000

/-- The pair and the number of scalings that `asif_tgamma_pos_df` returns for `y`. -/
def Computes (y : DF) (E : ℝ) : Prop := ∃ m ≤ 3, (asif_tgamma_pos_df y).2 = BitVec.ofNat 32 (64*m) ∧
  Rel (asif_tgamma_pos_df y).1 (Gamma (dv y)/2^(64*m)) E ∧ Exp.Pair (asif_tgamma_pos_df y).1.hi (asif_tgamma_pos_df y).1.lo ∧
  1/2 ≤ Gamma (dv y)/2^(64*m) ∧ Gamma (dv y)/2^(64*m) ≤ 2^64*(1 + 1/2^20)

theorem Computes.mono {y : DF} {E E' : ℝ} (h : Computes y E) (le : E ≤ E') : Computes y E' := by
  obtain ⟨m, a, b, c, d⟩ := h
  exact ⟨m, a, b, c.mono le, d⟩

theorem whole_word {x : W} (fx : finite x) {n : ℕ} (n43 : n < 44) (lo : (n:ℝ) ≤ real x) (hi : real x < n+1) : Whole ⟨x, 0#32⟩ n := by
  have r := rel_word fx
  have z : val 0#32 = 0 := zero_word.2
  have T : (0:ℝ) < 2^149 := by positivity
  have e : dv (⟨x, 0#32⟩ : DF) = real x := by unfold dv; dsimp only; rw [real_zero z, _root_.add_zero]
  refine ⟨r.ok, lo, hi, fun j j1 jn => ?_, by rw [e]; exact lo, by rw [e]; exact hi.le⟩
  dsimp only
  rw [z, Int.add_zero]
  have hj : (j:Int)*2^149 ≤ val x := by
    have : (j:ℝ)*2^149 ≤ val x := by
      have := (show (j:ℝ) ≤ n by exact_mod_cast jn).trans lo
      unfold real at this; rwa [le_div_iff₀ T] at this
    exact_mod_cast this
  refine fits_sub fx hj ?_
  have : (val x : ℝ) ≤ 2^172 := by
    have := hi.le
    unfold real at this; rw [div_le_iff₀ T] at this
    have n' : (n:ℝ) ≤ 43 := by exact_mod_cast (by omega : n ≤ 43)
    refine this.trans ?_
    calc ((n:ℝ)+1)*2^149 ≤ 64*2^149 := by gcongr; linarith
      _ ≤ _ := by norm_num
  exact_mod_cast this

/-- `1*(y + 0)`. -/
theorem first_factor {y : DF} (o : Ok y) (lo : 1/2 ≤ dv y) (hi : dv y ≤ 2) :
    Rel (asif_df_mul ⟨0x3f800000#32, 0#32⟩ (asif_df_add_f y (ofInt 0#32))) (dv y) 6.002 ∧
      (val y.lo = 0 → Rel (asif_df_mul ⟨0x3f800000#32, 0#32⟩ (asif_df_add_f y (ofInt 0#32))) (dv y) 2.002) := by
  obtain ⟨f0, v0⟩ := ofInt_small (j := 0) (by decide)
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl] at f0 v0
  have v0 : val (ofInt 0#32) = 0 := by rw [v0]; norm_num
  have r0 : real (ofInt 0#32) = 0 := real_zero v0
  have one := rel_word one_word.1
  rw [one_word.2] at one
  have sm := o.small
  have b : |real y.hi| ≤ 3 := by
    have := parts_of o
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ dv y)] at this
    norm_num [-abs_nonneg] at *; linarith [this.1]
  have p := shift_pair o f0 (by rw [v0, Int.add_zero]; exact fits o.hi) (b.trans (by norm_num)) (by rw [r0]; norm_num) (.inl (by
    rw [v0, Int.add_zero]
    have T : (0:ℝ) < 2^149 := by positivity
    unfold real at sm
    rw [abs_div, abs_div, abs_int, abs_int, abs_of_pos T, ← mul_div_assoc, div_le_div_iff_of_pos_right T] at sm
    have : ((val y.lo).natAbs : ℝ) ≤ (val y.hi).natAbs := sm.trans (by
      have : (0:ℝ) ≤ (val y.hi).natAbs := Nat.cast_nonneg _
      have a : |(val y.lo : ℝ)| = ((val y.lo).natAbs : ℝ) := abs_int _
      linarith)
    exact_mod_cast this))
  rw [v0, Int.add_zero] at p
  have q := pair_rel p
  have e : ((val y.hi + val y.lo : ℤ) : ℝ)/2^149 = dv y := by unfold dv real; push_cast; ring
  rw [e] at q
  have a : |1*dv y| = dv y := by rw [one_mul, abs_of_pos (by linarith)]
  constructor
  · have := one.mul q (by norm_num) (by norm_num) (by norm_num) (τ := 6.002) (by rw [a]; norm_num; linarith) (by rw [a]; norm_num; linarith) (by norm_num)
    rwa [one_mul] at this
  · intro z
    obtain ⟨s1, s2⟩ := pair_single p (by rw [z, Int.add_zero]; exact fits o.hi)
    have h : real (asif_df_add_f y (ofInt 0#32)).hi = dv y := by unfold real; rw [s1, e]
    have := (mul_word_rel one p.hi p.lo s2 h (by norm_num) (τ := 2.002) (by rw [a]; norm_num; linarith) (by rw [a]; norm_num; linarith) (by norm_num)).1
    rwa [one_mul] at this

theorem gamma_low {Y : ℝ} (lo : 1/2 ≤ Y) (hi : Y ≤ 2) : 1/2 ≤ Gamma Y ∧ Gamma Y ≤ 8/3 := by
  have Y0 : 0 < Y := by linarith
  rcases le_total 1 Y with h | h
  · obtain ⟨a, b⟩ := gamma_two_three (z := Y+1) (by linarith) (by linarith)
    rw [Gamma_add_one Y0.ne'] at a b
    constructor <;> nlinarith
  · obtain ⟨a, b⟩ := gamma_two_three (z := Y+1+1) (by linarith) (by linarith)
    rw [Gamma_add_one (by linarith), Gamma_add_one Y0.ne'] at a b
    have : 3/4 ≤ (Y+1)*Y := by nlinarith
    have : (Y+1)*Y ≤ 2 := by nlinarith
    constructor <;> nlinarith

theorem computes_of {y g : DF} {E : ℝ} (e : asif_tgamma_pos_df y = (g, 0#32)) (r : Rel g (Gamma (dv y)) E) (E1 : E ≤ 2^12) {x : ℤ} (p : Pair x g)
    (lo : 1/2 ≤ Gamma (dv y)) (hi : Gamma (dv y) ≤ 8/3) : Computes y E := by
  refine ⟨0, by decide, by rw [e], ?_, ?_, ?_, ?_⟩
  · rw [e, Nat.mul_zero, pow_zero, div_one]; exact r
  · rw [e]; exact own_word p (Rel.positive r E1 (by linarith))
  · rw [Nat.mul_zero, pow_zero, div_one]; exact lo
  · rw [Nat.mul_zero, pow_zero, div_one]; refine hi.trans (by norm_num)

/-- From 1 to 2. -/
theorem pos_one {y : DF} (w : Whole y 1) : Computes y 20.98 ∧ (val y.lo = 0 → Computes y 16.98) := by
  have ab := w.above
  have be := w.below
  norm_num at ab be
  obtain ⟨po, pe⟩ := w.place le_rfl (by decide)
  obtain ⟨R, -⟩ := core_rel po (by rw [pe]; norm_num; linarith) (by rw [pe]; norm_num; linarith)
  have z : 5/2 + dv (place y 1) = dv y + 1 := by rw [pe]; push_cast; ring
  have Y0 : dv y ≠ 0 := by linarith
  rw [z] at R
  obtain ⟨g1, g2⟩ := gamma_two_three (z := dv y + 1) (by linarith) (by linarith)
  obtain ⟨g3, g4⟩ := gamma_low (Y := dv y) (by linarith) (by linarith)
  have code := pos_code1 (y := y) (floor_small w.ok.hi (n := 1) (by decide) w.lo w.hi)
  have ga : |Gamma (dv y + 1)| = Gamma (dv y + 1) := abs_of_pos (by linarith)
  have da : |dv y| = dv y := abs_of_pos (by linarith)
  have quot : Gamma (dv y + 1)/dv y = Gamma (dv y) := by rw [Gamma_add_one Y0]; field_simp
  obtain ⟨F1, F2⟩ := first_factor w.ok (by linarith) (by linarith)
  constructor
  · obtain ⟨q, x, p⟩ := quot_rel R F1 (by norm_num) (by norm_num) (by rw [da]; norm_num; linarith) (by rw [da]; norm_num; linarith)
      (by rw [ga]; norm_num; linarith) (by rw [ga]; norm_num; linarith) (τ := 20.98) (by norm_num)
    rw [quot] at q
    exact computes_of code q (by norm_num) p g3 g4
  · intro l0
    obtain ⟨q, x, p⟩ := quot_rel R (F2 l0) (by norm_num) (by norm_num) (by rw [da]; norm_num; linarith) (by rw [da]; norm_num; linarith)
      (by rw [ga]; norm_num; linarith) (by rw [ga]; norm_num; linarith) (τ := 16.98) (by norm_num)
    rw [quot] at q
    exact computes_of code q (by norm_num) p g3 g4

/-- From 1/2 to 1. -/
theorem pos_zero {x : W} (fx : finite x) (lo : 1/2 ≤ real x) (hi : real x < 1) : Computes ⟨x, 0#32⟩ 22.98 := by
  have z0 : val 0#32 = 0 := zero_word.2
  have e : dv (⟨x, 0#32⟩ : DF) = real x := by unfold dv; dsimp only; rw [real_zero z0, _root_.add_zero]
  have a : |real x| = real x := abs_of_pos (by linarith)
  -- the argument of the polynomial
  obtain ⟨n1, n2⟩ := neg_int (j := 0) (by decide)
  have n2 : val (fneg (ofInt (BitVec.ofNat 32 0))) = 0 := by rw [n2]; norm_num
  have p := shift_word fx zero_word.1 z0 n1 (by rw [a]; norm_num; linarith) (by rw [real_zero n2]; norm_num)
  rw [n2, Int.add_zero] at p
  obtain ⟨p1, p2⟩ := pair_single p (fits fx)
  have h : real (fneg 0x3f000000#32) = -1/2 := by unfold real; rw [half_word.2]; push_cast; norm_num
  have rx : real (asif_df_add_f ⟨x, 0#32⟩ (fneg (ofInt (BitVec.ofNat 32 0)))).hi = real x := by unfold real; rw [p1]
  have q := shift_word p.hi p.lo p2 half_word.1 (by rw [rx, a]; norm_num; linarith) (by rw [h, abs_le]; constructor <;> norm_num)
  obtain ⟨po, pe⟩ := ok_of_pair q
  have pe : dv (place ⟨x, 0#32⟩ 0) = real x - 1/2 := by
    refine pe.trans ?_
    rw [p1, half_word.2]; unfold real; push_cast; norm_num; ring
  obtain ⟨R, -⟩ := core_rel (t := place ⟨x, 0#32⟩ 0) po (by rw [pe]; linarith) (by rw [pe]; linarith)
  rw [pe, show 5/2 + (real x - 1/2) = real x + 1 + 1 by ring] at R
  -- the divisor
  have F2 := (first_factor (rel_word fx).ok (by rw [e]; exact lo) (by rw [e]; linarith)).2 z0
  rw [e] at F2
  obtain ⟨i1, i2⟩ := ofInt_small (j := 1) (by decide)
  have i3 : real (ofInt (BitVec.ofNat 32 1)) = 1 := by unfold real; rw [i2]; norm_num
  have s := pair_rel (shift_word fx zero_word.1 z0 i1 (by rw [a]; norm_num; linarith) (by rw [i3]; norm_num))
  have se : ((val x + val (ofInt (BitVec.ofNat 32 1)) : ℤ) : ℝ)/2^149 = real x + 1 := by
    rw [← i3]; unfold real; push_cast; ring
  rw [se] at s
  have m : |real x*(real x + 1)| = real x*(real x + 1) := abs_of_pos (by nlinarith)
  have m1 : 3/4 ≤ real x*(real x + 1) := by nlinarith
  have m2 : real x*(real x + 1) ≤ 2 := by nlinarith
  have D := F2.mul s (by norm_num) (by norm_num) (by norm_num) (τ := 8.004) (by rw [m]; norm_num; linarith) (by rw [m]; norm_num; linarith) (by norm_num)
  obtain ⟨g1, g2⟩ := gamma_two_three (z := real x + 1 + 1) (by linarith) (by linarith)
  obtain ⟨g3, g4⟩ := gamma_low (Y := real x) (by linarith) (by linarith)
  have ga : |Gamma (real x + 1 + 1)| = Gamma (real x + 1 + 1) := abs_of_pos (by linarith)
  obtain ⟨q, x', p⟩ := quot_rel R D (by norm_num) (by norm_num) (by rw [m]; norm_num; linarith) (by rw [m]; norm_num; linarith)
    (by rw [ga]; norm_num; linarith) (by rw [ga]; norm_num; linarith) (τ := 22.98) (by norm_num)
  have quot : Gamma (real x + 1 + 1)/(real x*(real x + 1)) = Gamma (real x) := by
    rw [Gamma_add_one (by linarith), Gamma_add_one (by linarith)]
    have : real x ≠ 0 := by linarith
    have : real x + 1 ≠ 0 := by linarith
    field_simp
  rw [quot] at q
  exact computes_of (pos_code0 (floor_small (w := x) fx (n := 0) (by decide) (by push_cast; linarith) (by push_cast; linarith))) (by rw [e]; exact q)
    (by norm_num) p (by rw [e]; exact g3) (by rw [e]; exact g4)

/-- The error for the words from 1/2 on, by the integer part. -/
noncomputable def plusError : ℕ → ℝ
  | 0 => 22.98
  | 1 => 16.98
  | n+2 => 10.9 + 2.002*n

/-- **`asif_tgamma_pos_df` of a word.** -/
theorem pos_word {x : W} (fx : finite x) {n : ℕ} (n42 : n ≤ 42) (half : 1/2 ≤ real x) (lo : (n:ℝ) ≤ real x) (hi : real x < n+1) :
    Computes ⟨x, 0#32⟩ (plusError n) := by
  match n with
  | 0 => exact pos_zero fx half (by push_cast at hi; linarith)
  | 1 => exact (pos_one (whole_word fx (by decide) lo hi)).2 zero_word.2
  | n+2 =>
    obtain ⟨m, m3, a, b, c, d, e⟩ := pos_high (whole_word fx (by omega) lo hi) (by omega) n42
    refine ⟨m, m3, a, b.mono (le_of_eq ?_), c, by linarith, e⟩
    simp only [plusError]; push_cast; ring

/-! ### Rounding -/

/-- The words for the exponents. -/
theorem shift_words : ∀ m < 4, (BitVec.ofNat 32 (64*m)).toInt = ((64*m : ℕ) : ℤ) ∧ (-BitVec.ofNat 32 (64*m)).toInt = -((64*m : ℕ) : ℤ) := by decide

/-- The scaling step rounds the scaled pair. -/
theorem scaled_rounds {r : DF} (own : Exp.Pair r.hi r.lo) (lo : 1/2^69 ≤ |dv r|) (hi : |dv r| ≤ 2^81) {k : W} {p q : ℕ}
    (hk : k.toInt = (p:ℤ) - q) (p1 : p ≤ 2^30) (q1 : q ≤ 2^30) : Rounds (dv r*(2^p/2^q)) (asif_mc_scale_df_pow2 r k) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have e : dv r = ((val r.hi + val r.lo : ℤ) : ℝ)/2^149 := by unfold dv real; push_cast; ring
  have c : |dv r| = ((val r.hi + val r.lo).natAbs : ℝ)/2^149 := by rw [e, abs_div, abs_int, abs_of_pos T]
  rw [c] at lo hi
  have lo' : 2^80 ≤ (val r.hi + val r.lo).natAbs := by
    rw [le_div_iff₀ T] at lo
    have : (2:ℝ)^80 ≤ ((val r.hi + val r.lo).natAbs : ℝ) := by refine le_trans (le_of_eq ?_) lo; norm_num
    exact_mod_cast this
  have hi' : (val r.hi + val r.lo).natAbs ≤ 2^230 := by
    rw [div_le_iff₀ T] at hi
    have : ((val r.hi + val r.lo).natAbs : ℝ) ≤ 2^230 := by refine hi.trans (le_of_eq ?_); norm_num
    exact_mod_cast this
  have s := scale_wide own lo' hi' hk (by omega) (by omega)
  rw [e]
  refine Expm1.rounds_code (fun z => ?_) s
  rw [z] at lo'; norm_num at lo'

end AsIfReal.Tgamma
