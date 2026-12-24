import AsIfReal.Math64.ArcResult
import AsIf.Math64.Source.Asin

/-!
**`as_if_asin_cr` rounds `arcsin x` correctly for every binary64 `x` from -1 to 1**:
`asin_correct` for all of them but the zeros, `asin_zeros`, and `asin_special` for every other word.
-/

namespace AsIfReal.Math64.Asin
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineSign ArcResult
open DdRound (Right)
open TrigSide (angleOf wave)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-- The program for any guess and any last step: with unknown parts, Lean cannot try to evaluate
them. -/
def program (A : W64 → Sguess) (N : ℕ → W64 → W64 → Option W64) (fuel : ℕ) (x : W64) :
    Option W64 :=
  let u : W64 := dabs x
  let sign : W64 := x &&& 0x8000000000000000#64
  cond (BitVec.ule 0x3ff0000000000000#64 u)
    (cond (u == 0x3ff0000000000000#64) (some (sign ||| 0x3ff921fb54442d18#64))
      (some (ddiv (dsub x x) (dsub x x)))) <|
  cond (BitVec.ult u 0x3e50000000000000#64) (some x) <|
  let r : Sguess := A u
  cond (r.sure != 0#32) (some (sign ||| r.c)) <|
  match N fuel u r.c with
  | none => none
  | some c => some (sign ||| c)

/-- The guess. -/
def guess (u : W64) : Sguess :=
  asif_m64_dd_near (asif_m64_atan_core ⟨u, 0#64⟩ (asif_m64_atan_leg u) 0#32) 67#32

theorem program_eq (fuel : ℕ) (x : W64) :
    as_if_asin_cr fuel x = program guess asif_m64_asin_near fuel x := rfl

variable {A : W64 → Sguess} {N : ℕ → W64 → W64 → Option W64} {fuel : ℕ}

theorem one_test (x : W64) : BitVec.ule 0x3ff0000000000000#64 (dabs x) = true ↔
    0x3ff0000000000000 ≤ x.toNat % 2^63 := by
  rw [BitVec.ule_iff_toNat_le, dabs_toNat]; rfl

theorem equal_test (x : W64) : (dabs x == 0x3ff0000000000000#64) = true ↔
    x.toNat % 2^63 = 0x3ff0000000000000 := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, dabs_toNat]; rfl

theorem program_one (h : x.toNat % 2^63 = 0x3ff0000000000000) :
    program A N fuel x = some ((x &&& 0x8000000000000000#64) ||| 0x3ff921fb54442d18#64) := by
  simp only [program, (one_test x).mpr h.ge, (equal_test x).mpr h, Bool.cond_true]

theorem program_invalid (h : 0x3ff0000000000000 < x.toNat % 2^63) :
    program A N fuel x = some 0x7ff8000000000000#64 := by
  simp only [program, (one_test x).mpr h.le, Bool.eq_false_iff.mpr (mt (equal_test x).mp h.ne'),
    Bool.cond_true, Bool.cond_false, invalid]

theorem program_small (h : x.toNat % 2^63 < 0x3e50000000000000) :
    program A N fuel x = some x := by
  simp only [program, Bool.eq_false_iff.mpr (mt (one_test x).mp (by omega)),
    (Sin.small_test x).mpr h, Bool.cond_true, Bool.cond_false]

theorem program_middle {r : Sguess} {y : W64} (h : x.toNat % 2^63 < 0x3ff0000000000000)
    (s : ¬ x.toNat % 2^63 < 0x3e50000000000000) (hr : A (dabs x) = r)
    (cases : (r.sure ≠ 0#32 ∧ y = r.c) ∨ (r.sure = 0#32 ∧ N fuel (dabs x) r.c = some y)) :
    program A N fuel x = some ((x &&& 0x8000000000000000#64) ||| y) := by
  simp only [program, Bool.eq_false_iff.mpr (mt (one_test x).mp (not_le.mpr h)),
    Bool.eq_false_iff.mpr (mt (Sin.small_test x).mp s), Bool.cond_false, hr]
  rcases cases with ⟨c, e⟩ | ⟨c, e⟩
  · rw [bne_iff_ne.mpr c, Bool.cond_true, e]
  · rw [c, bne_self_eq_false, Bool.cond_false, e]

theorem arcsin_odd (t : ℝ) : arcsin (-t) = -arcsin t := arcsin_neg t

/-- Below `2^-26` the arcsine is closer to `x` than to the number after it. -/
theorem small {X : ℝ} (X0 : 0 < X) (X1 : X ≤ 1/2^26) :
    X * (1 - 0.9/2^54) ≤ arcsin X ∧ arcsin X ≤ X * (1 + 1/2^54) := by
  have p3 := pi_gt_three
  have x1 : X ≤ 0.001 := X1.trans (by norm_num)
  have mem : X ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, by linarith⟩
  constructor
  · refine le_trans ?_ ((le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ mem).mpr (sin_le X0.le))
    have : 0 ≤ X * (0.9/2^54) := by positivity
    linarith
  · obtain ⟨t, ht⟩ : ∃ t, t = X * (1 + 1/2^54) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; positivity
    have t1 : t ≤ 1.0001/2^26 := by
      rw [ht]
      calc X * (1 + 1/2^54) ≤ 1/2^26 * (1 + 1/2^54) := by gcongr
        _ ≤ _ := by norm_num
    have t2 : t ≤ 1 := t1.trans (by norm_num)
    rw [← ht, arcsin_le_iff_le_sin mem ⟨by linarith, by linarith⟩]
    have b := (abs_le.mp (sin_bound (x := t) (by rw [abs_of_pos t0]; exact t2))).1
    rw [abs_of_pos t0] at b
    have c3 : t^3 ≤ t * (1.001/2^52) := by
      calc t^3 = t * t^2 := by ring
        _ ≤ t * (1.0001/2^26)^2 := by gcongr
        _ ≤ _ := by gcongr; norm_num
    have c4 : t^4 ≤ t * (1/2^60) := by
      calc t^4 = t * t^3 := by ring
        _ ≤ t * (1.0001/2^26)^3 := by gcongr
        _ ≤ _ := by gcongr; norm_num
    have c5 : t^5 ≤ t * (1/2^60) := by
      calc t^5 = t * t^4 := by ring
        _ ≤ t * (1.0001/2^26)^4 := by gcongr
        _ ≤ _ := by gcongr; norm_num
    have back : X ≤ t * (1 - 0.18/2^52) := by
      rw [ht, mul_assoc]
      calc X = X * 1 := (mul_one X).symm
        _ ≤ _ := by gcongr; norm_num
    norm_num at b c3 c4 c5 back ⊢
    linarith

/-- An arcsine of a word below 1 is below the rounding of `π/2`. -/
theorem below_half {v : W64} (v0 : 0 < real64 v) (hi : real64 v < 1) :
    arcsin (real64 v) ≤ 0x1921fb54442d18/2^52 := by
  obtain ⟨p0, -⟩ := half_pi_bounds
  have h : (0:ℝ) < 0x1921fb54442d18/2^52 := by positivity
  rw [arcsin_le_iff_le_sin ⟨by linarith, hi.le⟩
    ⟨by linarith [pi_pos], by linarith [show (0:ℝ) ≤ 0.55/2^53 by positivity]⟩]
  exact (AtanPoint.below_one hi).trans sine_half

/-- **The last step.** The code of the guess is right, or the one after it. -/
theorem near_spec {u c : W64} (lo : 0x3e50000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x3ff0000000000000) (u0 : 0 < real64 u) (u1 : real64 u < 1)
    (l : point .binary64 c.toNat < arcsin (real64 u))
    (r : arcsin (real64 u) < point .binary64 (c.toNat + 1)) :
    ∃ n y, Nearest64 (arcsin (real64 u)) y ∧
      ∀ fuel ≥ n, asif_m64_asin_near fuel u c = some y := by
  obtain ⟨p0, -⟩ := half_pi_bounds
  have code : c.toNat < 0x3ff921fb54442d18 := code_lt (by
    rw [half_point]; exact l.trans_le (below_half u0 u1))
  have cpos := cut_pos (f := .binary64) c.toNat
  have chalf : cut .binary64 c.toNat < π/2 := by
    refine (cut_lt_point code).trans_le ?_
    rw [half_point]
    linarith [show (0:ℝ) ≤ 0.55/2^53 by positivity]
  obtain ⟨m62, val⟩ := word_fraction (u := u) (by omega) (by omega)
  obtain ⟨n, all⟩ := wave_side (c := c) (by omega) 0#32
    (0x433#32 - BitVec.setWidth 32 (u >>> 52)) m62
  rw [val] at all
  have sine : |wave ((0#32 : W) != 0#32) (cut .binary64 c.toNat)| =
      sin (cut .binary64 c.toNat) := by
    show |sin _| = _
    exact abs_of_pos (sin_pos_of_pos_of_lt_pi cpos (by linarith [pi_pos]))
  rw [sine] at all
  have mem : real64 u ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, u1.le⟩
  have cmem : cut .binary64 c.toNat ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith [pi_pos], chalf.le⟩
  have order := arcsin_lt_iff_lt_sin mem cmem
  have ne : arcsin (real64 u) ≠ cut .binary64 c.toNat := by
    intro e
    have s := sin_arcsin mem.1 mem.2
    rw [e, ← val, TrigSide.dyadic_nat] at s
    exact wave_ne (c := c) (by omega) false _ _ s
  have form (fuel : ℕ) (b : W) (h : asif_m64_trig_above fuel 0#32 ((asif_m64_mid c).m >>> 10) 2#32
      (((-61#32) - (asif_m64_mid c).e) &&& 0x7ff#32)
      ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
      (0x433#32 - BitVec.setWidth 32 (u >>> 52)) = some b) :
      asif_m64_asin_near fuel u c = some (c + 1#64 - BitVec.setWidth 64 b) := by
    unfold asif_m64_asin_near
    dsimp only
    rw [h]
  refine ⟨n, _, AtanNear.side_nearest (by omega) l r ne rfl, fun fuel hf => ?_⟩
  rw [form fuel _ (all fuel hf)]
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [ite_eq_left (order.mp lt), ite_eq_right (not_lt.mpr lt.le)]
    show some (c + 1#64 - 1#64) = some (c + 0#64)
    rw [BitVec.add_sub_cancel, BitVec.add_zero]
  · rw [ite_eq_right (mt order.mpr (not_lt.mpr gt.le)), ite_eq_left gt]
    show some (c + 1#64 - 0#64) = some (c + 1#64)
    rw [BitVec.sub_zero]

/-- The guess and the last step from `2^-26` to 1. -/
theorem middle {u : W64} (lo : 0x3e50000000000000 ≤ u.toNat) (hi : u.toNat < 0x3ff0000000000000) :
    ∃ n y, Nearest64 (arcsin (real64 u)) y ∧ (((guess u).sure ≠ 0#32 ∧ y = (guess u).c) ∨
      ((guess u).sure = 0#32 ∧ ∀ fuel ≥ n, asif_m64_asin_near fuel u (guess u).c = some y)) := by
  have u63 : u.toNat < 2^63 := by omega
  have um : u.toNat % 2^63 = u.toNat := Nat.mod_eq_of_lt u63
  have fu : finite u := by
    show u.toNat % 2^63 < 0x7ff0000000000000
    omega
  have pos : |real64 u| = real64 u := by
    rw [abs_of_nonneg]; rw [real64_pos u63]; exact point_nonneg _
  have X0 : 1/2^26 ≤ real64 u := by
    have := power_le_abs (x := u) 997 (by norm_num) (by norm_num) (by omega)
    rw [pos] at this
    exact le_trans (by norm_num) this
  have X1 : real64 u < 1 := by
    have := abs_lt_power (x := u) 1023 (by norm_num) (by norm_num) (by omega)
    rw [pos] at this
    exact this.trans_eq (by norm_num)
  have u0 : 0 < real64 u := lt_of_lt_of_le (by positivity) X0
  have mem : real64 u ∈ Set.Ioo (-1:ℝ) 1 := ⟨by linarith, X1⟩
  have angle : angleOf false (real64 u) (√(1 - real64 u^2)) = arcsin (real64 u) :=
    (arcsin_eq_arctan mem).symm
  have core := (circle fu (le_trans (by norm_num) X0) X1 false).1
  rw [angle] at core
  have V0 : 1/2^100 ≤ arcsin (real64 u) := by
    refine le_trans (le_trans (by norm_num) X0) ?_
    exact (le_arcsin_iff_sin_le ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
      ⟨mem.1.le, mem.2.le⟩).mpr (sin_le u0.le)
  have right : Right (arcsin (real64 u)) (guess u) :=
    guess_right core V0 ((arcsin_le_pi_div_two _).trans (by linarith [pi_lt_four]))
  generalize guess u = r at right ⊢
  obtain ⟨sure, unsure⟩ := right
  by_cases s : r.sure = 0#32
  · obtain ⟨-, l, h⟩ := unsure s
    obtain ⟨n, y, near, all⟩ := near_spec lo hi u0 X1 l h
    exact ⟨n, y, near, .inr ⟨s, all⟩⟩
  · exact ⟨0, r.c, sure s, .inl ⟨s, rfl⟩⟩

/-- **`as_if_asin_cr` returns the rounding of `arcsin x`** for every `x` from -1 to 1 but the zeros,
for every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.asin_correct (fx : finite x) (nz : real64 x ≠ 0)
    (h : |real64 x| ≤ 1) :
    ∃ n y, Rounds64 (arcsin (real64 x)) y ∧ ∀ fuel ≥ n, as_if_asin_cr fuel x = some y := by
  obtain ⟨m0, -⟩ := magnitude_range fx nz
  have X0 := magnitude_pos m0
  have A0 : 0 < arcsin |real64 x| := arcsin_pos.mpr X0
  have top := power_point (b := 1023) (by norm_num) (by norm_num)
  norm_num at top
  have code := (real64_code x).1
  have le : x.toNat % 2^63 ≤ 0x3ff0000000000000 := by
    by_contra c
    have := point_lt (f := .binary64) (not_le.mp c)
    rw [top, ← code] at this
    linarith
  simp only [program_eq]
  rcases Nat.eq_or_lt_of_le le with e | l
  · have one : |real64 x| = 1 := by rw [code, e, top]
    refine ⟨0, _, odd_result arcsin_odd A0 ?_, fun _ _ => program_one e⟩
    rw [one, arcsin_one]
    exact half_pi_near (sub_le_self _ (by positivity)) (le_add_of_nonneg_right (by positivity))
  by_cases s : x.toNat % 2^63 < 0x3e50000000000000
  · have X1 : |real64 x| ≤ 1/2^26 :=
      (abs_lt_power 997 (by norm_num) (by norm_num) (by omega)).le.trans (by norm_num)
    obtain ⟨lo, up⟩ := small X0 X1
    exact ⟨0, x, self_result arcsin_odd fx m0 lo up, fun _ _ => program_small s⟩
  · obtain ⟨n, y, near, cases⟩ := middle (u := dabs x) (by rw [dabs_toNat]; omega)
      (by rw [dabs_toNat]; omega)
    rw [real64_dabs] at near
    exact ⟨n, _, odd_result arcsin_odd A0 near, fun fuel hf =>
      program_middle l s rfl (cases.imp_right fun h => ⟨h.1, h.2 fuel hf⟩)⟩

/-- A zero gives itself: `arcsin 0 = 0` and `arcsin(-0) = -0`. -/
theorem _root_.AsIfReal.Math64.asin_zeros (fuel : ℕ) (h : real64 x = 0) :
    as_if_asin_cr fuel x = some x := by
  rw [program_eq]
  refine program_small ?_
  rcases zero_words h with e | e <;> rw [e] <;> decide

/-- A NaN, an infinity and every number outside of -1 to 1 give the NaN of the model. -/
theorem _root_.AsIfReal.Math64.asin_special (fuel : ℕ) (h : ¬ (finite x ∧ |real64 x| ≤ 1)) :
    as_if_asin_cr fuel x = some 0x7ff8000000000000#64 := by
  rw [program_eq]
  refine program_invalid ?_
  by_contra c
  have top := power_point (b := 1023) (by norm_num) (by norm_num)
  norm_num at top
  refine h ⟨lt_of_le_of_lt (not_lt.mp c) (by decide +kernel), ?_⟩
  rw [(real64_code x).1, ← top]
  exact point_le (not_lt.mp c)

end AsIfReal.Math64.Asin
