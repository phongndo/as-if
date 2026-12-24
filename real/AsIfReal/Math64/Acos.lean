import AsIfReal.Math64.Asin
import AsIf.Math64.Source.Acos

/-!
**`as_if_acos_cr` rounds `arccos x` correctly for every binary64 `x` from -1 to 1**:
`acos_correct` for all of them but 1, `acos_one`, and `acos_special` for every other word.
-/

namespace AsIfReal.Math64.Acos
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real SineSign ArcResult
open DdRound (Right)
open TrigSide (angleOf wave)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-- The program for any guess and any last step: with unknown parts, Lean cannot try to evaluate
them. `l` is the sign bit of `x`. -/
def program (A : W64 → Bool → Sguess) (N : ℕ → W64 → W → W64 → Option W64) (fuel : ℕ) (x : W64)
    (l : Bool) : Option W64 :=
  let u : W64 := dabs x
  cond (BitVec.ule 0x3ff0000000000000#64 u)
    (cond (u == 0x3ff0000000000000#64)
      (some (cond (bit l != 0#32) 0x400921fb54442d18#64 0x0000000000000000#64))
      (some (ddiv (dsub x x) (dsub x x)))) <|
  cond (BitVec.ult u (cond (bit l != 0#32) 0x3c80000000000000#64 0x3ca0000000000000#64))
    (some 0x3ff921fb54442d18#64) <|
  let r : Sguess := A u l
  cond (r.sure != 0#32) (some r.c) <|
  match N fuel u (bit l) r.c with
  | none => none
  | some c => some c

/-- The guess. -/
def guess (u : W64) (l : Bool) : Sguess :=
  asif_m64_dd_near (asif_m64_atan_core (asif_m64_atan_leg u) ⟨u, 0#64⟩ (bit l)) 67#32

/-- The shift of the C code gives the sign bit. -/
theorem left_word (x : W64) : BitVec.setWidth 32 (x >>> 63) = bit (isNeg x) := by
  apply BitVec.eq_of_toNat_eq
  have l := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold isNeg
  by_cases h : 2^63 ≤ x.toNat
  · rw [decide_eq_true h, show (bit true).toNat = 1 from rfl]; omega
  · rw [decide_eq_false h, show (bit false).toNat = 0 from rfl]; omega

theorem program_eq (fuel : ℕ) (x : W64) :
    as_if_acos_cr fuel x = program guess asif_m64_acos_near fuel x (isNeg x) := by
  unfold as_if_acos_cr
  dsimp only
  rw [left_word]
  rfl

variable {A : W64 → Bool → Sguess} {N : ℕ → W64 → W → W64 → Option W64} {fuel : ℕ} {l : Bool}

theorem small_test (x : W64) (l : Bool) : BitVec.ult (dabs x)
    (cond (bit l != 0#32) 0x3c80000000000000#64 0x3ca0000000000000#64) = true ↔
      x.toNat % 2^63 < cond l 0x3c80000000000000 0x3ca0000000000000 := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, dabs_toNat]
  cases l <;> rfl

theorem program_one (h : x.toNat % 2^63 = 0x3ff0000000000000) :
    program A N fuel x l = some (cond l 0x400921fb54442d18#64 0#64) := by
  simp only [program, (Asin.one_test x).mpr h.ge, (Asin.equal_test x).mpr h, Bool.cond_true]
  cases l <;> rfl

theorem program_invalid (h : 0x3ff0000000000000 < x.toNat % 2^63) :
    program A N fuel x l = some 0x7ff8000000000000#64 := by
  simp only [program, (Asin.one_test x).mpr h.le,
    Bool.eq_false_iff.mpr (mt (Asin.equal_test x).mp h.ne'), Bool.cond_true, Bool.cond_false,
    invalid]

theorem program_small (h : x.toNat % 2^63 < cond l 0x3c80000000000000 0x3ca0000000000000) :
    program A N fuel x l = some 0x3ff921fb54442d18#64 := by
  have b : ¬ 0x3ff0000000000000 ≤ x.toNat % 2^63 := by
    cases l <;> simp only [Bool.cond_true, Bool.cond_false] at h <;> omega
  simp only [program, Bool.eq_false_iff.mpr (mt (Asin.one_test x).mp b), (small_test x l).mpr h,
    Bool.cond_true, Bool.cond_false]

theorem program_middle {r : Sguess} {y : W64} (h : x.toNat % 2^63 < 0x3ff0000000000000)
    (s : ¬ x.toNat % 2^63 < cond l 0x3c80000000000000 0x3ca0000000000000)
    (hr : A (dabs x) l = r) (cases : (r.sure ≠ 0#32 ∧ y = r.c) ∨
      (r.sure = 0#32 ∧ N fuel (dabs x) (bit l) r.c = some y)) :
    program A N fuel x l = some y := by
  simp only [program, Bool.eq_false_iff.mpr (mt (Asin.one_test x).mp (not_le.mpr h)),
    Bool.eq_false_iff.mpr (mt (small_test x l).mp s), Bool.cond_false, hr]
  rcases cases with ⟨c, e⟩ | ⟨c, e⟩
  · rw [bne_iff_ne.mpr c, Bool.cond_true, e]
  · rw [c, bne_self_eq_false, Bool.cond_false, e]

/-! ## The angle -/

/-- `arccos X`, or `arccos(-X)` with `l`. -/
noncomputable def angle (l : Bool) (X : ℝ) : ℝ := cond l (π - arccos X) (arccos X)

theorem angle_eq (x : W64) : arccos (real64 x) = angle (isNeg x) |real64 x| := by
  conv_lhs => rw [real_sign x]
  cases isNeg x
  · rfl
  · exact arccos_neg _

/-- The cosine on the side of the midpoint: with `l` the angle is above `π/2`. -/
theorem order {l : Bool} {X C : ℝ} (X0 : 0 < X) (X1 : X < 1) (C0 : 0 < C) (C1 : C < π)
    (side : cond l (π/2 < C) (C < π/2)) :
    (X < |cos C| ↔ cond l (angle l X < C) (C < angle l X)) := by
  have mem : X ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, X1.le⟩
  have turn {D : ℝ} (d0 : 0 ≤ D) (d1 : D ≤ π) : X < cos D ↔ D < arccos X := by
    rw [← cos_arccos mem.1 mem.2]
    rw [arccos_cos (arccos_nonneg X) (arccos_le_pi X)]
    exact strictAntiOn_cos.lt_iff_gt ⟨arccos_nonneg X, arccos_le_pi X⟩ ⟨d0, d1⟩
  cases l
  · have side : C < π/2 := side
    rw [abs_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], side⟩)]
    exact turn C0.le C1.le
  · have side : π/2 < C := side
    rw [abs_of_neg (cos_neg_of_pi_div_two_lt_of_lt side (by linarith [pi_pos])), ← cos_pi_sub]
    show _ ↔ π - arccos X < C
    rw [turn (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith

/-- The angle is away from `π/2` and from `π` by more than their roundings. -/
theorem range {v : W64} {l : Bool} (lo : cond l (1/2^55) (1/2^53) ≤ real64 v)
    (hi : real64 v < 1) :
    cond l (π/2 < angle l (real64 v) ∧ angle l (real64 v) ≤ 0x1921fb54442d18/2^51)
      (1/2^100 ≤ angle l (real64 v) ∧ angle l (real64 v) ≤ 0x1921fb54442d18/2^52) := by
  obtain ⟨p0, p1⟩ := half_pi_bounds
  have v1 := AtanPoint.below_one hi
  have v0 : 0 < real64 v := lt_of_lt_of_le (by cases l <;> norm_num) lo
  have mem : real64 v ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, hi.le⟩
  -- `arccos v ≥ 2^-52`.
  have far : 1/2^52 ≤ arccos (real64 v) := by
    have c := one_sub_sq_div_two_le_cos (x := (1:ℝ)/2^52)
    have b : real64 v ≤ cos (1/2^52) := by
      refine v1.trans (le_trans ?_ c)
      norm_num
    have a := antitone_arccos b
    rwa [arccos_cos (by positivity) (by linarith [pi_gt_three, show (1:ℝ)/2^52 ≤ 1 by norm_num])]
      at a
  have sine : real64 v ≤ arcsin (real64 v) :=
    (le_arcsin_iff_sin_le ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩ mem).mpr
      (sin_le v0.le)
  have split := arccos_eq_pi_div_two_sub_arcsin (real64 v)
  cases l
  · refine ⟨le_trans (by norm_num) far, ?_⟩
    have lo : 1/2^53 ≤ real64 v := lo
    show arccos _ ≤ _
    rw [split]
    linarith [show (0.56:ℝ)/2^53 ≤ 1/2^53 by norm_num]
  · constructor
    · show π/2 < π - arccos _
      rw [split]
      linarith
    · show π - arccos _ ≤ _
      norm_num at p1 far ⊢
      linarith

/-- **The last step.** The code of the guess is right, or the one after it. -/
theorem near_spec {u c : W64} {l : Bool}
    (lo : cond l 0x3c80000000000000 0x3ca0000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x3ff0000000000000) (u0 : cond l (1/2^55) (1/2^53) ≤ real64 u)
    (u1 : real64 u < 1) (low : point .binary64 c.toNat < angle l (real64 u))
    (up : angle l (real64 u) < point .binary64 (c.toNat + 1)) :
    ∃ n y, Nearest64 (angle l (real64 u)) y ∧
      ∀ fuel ≥ n, asif_m64_acos_near fuel u (bit l) c = some y := by
  obtain ⟨p0, p1⟩ := half_pi_bounds
  have rg := range u0 u1
  have upos : 0 < real64 u := lt_of_lt_of_le (by cases l <;> norm_num) u0
  have un : 0x3c80000000000000 ≤ u.toNat := le_trans (by cases l <;> decide) lo
  have cpos := cut_pos (f := .binary64) c.toNat
  -- The midpoint is on the same side of `π/2` as the angle, and below `π`.
  have where_ : c.toNat < 0x400921fb54442d18 ∧ cut .binary64 c.toNat < π ∧
      cond l (π/2 < cut .binary64 c.toNat) (cut .binary64 c.toNat < π/2) := by
    cases l
    · have code : c.toNat < 0x3ff921fb54442d18 := code_lt (by
        rw [half_point]; exact low.trans_le rg.2)
      have below : cut .binary64 c.toNat < π/2 := by
        refine (cut_lt_point code).trans_le ?_
        rw [half_point]
        linarith [show (0:ℝ) ≤ 0.55/2^53 by positivity]
      exact ⟨by omega, by linarith [pi_pos], below⟩
    · have code : c.toNat < 0x400921fb54442d18 := code_lt (by
        rw [pi_point]; exact low.trans_le rg.2)
      have after : 0x3ff921fb54442d18 < c.toNat + 1 := code_lt (by
        rw [half_point]
        refine lt_of_le_of_lt ?_ (rg.1.trans up)
        linarith [show (0:ℝ) ≤ 0.55/2^53 by positivity])
      have least : cut .binary64 0x3ff921fb54442d18 ≤ cut .binary64 c.toNat := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ after) with e | g
        · rw [← e]
        · exact ((cut_lt_point g).trans (point_lt_cut _)).le
      rw [half_cuts.2] at least
      refine ⟨code, ?_, ?_⟩
      · refine (cut_lt_point code).trans_le ?_
        rw [pi_point]
        norm_num at p0 ⊢
        linarith
      · refine lt_of_lt_of_le ?_ least
        linarith [show (0.56:ℝ)/2^53 < 1/2^53 by norm_num]
  obtain ⟨code, cpi, side⟩ := where_
  obtain ⟨m62, val⟩ := word_fraction (u := u) (by omega) (by omega)
  obtain ⟨n, all⟩ := wave_side (c := c) (by omega) 1#32
    (0x433#32 - BitVec.setWidth 32 (u >>> 52)) m62
  rw [val, show wave ((1#32 : W) != 0#32) (cut .binary64 c.toNat) = cos (cut .binary64 c.toNat)
    from rfl] at all
  have ord := order upos u1 cpos cpi side
  have ne : angle l (real64 u) ≠ cut .binary64 c.toNat := by
    intro e
    have mem : real64 u ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith, u1.le⟩
    have s := cos_arccos mem.1 mem.2
    cases l
    · have e : arccos (real64 u) = cut .binary64 c.toNat := e
      rw [e, ← val, TrigSide.dyadic_nat] at s
      exact wave_ne (c := c) (by omega) true _ _ s
    · have e : π - arccos (real64 u) = cut .binary64 c.toNat := e
      rw [show arccos (real64 u) = π - cut .binary64 c.toNat by linarith, cos_pi_sub, ← val,
        TrigSide.dyadic_nat, neg_eq_iff_eq_neg, ← neg_mul, ← Int.cast_neg] at s
      exact wave_ne (c := c) (by omega) true _ _ s
  have form (fuel : ℕ) (b : W) (h : asif_m64_trig_above fuel 1#32 ((asif_m64_mid c).m >>> 10) 2#32
      (((-61#32) - (asif_m64_mid c).e) &&& 0x7ff#32)
      ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
      (0x433#32 - BitVec.setWidth 32 (u >>> 52)) = some b) :
      asif_m64_acos_near fuel u (bit l) c = some (c + BitVec.setWidth 64 (b ^^^ bit l)) := by
    unfold asif_m64_acos_near
    dsimp only
    rw [h]
  refine ⟨n, _, AtanNear.side_nearest (by omega) low up ne rfl, fun fuel hf => ?_⟩
  rw [form fuel _ (all fuel hf)]
  congr 3
  cases l
  · have ord : real64 u < |cos (cut .binary64 c.toNat)| ↔
        cut .binary64 c.toNat < angle false (real64 u) := ord
    simp only [ord]
    split <;> rfl
  · have ord : real64 u < |cos (cut .binary64 c.toNat)| ↔
        angle true (real64 u) < cut .binary64 c.toNat := ord
    simp only [ord]
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [ite_eq_left lt, ite_eq_right (not_lt.mpr lt.le)]; rfl
    · rw [ite_eq_right (not_lt.mpr gt.le), ite_eq_left gt]; rfl

/-- The guess and the last step, up to 1. -/
theorem middle {u : W64} {l : Bool}
    (lo : cond l 0x3c80000000000000 0x3ca0000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x3ff0000000000000) :
    ∃ n y, Nearest64 (angle l (real64 u)) y ∧ (((guess u l).sure ≠ 0#32 ∧ y = (guess u l).c) ∨
      ((guess u l).sure = 0#32 ∧
        ∀ fuel ≥ n, asif_m64_acos_near fuel u (bit l) (guess u l).c = some y)) := by
  have u63 : u.toNat < 2^63 := by omega
  have um : u.toNat % 2^63 = u.toNat := Nat.mod_eq_of_lt u63
  have fu : finite u := by
    show u.toNat % 2^63 < 0x7ff0000000000000
    omega
  have pos : |real64 u| = real64 u := by
    rw [abs_of_nonneg]; rw [real64_pos u63]; exact point_nonneg _
  have X0 : cond l (1/2^55) (1/2^53) ≤ real64 u := by
    rw [← pos]
    cases l
    · have lo : 0x3ca0000000000000 ≤ u.toNat := lo
      exact le_trans (by norm_num)
        (power_le_abs (x := u) 970 (by norm_num) (by norm_num) (by omega))
    · have lo : 0x3c80000000000000 ≤ u.toNat := lo
      exact le_trans (by norm_num)
        (power_le_abs (x := u) 968 (by norm_num) (by norm_num) (by omega))
  have X1 : real64 u < 1 := by
    have := abs_lt_power (x := u) 1023 (by norm_num) (by norm_num) (by omega)
    rw [pos] at this
    exact this.trans_eq (by norm_num)
  have X55 : 1/2^55 ≤ real64 u := le_trans (by cases l <;> norm_num) X0
  have u0 : 0 < real64 u := lt_of_lt_of_le (by positivity) X55
  have same : angleOf l (√(1 - real64 u^2)) (real64 u) = angle l (real64 u) := by
    unfold angleOf angle
    rw [arccos_eq_arctan u0]
  have core := (circle fu X55 X1 l).2
  rw [same] at core
  have rg := range X0 X1
  have V0 : 1/2^100 ≤ angle l (real64 u) := by
    cases l
    · exact rg.1
    · refine le_trans ?_ rg.1.le
      linarith [pi_gt_three, show (1:ℝ)/2^100 ≤ 1 by norm_num]
  have V1 : angle l (real64 u) ≤ 4 := by
    cases l
    · exact rg.2.trans (by norm_num)
    · exact rg.2.trans (by norm_num)
  have right : Right (angle l (real64 u)) (guess u l) := guess_right core V0 V1
  generalize guess u l = r at right ⊢
  obtain ⟨sure, unsure⟩ := right
  by_cases s : r.sure = 0#32
  · obtain ⟨-, low, up⟩ := unsure s
    obtain ⟨n, y, near, all⟩ := near_spec lo hi X0 X1 low up
    exact ⟨n, y, near, .inr ⟨s, all⟩⟩
  · exact ⟨0, r.c, sure s, .inl ⟨s, rfl⟩⟩

/-- Next to 0 the arccosine rounds to the word next to `π/2`. -/
theorem small {l : Bool} {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ cond l (1/2^55) (1/2^53)) :
    Nearest64 (angle l X) 0x3ff921fb54442d18#64 := by
  have b : 0 ≤ arcsin X ∧ arcsin X ≤ X * (1 + 1/2^54) := by
    rcases X0.eq_or_lt with z | p
    · rw [← z]; simp
    · exact ⟨arcsin_nonneg.mpr X0, (Asin.small p (X1.trans (by cases l <;> norm_num))).2⟩
  have split := arccos_eq_pi_div_two_sub_arcsin X
  cases l
  · have X1 : X ≤ 1/2^53 := X1
    show Nearest64 (arccos X) _
    have : X * (1 + 1/2^54) ≤ 1.01/2^53 := by
      calc _ ≤ (1/2^53 : ℝ) * (1 + 1/2^54) := by gcongr
        _ ≤ _ := by norm_num
    rw [split]
    refine half_pi_near (by linarith) ?_
    linarith [show (0:ℝ) ≤ 1.01/2^55 by positivity]
  · have X1 : X ≤ 1/2^55 := X1
    show Nearest64 (π - arccos X) _
    have : X * (1 + 1/2^54) ≤ 1.01/2^55 := by
      calc _ ≤ (1/2^55 : ℝ) * (1 + 1/2^54) := by gcongr
        _ ≤ _ := by norm_num
    rw [split]
    refine half_pi_near ?_ (by linarith)
    linarith [show (0:ℝ) ≤ 1.01/2^53 by positivity]

theorem code_one (h : |real64 x| ≤ 1) : x.toNat % 2^63 ≤ 0x3ff0000000000000 := by
  have top := power_point (b := 1023) (by norm_num) (by norm_num)
  norm_num at top
  by_contra c
  have := point_lt (f := .binary64) (not_le.mp c)
  rw [top, ← (real64_code x).1] at this
  linarith

/-- **`as_if_acos_cr` returns the rounding of `arccos x`** for every `x` from -1 to 1 but 1 itself,
for every large enough number of steps. Both zeros are among them. -/
theorem _root_.AsIfReal.Math64.acos_correct (h : |real64 x| ≤ 1) (n1 : real64 x ≠ 1) :
    ∃ n y, Rounds64 (arccos (real64 x)) y ∧ ∀ fuel ≥ n, as_if_acos_cr fuel x = some y := by
  have pos : 0 < arccos (real64 x) :=
    arccos_pos.mpr (lt_of_le_of_ne (abs_le.mp h).2 n1)
  have code := (real64_code x).1
  have top := power_point (b := 1023) (by norm_num) (by norm_num)
  norm_num at top
  simp only [program_eq]
  suffices ∃ n y, Nearest64 (arccos (real64 x)) y ∧
      ∀ fuel ≥ n, program guess asif_m64_acos_near fuel x (isNeg x) = some y by
    obtain ⟨n, y, near, all⟩ := this
    exact ⟨n, y, .inl ⟨pos, near⟩, all⟩
  rcases Nat.eq_or_lt_of_le (code_one h) with e | lt
  · -- Only -1 is left.
    have one : |real64 x| = 1 := by rw [code, e, top]
    have s := real_sign x
    refine ⟨0, _, ?_, fun _ _ => program_one e⟩
    cases c : isNeg x
    · rw [c, Bool.cond_false, one] at s
      exact absurd s n1
    · rw [c, Bool.cond_true, one] at s
      rw [s, arccos_neg_one]
      exact pi_nearest
  rw [angle_eq x]
  generalize isNeg x = l
  by_cases s : x.toNat % 2^63 < cond l 0x3c80000000000000 0x3ca0000000000000
  · refine ⟨0, _, small (abs_nonneg _) ?_, fun _ _ => program_small s⟩
    cases l
    · have s : x.toNat % 2^63 < 0x3ca0000000000000 := s
      exact (abs_lt_power 970 (by norm_num) (by norm_num) (by omega)).le.trans (by norm_num)
    · have s : x.toNat % 2^63 < 0x3c80000000000000 := s
      exact (abs_lt_power 968 (by norm_num) (by norm_num) (by omega)).le.trans (by norm_num)
  · obtain ⟨n, y, near, cases⟩ := middle (u := dabs x) (l := l)
      (by rw [dabs_toNat]; exact not_lt.mp s) (by rw [dabs_toNat]; exact lt)
    rw [real64_dabs] at near
    exact ⟨n, y, near, fun fuel hf =>
      program_middle lt s rfl (cases.imp_right fun h => ⟨h.1, h.2 fuel hf⟩)⟩

/-- `arccos 1` is `+0`. -/
theorem _root_.AsIfReal.Math64.acos_one (fuel : ℕ) :
    as_if_acos_cr fuel 0x3ff0000000000000#64 = some 0#64 ∧
      real64 0x3ff0000000000000#64 = 1 ∧ arccos 1 = 0 := by
  refine ⟨?_, AtanPoint.one_word.2, arccos_one⟩
  rw [program_eq, program_one (by decide)]
  rfl

/-- A NaN, an infinity and every number outside of -1 to 1 give the NaN of the model. -/
theorem _root_.AsIfReal.Math64.acos_special (fuel : ℕ) (h : ¬ (finite x ∧ |real64 x| ≤ 1)) :
    as_if_acos_cr fuel x = some 0x7ff8000000000000#64 := by
  rw [program_eq]
  refine program_invalid ?_
  by_contra c
  have top := power_point (b := 1023) (by norm_num) (by norm_num)
  norm_num at top
  refine h ⟨lt_of_le_of_lt (not_lt.mp c) (by decide +kernel), ?_⟩
  rw [(real64_code x).1, ← top]
  exact point_le (not_lt.mp c)

end AsIfReal.Math64.Acos
