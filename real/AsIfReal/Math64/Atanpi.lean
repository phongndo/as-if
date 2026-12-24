import AsIfReal.Math64.AtanSide
import AsIfReal.Math64.AtanTurns
import AsIf.Math64.Source.Atanpi

/-!
**`as_if_atanpi_cr` rounds `arctan x / π` correctly for every binary64 `x`**: `atanpi_correct` for
the finite ones but the zeros, and `atanpi_every` for all words.
-/

namespace AsIfReal.Math64.Atanpi
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound AtanTurns
open HyperNear (below_test odd)
open HyperParts (least kinds nan_sum)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The fields of a positive word below `2^56`, as the quotient of two dyadic numbers. -/
theorem fields {g : W64} (h : g.toNat < 0x4370000000000000) :
    let e := BitVec.setWidth 32 (g >>> 52)
    let f := g &&& 0xfffffffffffff#64
    let m := cond (e == 0#32) f (f ||| 0x10000000000000#64)
    let k := cond (e == 0#32) 1#32 e
    let kb := cond (BitVec.ult k 0x433#32) (0x433#32 - k) 0#32
    let ka := cond (BitVec.ult k 0x433#32) 0#32 (k - 0x433#32)
    m.toNat < 2^53 ∧ ((m.toNat:ℝ)/2^kb.toNat) / (((1#64).toNat:ℝ)/2^ka.toNat) = real64 g := by
  intro e f m k kb ka
  have en : e.toNat = g.toNat/2^52 := by
    simp only [e, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have fn : f.toNat = g.toNat % 2^52 := by
    simp only [f, BitVec.toNat_and]
    rw [show (0xfffffffffffff#64).toNat = 2^52-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have on : (f ||| 0x10000000000000#64).toNat = 2^52 + g.toNat % 2^52 := by
    rw [BitVec.or_comm, BitVec.toNat_or, fn, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one]
  rw [(real64_split g).1 (by omega), Nat.mod_eq_of_lt (show g.toNat < 2^63 by omega)]
  have em : m = cond (e == 0#32) f (f ||| 0x10000000000000#64) := rfl
  have ek : k = cond (e == 0#32) 1#32 e := rfl
  have eb : kb = cond (BitVec.ult k 0x433#32) (0x433#32 - k) 0#32 := rfl
  have ea : ka = cond (BitVec.ult k 0x433#32) 0#32 (k - 0x433#32) := rfl
  clear_value m kb ka k f e
  -- The first exponent, at least 1.
  obtain ⟨mn, kn, val⟩ : m.toNat < 2^53 ∧ (1 ≤ k.toNat ∧ k.toNat < 2^11) ∧
      value (2^52) g.toNat = m.toNat * 2^(k.toNat - 1) := by
    unfold value spacing
    by_cases z : g.toNat/2^52 = 0
    · have : e = 0#32 := BitVec.eq_of_toNat_eq (by rw [en, z]; rfl)
      rw [this, beq_self_eq_true, Bool.cond_true] at em ek
      rw [em, ek, fn, ite_eq_left z, z]
      refine ⟨by omega, by decide, by simp⟩
    · have : (e == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact z en.symm
      rw [this, Bool.cond_false] at em ek
      rw [em, ek, on, en, ite_eq_right z]
      exact ⟨by omega, by omega, rfl⟩
  refine ⟨mn, ?_⟩
  rw [val, show ((1#64).toNat:ℝ) = 1 by norm_num]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 1074 := ⟨_, rfl⟩
  rw [show (2:ℝ)^1074 = 2^D by rw [hD], Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  by_cases c : k.toNat < 0x433
  · rw [show BitVec.ult k 0x433#32 = true from BitVec.ult_iff_lt.mpr c, Bool.cond_true] at eb ea
    have b : kb.toNat = 0x433 - k.toNat := by
      rw [eb, BitVec.toNat_sub, show (0x433#32).toNat = 0x433 from rfl]; omega
    rw [ea, b, show (0#32).toNat = 0 from rfl, pow_zero, div_one, div_one,
      div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
    congr 2; omega
  · rw [show BitVec.ult k 0x433#32 = false from
      Bool.eq_false_iff.mpr (mt BitVec.ult_iff_lt.mp c), Bool.cond_false] at eb ea
    have a : ka.toNat = k.toNat - 0x433 := by
      rw [ea, BitVec.toNat_sub, show (0x433#32).toNat = 0x433 from rfl]; omega
    rw [eb, a, show (0#32).toNat = 0 from rfl, pow_zero, div_one, div_div_eq_mul_div, div_one,
      eq_div_iff (by positivity), mul_assoc, ← pow_add]
    congr 2; omega

/-- **The exact step** rounds `arctan X / π` between two neighbors. -/
theorem near_spec {u : W64} {r : Sguess} (hu : u.toNat < 0x4370000000000000) (u0 : 0 < real64 u)
    (ne1 : real64 u ≠ 1) (h : Right (arctan (real64 u)/π) r) (s : r.sure = 0#32) :
    ∃ n y, Nearest64 (arctan (real64 u)/π) y ∧
      ∀ fuel ≥ n, asif_m64_atanpi_near fuel u r.c = some y := by
  have p := pi_pos
  obtain ⟨-, lo, -⟩ := h.2 s
  have V1 : arctan (real64 u)/π < 1/2 := by
    rw [div_lt_iff₀ p]; linarith [arctan_lt_pi_div_two (real64 u)]
  have c1 := (cut_half (c := r.c.toNat)).1 (lo.trans V1)
  have hc := SineRound.below_one (lo.trans (V1.trans (by norm_num)))
  obtain ⟨-, y54, ey⟩ := cut_args hc
  have parts := fields hu
  extract_lets e f m k kb ka at parts
  obtain ⟨m53, eu⟩ := parts
  change ∃ n y, Nearest64 _ y ∧ ∀ fuel ≥ n,
    (match asif_m64_atanpi_above fuel m kb 1#64 ka ((asif_m64_mid r.c).m >>> 10)
      (((-10#32) - (asif_m64_mid r.c).e) &&& 0x7ff#32) with
    | none => none
    | some side => some (r.c + BitVec.setWidth 64 side)) = some y
  generalize (asif_m64_mid r.c).m >>> 10 = ym at *
  generalize ((-10#32) - (asif_m64_mid r.c).e) &&& 0x7ff#32 = yk at *
  have m0 : 0 < m.toNat := by
    by_contra n
    rw [show m.toNat = 0 by omega, Nat.cast_zero, zero_div, zero_div] at eu
    exact u0.ne eu
  have a0 : (0:ℝ) < ((1#64).toNat:ℝ)/2^ka.toNat := by
    rw [show ((1#64).toNat:ℝ) = 1 by norm_num]; positivity
  have y1 : ym.toNat < 2^yk.toNat := by
    have : (ym.toNat:ℝ)/2^yk.toNat < 1 := by rw [ey]; linarith
    rw [div_lt_one (by positivity)] at this
    exact_mod_cast this
  obtain ⟨n, all⟩ := atanpi_above_ends m kb 1#64 ka ym yk m0 (by decide) m53 (by decide) y1
    (y54.trans (by norm_num))
    (fun e => ne1 (by rw [← eu, e, div_self a0.ne']))
  rw [eu, ey] at all
  have side : π * cut .binary64 r.c.toNat < arctan (real64 u) ↔
      cut .binary64 r.c.toNat < arctan (real64 u)/π := by rw [lt_div_iff₀ p, mul_comm]
  refine ⟨n, _, h.side s ?_ rfl, fun fuel hf => ?_⟩
  · intro c
    obtain ⟨q, hq⟩ : ∃ q : ℚ, (q:ℝ) = real64 u :=
      ⟨((m.toNat:ℚ)/2^kb.toNat) / (((1#64).toNat:ℚ)/2^ka.toNat), by rw [← eu]; push_cast; rfl⟩
    rw [← hq] at u0 ne1 c
    refine AtanSide.arctan_ne_pi_mul (q := q) (by exact_mod_cast u0)
      (fun e => ne1 (by rw [e]; norm_num)) ym.toNat (-(yk.toNat:ℤ)) ?_
    rw [← TrigSide.dyadic_nat, ey, ← c]
    field_simp
  · rw [all fuel hf]
    simp only [side]

theorem quarter : point .binary64 0x3fd0000000000000 = 1/4 := by
  obtain ⟨-, o⟩ := real64_power (w := 0x3fd0000000000000#64) (b := 1021) (by decide)
    (by norm_num) (by norm_num)
  rw [real64_pos (by decide)] at o
  exact o.trans (by norm_num)

/-- The angle of a large number. -/
theorem large {t : ℝ} (h : 2^56 ≤ t) : Nearest64 (arctan t/π) 0x3fe0000000000000#64 := by
  have p := pi_pos
  have p1 := pi_gt_three
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) h
  have i : arctan t⁻¹ ≤ 1/2^56 := by
    have a := arctan_pos.mpr (inv_pos.mpr t0)
    have := le_tan a.le (arctan_lt_pi_div_two _)
    rw [tan_arctan] at this
    refine this.trans ?_
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) h
  rw [arctan_inv_of_pos t0] at i
  refine near_half ?_ ?_
  · rw [lt_div_iff₀ p]; norm_num at i ⊢; linarith
  · rw [div_lt_iff₀ p]
    have := arctan_lt_pi_div_two t
    norm_num; linarith

/-- The code before the exact step. -/
theorem guess_right {u : W64} (hu : u.toNat < 0x4370000000000000)
    (u0 : 0 < u.toNat) : Right (arctan (real64 u)/π)
      (cond (BitVec.ult u 0x3db0000000000000#64) (asif_m64_atanpi_tiny u)
        (asif_m64_dd_near (asif_m64_atan_half_turns (asif_m64_atan_word u)) 67#32)) := by
  have p := pi_pos
  have small : u.toNat % 2^63 = u.toNat := Nat.mod_eq_of_lt (by omega)
  have r0 : 0 < real64 u := (real64_sign (by rw [small]; exact u0)).1 (by omega)
  have fu : finite u := by
    show u.toNat % 2^63 < 0x7ff0000000000000
    omega
  obtain ⟨t1, t2⟩ := least (x := u) (b := 987) (c := 0x3db0000000000000#64) (by decide)
    (by norm_num) (by norm_num)
  obtain ⟨b1, -⟩ := least (x := u) (b := 1079) (c := 0x4370000000000000#64) (by decide)
    (by norm_num) (by norm_num)
  rw [small, abs_of_pos r0] at t1 t2 b1
  rw [show (2:ℝ)^(((987:ℕ):ℤ) - 1023) = 1/2^36 by norm_num] at t1 t2
  have b1 : real64 u ≤ 2^56 := (b1 hu).trans_eq (by norm_num)
  by_cases c : u.toNat < 0x3db0000000000000
  · rw [show BitVec.ult u 0x3db0000000000000#64 = true from BitVec.ult_iff_lt.mpr c,
      Bool.cond_true]
    refine atanpi_tiny_spec u0 (by omega) ?_ (arctan_near r0 (t1 c))
    rw [div_le_one p]; linarith [arctan_lt_pi_div_two (real64 u)]
  · rw [show BitVec.ult u 0x3db0000000000000#64 = false from
      Bool.eq_false_iff.mpr (mt BitVec.ult_iff_lt.mp c), Bool.cond_false]
    have lo := t2 (not_lt.mp c)
    refine turns_right (atan_word_spec fu lo b1) ?_ ?_
    · have a := (abs_le.mp (arctan_near (x := 1/2^36) (by positivity) le_rfl)).1
      have m : arctan (1/2^36) ≤ arctan (real64 u) := arctan_strictMono.monotone lo
      rw [← sub_div, ← mul_div_assoc, ← neg_div, div_le_div_iff_of_pos_right p] at a
      generalize arctan (1/2^36) = s at a m
      generalize arctan (real64 u) = t at m ⊢
      norm_num at a ⊢
      linarith
    · linarith [arctan_lt_pi_div_two (real64 u), pi_lt_d2]

/-- **`as_if_atanpi_cr` returns the rounding of `arctan x / π`** for every finite `x` that is not
zero, for every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.atanpi_correct {x : W64} (fx : finite x)
    (nz : real64 x ≠ 0) : ∃ y, Rounds64 (arctan (real64 x)/π) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_atanpi_cr fuel x = some y := by
  have p := pi_pos
  have X0 := abs_pos.mpr nz
  have pos : 0 < arctan |real64 x|/π := div_pos (arctan_pos.mpr X0) p
  have sym : ∀ t, arctan (-t)/π = -(arctan t/π) := fun t => by rw [arctan_neg, neg_div]
  have code := SineSign.dabs_toNat x
  have ab := real64_dabs x
  have f : x.toNat % 2^63 < 0x7ff0000000000000 := fx
  have z : x.toNat % 2^63 ≠ 0 := by
    intro z
    have := (real64_code x).1
    rw [z, point_zero] at this
    exact X0.ne' this
  unfold as_if_atanpi_cr
  dsimp only
  by_cases big : 0x4370000000000000 ≤ x.toNat % 2^63
  · have b := (least (x := x) (b := 1079) (c := 0x4370000000000000#64) (by decide)
      (by norm_num) (by norm_num)).2 big
    rw [show (2:ℝ)^(((1079:ℕ):ℤ) - 1023) = 2^56 by norm_num] at b
    refine ⟨_, odd (F := fun t => arctan t/π) sym pos (large b), 0, fun fuel _ => ?_⟩
    rw [(from_test (b := 0x4370000000000000#64)).mpr big, Bool.cond_true, Bool.eq_false_iff.mpr
      (mt (HyperParts.above_test (b := 0x7ff0000000000000#64)).mp (not_lt.mpr f.le)),
      Bool.cond_false]
  simp only [Bool.eq_false_iff.mpr (mt (from_test (b := 0x4370000000000000#64)).mp big),
    Bool.eq_false_iff.mpr (mt (same_test (b := 0#64)).mp z), Bool.cond_false]
  by_cases one : x.toNat % 2^63 = 0x3ff0000000000000
  · have e := (one_test x).2.mp one
    refine ⟨_, odd (F := fun t => arctan t/π) (y := 0x3fd0000000000000#64) sym pos ?_, 0,
      fun fuel _ => by rw [(same_test (b := 0x3ff0000000000000#64)).mpr one, Bool.cond_true]⟩
    have := nearest_point (f := .binary64) (m := 0x3fd0000000000000) (by decide +kernel)
    rw [quarter] at this
    rw [e, arctan_one, div_right_comm, div_self p.ne']
    exact this
  simp only [Bool.eq_false_iff.mpr (mt (same_test (b := 0x3ff0000000000000#64)).mp one),
    Bool.cond_false]
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl]
  have u1 : (dabs x).toNat < 0x4370000000000000 := by omega
  have guess := guess_right u1 (by omega)
  obtain ⟨n, y, near, all⟩ := finish (s := x &&& 0x8000000000000000#64)
    (f := fun fuel => asif_m64_atanpi_near fuel (dabs x) _) guess
    (near_spec u1 (by rw [ab]; exact X0) (by rw [ab]; exact mt (one_test x).2.mpr one) guess)
  rw [ab] at near
  exact ⟨_, odd (F := fun t => arctan t/π) sym pos near, n, all⟩

/-- **Every input.** Zeros give themselves, infinities give `1/2` with their sign, and a NaN gives
the NaN of the model. All other inputs are correctly rounded. -/
theorem _root_.AsIfReal.Math64.atanpi_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_atanpi_cr fuel x = some x) ∨
    (finite x ∧ real64 x ≠ 0 ∧ ∃ y, Rounds64 (arctan (real64 x)/π) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_atanpi_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_atanpi_cr fuel x = some 0x3fe0000000000000#64) ∨
    (x = 0xfff0000000000000#64 ∧ ∀ fuel, as_if_atanpi_cr fuel x = some 0xbfe0000000000000#64) ∨
    (isNaN x ∧ ∀ fuel, as_if_atanpi_cr fuel x = some 0x7ff8000000000000#64) := by
  rcases kinds x with z | ⟨fx, nz⟩ | rfl | rfl | nan
  · refine .inl ⟨z, fun fuel => ?_⟩
    unfold as_if_atanpi_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt from_test.mp (by rw [z]; decide)), Bool.cond_false,
      (same_test (b := 0#64)).mpr z, Bool.cond_true]
  · exact .inr (.inl ⟨fx, nz, atanpi_correct fx nz⟩)
  · exact .inr (.inr (.inl ⟨rfl, fun _ => rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, fun _ => rfl⟩)))
  · have h : 0x7ff0000000000000 < x.toNat % 2^63 := nan
    refine .inr (.inr (.inr (.inr ⟨nan, fun fuel => ?_⟩)))
    unfold as_if_atanpi_cr
    dsimp only
    rw [from_test.mpr (show (0x4370000000000000#64).toNat ≤ _ by
        rw [show (0x4370000000000000#64).toNat = 0x4370000000000000 from rfl]; omega),
      Bool.cond_true, (HyperParts.above_test (b := 0x7ff0000000000000#64)).mpr h, Bool.cond_true,
      nan_sum nan]

end AsIfReal.Math64.Atanpi
