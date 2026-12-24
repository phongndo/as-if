import AsIfReal.Math64.AtanTurns
import AsIf.Math64.Source.Acospi

/-!
**`as_if_acospi_cr` rounds `arccos x / π` correctly for every binary64 `x`**: `acospi_correct` for
the numbers of `[-1, 1)`, and `acospi_every` for all words.
-/

namespace AsIfReal.Math64.Acospi
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound AtanTurns
open HyperParts (least)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The argument from its size and its sign. -/
theorem sine_of_size {t c : ℝ} (t0 : -1 ≤ t) (t1 : t ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    (t < cos (π * c) ↔ c < arccos t/π) ∧ (cos (π * c) = t ↔ arccos t/π = c) := by
  have p := pi_pos
  have a : π * c ∈ Set.Icc 0 π := ⟨by positivity, by nlinarith⟩
  have b : arccos t ∈ Set.Icc 0 π := ⟨arccos_nonneg t, arccos_le_pi t⟩
  have e := cos_arccos t0 t1
  constructor
  · rw [lt_div_iff₀ p, mul_comm c]
    conv_lhs => rw [← e]
    exact strictAntiOn_cos.lt_iff_gt b a
  · rw [div_eq_iff p.ne', mul_comm c]
    conv_lhs => rw [← e]
    exact ⟨fun h => (strictAntiOn_cos.injOn a b h).symm, fun h => by rw [h]⟩

/-- The exponent of a midpoint between `1/2` and 1. -/
theorem half_exponent {m k : ℕ} (m1 : 2^53 ≤ m) (m2 : m < 2^54) (lo : 1/2 < (m:ℝ)/2^k)
    (hi : (m:ℝ)/2^k < 1) : k = 54 := by
  have p : (0:ℝ) < 2^k := by positivity
  rw [lt_div_iff₀ p] at lo
  rw [div_lt_one p] at hi
  have lo : 2^k < 2*m := by
    have : (2:ℝ)^k < 2*m := by linarith
    exact_mod_cast this
  have hi : m < 2^k := by exact_mod_cast hi
  have a : 53 < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (m1.trans_lt hi)
  have b : k < 55 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
    (lo.trans (by omega : 2*m < 2^55))
  omega

/-- **The exact step** rounds `arccos (±X) / π` between two neighbors, for `±X` other than 0. -/
theorem near_spec {u : W64} {l : Bool} {r : Sguess} (hu : u.toNat < 0x3ff0000000000000)
    (hn : 2^52 ≤ u.toNat) (u0 : 0 < real64 u) (u1 : real64 u < 1)
    (h : Right (arccos (cond l (-real64 u) (real64 u))/π) r) (s : r.sure = 0#32) :
    ∃ n y, Nearest64 (arccos (cond l (-real64 u) (real64 u))/π) y ∧
      ∀ fuel ≥ n, asif_m64_acospi_near fuel u (bit l) r.c = some y := by
  have p := pi_pos
  obtain ⟨-, lo, hi⟩ := h.2 s
  -- The fields of a normal number.
  have parts := Turn.fields hu
  have normal : (BitVec.setWidth 32 (u >>> 52) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0#32).toNat = 0 from rfl] at e
    omega
  dsimp only at parts
  rw [normal, Bool.cond_false, Bool.cond_false] at parts
  obtain ⟨m53, eu⟩ := parts
  unfold asif_m64_acospi_near
  dsimp only
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  generalize 0x433#32 - BitVec.setWidth 32 (u >>> 52) = k at *
  generalize real64 u = X at *
  -- The midpoint.
  have c0 := cut_pos (f := .binary64) r.c.toNat
  have T0 : -1 ≤ cond l (-X) X := by
    cases l <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
  have T1 : cond l (-X) X < 1 := by
    cases l <;> simp only [Bool.cond_true, Bool.cond_false] <;> linarith
  have V1 : arccos (cond l (-X) X)/π < 1 := by
    rw [div_lt_one p]
    refine lt_of_le_of_ne (arccos_le_pi _) fun e => ?_
    have e := arccos_eq_pi.mp e
    cases l <;> simp only [Bool.cond_true, Bool.cond_false] at e <;> linarith
  have hc := SineRound.below_one (lo.trans V1)
  have c1 : cut .binary64 r.c.toNat < 1 := by rw [← one_word]; exact cut_lt_point hc
  obtain ⟨y53, y54, ey⟩ := cut_args hc
  generalize hm : (asif_m64_mid r.c).m >>> 10 = ym at *
  generalize ((-10#32) - (asif_m64_mid r.c).e) &&& 0x7ff#32 = yk at *
  obtain ⟨order, tie⟩ := sine_of_size T0 T1.le c0.le c1.le
  cases l with
  | false =>
    simp only [Bool.cond_false] at *
    have V2 : arccos X/π < 1/2 := by
      rw [div_lt_iff₀ p]; linarith [arccos_lt_pi_div_two.mpr u0]
    have half := (cut_half (c := r.c.toNat)).1 (lo.trans V2)
    obtain ⟨ne, n, all⟩ := sine_ends (cosine := 1#32) ey eu c0 c1 half.ne
      (y54.trans (by norm_num)) (m53.trans (by norm_num))
    rw [show TrigSide.wave (1#32 != 0#32) (π * cut .binary64 r.c.toNat) =
      cos (π * cut .binary64 r.c.toNat) from rfl] at ne all
    refine ⟨n, _, h.side s (mt tie.mpr ne) rfl, fun fuel hf => ?_⟩
    rw [show (bit false != 0#32) = false from rfl, Bool.cond_false, all fuel hf]
    simp only [order]
    rw [show bit false = 0#32 from rfl, BitVec.xor_zero]
  | true =>
    simp only [Bool.cond_true] at *
    have V2 : 1/2 < arccos (-X)/π := by
      rw [lt_div_iff₀ p, arccos_neg]; linarith [arccos_lt_pi_div_two.mpr u0]
    have half := (cut_half (c := r.c.toNat)).2 (V2.trans hi)
    have k54 := half_exponent y53 y54 (by rw [ey]; exact half) (by rw [ey]; exact c1)
    have ey' : ((0x40000000000000#64 - ym).toNat:ℝ)/2^yk.toNat = 1 - cut .binary64 r.c.toNat := by
      have t : (0x40000000000000#64 - ym).toNat = 2^54 - ym.toNat := by
        rw [BitVec.toNat_sub, show (0x40000000000000#64).toNat = 2^54 from rfl]; omega
      rw [← ey, t, k54, Nat.cast_sub y54.le, sub_div]
      norm_num
    have y62 : (0x40000000000000#64 - ym).toNat < 2^62 := by
      rw [BitVec.toNat_sub, show (0x40000000000000#64).toNat = 2^54 from rfl]; omega
    obtain ⟨ne, n, all⟩ := sine_ends (cosine := 1#32) ey' eu (by linarith) (by linarith)
      (by intro e; linarith) y62 (m53.trans (by norm_num))
    rw [show TrigSide.wave (1#32 != 0#32) (π * (1 - cut .binary64 r.c.toNat)) =
      -cos (π * cut .binary64 r.c.toNat) by
        rw [← cos_pi_sub]; exact congrArg cos (by ring)] at ne all
    have ne' : arccos (-X)/π ≠ cut .binary64 r.c.toNat :=
      mt tie.mpr fun e => ne (by rw [e, neg_neg])
    refine ⟨n, _, h.side s ne' rfl, fun fuel hf => ?_⟩
    rw [show (bit true != 0#32) = true from rfl, Bool.cond_true, all fuel hf]
    by_cases c : cut .binary64 r.c.toNat < arccos (-X)/π
    · have := order.mpr c
      rw [ite_eq_left c, ite_eq_right (by linarith : ¬ X < -cos (π * cut .binary64 r.c.toNat))]
      rfl
    · have := lt_of_le_of_ne (not_lt.mp (mt order.mp c)) (mt tie.mp ne')
      rw [ite_eq_right c, ite_eq_left (by linarith : X < -cos (π * cut .binary64 r.c.toNat))]
      rfl

/-- The code before the exact step. -/
theorem guess_right {u : W64} (l : Bool) (hu : u.toNat < 0x3ff0000000000000)
    (lo : 0x3c80000000000000 ≤ u.toNat) :
    Right (arccos (cond l (-real64 u) (real64 u))/π)
      (asif_m64_dd_near (asif_m64_atan_half_turns (asif_m64_atan_core (asif_m64_atan_leg u)
        (Sdd.mk u 0x0000000000000000#64) (bit l))) 67#32) := by
  have p := pi_pos
  have small : u.toNat % 2^63 = u.toNat := Nat.mod_eq_of_lt (by omega)
  have r0 : 0 < real64 u := (real64_sign (by rw [small]; omega)).1 (by omega)
  have fu : finite u := by
    show u.toNat % 2^63 < 0x7ff0000000000000
    omega
  obtain ⟨-, t2⟩ := least (x := u) (b := 968) (c := 0x3c80000000000000#64) (by decide)
    (by norm_num) (by norm_num)
  have top := below_top (x := u) (by omega)
  rw [small, abs_of_pos r0] at t2
  rw [abs_of_pos r0] at top
  have lo := t2 lo
  rw [show (2:ℝ)^(((968:ℕ):ℤ) - 1023) = 1/2^55 by norm_num] at lo
  have r1 : real64 u < 1 := top.trans_lt (by norm_num)
  obtain ⟨l0, l1⟩ := leg_range r0 top
  have s := atan_leg_spec fu (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one_le_two (by norm_num))) lo) r1
  have s0 : 0 < √(1 - real64 u^2) := lt_of_lt_of_le (by positivity) l0
  have core := atan_core_spec s ((Approx.word fu).mono (by positivity) (by positivity)) le_rfl
    le_rfl s0 r0 (mid_small l0 l1 (by norm_num)) (mid_small lo r1.le (by norm_num))
    (by norm_num at l0 ⊢; linarith) (by norm_num at lo ⊢; linarith) l
  have angle : TrigSide.angleOf l √(1 - real64 u^2) (real64 u) =
      arccos (cond l (-real64 u) (real64 u)) := by
    unfold TrigSide.angleOf
    rw [← arccos_eq_arctan r0]
    cases l
    · rfl
    · exact (arccos_neg _).symm
  rw [angle] at core
  refine turns_right core ?_ (by linarith [arccos_le_pi (cond l (-real64 u) (real64 u)), pi_lt_d2])
  have least : √(1 - real64 u^2) ≤ arccos (cond l (-real64 u) (real64 u)) := by
    have := sin_le (arccos_nonneg (cond l (-real64 u) (real64 u)))
    rw [sin_arccos] at this
    cases l
    · exact this
    · rwa [Bool.cond_true, neg_sq] at this
  exact le_trans (by norm_num) (l0.trans least)

/-- Next to 0, the result is `1/2`. -/
theorem tiny {t : ℝ} (h : |t| ≤ 1/2^55) : Nearest64 (arccos t/π) 0x3fe0000000000000#64 := by
  have p := pi_pos
  have p1 := pi_gt_three
  have b : |arcsin t| ≤ 1.1/2^55 := by
    have size : |arcsin t| = arcsin |t| := by
      rcases le_total 0 t with c | c
      · rw [abs_of_nonneg c, abs_of_nonneg (arcsin_nonneg.mpr c)]
      · rw [abs_of_nonpos c, arcsin_neg, abs_of_nonpos (arcsin_nonpos.mpr c)]
    rw [size]
    rcases (abs_nonneg t).eq_or_lt with z | z
    · rw [← z, arcsin_zero]; positivity
    · have := (abs_le.mp (arcsin_near z (h.trans (by norm_num)))).2
      rw [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right p] at this
      norm_num at this h ⊢
      linarith
  have b := abs_le.mp b
  rw [arccos_eq_pi_div_two_sub_arcsin]
  refine near_half ?_ ?_
  · rw [lt_div_iff₀ p]; norm_num at b ⊢; linarith [b.2]
  · rw [div_lt_iff₀ p]; norm_num at b ⊢; linarith [b.1]

theorem left_bit (x : W64) : BitVec.setWidth 32 (x >>> 63) = bit (SineSign.isNeg x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  unfold SineSign.isNeg
  by_cases c : 2^63 ≤ x.toNat
  · rw [decide_eq_true c, show (bit true).toNat = 1 from rfl]; omega
  · rw [decide_eq_false c, show (bit false).toNat = 0 from rfl]; omega

/-- **`as_if_acospi_cr` returns the rounding of `arccos x / π`** for every number `x` of `[-1, 1)`,
for every large enough number of steps. The value is positive. -/
theorem _root_.AsIfReal.Math64.acospi_correct {x : W64} (hx : |real64 x| ≤ 1)
    (ne1 : real64 x ≠ 1) : ∃ y, Rounds64 (arccos (real64 x)/π) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_acospi_cr fuel x = some y := by
  have p := pi_pos
  have pos : 0 < arccos (real64 x)/π :=
    div_pos (arccos_pos.mpr (lt_of_le_of_ne (abs_le.mp hx).2 ne1)) p
  have code := SineSign.dabs_toNat x
  have ab := real64_dabs x
  have sign := SineSign.real_sign x
  obtain ⟨lt, eq⟩ := one_test x
  unfold as_if_acospi_cr
  dsimp only
  rw [left_bit x]
  rcases hx.eq_or_lt with one | less
  · rw [one] at sign
    refine ⟨0x3ff0000000000000#64, .inl ⟨pos, ?_⟩, 0, fun fuel _ => ?_⟩
    · have e : real64 x = -1 := by
        cases c : SineSign.isNeg x <;> rw [c] at sign
        · exact absurd sign ne1
        · exact sign
      rw [e, arccos_neg_one, div_self p.ne']
      exact SineSign.one_near (by norm_num) le_rfl
    · rw [(from_test (b := 0x3ff0000000000000#64)).mpr (eq.mpr one).ge, Bool.cond_true,
        (same_test (b := 0x3ff0000000000000#64)).mpr (eq.mpr one), Bool.cond_true]
      cases c : SineSign.isNeg x <;> rw [c] at sign
      · exact absurd sign ne1
      · rfl
  have u1 := lt.mpr less
  simp only [Bool.eq_false_iff.mpr (mt (from_test (b := 0x3ff0000000000000#64)).mp (not_le.mpr u1)),
    Bool.cond_false]
  by_cases c : x.toNat % 2^63 < 0x3c80000000000000
  · have b := (least (x := x) (b := 968) (c := 0x3c80000000000000#64) (by decide)
      (by norm_num) (by norm_num)).1 c
    rw [show (2:ℝ)^(((968:ℕ):ℤ) - 1023) = 1/2^55 by norm_num] at b
    exact ⟨_, .inl ⟨pos, tiny b⟩, 0, fun fuel _ => by
      rw [HyperNear.below_test.mpr c, Bool.cond_true]⟩
  simp only [Bool.eq_false_iff.mpr (mt (HyperNear.below_test (b := 0x3c80000000000000#64)).mp c),
    Bool.cond_false]
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl]
  rw [← code] at u1 c
  have c := not_lt.mp c
  have X0 : 0 < real64 (dabs x) :=
    (real64_sign (by rw [Nat.mod_eq_of_lt (SineSign.dabs_small x)]; omega)).1
      (SineSign.dabs_small x)
  have guess := guess_right (SineSign.isNeg x) u1 c
  have step := near_spec u1 (by omega) X0 (by rw [ab]; exact less) guess
  rw [ab, ← sign] at guess step
  generalize asif_m64_dd_near _ 67#32 = r at *
  by_cases d : r.sure = 0#32
  · obtain ⟨n, y, near, all⟩ := step d
    refine ⟨y, .inl ⟨pos, near⟩, n, fun fuel hf => ?_⟩
    rw [d, all fuel hf]; rfl
  · refine ⟨r.c, .inl ⟨pos, guess.1 d⟩, 0, fun fuel _ => ?_⟩
    rw [bne_iff_ne.mpr d, Bool.cond_true]

/-- **Every input.** 1 gives `+0`. Infinities, NaNs and all numbers outside `[-1, 1]` give the NaN
of the model. All other inputs are correctly rounded. -/
theorem _root_.AsIfReal.Math64.acospi_every (x : W64) :
    (x = 0x3ff0000000000000#64 ∧ ∀ fuel, as_if_acospi_cr fuel x = some 0#64) ∨
    (finite x ∧ real64 x ≠ 1 ∧ |real64 x| ≤ 1 ∧ ∃ y, Rounds64 (arccos (real64 x)/π) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_acospi_cr fuel x = some y) ∨
    ((¬ finite x ∨ 1 < |real64 x|) ∧
      ∀ fuel, as_if_acospi_cr fuel x = some 0x7ff8000000000000#64) := by
  obtain ⟨lt, eq⟩ := one_test x
  by_cases one : x = 0x3ff0000000000000#64
  · subst one
    exact .inl ⟨rfl, fun _ => rfl⟩
  by_cases c : x.toNat % 2^63 ≤ 0x3ff0000000000000
  · have fx : finite x := by
      show x.toNat % 2^63 < 0x7ff0000000000000
      omega
    have hx : |real64 x| ≤ 1 := by
      rcases Nat.eq_or_lt_of_le c with h | h
      exacts [(eq.mp h).le, (lt.mp h).le]
    have ne : real64 x ≠ 1 := by
      intro e
      have h := eq.mpr (by rw [e, abs_one])
      have s := (real64_code x).2.2
      have l := x.isLt
      refine one (BitVec.eq_of_toNat_eq ?_)
      rw [show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
      by_contra n
      have := s (by omega)
      linarith
    exact .inr (.inl ⟨fx, ne, hx, acospi_correct hx ne⟩)
  · have c := not_le.mp c
    refine .inr (.inr ⟨.inr (lt_of_le_of_ne (not_lt.mp (mt lt.mpr c.not_gt))
      fun e => c.ne' (eq.mpr e.symm)), fun fuel => ?_⟩)
    unfold as_if_acospi_cr
    dsimp only
    rw [from_test.mpr (show (0x3ff0000000000000#64).toNat ≤ _ from c.le), Bool.cond_true,
      Bool.eq_false_iff.mpr (mt (same_test (b := 0x3ff0000000000000#64)).mp c.ne'),
      Bool.cond_false, invalid]

end AsIfReal.Math64.Acospi
