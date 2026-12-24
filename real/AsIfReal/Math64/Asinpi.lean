import AsIfReal.Math64.AtanTurns
import AsIf.Math64.Source.Asinpi

/-!
**`as_if_asinpi_cr` rounds `arcsin x / π` correctly for every binary64 `x`**: `asinpi_correct` for
the numbers of `[-1, 1]` but the zeros, and `asinpi_every` for all words.
-/

namespace AsIfReal.Math64.Asinpi
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound AtanTurns
open HyperNear (odd)
open HyperParts (least)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **The exact step** rounds `arcsin X / π` between two neighbors. -/
theorem near_spec {u : W64} {r : Sguess} (hu : u.toNat < 0x3ff0000000000000) (u0 : 0 < real64 u)
    (u1 : real64 u < 1) (h : Right (arcsin (real64 u)/π) r) (s : r.sure = 0#32) :
    ∃ n y, Nearest64 (arcsin (real64 u)/π) y ∧
      ∀ fuel ≥ n, asif_m64_asinpi_near fuel u r.c = some y := by
  have p := pi_pos
  obtain ⟨-, lo, -⟩ := h.2 s
  have V1 : arcsin (real64 u)/π < 1/2 := by
    rw [div_lt_iff₀ p]; linarith [arcsin_lt_pi_div_two.mpr u1]
  have c0 := cut_pos (f := .binary64) r.c.toNat
  have c1 := (cut_half (c := r.c.toNat)).1 (lo.trans V1)
  have hc := SineRound.below_one (lo.trans (V1.trans (by norm_num)))
  obtain ⟨-, y54, ey⟩ := cut_args hc
  have parts := Turn.fields hu
  extract_lets e f m k at parts
  obtain ⟨m53, eu⟩ := parts
  change ∃ n y, Nearest64 _ y ∧ ∀ fuel ≥ n,
    (match asif_m64_sinpi_above fuel 0#32 ((asif_m64_mid r.c).m >>> 10)
      (((-10#32) - (asif_m64_mid r.c).e) &&& 0x7ff#32) m k with
    | none => none
    | some below => some ((r.c + 1#64) - BitVec.setWidth 64 below)) = some y
  obtain ⟨ne, n, all⟩ := sine_ends (cosine := 0#32) ey eu c0 (by linarith) c1.ne
    (y54.trans (by norm_num)) (m53.trans (by norm_num))
  rw [show TrigSide.wave (0#32 != 0#32) (π * cut .binary64 r.c.toNat) =
    sin (π * cut .binary64 r.c.toNat) from rfl] at ne all
  have ne' : arcsin (real64 u)/π ≠ cut .binary64 r.c.toNat := by
    intro c
    rw [div_eq_iff p.ne', mul_comm] at c
    exact ne (by rw [← c, sin_arcsin (by linarith) u1.le])
  have side : real64 u < sin (π * cut .binary64 r.c.toNat) ↔
      arcsin (real64 u)/π < cut .binary64 r.c.toNat := by
    rw [div_lt_iff₀ p, mul_comm _ π, arcsin_lt_iff_lt_sin' ⟨by nlinarith, by nlinarith⟩]
  refine ⟨n, _, h.side s ne' rfl, fun fuel hf => ?_⟩
  rw [all fuel hf]
  simp only [side]
  by_cases c : arcsin (real64 u)/π < cut .binary64 r.c.toNat
  · rw [ite_eq_left c, ite_eq_right c.not_gt]
    exact congrArg some ((BitVec.add_sub_cancel r.c 1#64).trans (BitVec.add_zero r.c).symm)
  · rw [ite_eq_right c, ite_eq_left (lt_of_le_of_ne (not_lt.mp c) ne'.symm)]
    exact congrArg some (BitVec.sub_zero _)

/-- The code before the exact step. -/
theorem guess_right {u : W64} (hu : u.toNat < 0x3ff0000000000000)
    (u0 : 0 < u.toNat) : Right (arcsin (real64 u)/π)
      (cond (BitVec.ult u 0x3db0000000000000#64) (asif_m64_atanpi_tiny u)
        (asif_m64_dd_near (asif_m64_atan_half_turns (asif_m64_atan_core
          (Sdd.mk u 0x0000000000000000#64) (asif_m64_atan_leg u) 0#32)) 67#32)) := by
  have p := pi_pos
  have small : u.toNat % 2^63 = u.toNat := Nat.mod_eq_of_lt (by omega)
  have r0 : 0 < real64 u := (real64_sign (by rw [small]; exact u0)).1 (by omega)
  have fu : finite u := by
    show u.toNat % 2^63 < 0x7ff0000000000000
    omega
  obtain ⟨t1, t2⟩ := least (x := u) (b := 987) (c := 0x3db0000000000000#64) (by decide)
    (by norm_num) (by norm_num)
  have top := below_top (x := u) (by omega)
  rw [small, abs_of_pos r0] at t1 t2
  rw [abs_of_pos r0] at top
  rw [show (2:ℝ)^(((987:ℕ):ℤ) - 1023) = 1/2^36 by norm_num] at t1 t2
  have r1 : real64 u < 1 := top.trans_lt (by norm_num)
  have a1 := arcsin_le_pi_div_two (real64 u)
  by_cases c : u.toNat < 0x3db0000000000000
  · rw [show BitVec.ult u 0x3db0000000000000#64 = true from BitVec.ult_iff_lt.mpr c,
      Bool.cond_true]
    refine atanpi_tiny_spec u0 (by omega) ?_ (arcsin_near r0 (t1 c))
    rw [div_le_one p]; linarith
  · rw [show BitVec.ult u 0x3db0000000000000#64 = false from
      Bool.eq_false_iff.mpr (mt BitVec.ult_iff_lt.mp c), Bool.cond_false]
    have lo := t2 (not_lt.mp c)
    obtain ⟨l0, l1⟩ := leg_range r0 top
    have l := atan_leg_spec fu (le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (by norm_num))) lo) r1
    have s0 : 0 < √(1 - real64 u^2) := lt_of_lt_of_le (by positivity) l0
    have core := atan_core_spec ((Approx.word fu).mono (by positivity) (by positivity)) l le_rfl
      le_rfl r0 s0 (mid_small lo r1.le (by norm_num)) (mid_small l0 l1 (by norm_num))
      (by norm_num at lo ⊢; linarith) (by norm_num at l0 ⊢; linarith) false
    rw [show TrigSide.angleOf false (real64 u) √(1 - real64 u^2) = arcsin (real64 u) from
      (arcsin_eq_arctan ⟨by linarith, r1⟩).symm] at core
    refine turns_right core ?_ (by linarith [pi_lt_d2])
    have := sin_le (arcsin_nonneg.mpr r0.le)
    rw [sin_arcsin (by linarith) r1.le] at this
    norm_num at lo ⊢
    linarith

/-- **`as_if_asinpi_cr` returns the rounding of `arcsin x / π`** for every number `x` of `[-1, 1]`
that is not zero, for every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.asinpi_correct {x : W64} (hx : |real64 x| ≤ 1)
    (nz : real64 x ≠ 0) : ∃ y, Rounds64 (arcsin (real64 x)/π) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_asinpi_cr fuel x = some y := by
  have p := pi_pos
  have X0 := abs_pos.mpr nz
  have pos : 0 < arcsin |real64 x|/π := div_pos (arcsin_pos.mpr X0) p
  have sym : ∀ t, arcsin (-t)/π = -(arcsin t/π) := fun t => by rw [arcsin_neg, neg_div]
  have code := SineSign.dabs_toNat x
  have ab := real64_dabs x
  obtain ⟨lt, eq⟩ := one_test x
  have z : x.toNat % 2^63 ≠ 0 := by
    intro z
    have := (real64_code x).1
    rw [z, point_zero] at this
    exact X0.ne' this
  unfold as_if_asinpi_cr
  dsimp only
  rcases hx.eq_or_lt with one | less
  · refine ⟨_, odd (F := fun t => arcsin t/π) (y := 0x3fe0000000000000#64) sym pos ?_, 0,
      fun fuel _ => by
        rw [(from_test (b := 0x3ff0000000000000#64)).mpr (eq.mpr one).ge, Bool.cond_true,
          (same_test (b := 0x3ff0000000000000#64)).mpr (eq.mpr one), Bool.cond_true]⟩
    rw [one, arcsin_one, div_right_comm, div_self p.ne']
    exact near_half (by norm_num) (by norm_num)
  have u1 := lt.mpr less
  simp only [Bool.eq_false_iff.mpr (mt (from_test (b := 0x3ff0000000000000#64)).mp (not_le.mpr u1)),
    Bool.eq_false_iff.mpr (mt (same_test (b := 0#64)).mp z), Bool.cond_false]
  simp only [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl]
  rw [← code] at u1
  have guess := guess_right u1 (by omega)
  obtain ⟨n, y, near, all⟩ := finish (s := x &&& 0x8000000000000000#64)
    (f := fun fuel => asif_m64_asinpi_near fuel (dabs x) _) guess
    (near_spec u1 (by rw [ab]; exact X0) (by rw [ab]; exact less) guess)
  rw [ab] at near
  exact ⟨_, odd (F := fun t => arcsin t/π) sym pos near, n, all⟩

/-- **Every input.** Zeros give themselves. Infinities, NaNs and all numbers outside `[-1, 1]` give
the NaN of the model. All other inputs are correctly rounded. -/
theorem _root_.AsIfReal.Math64.asinpi_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_asinpi_cr fuel x = some x) ∨
    (finite x ∧ real64 x ≠ 0 ∧ |real64 x| ≤ 1 ∧ ∃ y, Rounds64 (arcsin (real64 x)/π) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_asinpi_cr fuel x = some y) ∨
    ((¬ finite x ∨ 1 < |real64 x|) ∧
      ∀ fuel, as_if_asinpi_cr fuel x = some 0x7ff8000000000000#64) := by
  obtain ⟨lt, eq⟩ := one_test x
  by_cases z : x.toNat % 2^63 = 0
  · refine .inl ⟨z, fun fuel => ?_⟩
    unfold as_if_asinpi_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt from_test.mp (by rw [z]; decide)), Bool.cond_false,
      (same_test (b := 0#64)).mpr z, Bool.cond_true]
  by_cases c : x.toNat % 2^63 ≤ 0x3ff0000000000000
  · have fx : finite x := by
      show x.toNat % 2^63 < 0x7ff0000000000000
      omega
    have hx : |real64 x| ≤ 1 := by
      rcases Nat.eq_or_lt_of_le c with h | h
      exacts [(eq.mp h).le, (lt.mp h).le]
    have nz := HyperNear.zero_code z
    exact .inr (.inl ⟨fx, nz, hx, asinpi_correct hx nz⟩)
  · have c := not_le.mp c
    refine .inr (.inr ⟨?_, fun fuel => ?_⟩)
    · right
      refine lt_of_le_of_ne (not_lt.mp (mt lt.mpr c.not_gt)) (fun e => c.ne' (eq.mpr e.symm))
    · unfold as_if_asinpi_cr
      dsimp only
      rw [from_test.mpr (show (0x3ff0000000000000#64).toNat ≤ _ from c.le), Bool.cond_true,
        Bool.eq_false_iff.mpr (mt (same_test (b := 0x3ff0000000000000#64)).mp c.ne'),
        Bool.cond_false, invalid]

end AsIfReal.Math64.Asinpi
