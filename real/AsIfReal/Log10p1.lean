import AsIfReal.Log10p1Far
import AsIfReal.Log10p1Near
import AsIfReal.Log1p
import AsIf.MathCore.Log10p1All

/-! Correct rounding of `as_if_log10p1f_cr`: `log10(1 + x)`. Below `2^-51` the C code rounds `x*log10 e`; up to 1/8 the proof sweeps over
the inputs, beyond it walks over the midpoints of the results. The inputs that both leave are computed one by one and compared with the
Taylor polynomial or with the powers of ten at the midpoints. -/

namespace AsIfReal.Log10p1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Cross Real AsIfReal.Log AsIfReal.Softsign AsIfReal.Sigmoid1
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (Near)
open AsIf.Log10p1
open AsIf.Log1p (fineA shiftS gridValue)
open AsIf.Log2p1 (inMain clearAt)
open AsIfReal.Asin (cut_mono cut_pos)
open AsIfReal.Invsoftplus (head_range value_next)
open AsIfReal.Log1p (F one_plus rounds_move log_size main_sign grid_of)
open AsIfReal.Erf (ev_int inside_nearest)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

/-! ### One input beyond 1/8 -/

theorem ln10N_near : |log 10 - (ln10N : ℝ)/2^100| ≤ 1/2^96 + 1/2^100 := by
  have h := abs_le.mp Log10.ln10_near
  rw [show Log10.ln10 = 2918873375210475425442079017696 by decide +kernel] at h
  unfold ln10N
  rw [abs_le]; constructor <;> norm_num at * <;> linarith [h.1, h.2]

/-- The power of ten at a midpoint. -/
theorem edge_real {neg over : Bool} {c : ℕ} {v : ℤ} (ok : edge neg c v over = true) :
    (over = true → (v:ℝ)/2^149 < exp (cond neg (-(cut c*log 10)) (cut c*log 10))) ∧
      (over = false → exp (cond neg (-(cut c*log 10)) (cut c*log 10)) < (v:ℝ)/2^149) := by
  unfold edge at ok
  simp only [forceNat_eq] at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ok
  obtain ⟨⟨dvd, top⟩, ok⟩ := ok
  have p : cut c = ((mid c/2^50 : ℕ) : ℝ)/2^100 := by
    unfold cut
    rw [show (mid c : ℝ) = ((mid c/2^50 : ℕ) : ℝ)*2^50 by exact_mod_cast (show mid c = mid c/2^50*2^50 by omega),
      show (2:ℝ)^150 = 2^100*2^50 by norm_num, mul_div_mul_right _ _ (by positivity)]
  have m40 : ((mid c/2^50 : ℕ) : ℝ) ≤ 40*2^100 := by exact_mod_cast (show mid c/2^50 ≤ 40*2^100 by omega)
  have ln := abs_le.mp ln10N_near
  have near : |cut c*log 10*2^100 - ((mid c/2^50*ln10N/2^100 : ℕ) : ℝ)| ≤ 700 := by
    rw [p]
    have h1 := Nat.div_mul_le_self (mid c/2^50*ln10N) (2^100)
    have h2 := Nat.lt_div_mul_add (a := mid c/2^50*ln10N) (show 0 < 2^100 by positivity)
    generalize mid c/2^50*ln10N/2^100 = A at *
    generalize mid c/2^50 = M at *
    have h1 : (A:ℝ)*2^100 ≤ M*ln10N := by exact_mod_cast h1
    have h2 : (M:ℝ)*ln10N < A*2^100 + 2^100 := by exact_mod_cast h2
    have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
    generalize (ln10N : ℝ) = l at *
    have a : |(M:ℝ)*(log 10 - l/2^100)| ≤ 40*2^100*(1/2^96 + 1/2^100) := by
      rw [abs_mul, abs_of_nonneg M0]; exact mul_le_mul m40 (abs_le.mpr ln) (abs_nonneg _) (by positivity)
    have a := abs_le.mp (a.trans (show (40:ℝ)*2^100*(1/2^96 + 1/2^100) ≤ 680 by norm_num))
    have h1 : (A:ℝ) ≤ M*l/2^100 := by rwa [le_div_iff₀ (by positivity)]
    have h2 : (M:ℝ)*l/2^100 < A + 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    rw [show (M:ℝ)/2^100*log 10*2^100 = M*(log 10 - l/2^100) + M*l/2^100 by field_simp; ring, abs_le]
    constructor <;> linarith [a.1, a.2]
  generalize mid c/2^50*ln10N/2^100 = A at near ok
  have i : Is 0 ⟨[cond neg (-(A : ℤ)) (A : ℤ)], 700⟩ (cond neg (-(cut c*log 10)) (cut c*log 10)) := by
    unfold Is
    cases neg
    · simpa [line] using near
    · rw [← abs_neg]
      refine le_trans (le_of_eq ?_) near
      congr 1; simp [line]; ring
  obtain ⟨m, k, hm, ok⟩ := exp_is (y := 0) (R := 0) (by simp) (by norm_num) i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨-, k0⟩, ok⟩ := ok
  obtain ⟨lo, hi⟩ := head_range hm k0
  generalize exp (cond neg (-(cut c*log 10)) (cut c*log 10)) = S at *
  have T : (0:ℝ) < 2^349 := by positivity
  have V : ((v*((2^200 : ℕ) : ℤ) : ℤ) : ℝ) = (v:ℝ)/2^149*2^349 := by push_cast; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; ring
  constructor <;> intro o <;> subst o
  · rw [cond_t, decide_eq_true_eq] at ok
    have ok := (Int.cast_lt (R := ℝ)).mpr ok
    rw [V, Int.cast_mul, Int.cast_sub, Int.cast_natCast m.e] at ok
    exact lt_of_mul_lt_mul_right (ok.trans_le lo) T.le
  · rw [cond_f, decide_eq_true_eq] at ok
    have ok := (Int.cast_lt (R := ℝ)).mpr ok
    rw [V, Int.cast_mul, Int.cast_add, Int.cast_natCast m.e] at ok
    exact lt_of_mul_lt_mul_right (hi.trans_lt ok) T.le

theorem ln10_pos : 0 < log 10 := by linarith [Log10.ln10_bounds.1]

/-- The kernel test of one input beyond 1/8 means correct rounding. -/
theorem back_real {x y : W} (x1 : -1 < real x) (ok : backOk x y = true) : Rounds (log (1 + real x)/log 10) y := by
  unfold backOk at ok
  simp only [forceInt_eq, forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨c0, c1⟩, ok⟩ := ok
  have p : 0 < 1 + real x := by linarith
  have L0 := ln10_pos
  have mag : (y &&& 0x7fffffff#32).toNat = y.toNat % 2^31 := mag_eq y
  cases s : BitVec.ult x 0x80000000#32
  · rw [s] at ok
    simp only [Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨⟨y0, a⟩, b⟩ := ok
    have a := (edge_real a).2 rfl
    have b := (edge_real b).1 rfl
    rw [← one_plus, Bool.cond_true] at a b
    rw [← lt_log_iff_exp_lt p, ← neg_mul, ← lt_div_iff₀ L0] at a
    rw [← log_lt_iff_lt_exp p, ← neg_mul, ← div_lt_iff₀ L0] at b
    have := cut_pos (y.toNat % 2^31 - 1)
    exact .inr ⟨b.trans (neg_neg_of_pos this), y0, nearest_between (by omega) (by omega) (by rw [mag]; linarith) (by rw [mag]; linarith)⟩
  · rw [s] at ok
    simp only [Bool.cond_true, Bool.and_eq_true, Nat.blt_eq] at ok
    obtain ⟨⟨y0, a⟩, b⟩ := ok
    have a := (edge_real a).2 rfl
    have b := (edge_real b).1 rfl
    rw [← one_plus, Bool.cond_false] at a b
    rw [← lt_log_iff_exp_lt p, ← lt_div_iff₀ L0] at a
    rw [← log_lt_iff_lt_exp p, ← div_lt_iff₀ L0] at b
    rw [Nat.mod_eq_of_lt y0] at a b c0 c1
    have := cut_pos (y.toNat - 1)
    exact .inl ⟨this.trans a, nearest_between (by omega) (by omega) a b⟩

/-! ### Beyond 1/8 -/

/-- A midpoint near the size of the logarithm, as a point of a walk. -/
theorem walk_point {c : ℕ} (lo : 1/25 < cut c) (hi : cut c < 39) :
    ∃ h t : ℕ, 11 ≤ h ∧ h ≤ 21 ∧ t < 2^23 ∧ cut c = (2^24 + 2*(t:ℝ) + 1)*2^h*(1/2^40) := by
  have c23 : 2^23 ≤ c := by
    by_contra n
    have a := cut_mono (show c ≤ 2^23 by omega)
    have b : cut (2^23) = (2^25 + 2)/2^151 := by
      unfold cut; rw [show mid (2^23) = 2^24 + 1 by decide +kernel]; norm_num
    rw [b] at a
    norm_num at *; linarith
  obtain ⟨E, hE⟩ : ∃ E, E = c/2^23 := ⟨_, rfl⟩
  have m : cut c = (2^24 + 2*((c%2^23 : ℕ) : ℝ) + 1)*2^(E-1)/2^150 := by
    unfold cut mid
    rw [value_next, value_fields c23, show max (c/2^23) 1 - 1 = E - 1 by omega, ← hE]
    push_cast; ring
  have t0 : (0:ℝ) ≤ ((c%2^23 : ℕ) : ℝ) := Nat.cast_nonneg _
  have t1 : ((c%2^23 : ℕ) : ℝ) + 1 ≤ 2^23 := by exact_mod_cast (show c%2^23 + 1 ≤ 2^23 by omega)
  have P : (0:ℝ) < 2^(E-1) := by positivity
  have e1 : 122 ≤ E := by
    by_contra n
    have : (2:ℝ)^(E-1) ≤ 2^120 := by gcongr <;> first | omega | norm_num
    have : (2^24 + 2*((c%2^23 : ℕ) : ℝ) + 1)*2^(E-1) ≤ 2^25*2^120 := by gcongr; linarith
    rw [m, lt_div_iff₀ (by positivity)] at lo
    norm_num at *; linarith
  have e2 : E ≤ 132 := by
    by_contra n
    have : (2:ℝ)^132 ≤ 2^(E-1) := by gcongr <;> first | omega | norm_num
    have : (2:ℝ)^24*2^132 ≤ (2^24 + 2*((c%2^23 : ℕ) : ℝ) + 1)*2^(E-1) := mul_le_mul (by linarith) this (by positivity) (by positivity)
    rw [m, div_lt_iff₀ (by positivity)] at hi
    norm_num at *; linarith
  refine ⟨E-111, c%2^23, by omega, by omega, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [m, mul_div_assoc, mul_assoc]
  congr 1
  rw [show (2:ℝ)^150 = 2^110*2^40 by norm_num, show E - 1 = (E-111) + 110 by omega, pow_add]
  field_simp

theorem ups_at {i : ℕ} (hi : i < 11) : ∃ u ∈ ups, Fits (AsIf.Log10.upPowers.getD · ⟨0, 0⟩) (i+11) u ∧ u.blocks ≤ 256 ∧
    (u.blocks = 256 ∨ i = 10 ∧ u.blocks = 53) := by
  have := List.all_eq_true.mp ups_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u hu
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, walk_fits this.1, by omega, by omega⟩
  · exact absurd this (by decide)

theorem downs_at {i : ℕ} (hi : i < 8) : ∃ u ∈ downs, Fits (AsIf.Log10.downPowers.getD · ⟨0, 0⟩) (i+11) u ∧ u.blocks ≤ 256 ∧
    (u.blocks = 256 ∨ i = 7 ∧ u.blocks = 207) := by
  have := List.all_eq_true.mp downs_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u hu
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, walk_fits this.1, by omega, by omega⟩
  · exact absurd this (by decide)

/-- The size of the result beyond 1/8. -/
theorem lg_size {x : W} (hx : inMain x) :
    (0 < log (1 + real x)/log 10 ∧ 0.048 ≤ log (1 + real x)/log 10 ∧ log (1 + real x)/log 10 ≤ 38.54) ∨
    (log (1 + real x)/log 10 < 0 ∧ 0.048 ≤ -(log (1 + real x)/log 10) ∧ -(log (1 + real x)/log 10) ≤ 7.2252) := by
  obtain ⟨t0, t1⟩ := Log10.ln10_bounds
  have L0 := ln10_pos
  rcases log_size hx with ⟨-, a, b⟩ | ⟨-, a, b⟩
  · left
    refine ⟨div_pos (by linarith) L0, ?_, ?_⟩
    · rw [le_div_iff₀ L0]; norm_num at *; linarith
    · rw [div_le_iff₀ L0]; norm_num at *; linarith
  · right
    refine ⟨div_neg_of_neg_of_pos (by linarith) L0, ?_, ?_⟩
    · rw [← neg_div, le_div_iff₀ L0]; norm_num at *; linarith
    · rw [← neg_div, div_le_iff₀ L0]; norm_num at *; linarith

theorem above {x : W} (hx : inMain x) : -1 < real x := by
  rcases main_sign hx with ⟨lo, -⟩ | ⟨hi, lo, -⟩
  · linarith
  · have : (0:ℝ) < 1/2^24 := by positivity
    linarith

theorem far_correct {x : W} (hx : inMain x) (soft : x ∉ hardWords) : Rounds (log (1 + real x)/log 10) (mainC x) := by
  have size := lg_size hx
  have L0 := ln10_pos
  obtain ⟨t0, t1⟩ := Log10.ln10_bounds
  have big : |logb 2 (1 + real x)| ≤ 150 := by
    have l2 := Log2.log2_low
    have P : 0 < log 2 := by linarith
    rw [logb, abs_div, abs_of_pos P, div_le_iff₀ P, abs_le]
    rcases log_size hx with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> constructor <;> norm_num at * <;> linarith
  obtain ⟨f1, f2, ε, near, ε0, ε1, hε⟩ := main_real hx big
  have sm : (400:ℝ)/2^48 ≤ 1/2^30 := by norm_num
  have x1 := above hx
  have Y0 : 0 < 1 + real x := by linarith
  have near' := abs_le.mp near
  by_cases far' : ∀ i, ε < |(|log (1 + real x)/log 10|) - cut i|
  · -- No midpoint is close.
    have sign : (0 < dv (mainPair x) ∧ 0 < log (1 + real x)/log 10) ∨ (dv (mainPair x) < 0 ∧ log (1 + real x)/log 10 < 0) := by
      rcases size with ⟨p, a, -⟩ | ⟨p, a, -⟩
      · exact .inl ⟨by norm_num at *; linarith, p⟩
      · exact .inr ⟨by norm_num at *; linarith, p⟩
    refine rounds_move (nearest_sum f1 f2 (by
      change dv _ ≠ 0; rcases sign with s | s; exacts [s.1.ne', s.1.ne])) sign fun w N => ?_
    refine Sigmoid1.nearest_of_far N ?_ far'
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans near
  -- The walk.
  push Not at far'
  obtain ⟨c, close⟩ := far'
  have close' := abs_le.mp close
  suffices hit : ∃ N e, hitOk (N, e) = true ∧ gridValue e.1 e.2 = val x by
    obtain ⟨t, e, h, g⟩ := hit
    have big : 0x3e000000 < x.toNat % 2^31 := by unfold inMain at hx; omega
    have p := point_check (hit_sound (t := t) (N := e.1) (e := e.2) h hx g.symm) soft
    rw [outcome_main big] at p
    unfold checkOk at p
    rw [BitVec.ule, mag_eq, decide_eq_false (by change ¬ _ ≤ 0x3e000000; omega), Bool.cond_false] at p
    exact back_real x1 p
  -- The distance as a natural logarithm.
  have scale {m : ℝ} (h : |log (1 + real x)/log 10 - m| ≤ ε) : |log (1 + real x) - m*log 10| ≤ ε*2.3026 := by
    rw [show log (1 + real x) - m*log 10 = (log (1 + real x)/log 10 - m)*log 10 by field_simp, abs_mul, abs_of_pos L0]
    exact mul_le_mul h t1 L0.le ε0
  have room0 : ε*2.3026 + 400/2^60 ≤ 2^23/2^60 := by norm_num at *; linarith
  have grid (e : ℤ) (lo : (2:ℝ)^e ≤ 1 + real x) (hi : 1 + real x < 2^(e+2)) := grid_of hx lo hi
  rcases size with ⟨p, a, b⟩ | ⟨p, a, b⟩
  · rw [abs_of_pos p] at close close'
    obtain ⟨h, t, h3, h13, t23, eq⟩ := walk_point (c := c) (by norm_num at *; linarith) (by norm_num at *; linarith)
    obtain ⟨u, hu, fit, few, blocks⟩ := ups_at (i := h-11) (by omega)
    rw [show h-11+11 = h by omega] at fit
    have ht : t < u.blocks*2^15 := by
      rcases blocks with b' | ⟨h', b'⟩
      · rw [b']; omega
      · have : h = 21 := by omega
        subst this
        have : (t:ℝ) < 1736704 := by
          by_contra n
          have n := not_lt.mp n
          norm_num at eq ε1 close' b
          linarith [close'.1, close'.2]
        have : t < 1736704 := by exact_mod_cast this
        rw [b']; omega
    have d := scale close
    rw [eq, show (2^24 + 2*(t:ℝ) + 1)*2^h*(1/2^40)*log 10 = (2^24 + 2*(t:ℝ) + 1)*2^h*(log 10/2^40) by ring] at d
    obtain ⟨N, e, m, g⟩ := cross fit (ups_clear u hu) (fun n hn => Log10.ten_powers (by omega)) few ht Y0 d room0 hε
      (fun e lo hi => (grid e lo hi).imp fun N h => h.2)
    exact ⟨t, (N, e), ups_hits u hu _ m, g⟩
  · rw [abs_of_neg p] at close close'
    obtain ⟨h, t, h3, h13, t23, eq⟩ := walk_point (c := c) (by norm_num at *; linarith) (by norm_num at *; linarith)
    have t0' : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have h11 : h ≤ 18 := by
      by_contra n
      have : (2:ℝ)^19 ≤ 2^h := by gcongr <;> first | omega | norm_num
      have : (2:ℝ)^24*2^19*(1/2^40) ≤ (2^24 + 2*(t:ℝ) + 1)*2^h*(1/2^40) := by gcongr; linarith
      norm_num at *; linarith
    obtain ⟨u, hu, fit, few, blocks⟩ := downs_at (i := h-11) (by omega)
    rw [show h-11+11 = h by omega] at fit
    have ht : t < u.blocks*2^15 := by
      rcases blocks with b' | ⟨h', b'⟩
      · rw [b']; omega
      · have : h = 18 := by omega
        subst this
        have : (t:ℝ) < 6782976 := by
          by_contra n
          have n := not_lt.mp n
          norm_num at eq ε1 close' b
          linarith [close'.1, close'.2]
        have : t < 6782976 := by exact_mod_cast this
        rw [b']; omega
    have d := scale (m := -cut c) (by rw [← abs_neg]; refine le_trans (le_of_eq ?_) close; congr 1; ring)
    rw [eq, show -((2^24 + 2*(t:ℝ) + 1)*2^h*(1/2^40))*log 10 = (2^24 + 2*(t:ℝ) + 1)*2^h*(-(log 10/2^40)) by ring] at d
    obtain ⟨N, e, m, g⟩ := cross fit (downs_clear u hu) (fun n hn => Log10.tenth_powers (by omega)) few ht Y0 d room0 hε
      (fun e lo hi => (grid e lo hi).imp fun N h => h.2)
    exact ⟨t, (N, e), downs_hits u hu _ m, g⟩

/-! ### From `2^-51` to 1/8 -/

theorem mag_real {x : W} {E m : ℕ} (e1 : 1 ≤ E) (e2 : E ≤ 149) (m1 : 2^23 ≤ m) (m2 : m ≤ 2^24) (code : x.toNat % 2^31 = (E-1)*2^23 + m) :
    |real x| = (m:ℝ)/2^(150-E) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) = m*2^(E-1) := by
    rcases Nat.lt_or_ge m (2^24) with t | t
    · rw [value_fields (by omega), show x.toNat % 2^31/2^23 - 1 = E-1 by omega, show 2^23 + x.toNat % 2^31 % 2^23 = m by omega]
    · have : m = 2^24 := by omega
      subst this
      rw [value_fields (by omega), show x.toNat % 2^31/2^23 - 1 = E by omega, show 2^23 + x.toNat % 2^31 % 2^23 = 2^23 by omega,
        show 2^24 = 2^23*2 by norm_num, mul_assoc, ← pow_succ', show E - 1 + 1 = E by omega]
  unfold real
  rw [abs_div, abs_of_pos T, abs_int, show (val x).natAbs = m*2^(E-1) by have := (val_code x).1; omega, div_eq_div_iff T.ne' (by positivity)]
  push_cast
  rw [mul_assoc, ← pow_add]; congr 2; omega

/-- The sign of a word and of its value. -/
theorem sign_real (x : W) : real x = cond (decide (2^31 ≤ x.toNat)) (-|real x|) |real x| := by
  have T : (0:ℝ) < 2^149 := by positivity
  rcases Nat.lt_or_ge x.toNat (2^31) with s | s
  · rw [decide_eq_false (by omega), Bool.cond_false, abs_of_nonneg]
    unfold real; exact div_nonneg (by exact_mod_cast (val_code x).2.1 s) T.le
  · rw [decide_eq_true s, Bool.cond_true, abs_of_nonpos, neg_neg]
    unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (val_code x).2.2 s) T.le

/-- The function in terms of `F`. -/
theorem lg_F {neg : Bool} {r X : ℝ} (h : r = cond neg (-X) X) : log (1 + r)/log 10 = cond neg (-(F neg X/log 10)) (F neg X/log 10) := by
  subst h
  cases neg
  · rfl
  · unfold AsIfReal.Log1p.F; rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, neg_div, neg_neg, ← sub_eq_add_neg]

theorem F_pos (neg : Bool) {X : ℝ} (X0 : 0 < X) (X1 : X ≤ 1/8) : 0 < F neg X/log 10 := by
  refine div_pos ?_ ln10_pos
  cases neg
  · exact log_pos (by linarith)
  · exact neg_pos.mpr (log_neg (by linarith) (by linarith))

/-- From the magnitude to the function. -/
theorem rounds_F {neg : Bool} {r X : ℝ} (h : r = cond neg (-X) X) (X0 : 0 < X) (X1 : X ≤ 1/8) {y : W}
    (sg : decide (2^31 ≤ y.toNat) = neg) (N : Nearest (F neg X/log 10) (y &&& 0x7fffffff#32)) : Rounds (log (1 + r)/log 10) y := by
  have p := F_pos neg X0 X1
  rw [lg_F h]
  cases neg
  · have s : y.toNat < 2^31 := by simpa using sg
    have my : y &&& 0x7fffffff#32 = y := by apply BitVec.eq_of_toNat_eq; rw [mag_eq]; omega
    rw [my] at N
    exact .inl ⟨p, N⟩
  · have s : 2^31 ≤ y.toNat := by simpa using sg
    rw [Bool.cond_true]
    exact .inr ⟨by linarith, s, by rw [neg_neg]; exact N⟩

/-- The kernel test of one input up to 1/8 means correct rounding. -/
theorem near_real {x y : W} (lo : 0x26000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x3e000000) (ok : nearOk x y = true) :
    Rounds (log (1 + real x)/log 10) y := by
  unfold nearOk at ok
  simp only [forceInt_eq, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨sg, ok⟩ := ok
  have mag := mag_real (x := x) (E := x.toNat % 2^31/2^23) (m := 2^23 + x.toNat % 2^31 % 2^23) (by omega) (by omega) (by omega) (by omega) (by omega)
  have sr := sign_real x
  have g1 : 26 ≤ 150 - x.toNat % 2^31/2^23 := by omega
  have g2 : 150 - x.toNat % 2^31/2^23 = 26 → 2^23 + x.toNat % 2^31 % 2^23 = 2^23 := by omega
  generalize 150 - x.toNat % 2^31/2^23 = g at *
  have m2 : 2^23 + x.toNat % 2^31 % 2^23 ≤ 2^24 := by omega
  have m1 : 2^23 ≤ 2^23 + x.toNat % 2^31 % 2^23 := by omega
  generalize 2^23 + x.toNat % 2^31 % 2^23 = m at *
  generalize decide (2^31 ≤ x.toNat) = neg at *
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have X0 : 0 < (m:ℝ)/2^g := by positivity
  have X1 : (m:ℝ)/2^g ≤ 1/8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases Nat.lt_or_ge 26 g with h | h
    · have a : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2
      have b : (2:ℝ)^27 ≤ 2^g := by gcongr <;> first | omega | norm_num
      rw [one_mul]
      calc (m:ℝ)*8 ≤ 2^24*8 := by gcongr
        _ = 2^27 := by norm_num
        _ ≤ 2^g := b
    · have e : g = 26 := by omega
      rw [g2 e, e]; norm_num
  rw [mag] at sr
  refine rounds_F sr X0 X1 sg ?_
  rw [← mag_eq] at ok
  refine inside_nearest ok ?_
  have n := line_near neg (g := g) (m := m) m2 X1
  rw [← ev_int, abs_sub_comm]
  simp only [Int.cast_natCast]
  refine n.trans (le_of_eq ?_)
  rw [show 100+20*g = 59+19*g + (41+g) by omega, pow_add (2:ℝ) (59+19*g) (41+g)]
  push_cast; field_simp

theorem small_correct {x : W} (lo : 0x26000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x3e000000) (soft : x ∉ hardWords) :
    Rounds (log (1 + real x)/log 10) (small x) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  -- The binade and the significand.
  obtain ⟨k, m, k1, k2, m1, m2, code⟩ : ∃ k m, 4 ≤ k ∧ k ≤ 51 ∧ 2^23 ≤ m ∧ m < 2^24 + cond (k == 4) 1 0 ∧
      x.toNat % 2^31 = (127-k-1)*2^23 + m := by
    by_cases t : x.toNat % 2^31 = 0x3e000000
    · exact ⟨4, 2^24, by norm_num, by norm_num, by norm_num, by decide, by omega⟩
    · exact ⟨127 - x.toNat % 2^31/2^23, 2^23 + x.toNat % 2^31 % 2^23, by omega, by omega, by omega, by omega, by omega⟩
  have m3 : m ≤ 2^24 := by
    cases h : k == 4 <;> rw [h] at m2 <;> simp only [Bool.cond_true, Bool.cond_false] at m2 <;> omega
  have mag := mag_real (x := x) (E := 127-k) (m := m) (by omega) (by omega) m1 m3 code
  rw [show 150-(127-k) = k+23 by omega] at mag
  have sr := sign_real x
  have word : x = wordOf (k+23) m (decide (2^31 ≤ x.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    unfold wordOf
    rw [BitVec.toNat_ofNat, show 149-(k+23) = 127-k-1 by omega]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s, Bool.cond_true, Nat.add_assoc, ← code]; omega
    · rw [decide_eq_false s, Bool.cond_false, Nat.zero_add, ← code]; omega
  have mR : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have mR' : (m:ℝ) ≤ 2^24 := by exact_mod_cast m3
  have X0 : 0 < (m:ℝ)/2^(k+23) := by positivity
  have low : 1/2^k ≤ (m:ℝ)/2^(k+23) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]; gcongr
  have top : (m:ℝ)/2^(k+23) ≤ 2/2^k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (m:ℝ)*2^k ≤ 2^24*2^k := by gcongr
      _ = 2*2^(k+23) := by rw [pow_add]; ring
  have t16 : (1:ℝ)/2^k ≤ 1/16 := by
    have : (2:ℝ)^4 ≤ 2^k := by gcongr; norm_num
    gcongr; norm_num at this; exact this
  have X1 : (m:ℝ)/2^(k+23) ≤ 1/8 := by rw [show (2:ℝ)/2^k = 2*(1/2^k) by ring] at top; linarith
  obtain ⟨f1, f2, V⟩ := value_near fx k1 k2 (by rw [mag]; exact top)
  rw [mag] at sr
  -- The sweep and the listed inputs of this binade and sign.
  obtain ⟨clear, skips⟩ : clearWith (pieces k (decide (2^31 ≤ x.toNat))) k (decide (2^31 ≤ x.toNat)) = true ∧
      skipsWith (pieces k (decide (2^31 ≤ x.toNat))) (decide (2^31 ≤ x.toNat)) = true := by
    cases decide (2^31 ≤ x.toNat)
    · exact ⟨clear_allP k k1 k2, skips_allP k k1 k2⟩
    · exact ⟨clear_allN k k1 k2, skips_allN k k1 k2⟩
  by_cases bad : ∃ u ∈ pieces k (decide (2^31 ≤ x.toNat)), u.g = k+23 ∧ m ∈ u.band.skip ∧ m < u.band.lo + u.band.n
  · obtain ⟨u, hu, ug, ms, mt⟩ := bad
    unfold skipsWith at skips
    have p := List.all_eq_true.mp (List.all_eq_true.mp skips u hu) m ms
    rw [Bool.or_eq_true, Nat.ble_eq, ug, ← word] at p
    have p := point_check (p.resolve_left (by omega)) soft
    rw [outcome_small hi] at p
    unfold checkOk at p
    rw [BitVec.ule, mag_eq, decide_eq_true (by change _ ≤ 0x3e000000; omega), Bool.cond_true] at p
    exact near_real lo hi p
  generalize decide (2^31 ≤ x.toNat) = neg at *
  have FF := lg_F sr
  have Fp := F_pos neg X0 X1
  have Fl : 0.3*(1/2^k) ≤ F neg ((m:ℝ)/2^(k+23))/log 10 := by
    have t1 := Log10.ln10_bounds.2
    have L0 := ln10_pos
    have b : 8/9*((m:ℝ)/2^(k+23)) ≤ F neg ((m:ℝ)/2^(k+23)) := by
      generalize (m:ℝ)/2^(k+23) = X at *
      cases neg
      · have := one_sub_inv_le_log_of_pos (show 0 < 1 + X by linarith)
        have e : 1 - (1+X)⁻¹ = X/(1+X) := by field_simp; ring
        rw [e] at this
        refine le_trans ?_ this
        rw [le_div_iff₀ (by linarith)]; nlinarith
      · have := log_le_sub_one_of_pos (show 0 < 1 - X by linarith)
        unfold AsIfReal.Log1p.F; rw [Bool.cond_true]; linarith
    rw [le_div_iff₀ L0]
    have t0 : (0:ℝ) < 1/2^k := by positivity
    calc 0.3*(1/2^k)*log 10 ≤ 0.3*(1/2^k)*2.3026 := by gcongr
      _ ≤ 8/9*(1/2^k) := by linarith
      _ ≤ 8/9*((m:ℝ)/2^(k+23)) := by gcongr
      _ ≤ _ := b
  have Es : errB k ≤ 1/2^30*(1/2^k) := by
    unfold errB
    have t0 : (0:ℝ) < 1/2^k := by positivity
    generalize (1:ℝ)/2^k = t at *
    have : t^2 ≤ t := by nlinarith
    norm_num at *; linarith
  have V' : |(|dv (smallC x)|) - F neg ((m:ℝ)/2^(k+23))/log 10| ≤ errB k := by
    have a : |log (1 + real x)/log 10| = F neg ((m:ℝ)/2^(k+23))/log 10 := by
      rw [FF]; cases neg
      · exact abs_of_pos Fp
      · rw [Bool.cond_true, abs_neg]; exact abs_of_pos Fp
    rw [← a]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans V
  have v := abs_le.mp V
  have t0 : (0:ℝ) < 1/2^k := by positivity
  have sign : (0 < dv (smallC x) ∧ 0 < log (1 + real x)/log 10) ∨ (dv (smallC x) < 0 ∧ log (1 + real x)/log 10 < 0) := by
    rw [FF] at v ⊢
    cases neg
    · left; rw [Bool.cond_false] at v ⊢; exact ⟨by norm_num at *; linarith, Fp⟩
    · right; rw [Bool.cond_true] at v ⊢; exact ⟨by norm_num at *; linarith, by linarith⟩
  refine rounds_move (nearest_sum f1 f2 (by change dv _ ≠ 0; rcases sign with s | s; exacts [s.1.ne', s.1.ne])) sign fun w N => ?_
  have a : |log (1 + real x)/log 10| = F neg ((m:ℝ)/2^(k+23))/log 10 := by
    rw [FF]; cases neg
    · exact abs_of_pos Fp
    · rw [Bool.cond_true, abs_neg]; exact abs_of_pos Fp
  rw [a]
  exact (sweep_nearest clear k1 k2 m1 m2 V' N).resolve_right bad

/-! ### All inputs -/

/-- **`as_if_log10p1f_cr` is correctly rounded** for every binary32 number above -1. At `±0` it returns its input. -/
theorem _root_.AsIfReal.log10p1f_correct {x : BitVec 32} (fx : finite x) (dom : -1 < real x) :
    (real x = 0 ∧ as_if_log10p1f_cr x = x) ∨ Rounds (log (1 + real x)/log 10) (as_if_log10p1f_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have T : (0:ℝ) < 2^149 := by positivity
  have below : x.toNat < 0xbf800000 := by
    by_contra n
    have a : value AsIf.EFT.Lane.F.n 0x3f800000 ≤ value AsIf.EFT.Lane.F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x3f800000 = 2^149 by decide +kernel] at a
    have b := (val_code x).2.2 (by omega)
    have c := (val_code x).1
    have : (val x : ℝ) ≤ ((-2^149 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
    unfold real at dom
    rw [lt_div_iff₀ T] at dom
    push_cast at this; linarith
  by_cases z : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, of_zero z⟩
    have c := (val_code x).1
    rw [z, show value AsIf.EFT.Lane.F.n 0 = 0 by decide +kernel] at c
    unfold real
    rw [show val x = 0 by omega]; simp
  right
  by_cases hard : x ∈ hardWords
  · have p := List.all_eq_true.mp entries_ok x hard
    rw [Bool.and_eq_true, Nat.ble_eq] at p
    obtain ⟨lo, p⟩ := p
    unfold checkOk at p
    by_cases s : x.toNat % 2^31 ≤ 0x3e000000
    · rw [BitVec.ule, mag_eq, decide_eq_true (by exact s), Bool.cond_true] at p
      exact near_real lo s p
    · rw [BitVec.ule, mag_eq, decide_eq_false (by exact s), Bool.cond_false] at p
      exact back_real dom p
  by_cases tiny : x.toNat % 2^31 < 0x26000000
  · rw [of_tiny z tiny below hard]
    have := tiny_rounds (x := x) (by omega) tiny
    rwa [logb] at this
  rw [of_ordinary (by omega) f below hard]
  by_cases s : x.toNat % 2^31 ≤ 0x3e000000
  · rw [outcome_small s]; exact small_correct (by omega) s hard
  · rw [outcome_main (by omega)]; exact far_correct (by unfold inMain; omega) hard

/-- The other inputs: -1 gives minus infinity, numbers below -1 and minus infinity give the NaN `0x7fc00000`, infinity and `±0` give
themselves, and a NaN `x` gives the NaN `x + x`. -/
theorem _root_.AsIfReal.log10p1f_special :
    as_if_log10p1f_cr 0xbf800000#32 = 0xff800000#32 ∧
    (∀ x : BitVec 32, 0xbf800000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_log10p1f_cr x = 0x7fc00000#32) ∧
    as_if_log10p1f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_log10p1f_cr 0x00000000#32 = 0x00000000#32 ∧ as_if_log10p1f_cr 0x80000000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_log10p1f_cr x = fadd x x :=
  ⟨of_minus_one, fun _ h1 h2 => of_below h1 (by omega), of_infinity, of_zero rfl, of_zero rfl, fun _ h => of_nan h⟩

/-- `log10p1f_special` covers every input that is not a number above -1. -/
theorem _root_.AsIfReal.log10p1f_domain {x : BitVec 32} (h : ¬ (finite x ∧ -1 < real x)) :
    x = 0xbf800000#32 ∨ (0xbf800000 < x.toNat ∧ x.toNat ≤ 0xff800000) ∨ x = 0x7f800000#32 ∨ 0x7f800000 < x.toNat % 2^31 := by
  have T : (0:ℝ) < 2^149 := by positivity
  by_contra c
  rw [not_or, not_or, not_or] at c
  obtain ⟨c1, c2, c3, c4⟩ := c
  have c1 : x.toNat ≠ 0xbf800000 := fun e => c1 (BitVec.eq_of_toNat_eq e)
  have c3 : x.toNat ≠ 0x7f800000 := fun e => c3 (BitVec.eq_of_toNat_eq e)
  have l := x.isLt
  refine h ⟨by unfold finite; rw [F_sign, F_inf]; omega, ?_⟩
  unfold real
  rw [lt_div_iff₀ T]
  suffices v : -2^149 < val x by
    have := (Int.cast_lt (R := ℝ)).mpr v
    push_cast at this; linarith
  rcases Nat.lt_or_ge x.toNat (2^31) with s | s
  · have := (val_code x).2.1 s; omega
  · have a := (val_code x).1
    have b : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) < value AsIf.EFT.Lane.F.n 0x3f800000 := value_strict (by omega)
    rw [show value AsIf.EFT.Lane.F.n 0x3f800000 = 2^149 by decide +kernel] at b
    omega

end AsIfReal.Log10p1
