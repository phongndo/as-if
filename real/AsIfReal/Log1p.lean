import AsIfReal.Log1pFar
import AsIfReal.Log1pNear
import AsIf.MathCore.Log1pAll

/-! Correct rounding of `as_if_log1pf_cr`: `log(1 + x)`. Up to 1/8 the proof sweeps over the inputs, beyond it walks over the midpoints of
the results. The inputs that both leave are computed one by one and compared with the exponentials of the midpoints. -/

namespace AsIfReal.Log1p
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Cross Real AsIfReal.Log AsIfReal.Softsign AsIfReal.Sigmoid1
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (const Near)
open AsIf.Log1p
open AsIf.Log2p1 (inMain pairOf clearAt)
open AsIfReal.Asin (cut_mono cut_pos)
open AsIfReal.Invsoftplus (head_range value_next)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### One input -/

theorem edge_real {neg over : Bool} {c : ℕ} {v : ℤ} (ok : edge neg c v over = true) :
    (over = true → (v:ℝ)/2^149 < exp (cond neg (-cut c) (cut c))) ∧ (over = false → exp (cond neg (-cut c) (cut c)) < (v:ℝ)/2^149) := by
  unfold edge at ok
  rw [forceNat_eq, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨dvd, ok⟩ := ok
  have e : ((cond neg (-((mid c/2^50 : ℕ) : ℤ)) ((mid c/2^50 : ℕ) : ℤ) : ℤ) : ℝ)/2^100 = cond neg (-cut c) (cut c) := by
    have m : (mid c : ℝ) = ((mid c/2^50 : ℕ) : ℝ)*2^50 := by
      have : mid c = mid c/2^50*2^50 := by omega
      exact_mod_cast this
    have p : cut c = ((mid c/2^50 : ℕ) : ℝ)/2^100 := by
      unfold cut
      rw [m, show (2:ℝ)^150 = 2^100*2^50 by norm_num, mul_div_mul_right _ _ (by positivity)]
    rw [p]
    cases neg
    · simp only [Bool.cond_false, Int.cast_natCast]
    · simp only [Bool.cond_true, Int.cast_neg, Int.cast_natCast]; ring
  have i := const_is (cond neg (-((mid c/2^50 : ℕ) : ℤ)) ((mid c/2^50 : ℕ) : ℤ)) 0
  rw [e] at i
  obtain ⟨m, k, hm, ok⟩ := exp_is (y := 0) (R := 0) (by simp) (by norm_num) i ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨-, k0⟩, ok⟩ := ok
  obtain ⟨lo, hi⟩ := head_range hm k0
  generalize exp (cond neg (-cut c) (cut c)) = S at *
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

/-- The kernel test of one input means correct rounding. -/
theorem back_real {x y : W} (x1 : -1 < real x) (ok : backOk x y = true) : Rounds (log (1 + real x)) y := by
  unfold backOk at ok
  simp only [forceInt_eq, forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨c0, c1⟩, ok⟩ := ok
  have p : 0 < 1 + real x := by linarith
  have mag : (y &&& 0x7fffffff#32).toNat = y.toNat % 2^31 := mag_eq y
  cases s : BitVec.ult x 0x80000000#32
  · rw [s] at ok
    simp only [Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨⟨y0, a⟩, b⟩ := ok
    have a := (edge_real a).2 rfl
    have b := (edge_real b).1 rfl
    rw [← one_plus, Bool.cond_true] at a b
    rw [← lt_log_iff_exp_lt p] at a
    rw [← log_lt_iff_lt_exp p] at b
    have := cut_pos (y.toNat % 2^31 - 1)
    exact .inr ⟨by linarith, y0, nearest_between (by omega) (by omega) (by rw [mag]; linarith) (by rw [mag]; linarith)⟩
  · rw [s] at ok
    simp only [Bool.cond_true, Bool.and_eq_true, Nat.blt_eq] at ok
    obtain ⟨⟨y0, a⟩, b⟩ := ok
    have a := (edge_real a).2 rfl
    have b := (edge_real b).1 rfl
    rw [← one_plus, Bool.cond_false] at a b
    rw [← lt_log_iff_exp_lt p] at a
    rw [← log_lt_iff_lt_exp p] at b
    rw [Nat.mod_eq_of_lt y0] at a b c0 c1
    have := cut_pos (y.toNat - 1)
    exact .inl ⟨by linarith, nearest_between (by omega) (by omega) a b⟩

/-- From one real number to another of the same sign with the same nearest word. -/
theorem rounds_move {V T : ℝ} {y : W} (h : Rounds V y) (sign : (0 < V ∧ 0 < T) ∨ (V < 0 ∧ T < 0))
    (move : ∀ w, Nearest |V| w → Nearest |T| w) : Rounds T y := by
  rcases sign with ⟨a, b⟩ | ⟨a, b⟩
  · rw [abs_of_pos a, abs_of_pos b] at move
    rcases h with h | h
    · exact .inl ⟨b, move _ h.2⟩
    · linarith [h.1]
  · rw [abs_of_neg a, abs_of_neg b] at move
    rcases h with h | h
    · linarith [h.1]
    · exact .inr ⟨b, h.2.1, move _ h.2.2⟩

/-! ### Beyond 1/8 -/

/-- A midpoint near the size of the logarithm, as a point of a walk. -/
theorem walk_point {c : ℕ} (lo : 1/16 < cut c) (hi : cut c < 90) :
    ∃ h t : ℕ, 3 ≤ h ∧ h ≤ 13 ∧ t < 2^23 ∧ cut c = (2^24 + 2*(t:ℝ) + 1)*2^h*(1/2^31) := by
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
  have e1 : 123 ≤ E := by
    by_contra n
    have : (2:ℝ)^(E-1) ≤ 2^121 := by gcongr <;> first | omega | norm_num
    have : (2^24 + 2*((c%2^23 : ℕ) : ℝ) + 1)*2^(E-1) ≤ 2^25*2^121 := by gcongr; linarith
    rw [m, lt_div_iff₀ (by positivity)] at lo
    norm_num at *; linarith
  have e2 : E ≤ 133 := by
    by_contra n
    have : (2:ℝ)^133 ≤ 2^(E-1) := by gcongr <;> first | omega | norm_num
    have : (2:ℝ)^24*2^133 ≤ (2^24 + 2*((c%2^23 : ℕ) : ℝ) + 1)*2^(E-1) := mul_le_mul (by linarith) this (by positivity) (by positivity)
    rw [m, div_lt_iff₀ (by positivity)] at hi
    norm_num at *; linarith
  refine ⟨E-120, c%2^23, by omega, by omega, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [m, mul_div_assoc, mul_assoc]
  congr 1
  rw [show (2:ℝ)^150 = 2^119*2^31 by norm_num, show E - 1 = (E-120) + 119 by omega, pow_add]
  field_simp

theorem ups_at {i : ℕ} (hi : i < 11) : ∃ u ∈ ups, Fits (Logf.upPowers.getD · ⟨0, 0⟩) (i+3) u ∧ u.blocks ≤ 256 ∧
    (u.blocks = 256 ∨ i = 10 ∧ u.blocks = 99) := by
  have := List.all_eq_true.mp ups_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u hu
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, walk_fits this.1, by omega, by omega⟩
  · exact absurd this (by decide)

theorem downs_at {i : ℕ} (hi : i < 8) : ∃ u ∈ downs, Fits (Logf.downPowers.getD · ⟨0, 0⟩) (i+4) u ∧ u.blocks ≤ 256 ∧
    (u.blocks = 256 ∨ i = 7 ∧ u.blocks = 11) := by
  have := List.all_eq_true.mp downs_fit i (List.mem_range.mpr hi)
  split at this
  · rename_i u hu
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact ⟨u, List.mem_of_getElem? hu, walk_fits this.1, by omega, by omega⟩
  · exact absurd this (by decide)

/-- The size of the logarithm beyond 1/8. -/
theorem log_size {x : W} (hx : inMain x) : (1/8 < real x ∧ 1/9 ≤ log (1 + real x) ∧ log (1 + real x) ≤ 88.7229) ∨
    (real x < -(1/8) ∧ 0.13 ≤ -log (1 + real x) ∧ -log (1 + real x) ≤ 16.6356) := by
  have l2 := Real.log_two_lt_d9
  rcases main_sign hx with ⟨lo, -⟩ | ⟨hi, lo, -⟩
  · left
    have p : 0 < 1 + real x := by linarith
    refine ⟨lo, ?_, ?_⟩
    · have a := one_sub_inv_le_log_of_pos p
      have : (1 + real x)⁻¹ ≤ 8/9 := by rw [inv_le_comm₀ p (by norm_num)]; norm_num; linarith
      linarith
    · have T : (0:ℝ) < 2^149 := by positivity
      have top : 1 + real x ≤ 2^128 := by
        have a : ((2^149 + val x : ℤ) : ℝ) ≤ ((2^277 : ℤ) : ℝ) := by
          have h := hx
          have b : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) ≤ value AsIf.EFT.Lane.F.n 0x7f7fffff := value_le.mpr (by unfold inMain at h; omega)
          rw [show value AsIf.EFT.Lane.F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel] at b
          have := (val_code x).1
          exact Int.cast_le.mpr (by omega)
        rw [one_plus, div_le_iff₀ T]
        push_cast at a ⊢
        exact a.trans (by norm_num)
      have := log_le_log p top
      rw [Real.log_pow] at this
      norm_num at *; linarith
  · right
    have p : 0 < 1 + real x := by have : (0:ℝ) < 1/2^24 := by positivity
                                  linarith
    refine ⟨hi, ?_, ?_⟩
    · have a := log_le_log p (show 1 + real x ≤ 1 - 1/8 by linarith)
      have s := abs_le.mp (abs_log_sub_add_sum_range_le (x := (1/8 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num) 2)
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/8)] at s
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
      norm_num at *; linarith [s.2]
    · have := log_le_log (by positivity) (show (1:ℝ)/2^24 ≤ 1 + real x by linarith)
      rw [log_div (by norm_num) (by positivity), log_one, Real.log_pow] at this
      norm_num at *; linarith

theorem far_correct {x : W} (hx : inMain x) (soft : x ∉ hardWords) : Rounds (log (1 + real x)) (far x) := by
  obtain ⟨o, ε, near, ε1, hε⟩ := far_real hx
  have size := log_size hx
  have sm : (1996:ℝ)/2^49 ≤ 1/2^30 := by norm_num
  have x1 : -1 < real x := by
    rcases main_sign hx with ⟨lo, -⟩ | ⟨hi, lo, -⟩
    · linarith
    · have : (0:ℝ) < 1/2^24 := by positivity
      linarith
  have Y0 : 0 < 1 + real x := by linarith
  have near' := abs_le.mp near
  by_cases far' : ∀ i, ε < |(|log (1 + real x)|) - cut i|
  · -- No midpoint is close.
    have sign : (0 < dv (asif_log_df (pairOf x) 0#32) ∧ 0 < log (1 + real x)) ∨ (dv (asif_log_df (pairOf x) 0#32) < 0 ∧ log (1 + real x) < 0) := by
      rcases size with ⟨-, a, -⟩ | ⟨-, a, -⟩
      · left; norm_num at *; constructor <;> linarith
      · right; norm_num at *; constructor <;> linarith
    refine rounds_move (nearest_sum o.hi o.lo (by
      change dv _ ≠ 0; rcases sign with s | s; exacts [s.1.ne', s.1.ne])) sign fun w N => ?_
    refine Sigmoid1.nearest_of_far N ?_ far'
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans near
  -- The walk.
  push Not at far'
  obtain ⟨c, close⟩ := far'
  have close' := abs_le.mp close
  suffices hit : ∃ N e, hitOk (N, e) = true ∧ gridValue e.1 e.2 = val x by
    obtain ⟨t, e, h, g⟩ := hit
    have p := point_back (hit_sound (t := t) (N := e.1) (e := e.2) h hx g.symm) soft
    have fr : outcome x = far x := outcome_far (by unfold inMain at hx; omega)
    rw [fr] at p
    exact back_real x1 p
  rcases size with ⟨-, a, b⟩ | ⟨-, a, b⟩
  · rw [abs_of_pos (show 0 < log (1 + real x) by linarith)] at close close'
    obtain ⟨h, t, h3, h13, t23, eq⟩ := walk_point (c := c) (by norm_num at *; linarith) (by norm_num at *; linarith)
    obtain ⟨u, hu, fit, few, blocks⟩ := ups_at (i := h-3) (by omega)
    rw [show h-3+3 = h by omega] at fit
    have ht : t < u.blocks*2^15 := by
      rcases blocks with b' | ⟨h', b'⟩
      · rw [b']; omega
      · have : h = 13 := by omega
        subst this
        have : (t:ℝ) < 3244032 := by
          by_contra n
          have n := not_lt.mp n
          norm_num at eq ε1 close'
          linarith [close'.1, close'.2]
        have : t < 3244032 := by exact_mod_cast this
        rw [b']; omega
    obtain ⟨N, e, m, g⟩ := cross fit (ups_clear u hu) (fun n hn => Logf.up_powers (by omega)) few ht Y0 (by rw [← eq]; exact close) ε1 hε
      (fun e lo hi => grid_of hx lo hi)
    exact ⟨t, (N, e), ups_hits u hu _ m, g⟩
  · rw [abs_of_neg (show log (1 + real x) < 0 by linarith)] at close close'
    obtain ⟨h, t, h3, h13, t23, eq⟩ := walk_point (c := c) (by norm_num at *; linarith) (by norm_num at *; linarith)
    have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have t1 : (t:ℝ) + 1 ≤ 2^23 := by exact_mod_cast (show t + 1 ≤ 2^23 by omega)
    have h4 : 4 ≤ h := by
      by_contra n
      have : h = 3 := by omega
      subst this
      norm_num at *; linarith
    have h11 : h ≤ 11 := by
      by_contra n
      have : (2:ℝ)^12 ≤ 2^h := by gcongr <;> first | omega | norm_num
      have : (2:ℝ)^24*2^12*(1/2^31) ≤ (2^24 + 2*(t:ℝ) + 1)*2^h*(1/2^31) := by gcongr; linarith
      norm_num at *; linarith
    obtain ⟨u, hu, fit, few, blocks⟩ := downs_at (i := h-4) (by omega)
    rw [show h-4+4 = h by omega] at fit
    have ht : t < u.blocks*2^15 := by
      rcases blocks with b' | ⟨h', b'⟩
      · rw [b']; omega
      · have : h = 11 := by omega
        subst this
        have : (t:ℝ) < 360448 := by
          by_contra n
          have n := not_lt.mp n
          norm_num at eq ε1 close'
          linarith [close'.1, close'.2]
        have : t < 360448 := by exact_mod_cast this
        rw [b']; omega
    obtain ⟨N, e, m, g⟩ := cross fit (downs_clear u hu) (fun n hn => Logf.down_powers (by omega)) few ht Y0 (by
      rw [← abs_neg]
      refine le_trans (le_of_eq ?_) close
      congr 1; rw [eq]; ring) ε1 hε (fun e lo hi => grid_of hx lo hi)
    exact ⟨t, (N, e), downs_hits u hu _ m, g⟩

/-! ### Up to 1/8 -/

theorem small_correct {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x3e000000) (soft : x ∉ hardWords) :
    Rounds (log (1 + real x)) (small x) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  -- The binade and the significand.
  obtain ⟨k, m, k1, k2, m1, m2, code⟩ : ∃ k m, 4 ≤ k ∧ k ≤ 25 ∧ 2^23 ≤ m ∧ m < 2^24 + cond (k == 4) 1 0 ∧
      x.toNat % 2^31 = (149-(k+23))*2^23 + m := by
    by_cases t : x.toNat % 2^31 = 0x3e000000
    · exact ⟨4, 2^24, by norm_num, by norm_num, by norm_num, by decide, by omega⟩
    · exact ⟨127 - x.toNat % 2^31/2^23, 2^23 + x.toNat % 2^31 % 2^23, by omega, by omega, by omega, by omega, by omega⟩
  have T : (0:ℝ) < 2^149 := by positivity
  have mag : |real x| = (m:ℝ)/2^(k+23) := by
    have v : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) = m*2^(149-(k+23)) := by
      by_cases t : m < 2^24
      · rw [value_fields (by omega), show x.toNat % 2^31/2^23 - 1 = 149-(k+23) by omega, show 2^23 + x.toNat % 2^31 % 2^23 = m by omega]
      · have k4 : k = 4 := by
          by_contra n
          rw [show (k == 4) = false by simpa using n, Bool.cond_false] at m2; omega
        subst k4
        have : m = 2^24 := by simp only [beq_self_eq_true, Bool.cond_true] at m2; omega
        subst this
        rw [show x.toNat % 2^31 = 0x3e000000 by omega]; decide +kernel
    unfold real
    rw [abs_div, abs_of_pos T, abs_int, show (val x).natAbs = m*2^(149-(k+23)) by have := (val_code x).1; omega, div_eq_div_iff T.ne' (by positivity)]
    push_cast
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have m0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m3 : (m:ℝ) ≤ 2^24 := by
    exact_mod_cast (show m ≤ 2^24 by cases h : k == 4 <;> rw [h] at m2 <;> simp only [Bool.cond_true, Bool.cond_false] at m2 <;> omega)
  have a1 : 1/2^25 ≤ |real x| := by
    rw [mag, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1:ℝ)*2^(k+23) ≤ 1*2^48 := by gcongr <;> first | omega | norm_num
      _ = 2^23*2^25 := by norm_num
      _ ≤ _ := by gcongr
  have a2 : |real x| ≤ 1/8 := by
    rw [mag, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (m:ℝ)*8 ≤ 2^24*8 := by gcongr
      _ = 1*2^27 := by norm_num
      _ ≤ _ := by gcongr <;> first | omega | norm_num
  have b := abs_le.mp a2
  obtain ⟨-, near, size⟩ := small_real fx a1 a2
  have N := small_rounds fx a1 a2
  have x2 : real x^2 ≤ 1/8*|real x| := by rw [← sq_abs]; nlinarith [abs_nonneg (real x)]
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) a1
  -- The sweep, for the sign `neg`.
  have main {neg : Bool} (sg : x = wordOf (k+23) m neg) (val : |log (1 + real x)| = F neg ((m:ℝ)/2^(k+23)))
      (sign : (0 < real x + dv (delta x) ∧ 0 < log (1 + real x)) ∨ (real x + dv (delta x) < 0 ∧ log (1 + real x) < 0))
      (clear : clearWith (pieces k neg) k neg = true) : Rounds (log (1 + real x)) (small x) := by
    by_cases bad : ∃ u ∈ pieces k neg, u.g = k+23 ∧ m ∈ u.band.skip ∧ m < u.band.lo + u.band.n
    · obtain ⟨u, hu, ug, ms, mt⟩ := bad
      have s := List.all_eq_true.mp skips_all k (List.mem_range.mpr (by omega))
      rw [Bool.and_eq_true] at s
      have s : skipsWith (pieces k neg) neg = true := by cases neg; exacts [s.1, s.2]
      unfold skipsWith at s
      have p := List.all_eq_true.mp (List.all_eq_true.mp s u hu) m ms
      rw [Bool.or_eq_true, Nat.ble_eq, ug, ← sg] at p
      have p := point_back (p.resolve_left (by omega)) soft
      rw [outcome_small hi] at p
      exact back_real (by linarith) p
    · refine rounds_move N sign fun w Nw => ?_
      rw [val]
      have hV : |(|real x + dv (delta x)|) - F neg ((m:ℝ)/2^(k+23))| ≤ ((m:ℝ)/2^(k+23))^2/2^41 := by
        rw [← val, ← mag, sq_abs]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans near
      exact (sweep_nearest clear k1 k2 m1 m2 hV Nw).resolve_right bad
  have d := abs_le.mp size
  rcases lt_or_ge x.toNat (2^31) with s | s
  · have r0 : 0 < real x := by
      have := (val_code x).2.1 s
      have n : real x ≠ 0 := fun z => by rw [z, abs_zero] at x0; exact lt_irrefl _ x0
      refine lt_of_le_of_ne ?_ (Ne.symm n)
      unfold real; exact div_nonneg (by exact_mod_cast this) T.le
    rw [abs_of_pos r0] at mag x2
    have l0 : 0 < log (1 + real x) := log_pos (by linarith)
    refine main (neg := false) ?_ ?_ (.inl ⟨by linarith, l0⟩) (clear_allP k k1 k2)
    · apply BitVec.eq_of_toNat_eq
      unfold wordOf
      rw [Bool.cond_false, Nat.zero_add, ← code, Nat.mod_eq_of_lt s, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [abs_of_pos l0, mag]; rfl
  · have r0 : real x < 0 := by
      have := (val_code x).2.2 s
      have n : real x ≠ 0 := fun z => by rw [z, abs_zero] at x0; exact lt_irrefl _ x0
      refine lt_of_le_of_ne ?_ n
      unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) T.le
    rw [abs_of_neg r0] at mag x2
    have l0 : log (1 + real x) < 0 := log_neg (by linarith) (by linarith)
    refine main (neg := true) ?_ ?_ (.inr ⟨by linarith, l0⟩) (clear_allN k k1 k2)
    · apply BitVec.eq_of_toNat_eq
      unfold wordOf
      have := x.isLt
      rw [Bool.cond_true, Nat.add_assoc, ← code, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [abs_of_neg l0, ← mag]; unfold F; rw [Bool.cond_true, sub_neg_eq_add]

/-! ### All inputs -/

/-- Below `2^-25` the logarithm rounds to its argument. -/
theorem tiny_correct {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h1 : x.toNat % 2^31 < 0x33000000) : Rounds (log (1 + real x)) x := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : value AsIf.EFT.Lane.F.n (x.toNat % 2^31) < value AsIf.EFT.Lane.F.n 0x33000000 := value_strict h1
  rw [show value AsIf.EFT.Lane.F.n 0x33000000 = 2^124 by decide +kernel] at v
  have v0 : 0 < value AsIf.EFT.Lane.F.n (x.toNat % 2^31) := by
    have := value_strict (show 0 < x.toNat % 2^31 by omega)
    omega
  have size : |real x| = (value AsIf.EFT.Lane.F.n (x.toNat % 2^31) : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, abs_int]; congr 2; have := (val_code x).1; omega
  have hi : |real x| < 1/2^25 := by
    rw [size, div_lt_div_iff₀ T (by positivity)]
    have : (value AsIf.EFT.Lane.F.n (x.toNat % 2^31) : ℝ) < ((2^124 : ℕ) : ℝ) := Nat.cast_lt.mpr v
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    calc _ < (2:ℝ)^124*2^25 := by gcongr
      _ = _ := by norm_num
  have x0 : 0 < |real x| := by rw [size]; have : (0:ℝ) < value AsIf.EFT.Lane.F.n (x.toNat % 2^31) := by exact_mod_cast v0
                               positivity
  refine Expm1.rounds_self (by omega) (by omega) ?_
  have h1 : |real x| ≤ 1/2 := hi.le.trans (by norm_num)
  have s := abs_log_sub_add_sum_range_le (x := -real x) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add] at s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  rw [show 0 + (-real x)^(0+1)/(((0:ℕ):ℝ)+1) + (-real x)^(1+1)/(((1:ℕ):ℝ)+1) + log (1 + real x) = log (1 + real x) - real x + real x^2/2 by
    push_cast; ring] at s
  have t : |real x|^(2+1)/(1 - |real x|) ≤ |real x| *(1/2^49) := by
    rw [div_le_iff₀ (by linarith), pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ x0.le
    calc |real x|^2 ≤ (1/2^25)^2 := by gcongr
      _ = 1/2^49*(1/2) := by norm_num
      _ ≤ _ := by gcongr; linarith
  have u : real x^2 ≤ |real x| *(1/2^25) := by rw [← sq_abs, sq]; gcongr
  have s := abs_le.mp (s.trans t)
  have u0 := sq_nonneg (real x)
  rw [abs_lt]
  obtain ⟨q1, q2⟩ := s
  constructor <;> norm_num [-abs_nonneg] at q1 q2 u ⊢ <;> linarith

/-- **`as_if_log1pf_cr` is correctly rounded** for every binary32 number above -1. At `±0` it returns its input. -/
theorem _root_.AsIfReal.log1pf_correct {x : BitVec 32} (fx : finite x) (x0 : -1 < real x) :
    (real x = 0 ∧ as_if_log1pf_cr x = x) ∨ Rounds (log (1 + real x)) (as_if_log1pf_cr x) := by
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
  by_cases z : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, of_zero z⟩
    have c := (val_code x).1
    rw [z, show value AsIf.EFT.Lane.F.n 0 = 0 by decide +kernel] at c
    unfold real
    rw [show val x = 0 by omega]; simp
  right
  by_cases tiny : x.toNat % 2^31 < 0x33000000
  · rw [of_tiny z tiny below]; exact tiny_correct z tiny
  by_cases hard : x ∈ hardWords
  · exact back_real x0 (List.all_eq_true.mp entries_ok x hard)
  rw [of_ordinary (by omega) f below hard]
  by_cases s : x.toNat % 2^31 ≤ 0x3e000000
  · rw [outcome_small s]; exact small_correct (by omega) s hard
  · rw [outcome_far (by omega)]; exact far_correct (by unfold inMain; omega) hard

/-- The other inputs: -1 gives minus infinity, numbers below -1 and minus infinity give the NaN `0x7fc00000`, infinity and `±0` give
themselves, and a NaN `x` gives the NaN `x + x`. -/
theorem _root_.AsIfReal.log1pf_special :
    as_if_log1pf_cr 0xbf800000#32 = 0xff800000#32 ∧
    (∀ x : BitVec 32, 0xbf800000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_log1pf_cr x = 0x7fc00000#32) ∧
    as_if_log1pf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_log1pf_cr 0x00000000#32 = 0x00000000#32 ∧ as_if_log1pf_cr 0x80000000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_log1pf_cr x = fadd x x :=
  ⟨of_minus_one, fun _ h1 h2 => of_below h1 (by omega), of_infinity, of_zero rfl, of_zero rfl, fun _ h => of_nan h⟩

end AsIfReal.Log1p
