import AsIfReal.DigammaTiny
import AsIfReal.DigammaPoint

/-! `digammaf` below `2^-26` in magnitude: away from the midpoints, and the checked inputs. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Real AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Rsqrt1p (ok_parts)
open AsIfReal.Trigamma (pair_one)
open AsIf.Digamma (split small tinyOk smallK_sound tinyOr isHard_mem hardWords twice lowAll next next_eq)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

variable {x : W} {m p : ℕ}

/-- The word that the code returns. -/
noncomputable def tinyWord (x : W) : W := asif_mc_scale_df_pow2 (small x) (-(split x).2)

theorem tiny_scaled (h : Tiny x m p) : Rounds (dv (small x)*2^p) (tinyWord x) ∧ |digamma (real x)| = |digamma (real x)/2^p| * 2^p := by
  obtain ⟨n, o, P, b0, b1⟩ := small_near h
  have T : (0:ℝ) < 2^p := by positivity
  have k : (-(split x).2).toInt = p := by
    have e := h.ex
    have p1 := h.p1
    rw [BitVec.toInt_neg, e, Int.neg_neg, Int.bmod_def]; split <;> omega
  have t1 := abs_add_le (dv (small x) - digamma (real x)/2^p) (digamma (real x)/2^p)
  have t2 := abs_add_le (digamma (real x)/2^p - dv (small x)) (dv (small x))
  rw [sub_add_cancel] at t1 t2
  rw [abs_sub_comm] at t2
  refine ⟨rounds_scaled o P ?_ ?_ k (h.p1.trans (by norm_num)), ?_⟩
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith
  · rw [abs_div, abs_of_pos T, div_mul_cancel₀ _ T.ne']

/-- **Below `2^-26`, away from the midpoints.** -/
theorem tiny_away (h : Tiny x m p) (a : Away (12/2^48 * |digamma (real x)|) (digamma (real x))) : Rounds (digamma (real x)) (tinyWord x) := by
  obtain ⟨n, -, -, b0, -⟩ := small_near h
  obtain ⟨R, s⟩ := tiny_scaled h
  have T : (1:ℝ) ≤ 2^p := one_le_pow₀ one_le_two
  have low : 1/4 ≤ |digamma (real x)| := by rw [s]; nlinarith
  have near : |dv (small x)*2^p - digamma (real x)| ≤ 12/2^48 * |digamma (real x)| := by
    have e : dv (small x)*2^p - digamma (real x) = (dv (small x) - digamma (real x)/2^p)*2^p := by field_simp
    rw [e, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2^p), s, ← mul_assoc]; gcongr
  refine rounds_same R (near.trans_lt ?_) fun i => near.trans_lt (a.cut ?_ ?_ i)
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith
  · norm_num [-abs_nonneg] at *; linarith

theorem rounds_move {v y : ℝ} {w : W} (h : Rounds v w) (sg : 0 < v ↔ 0 < y) (y0 : y ≠ 0)
    (same : ∀ i, (cut i < |v| ∨ (cut i = |v| ∧ i % 2 = 1)) ↔ (cut i < |y| ∨ (cut i = |y| ∧ i % 2 = 1))) : Rounds y w := by
  have mv {V F : ℝ} {y : W} (h : Nearest V y) (same : ∀ i, (cut i < V ∨ (cut i = V ∧ i % 2 = 1)) ↔ (cut i < F ∨ (cut i = F ∧ i % 2 = 1))) :
      Nearest F y := ⟨h.1, fun i hi => (h.2 i hi).trans (same i)⟩
  rcases h with ⟨v0, n⟩ | ⟨v0, s, n⟩
  · have p := sg.mp v0
    rw [abs_of_pos v0, abs_of_pos p] at same
    exact .inl ⟨p, mv n same⟩
  · have p : y < 0 := lt_of_le_of_ne (not_lt.mp fun c => by linarith [sg.mpr c]) y0
    rw [abs_of_neg v0, abs_of_neg p] at same
    exact .inr ⟨p, s, mv n same⟩

theorem neg_toNat {e : W} (h : e.toInt = -(p:ℤ)) (h1 : p < 2^31) : (-e).toNat = p := by
  rw [BitVec.toNat_neg]
  have := BitVec.toInt_eq_toNat_cond e
  have := e.isLt
  split at * <;> omega

/-- **A checked input.** -/
theorem tiny_point (h : Tiny x m p) (H : tinyOk x = true) : Rounds (digamma (real x)) (tinyWord x) := by
  obtain ⟨R, -⟩ := tiny_scaled h
  obtain ⟨-, up, -, val⟩ := tiny_value h
  obtain ⟨g0, g1⟩ := near_gamma up
  generalize digamma (1 + real x) = u at *
  unfold tinyOk at H
  obtain ⟨a, b, r, H⟩ := smallK_sound H
  simp only [AsIf.Sweep.forceNat_eq] at H
  rw [h.sigCode, neg_toNat h.ex (by have := h.p1; omega), show 127*2^23 + m - 127*2^23 + 2^23 = 2^23 + m by omega] at H
  have m1 := h.m1
  obtain ⟨M, hM⟩ : ∃ M, M = 2^23 + m := ⟨_, rfl⟩
  rw [← hM] at H
  have Mp : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have T : (0:ℝ) < 2^p := by positivity
  have frac : 1/(1 + (m:ℝ)/2^23)*2^p = 2^(p+23)/M := by
    rw [hM, pow_add]; push_cast; field_simp; norm_num
  rw [frac] at val
  have dvr : dv (small x)*2^p = ((a+b : ℤ):ℝ)*2^p/2^149 := by
    unfold dv real; rw [r.hi.eq, r.lo.eq]; push_cast; ring
  rw [dvr] at R
  generalize Nat.add _ _ = c0 at H
  generalize cond (Nat.blt (mid c0) _ || _) (c0+1) c0 = c at H
  have mono {i j : ℕ} (h : i < j) : cut i < cut j := by
    have a : value F.n i < value F.n j := Nat.lt_of_not_le fun l => absurd (value_le.mp l) (by omega)
    have b : value F.n (i+1) ≤ value F.n (j+1) := value_le.mpr (by omega)
    have : mid i < mid j := Nat.add_lt_add_of_lt_of_le a b
    have : (mid i : ℝ) < mid j := by exact_mod_cast this
    unfold cut; gcongr
  -- The value `v` rounds to `c`, and `y` lies between the midpoints around `c`.
  have both {v y : ℝ} (c0 : 0 < c) (l1 : cut (c-1) < v ∨ (cut (c-1) = v ∧ c % 2 = 0)) (l2 : cut (c-1) < y) (r1 : v < cut c ∨ (v = cut c ∧ c % 2 = 0))
      (r2 : y < cut c) (i : ℕ) : (cut i < v ∨ (cut i = v ∧ i % 2 = 1)) ↔ (cut i < y ∨ (cut i = y ∧ i % 2 = 1)) := by
    rcases Nat.lt_trichotomy i c with k | rfl | k
    · have a : cut i ≤ cut (c-1) := by
        rcases Nat.eq_or_lt_of_le (show i ≤ c-1 by omega) with e | e
        · rw [e]
        · exact (mono e).le
      refine iff_of_true ?_ (.inl (a.trans_lt l2))
      rcases l1 with l1 | ⟨l1, l3⟩
      · exact .inl (a.trans_lt l1)
      · rcases Nat.eq_or_lt_of_le (show i ≤ c-1 by omega) with e | e
        · exact .inr ⟨by rw [e, l1], by omega⟩
        · exact .inl ((mono e).trans_eq l1)
    · refine iff_of_false ?_ ?_
      · rintro (e | ⟨e, o⟩)
        · rcases r1 with r1 | ⟨r1, -⟩ <;> linarith
        · rcases r1 with r1 | ⟨-, r3⟩
          · linarith
          · omega
      · rintro (e | ⟨e, o⟩) <;> linarith
    · have := mono k
      refine iff_of_false ?_ ?_
      · rintro (e | ⟨e, o⟩) <;> rcases r1 with r1 | ⟨r1, -⟩ <;> linarith
      · rintro (e | ⟨e, o⟩) <;> linarith
  have cp (i : ℕ) : 0 ≤ cut i := by unfold cut; positivity
  have av : |((a+b : ℤ):ℝ)*2^p/2^149| = (((a+b).natAbs*2^p : ℕ):ℝ)/2^149 := by
    rw [abs_div, abs_mul, abs_int, abs_of_pos T, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; ring
  have half (V : ℕ) : (V:ℝ)/2^149 = (2*V : ℕ)/2^150 := by rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ (2:ℝ) 149]; field_simp
  have two (V i : ℕ) (k : mid i < 2*V ∨ (mid i = 2*V ∧ c % 2 = 0)) : cut i < (V:ℝ)/2^149 ∨ (cut i = (V:ℝ)/2^149 ∧ c % 2 = 0) := by
    rw [half]; unfold cut
    rcases k with k | ⟨k, o⟩
    · have : (mid i : ℝ) < (2*V : ℕ) := by exact_mod_cast k
      left; gcongr
    · exact .inr ⟨by rw [k], o⟩
  have two' (V i : ℕ) (k : 2*V < mid i ∨ (2*V = mid i ∧ c % 2 = 0)) : (V:ℝ)/2^149 < cut i ∨ ((V:ℝ)/2^149 = cut i ∧ c % 2 = 0) := by
    rw [half]; unfold cut
    rcases k with k | ⟨k, o⟩
    · have : ((2*V : ℕ) : ℝ) < mid i := by exact_mod_cast k
      left; gcongr
    · exact .inr ⟨by rw [k], o⟩
  have P23 : (0:ℝ) < 2^(p+23) := by positivity
  have T150 : (0:ℝ) < 2^150 := by positivity
  rw [sign_test] at H
  unfold sgn at val
  by_cases s : 2^31 ≤ x.toNat
  · rw [decide_eq_true s, Bool.not_true, Bool.cond_false] at H
    rw [ite_eq_left s, show -(-1*((2:ℝ)^(p+23)/M)) = 2^(p+23)/M by ring] at val
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq] at H
    obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, ⟨d1, d2⟩, d3⟩ := H
    have d2 : (mid (c-1):ℝ)*(M*10^7) + 2^150*(5772158*M) < 2^150*(2^(p+23)*10^7) := by exact_mod_cast d2
    have d3 : (2:ℝ)^150*(2^(p+23)*10^7) < mid c*(M*10^7) + 2^150*(5772156*M) := by exact_mod_cast d3
    have z : digamma (real x) = u + 2^(p+23)/M := val
    have e1 : cut (c-1) < 2^(p+23)/M - 5772158/10^7 := by
      unfold cut; rw [lt_sub_iff_add_lt, div_add_div _ _ T150.ne' (by positivity), div_lt_div_iff₀ (by positivity) Mp]
      calc _ = (mid (c-1):ℝ)*(M*10^7) + 2^150*(5772158*M) := by ring
        _ < _ := d2
        _ = _ := by ring
    have e2 : 2^(p+23)/M - 5772156/10^7 < cut c := by
      unfold cut; rw [sub_lt_iff_lt_add, div_add_div _ _ T150.ne' (by positivity), div_lt_div_iff₀ Mp (by positivity)]
      calc _ = (2:ℝ)^150*(2^(p+23)*10^7) := by ring
        _ < _ := d3
        _ = _ := by ring
    have y0 : 0 < digamma (real x) := by rw [z]; linarith [cp (c-1)]
    have v0 : 0 < ((a+b : ℤ):ℝ)*2^p/2^149 := by
      have : (0:ℝ) < ((a+b : ℤ):ℝ) := by exact_mod_cast d1
      positivity
    refine rounds_move R (iff_of_true v0 y0) y0.ne' ?_
    rw [av, abs_of_pos y0]
    exact both c0 (two _ _ c2) (by rw [z]; linarith) (two' _ _ c3) (by rw [z]; linarith)
  · rw [decide_eq_false s, Bool.not_false, Bool.cond_true] at H
    rw [ite_eq_right s, one_mul] at val
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq] at H
    obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, ⟨d1, d2⟩, d3⟩ := H
    have d2 : (mid (c-1):ℝ)*(M*10^7) < 2^150*(2^(p+23)*10^7 + 5772156*M) := by exact_mod_cast d2
    have d3 : (2:ℝ)^150*(2^(p+23)*10^7 + 5772158*M) < mid c*(M*10^7) := by exact_mod_cast d3
    have e1 : cut (c-1) < 2^(p+23)/M + 5772156/10^7 := by
      unfold cut; rw [div_add_div _ _ Mp.ne' (by positivity), div_lt_div_iff₀ T150 (by positivity)]
      calc _ < (2:ℝ)^150*(2^(p+23)*10^7 + 5772156*M) := d2
        _ = _ := by ring
    have e2 : 2^(p+23)/M + 5772158/10^7 < cut c := by
      unfold cut; rw [div_add_div _ _ Mp.ne' (by positivity), div_lt_div_iff₀ (by positivity) T150]
      calc _ = (2:ℝ)^150*(2^(p+23)*10^7 + 5772158*M) := by ring
        _ < _ := d3
    have fp : 0 < (2:ℝ)^(p+23)/M := by positivity
    have y0 : digamma (real x) < 0 := by rw [val]; linarith
    have v0 : ((a+b : ℤ):ℝ)*2^p/2^149 < 0 := by
      have : ((a+b : ℤ):ℝ) < 0 := by exact_mod_cast d1
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this T) (by positivity)
    refine rounds_move R (iff_of_false (by linarith) (by linarith)) y0.ne ?_
    rw [av, abs_of_neg y0]
    exact both c0 (two _ _ c2) (by rw [val]; linarith) (two' _ _ c3) (by rw [val]; linarith)

/-! ### One sweep for all exponents below `2^-45` -/

theorem Away.near {δ δ' y y' : ℝ} (a : Away δ y) (h : δ' + |(|y'| - |y|)| ≤ δ) : Away δ' y' := by
  intro z j b c o
  have := a z j b c o
  have t := abs_add_le (|y'| - z*2^j) (|y| - |y'|)
  rw [show |y'| - z*2^j + (|y| - |y'|) = |y| - z*2^j by ring, abs_sub_comm |y| |y'|] at t
  linarith

/-- The sweep over the positive inputs from `2^-46` on. -/
theorem low_away (h : Tiny x m p) (hp : 46 ≤ p)
    (a : Away (22/2^48 * |digamma (mag 18 m)|) (digamma (mag 18 m))) : Away (12/2^48 * |digamma (real x)|) (digamma (real x)) := by
  obtain ⟨-, up, -, val⟩ := tiny_value h
  obtain ⟨g0, g1⟩ := near_gamma up
  generalize digamma (1 + real x) = u at *
  have M0 : (0:ℝ) ≤ (m:ℝ)/2^23 := by positivity
  have M1 : (m:ℝ)/2^23 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast h.m1.le
  have mv : mag 18 m = (1 + (m:ℝ)/2^23)/2^46 := by
    unfold mag AsIf.Digamma.unitS AsIf.Digamma.unitN
    push_cast; norm_num; ring
  have pm : 0 < mag 18 m := by rw [mv]; positivity
  have lm : |mag 18 m| ≤ 1/2^26 := by rw [abs_of_pos pm, mv]; norm_num at *; linarith
  obtain ⟨k0, k1⟩ := near_gamma lm
  have v2 : digamma (mag 18 m) = digamma (1 + mag 18 m) - 1/(1 + (m:ℝ)/2^23)*2^46 := by
    rw [add_comm 1, digamma_add_one (not_pole pm), mv, one_div_div]; ring
  generalize digamma (1 + mag 18 m) = w at *
  obtain ⟨g, hg⟩ : ∃ g, g = 1/(1 + (m:ℝ)/2^23) := ⟨_, rfl⟩
  have G0 : 1/2 ≤ g := by rw [hg, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have G1 : g ≤ 1 := by rw [hg, div_le_one (by linarith)]; linarith
  rw [← hg] at val v2
  have T : (0:ℝ) < 2^p := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1/2^p := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have Q1 : Q ≤ 1/2^46 := by rw [hQ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hp)
  have uq0 : 5772156/10^7*Q ≤ -u*Q := by gcongr; linarith
  have uq1 : -u*Q ≤ 5772158/10^7*Q := by gcongr; linarith
  have b := a.scale (-46)
  have s1 : digamma (mag 18 m)*2^(-46:ℤ) = -(g - w/2^46) := by
    rw [v2, zpow_neg]; norm_num; ring
  have s2 : 22/2^48 * |digamma (mag 18 m)| * 2^(-46:ℤ) = 22/2^48*(g - w/2^46) := by
    rw [mul_assoc, ← abs_of_pos (by positivity : (0:ℝ) < 2^(-46:ℤ)), ← abs_mul, s1, abs_neg,
      abs_of_pos (by norm_num at *; linarith)]
  rw [s1, s2] at b
  have ab : |-(g - w/2^46)| = g - w/2^46 := by rw [abs_neg, abs_of_pos (by norm_num at *; linarith)]
  have size : |digamma (real x)/2^p| = g - sgn x * (u*Q) ∧ (sgn x = 1 ∨ sgn x = -1) := by
    have : digamma (real x)/2^p = u*Q - sgn x * g := by rw [val, hQ]; field_simp; ring
    rw [this]
    unfold sgn; split
    · refine ⟨?_, .inr rfl⟩; rw [abs_of_pos (by norm_num at *; linarith)]; ring
    · refine ⟨?_, .inl rfl⟩; rw [abs_of_neg (by norm_num at *; linarith)]; ring
  obtain ⟨size, two⟩ := size
  have c : Away (12/2^48 * |digamma (real x)/2^p|) (digamma (real x)/2^p) := by
    refine b.near ?_
    rw [ab, size]
    have : |g - sgn x * (u*Q) - (g - w/2^46)| ≤ 462/100/2^48 := by
      rcases two with e | e <;> rw [e, abs_le] <;> constructor <;> norm_num at * <;> linarith
    rcases two with e | e <;> rw [e] at this ⊢ <;> norm_num [-abs_nonneg] at * <;> linarith
  have d := c.scale p
  rw [zpow_natCast, div_mul_cancel₀ _ T.ne', mul_assoc, abs_div, abs_of_pos T, div_mul_cancel₀ _ T.ne'] at d
  exact d

/-! ### The listed inputs -/

theorem tiny_or (h : tinyOr x = true) : x ∈ hardWords ∨ tinyOk x = true := by
  unfold tinyOr at h; rw [Bool.or_eq_true] at h; exact h.symm.imp isHard_mem id

theorem twice_sound {n : ℕ} (h : twice n = true) (e : x.toNat % 2^31 = n) : x ∈ hardWords ∨ tinyOk x = true := by
  unfold twice at h
  rw [Sweep.forceNat_eq, forceWord_eq, forceWord_eq, Bool.and_eq_true] at h
  have lt := x.isLt
  by_cases s : 2^31 ≤ x.toNat
  · have e : x = BitVec.ofNat 32 (2^31+n) := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    exact tiny_or (by rw [e]; exact h.2)
  · have e : x = BitVec.ofNat 32 n := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
    exact tiny_or (by rw [e]; exact h.1)

theorem low_points {l : List ℕ} (H : lowAll l = true) (h : Tiny x m p) (hp : 46 ≤ p) (h0 : 0x200000 < x.toNat % 2^31) (hm : m ∈ l) :
    x ∈ hardWords ∨ tinyOk x = true := by
  have t := List.all_eq_true.mp H m hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq, Nat.blt_eq] at t
  obtain ⟨⟨t1, t2⟩, t3⟩ := t
  have p1 := h.p1
  have m1 := h.m1
  by_cases c : p ≤ 126
  · exact twice_sound (t1 (126-p) (by omega)) (by rw [h.field c]; congr 2; omega)
  · have w := h.low (by omega)
    obtain rfl | rfl : p = 127 ∨ p = 128 := by omega
    · rcases t2 with t2 | t2
      · omega
      · exact twice_sound t2 (by omega)
    · rcases t3 with (t3 | t3) | t3
      · omega
      · omega
      · exact twice_sound t3 (by omega)

/-- What the code returns below `2^-26`. -/
theorem next_tiny (h1 : x.toNat % 2^31 < 0x32800000) : next x = tinyWord x := by
  unfold next AsIf.Digamma.mag
  rw [BitVec.ult, mag_eq, decide_eq_true (show x.toNat % 2^31 < (0x32800000#32 : W).toNat from h1), Bool.cond_true]; rfl

/-- **The code is correct below `2^-26`**, if every input is away from the midpoints or checked. -/
theorem tiny_right (h0 : 0x200000 < x.toNat % 2^31) (h1 : x.toNat % 2^31 < 0x32800000)
    (H : ∀ m p, Tiny x m p → (x ∈ hardWords ∨ tinyOk x = true) ∨ Away (12/2^48 * |digamma (real x)|) (digamma (real x))) :
    Rounds (digamma (real x)) (as_if_digammaf_cr x) := by
  by_cases hard : x ∈ hardWords
  · exact hard_right hard
  · rw [next_eq ⟨h0, by omega, by omega⟩ hard, next_tiny h1]
    obtain ⟨m, p, h⟩ := tiny_of h0 h1
    rcases H m p h with (k | k) | k
    · exact absurd k hard
    · exact tiny_point h k
    · exact tiny_away h k

end AsIfReal.Digamma
