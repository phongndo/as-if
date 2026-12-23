import AsIfReal.TgammaDeep
import AsIfReal.TgammaPoles
import AsIf.MathCore.TgammaAll

/-!
**`tgammaf` is correctly rounded.** The inputs by size: the ends, `1/x` below `2^-48`, one binade at a time up to 1, one unit at a time above,
and the two sides of each pole.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Below `2^-6` -/

theorem gap_recip {x : W} (x0 : real x ≠ 0) (hi : |real x| < 1/2^48) (norm : 2^23 ≤ (val x).natAbs) (i : ℕ) (h : 2^23 ≤ i) :
    4/5/2^49 ≤ |(|Gamma (real x)| *|real x|) - |real x| *cut i| := by
  have g := gamma_recip x0 (hi.le.trans (by norm_num))
  have r := recip_gap (x := x) (.inl norm) i h
  have sq : (real x)^2 ≤ 1/2^90 := by
    rw [← sq_abs]
    calc |real x|^2 ≤ (1/2^48)^2 := by gcongr
      _ ≤ 1/2^90 := by norm_num
  have b := abs_lt.mp hi
  obtain ⟨G, hG⟩ : ∃ G, G = |Gamma (real x)| *|real x| := ⟨_, rfl⟩
  rw [← hG] at g ⊢
  have g' := abs_le.mp g
  rcases le_abs.mp r with r | r
  · refine le_trans ?_ (neg_le_abs _); linarith [g'.2, b.1]
  · refine le_trans ?_ (le_abs_self _); linarith [g'.1, b.2]

theorem gap_clear {x : W} {neg : Bool} {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1/2^26) (hx : real x = cond neg (-d) d) (c : Clear 2048 (amp0 neg d/d))
    (i : ℕ) (hi : i < 0x7f800000) : 4/5/2^49 ≤ |(|Gamma (real x)| *|real x|) - |real x| *cut i| := by
  have m := pole_near (neg := neg) d0 (by linarith [(by norm_num : (1:ℝ)/2^26 < 1)]) 0
  rw [show -((0:ℕ):ℝ) + cond neg (-d) d = real x by rw [hx]; simp] at m
  have ad : |real x| = d := by rw [hx]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false, abs_neg] <;> exact abs_of_pos d0
  obtain ⟨V, hV⟩ : ∃ V, V = amp0 neg d/d := ⟨_, rfl⟩
  have e : V*d = amp0 neg d := by rw [hV, div_mul_cancel₀ _ d0.ne']
  have m : 0 < V ∧ |(|Gamma (real x)|) - V| ≤ V/2^59 := by rw [hV]; exact m
  rw [← hV] at c
  have k := clear_cut c (by norm_num) hi
  have a := abs_le.mp (amp0_low neg d0.le d1)
  have sq : d^2 ≤ 1/2^52 := by
    calc d^2 ≤ (1/2^26)^2 := by gcongr
      _ = 1/2^52 := by norm_num
  have s : |slope neg*d| ≤ 1/2^26 := by
    rw [abs_mul, abs_of_pos d0]
    have : |slope neg| ≤ 1 := by unfold slope; cases neg <;> simp only [Bool.cond_true, Bool.cond_false, abs_neg] <;> rw [abs_of_pos (by norm_num)] <;> norm_num
    calc _ ≤ 1*(1/2^26) := mul_le_mul this d1 d0.le (by norm_num)
      _ = _ := one_mul _
  have s := abs_le.mp s
  have A : 9/10 ≤ V*d := by rw [e]; linarith [a.1, s.1, s.2]
  rw [ad, mul_comm d, ← sub_mul, abs_mul, abs_of_pos d0]
  have t := abs_sub_le V |Gamma (real x)| (cut i)
  rw [abs_sub_comm V |Gamma (real x)|] at t
  have : (1/2^49 - 1/2^59)*V ≤ |(|Gamma (real x)|) - cut i| := by
    push_cast at k; linarith [m.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right this d0.le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left A (by norm_num))
  norm_num

/-- One of the binades `2^-s` below `2^-6`. -/
theorem polar_rounds {o a c m : ℕ} (a7 : 7 ≤ a) (m0 : 0 < m) (m128 : 128 % m = 0) (ok : ∀ t < 128/m, ∃ S, polarOk o a c m (t*m) S = true)
    {s : ℕ} (s0 : a ≤ s) (s1 : s < a + c) (s48 : s ≤ 48) {x : W} (fx : finite x) (lo : 1/2^s ≤ |real x|) (hi : |real x| < 2/2^s) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have G : (0:ℝ) < 2^s := by positivity
  have pw : (2:ℝ)^(23+s) = 2^23*2^s := pow_add _ _ _
  obtain ⟨M, m1, m2, e, vx⟩ := word_grid (x := x) (g := 23+s) (by omega) (by rw [pw]; refine le_trans (le_of_eq ?_) lo; field_simp)
    (by rw [pw]; refine lt_of_lt_of_eq hi ?_; field_simp)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le m1
  obtain ⟨neg, hn⟩ : ∃ neg : Bool, real x = cond neg (-|real x|) |real x| := by
    rcases le_total 0 (real x) with h | h
    · exact ⟨false, (abs_of_nonneg h).symm⟩
    · exact ⟨true, by rw [Bool.cond_true, abs_of_nonpos h, neg_neg]⟩
  obtain ⟨d, hd⟩ : ∃ d, d = |real x| := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact lt_of_lt_of_le (by positivity) lo
  have sig : (2:ℝ)^7 ≤ 2^s := pow_le_pow_right₀ (by norm_num) (by omega)
  have d1 : d < 1/2^6 := by
    rw [hd]
    refine lt_of_lt_of_le hi ?_
    rw [div_le_div_iff₀ G (by positivity)]; norm_num at sig ⊢; linarith
  -- the theorem and the block
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero m128
  have k1 : 128/m = k := by rw [hk]; exact Nat.mul_div_cancel_left _ m0
  have w0 : 0 < m*2^16 := by positivity
  have T1 : N/(m*2^16) < 128/m := by
    rw [k1, Nat.div_lt_iff_lt_mul w0]
    have : k*(m*2^16) = 2^23 := by rw [show k*(m*2^16) = m*k*2^16 by ring, ← hk]; norm_num
    omega
  obtain ⟨S, ok⟩ := ok _ T1
  simp only [polarOk, Bool.and_eq_true] at ok
  obtain ⟨run, pts⟩ := ok
  obtain ⟨n, hn'⟩ : ∃ n, n = N%(m*2^16) := ⟨_, rfl⟩
  have n1 : n < m*2^16 := by rw [hn']; exact Nat.mod_lt _ w0
  obtain ⟨i, hi'⟩ : ∃ i, i = N/(m*2^16)*m := ⟨_, rfl⟩
  have eN : N = i*2^16 + n := by
    have := Nat.div_add_mod N (m*2^16)
    rw [hi', hn', mul_assoc, mul_comm (N/(m*2^16))]; exact this.symm
  rw [← hi'] at run pts
  have sc : s - a < c := by omega
  obtain ⟨need, hneed⟩ : ∃ need, need = cond (Nat.ble s 26) (cond neg 94211 69635) 2048 := ⟨_, rfl⟩
  have entry : (binades a c)[cond neg c 0 + (s-a)]? = some ⟨neg, s, need⟩ := by
    have l1 : ((List.range c).map fun i => (⟨false, a+i, cond (Nat.ble (a+i) 26) 69635 2048⟩ : Binade)).length = c := by rw [List.length_map, List.length_range]
    unfold binades
    cases neg
    · rw [Bool.cond_false, Nat.zero_add, List.getElem?_append_left (by rw [l1]; exact sc), List.getElem?_map, List.getElem?_range sc, hneed]
      simp only [Option.map_some, Bool.cond_false]
      rw [show a + (s-a) = s by omega]
    · rw [Bool.cond_true, List.getElem?_append_right (by rw [l1]; omega), l1, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range sc, hneed]
      simp only [Option.map_some, Bool.cond_true]
      rw [show a + (s-a) = s by omega]
  have sizes : ∀ b ∈ binades a c, 7 ≤ b.s := by
    intro b hb
    unfold binades at hb
    rcases List.mem_append.mp hb with h | h <;> (obtain ⟨j, -, rfl⟩ := List.mem_map.mp h; dsimp only; omega)
  have cl := polar_clear sizes run n1 entry (d := d) (by rw [hd, e, eN])
  dsimp only at cl
  have hx : real x = cond neg (-d) d := by rw [hd]; exact hn
  have listed : Listed 16 S (cond neg c 0 + (s-a)) n → Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := fun ⟨l, u, v⟩ => by
    have p := List.all_eq_true.mp pts _ (mem_skipHits u v)
    have q1 : Nat.ble c (cond neg c 0 + (s-a)) = neg := by
      cases neg
      · rw [Bool.cond_false, Nat.zero_add, Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
      · rw [Bool.cond_true, Nat.ble_eq]; omega
    have q2 : a + (cond neg c 0 + (s-a)) % c = s := by
      have : (cond neg c 0 + (s-a)) % c = s - a := by
        cases neg
        · rw [Bool.cond_false, Nat.zero_add, Nat.mod_eq_of_lt sc]
        · rw [Bool.cond_true, Nat.add_mod_left, Nat.mod_eq_of_lt sc]
      rw [this]; omega
    unfold polarSpot at p
    dsimp only at p
    rw [q1, q2, ← eN] at p
    refine point_rounds p fx ?_
    rw [hx, hd, e]
    cases neg <;> simp [Spot.num]
    ring
  rcases Nat.lt_or_ge 26 s with big | big
  · -- the branch of the quotient
    rcases cl with l | cl
    · exact listed l
    · rw [show need = 2048 by rw [hneed, show Nat.ble s 26 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega]; rfl] at cl
      have s27 : (2:ℝ)^27 ≤ 2^s := pow_le_pow_right₀ (by norm_num) big
      have d26 : d < 1/2^26 := by
        rw [hd]
        refine lt_of_lt_of_le hi ?_
        rw [div_le_div_iff₀ G (by positivity)]; norm_num at s27 ⊢; linarith
      have s53 : (2:ℝ)^s ≤ 2^53 := pow_le_pow_right₀ (by norm_num) (by omega)
      exact small_rounds fx t (le_trans (one_div_le_one_div_of_le G s53) lo) (hd ▸ d26) fun i _ hi => gap_clear d0 d26.le hx cl i hi
  · have s26 : (2:ℝ)^s ≤ 2^26 := pow_le_pow_right₀ (by norm_num) big
    have d26 : 1/2^26 ≤ d := by rw [hd]; exact le_trans (one_div_le_one_div_of_le G s26) lo
    have mm := pole_near (neg := neg) d0 (by linarith [(by norm_num : (1:ℝ)/2^6 < 1)]) 0
    rw [show -((0:ℕ):ℝ) + cond neg (-d) d = real x by rw [hx]; simp] at mm
    refine finish mm cl (milli := cond neg 22980 16980) (E := cond neg 22.98 16.98) ?_ ?_ ?_ ?_ listed
    · rw [hneed, Nat.ble_eq.mpr big]; cases neg <;> decide
    · cases neg <;> norm_num
    · cases neg <;> norm_num
    · cases neg
      · have hx : real x = d := hx
        rw [is_nearPlus t (by rw [hx]; exact d26) (by rw [hx]; linarith [(by norm_num : (1:ℝ)/2^6 < 1/2)])]
        exact nearPlus_near fx (by rw [hx]; exact d26) (by rw [hx]; linarith [(by norm_num : (1:ℝ)/2^6 < 1/2)])
      · have hx : real x = -d := hx
        rw [is_nearMinus t (by rw [hx]; linarith) (by rw [hx]; linarith [(by norm_num : (1:ℝ)/2^6 < 1/2)])]
        exact nearMinus_near fx (by rw [hx]; linarith [(by norm_num : (1:ℝ)/2^6 < 1/2)]) (by rw [hx]; linarith)

/-! ### From -42 to -1/2 -/

theorem side_all {neg : Bool} {k M : ℕ} (k0 : 1 ≤ k) (k42 : k + cond neg 1 0 ≤ 42) (M0 : 0 < M) (M1 : M < 2^(grid neg k - 1)) {x : W} (fx : finite x)
    {d : ℝ} (hd : d = (M:ℝ)/2^(grid neg k)) (hx : real x = -(k:ℝ) + cond neg (-d) d) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  rcases Nat.lt_or_ge M (2^(grid neg k - 3)) with a | a
  · cases neg
    · exact ring_rounds corner_points (neg := false) (s := 21) ringP_run (by decide) ringP_points (by decide +kernel) (by decide +kernel) k0 k42 M0 a fx hd hx t
    · exact ring_rounds corner_points (neg := true) (s := 20) ringN_run (by decide) ringN_points (by decide +kernel) (by decide +kernel) k0 k42 M0 a fx hd hx t
  · obtain ⟨h, h1, h2, far, mid⟩ : ∃ h : Side, h.neg = neg ∧ h.k = k ∧ farOk h = true ∧ midOk h = true := by
      cases neg
      · exact sides_plus k k0 k42
      · exact sides_minus k k0 (by simp only [Bool.cond_true] at k42; omega)
    subst h1 h2
    rcases Nat.lt_or_ge M (2^(grid h.neg h.k - 2)) with b | b
    · exact mid_rounds corner_points mid k0 k42 a b fx hd hx t
    · exact far_rounds corner_points far k0 k42 b M1 fx hd hx t

theorem left_rounds {x : W} (fx : finite x) (hi : real x ≤ -(1/2)) (lo : -42 < real x) (np : ∀ n : ℕ, real x ≠ -(n:ℝ)) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have ab : |real x| = -real x := abs_of_neg (by linarith)
  obtain ⟨j, hj⟩ : ∃ j, j = ⌊-real x⌋₊ := ⟨_, rfl⟩
  have j0 : (j:ℝ) ≤ -real x := by rw [hj]; exact Nat.floor_le (by linarith)
  have j1 : -real x < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
  have j42 : j < 42 := by
    have : (j:ℝ) < 42 := by linarith
    exact_mod_cast this
  obtain ⟨g, hg⟩ : ∃ g, g = 24 - bits j := ⟨_, rfl⟩
  have shape : ∀ j < 42, bits j ≤ 6 ∧ (j = 0 ∨ 2^bits j ≤ 2*j) ∧ j + 1 ≤ 2^bits j := by decide +kernel
  obtain ⟨b6, l, u⟩ := shape j j42
  have G : (0:ℝ) < 2^g := by positivity
  have pw : (2:ℝ)^24 = 2^bits j*2^g := by rw [← pow_add]; congr 1; omega
  have u' : (j:ℝ) + 1 ≤ 2^bits j := by exact_mod_cast u
  have l' : (2:ℝ)^bits j ≤ 2*(-real x) := by
    rcases l with z | l
    · subst z; rw [show bits 0 = 0 by decide +kernel]; linarith
    · have : (2:ℝ)^bits j ≤ 2*j := by exact_mod_cast l
      linarith
  obtain ⟨m, m1, m2, e, -⟩ := word_grid (x := x) (g := g) (by omega)
    (by rw [ab, div_le_iff₀ G, show (2:ℝ)^23 = 2^24/2 by norm_num, pw]
        have := mul_le_mul_of_nonneg_right l' G.le
        linarith)
    (by rw [ab, lt_div_iff₀ G, pw]; exact mul_lt_mul_of_pos_right (by linarith) G)
  rw [ab, eq_div_iff G.ne'] at e
  have n1 : j*2^g ≤ m := by
    have := mul_le_mul_of_nonneg_right j0 G.le
    rw [e] at this; exact_mod_cast this
  have n2 : m < j*2^g + 2^g := by
    have := mul_lt_mul_of_pos_right j1 G
    rw [e] at this
    have : (m:ℝ) < j*2^g + 2^g := by linarith
    exact_mod_cast this
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n1
  have ex : real x = -(j:ℝ) - (N:ℝ)/2^g := by
    have : -real x = j + (N:ℝ)/2^g := by rw [← mul_left_inj' G.ne', e, add_mul, div_mul_cancel₀ _ G.ne']; push_cast; ring
    linarith
  have half : 2^g = 2*2^(g-1) := by rw [← pow_succ']; congr 1; omega
  have half' : (2:ℝ)^g = 2*2^(g-1) := by exact_mod_cast half
  have g1 : (0:ℝ) < 2^(g-1) := by positivity
  rcases Nat.eq_zero_or_pos N with z | N0
  · exact absurd (by rw [ex, z]; simp) (np j)
  rcases Nat.lt_trichotomy N (2^(g-1)) with h | h | h
  · -- next to `-j`
    have k0 : 1 ≤ j := by
      by_contra z
      have z : j = 0 := by omega
      subst z
      have : (N:ℝ)/2^g < 1/2 := by
        rw [div_lt_iff₀ G, half']
        have : (N:ℝ) < 2^(g-1) := by exact_mod_cast h
        linarith
      rw [ex] at hi; push_cast at hi; linarith
    exact side_all (neg := true) (k := j) (M := N) k0 (by simpa using j42) N0 (by rw [show grid true j = g by rw [hg]; rfl]; exact h) fx (d := (N:ℝ)/2^g)
      (by rw [show grid true j = g by rw [hg]; rfl]) (by rw [ex, Bool.cond_true]; ring) t
  · refine point_rounds (half_points j j42) fx ?_
    rw [ex, h, half']
    simp [Spot.num]; field_simp; ring
  · -- next to `-(j+1)`
    have gr : grid false (j+1) = g := by rw [hg]; rfl
    refine side_all (neg := false) (k := j+1) (M := 2^g - N) (by omega) (by simpa using j42) (by omega) (by rw [gr]; omega) fx (d := ((2^g - N : ℕ):ℝ)/2^g)
      (by rw [gr]) ?_ t
    rw [ex, Bool.cond_false, Nat.cast_sub (by omega)]; push_cast; field_simp; ring

/-! ### All inputs -/

theorem tiny_all {x : W} (lo : 1/2^128 < |real x|) (hi : |real x| < 1/2^53) (t : x ∉ hardInputs) : Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have r := real_mag x
  rw [val_mag, F_sign] at r
  rw [r] at lo hi
  rw [div_lt_div_iff₀ (by positivity) T] at lo
  rw [div_lt_div_iff₀ T (by positivity)] at hi
  refine tiny_rounds t ?_ ?_
  · rw [← not_le, ← value_le, show value F.n 0x200000 = 2^21 by decide +kernel, not_le]
    have : (2:ℝ)^21 < value F.n (x.toNat % 2^31) := by linarith
    exact_mod_cast this
  · rw [← not_le, ← value_le, show value F.n 0x25000000 = 2^96 by decide +kernel, not_le]
    have : (value F.n (x.toNat % 2^31) : ℝ) < 2^96 := by linarith
    exact_mod_cast this

/-- The binade of a number below 1. -/
theorem binade_of {x : W} (lo : 1/2^53 ≤ |real x|) (hi : |real x| < 1) : 2^23 ≤ (val x).natAbs ∧ ∃ s : ℕ, 1 ≤ s ∧ s ≤ 53 ∧ 1/2^s ≤ |real x| ∧ |real x| < 2/2^s := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [real_mag] at lo hi ⊢
  rw [div_le_div_iff₀ (by positivity) T] at lo
  rw [div_lt_one T] at hi
  have lo : 2^96 ≤ (val x).natAbs := by
    have : (2:ℝ)^96 ≤ (val x).natAbs := by norm_num at lo ⊢; linarith
    exact_mod_cast this
  have hi : (val x).natAbs < 2^149 := by exact_mod_cast hi
  have n : 2^23 ≤ (val x).natAbs := le_trans (by norm_num) lo
  obtain ⟨c, m, m1, m2, e⟩ := word_parts n
  have c1 : 73 ≤ c := by
    by_contra h
    have : 2^c ≤ 2^72 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_lt_mul_of_lt_of_le m2 this (by positivity)
    omega
  have c2 : c ≤ 125 := by
    by_contra h
    have : 2^126 ≤ 2^c := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul m1 this
    omega
  refine ⟨n, 126 - c, by omega, by omega, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) T, one_mul, e]
    have : (2:ℝ)^149 = 2^23*2^c*2^(126-c) := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this]; push_cast
    have : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
    gcongr
  · rw [div_lt_div_iff₀ T (by positivity), e]
    have : 2*(2:ℝ)^149 = 2^24*2^c*2^(126-c) := by rw [← pow_add, ← pow_add, ← pow_succ']; congr 1; omega
    rw [this]; push_cast
    have : (m:ℝ) < 2^24 := by exact_mod_cast m2
    gcongr

theorem not_whole {x : W} (x0 : real x < 0) (np : ∀ n : ℕ, real x ≠ -(n:ℝ)) : ¬ (2:ℤ)^149 ∣ val x := by
  intro ⟨n, hn⟩
  have e : real x = n := by unfold real; rw [hn, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp
  have n0 : n < 0 := by rw [e] at x0; exact_mod_cast x0
  refine np n.natAbs ?_
  rw [e, Nat.cast_natAbs, abs_of_neg n0]; push_cast; ring

/-- **Every input with a value of `Γ`.** The result has the sign of `Γ(x)`, also where it underflows to zero. -/
theorem _root_.AsIfReal.tgammaf_correct {x : BitVec 32} (fx : finite x) (np : ∀ n : ℕ, real x ≠ -n) :
    Rounds (Real.Gamma (real x)) (as_if_tgammaf_cr x) := by
  by_cases t : x ∈ hardInputs
  · exact table_rounds hard_words hard_points t
  have x0 : real x ≠ 0 := by simpa using np 0
  rcases le_or_gt |real x| (1/2^128) with a | a
  · exact low_rounds_inf x0 a
  rcases lt_or_ge |real x| (1/2^53) with b | b
  · exact tiny_all a b t
  rcases lt_or_gt_of_ne x0 with n | p
  · have ab : |real x| = -real x := abs_of_neg n
    rcases le_or_gt (real x) (-(1/2)) with c | c
    · rcases lt_trichotomy (real x) (-42) with d | d | d
      · exact deep_rounds fx t d (not_whole n np)
      · exact absurd (by rw [d]; norm_num) (np 42)
      · exact left_rounds fx c d np t
    · obtain ⟨norm, s, s1, s2, lo, hi⟩ := binade_of b (by rw [ab]; linarith)
      have two : 2 ≤ s := by
        by_contra h
        have : s = 1 := by omega
        subst this
        rw [ab] at lo; norm_num at lo; linarith
      rcases Nat.lt_or_ge 48 s with q | q
      · have : (2:ℝ)^49 ≤ 2^s := pow_le_pow_right₀ (by norm_num) q
        have h48 : |real x| < 1/2^48 := lt_of_lt_of_le hi (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at this ⊢; linarith)
        exact small_rounds fx t b (h48.trans (by norm_num)) fun i h _ => gap_recip x0 h48 norm i h
      rcases Nat.lt_or_ge 6 s with r | r
      · rcases Nat.lt_or_ge s 12 with u | u
        · exact polar_rounds (m := 8) (by norm_num) (by norm_num) (by norm_num) polars_3 r u q fx lo hi t
        rcases Nat.lt_or_ge s 21 with v | v
        · exact polar_rounds (m := 4) (by norm_num) (by norm_num) (by norm_num) polars_2 u v q fx lo hi t
        · exact polar_rounds (m := 4) (by norm_num) (by norm_num) (by norm_num) polars_1 v (by omega) q fx lo hi t
      · obtain ⟨L, whole, ok⟩ := edges_minus s two r
        exact edge_rounds whole s1 r (fun _ => two) ok fx (by rw [Bool.cond_true, ab, neg_neg]) lo hi t
  · have ab : |real x| = real x := abs_of_pos p
    rcases lt_or_ge (real x) 1 with c | c
    · obtain ⟨norm, s, s1, s2, lo, hi⟩ := binade_of b (by rw [ab]; exact c)
      rcases Nat.lt_or_ge 48 s with q | q
      · have : (2:ℝ)^49 ≤ 2^s := pow_le_pow_right₀ (by norm_num) q
        have h48 : |real x| < 1/2^48 := lt_of_lt_of_le hi (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at this ⊢; linarith)
        exact small_rounds fx t b (h48.trans (by norm_num)) fun i h _ => gap_recip x0 h48 norm i h
      rcases Nat.lt_or_ge 6 s with r | r
      · rcases Nat.lt_or_ge s 12 with u | u
        · exact polar_rounds (m := 8) (by norm_num) (by norm_num) (by norm_num) polars_3 r u q fx lo hi t
        rcases Nat.lt_or_ge s 21 with v | v
        · exact polar_rounds (m := 4) (by norm_num) (by norm_num) (by norm_num) polars_2 u v q fx lo hi t
        · exact polar_rounds (m := 4) (by norm_num) (by norm_num) (by norm_num) polars_1 v (by omega) q fx lo hi t
      · obtain ⟨L, whole, ok⟩ := edges_plus s s1 r
        exact edge_rounds (neg := false) whole s1 r (fun z => absurd z (by decide)) ok fx ab.symm lo hi t
    rcases lt_or_ge (real x) 2 with d | d
    · obtain ⟨L, whole, ok⟩ := high_first
      exact first_rounds whole ok fx c d t
    rcases lt_or_ge (real x) (35 + 10512/2^18) with e | e
    · obtain ⟨n, hn⟩ : ∃ n, n = ⌊real x - 2⌋₊ := ⟨_, rfl⟩
      have n0 : (n:ℝ) ≤ real x - 2 := by rw [hn]; exact Nat.floor_le (by linarith)
      have n1 : real x - 2 < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
      have n33 : n ≤ 33 := by
        have : (n:ℝ) < 34 := by norm_num at e; linarith
        have : n < 34 := by exact_mod_cast this
        omega
      obtain ⟨h, ok⟩ := highs_ok n n33
      exact high_rounds n33 ok fx (by linarith) (by linarith) e t
    · exact high_rounds_inf fx e

/-- Zeros give infinities with their sign. The negative integers, `-inf` and NaN give the quiet NaN, `+inf` gives itself. -/
theorem _root_.AsIfReal.tgammaf_special : as_if_tgammaf_cr 0x00000000#32 = 0x7f800000#32 ∧ as_if_tgammaf_cr 0x80000000#32 = 0xff800000#32 ∧
    (∀ x : BitVec 32, finite x → ∀ n : ℕ, 1 ≤ n → real x = -n → as_if_tgammaf_cr x = 0x7fc00000#32) ∧
    as_if_tgammaf_cr 0x7f800000#32 = 0x7f800000#32 ∧ as_if_tgammaf_cr 0xff800000#32 = 0x7fc00000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_tgammaf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, fun _ fx _ n1 h => whole_code fx n1 h, high_code (by decide) (by decide), by decide +kernel, fun _ h => nan_code h⟩

end AsIfReal.Tgamma
