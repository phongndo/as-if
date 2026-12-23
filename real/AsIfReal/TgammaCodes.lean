import AsIfReal.TgammaWords
import AsIf.MathCore.TgammaAt

/-!
Which branch of the code a real number selects, and the step from a sweep to the rounding.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf

set_option maxRecDepth 10000

/-! ### Words and values -/

theorem code_pos {x : W} (h : 0 < val x) : x.toNat < 2^31 ∧ val x = value F.n x.toNat := by
  obtain ⟨a, -, c⟩ := val_code x
  have s : x.toNat < 2^31 := by
    by_contra g
    exact absurd (c (not_lt.mp g)) (not_le.mpr h)
  rw [Nat.mod_eq_of_lt s] at a
  exact ⟨s, by rw [← a]; omega⟩

theorem code_neg {x : W} (h : val x < 0) : 2^31 ≤ x.toNat ∧ val x = -(value F.n (x.toNat - 2^31) : ℤ) := by
  obtain ⟨a, b, -⟩ := val_code x
  have s : 2^31 ≤ x.toNat := by
    by_contra g
    exact absurd (b (not_le.mp g)) (not_le.mpr h)
  have t : x.toNat % 2^31 = x.toNat - 2^31 := by have := x.isLt; omega
  rw [t] at a
  exact ⟨s, by rw [← a]; omega⟩

theorem pos_le {x : W} (h : 0 < real x) (n : ℕ) {v : ℕ} (hv : value F.n n = v) : (v:ℝ)/2^149 ≤ real x ↔ n ≤ x.toNat := by
  have T : (0:ℝ) < 2^149 := by positivity
  have h' : 0 < val x := by unfold real at h; exact_mod_cast (div_pos_iff_of_pos_right T).mp h
  rw [← value_le, hv]
  unfold real
  rw [(code_pos h').2, div_le_div_iff_of_pos_right T]
  norm_cast

theorem neg_le {x : W} (h : real x < 0) (n : ℕ) {v : ℕ} (hv : value F.n n = v) : real x ≤ -((v:ℝ)/2^149) ↔ 2^31 + n ≤ x.toNat := by
  have T : (0:ℝ) < 2^149 := by positivity
  have h' : val x < 0 := by
    unfold real at h
    by_contra g
    have : (0:ℝ) ≤ val x := by exact_mod_cast not_lt.mp g
    exact absurd h (not_lt.mpr (div_nonneg this T.le))
  obtain ⟨s, e⟩ := code_neg h'
  have q : 2^31 + n ≤ x.toNat ↔ n ≤ x.toNat - 2^31 := by omega
  rw [q, ← value_le, hv]
  unfold real
  rw [e, ← neg_div, div_le_div_iff_of_pos_right T]
  push_cast
  rw [neg_le_neg_iff]
  norm_cast

theorem value_tiny : value F.n 0x32800000 = 2^123 := by decide +kernel
theorem value_half : value F.n 0x3f000000 = 2^148 := by decide +kernel
theorem value_one : value F.n 0x3f800000 = 2^149 := by decide +kernel
theorem value_top : value F.n 0x420c2910 = 9185552*2^131 := by decide +kernel
theorem value_low : value F.n 0x42280000 = 42*2^149 := by decide +kernel

theorem tiny_real : ((2^123 : ℕ) : ℝ)/2^149 = 1/2^26 := by norm_num
theorem half_real : ((2^148 : ℕ) : ℝ)/2^149 = 1/2 := by norm_num
theorem one_real : ((2^149 : ℕ) : ℝ)/2^149 = 1 := by norm_num
theorem top_real : ((9185552*2^131 : ℕ) : ℝ)/2^149 = 35 + 10512/2^18 := by norm_num
theorem low_real : ((42*2^149 : ℕ) : ℝ)/2^149 = 42 := by norm_num

theorem is_plus {x : W} (h : x ∉ hardInputs) (lo : 1/2 ≤ real x) (hi : real x < 35 + 10512/2^18) : as_if_tgammaf_cr x = plus x := by
  have p : 0 < real x := by linarith
  refine at_plus h ((pos_le p _ value_half).mp (half_real ▸ lo)) (not_le.mp fun g => ?_)
  have := (pos_le p _ value_top).mpr g
  rw [top_real] at this
  linarith

theorem is_nearPlus {x : W} (h : x ∉ hardInputs) (lo : 1/2^26 ≤ real x) (hi : real x < 1/2) : as_if_tgammaf_cr x = nearPlus x := by
  have p : 0 < real x := lt_of_lt_of_le (by positivity) lo
  refine at_nearPlus h ((pos_le p _ value_tiny).mp (tiny_real ▸ lo)) (not_le.mp fun g => ?_)
  have := (pos_le p _ value_half).mpr g
  rw [half_real] at this
  linarith

theorem is_nearMinus {x : W} (h : x ∉ hardInputs) (hi : real x ≤ -(1/2^26)) (lo : -(1/2) < real x) : as_if_tgammaf_cr x = nearMinus x := by
  have p : real x < 0 := lt_of_le_of_lt hi (by norm_num)
  refine at_nearMinus h (le_trans (by decide) ((neg_le p _ value_tiny).mp (tiny_real ▸ hi))) (not_le.mp fun g => ?_)
  have := (neg_le p _ value_half).mpr (le_trans (by decide) g)
  rw [half_real] at this
  linarith

theorem is_minus {x : W} (fx : finite x) (h : x ∉ hardInputs) (hi : real x ≤ -(1/2)) (lo : -42 < real x) (ni : ¬ (2:ℤ)^149 ∣ val x) :
    as_if_tgammaf_cr x = minus x := by
  have T : (0:ℝ) < 2^149 := by positivity
  have p : real x < 0 := by linarith
  have v0 : val x < 0 := by
    by_contra g
    have : (0:ℝ) ≤ val x := by exact_mod_cast not_lt.mp g
    exact absurd p (not_lt.mpr (div_nonneg this T.le))
  have v1 : -42*2^149 < val x := by
    unfold real at lo
    rw [lt_div_iff₀ T] at lo
    exact_mod_cast lo
  refine at_minus h (le_trans (by decide) ((neg_le p _ value_half).mp (half_real ▸ hi))) (not_le.mp fun g => ?_) fun _ => regular fx v1 v0 ni
  have := (neg_le p _ value_low).mpr (le_trans (by decide) g)
  rw [low_real] at this
  linarith

theorem abs_quarter {r : W} (fr : finite r) : fle (fabsf r) 0x3e800000#32 = true ↔ |real r| ≤ 1/4 := by
  obtain ⟨fa, va⟩ := mag_word fr
  have w : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by decide +kernel
  have T : (0:ℝ) < 2^149 := by positivity
  rw [fle_iff fa w.1, va, w.2]
  unfold real
  rw [abs_div, abs_of_pos T, div_le_iff₀ T, show (1/4:ℝ)*2^149 = 2^147 by norm_num]
  norm_cast

/-! ### From a sweep to the rounding -/

theorem finish {x y : W} {V E : ℝ} {milli need : ℕ} {L : Prop} (m : Model |Gamma (real x)| V) (c : L ∨ Clear need V)
    (en : enough milli need = true) (E0 : 0 ≤ E) (e : E ≤ milli/1000) (comp : Computed (Gamma (real x)) y E) (listed : L → Rounds (Gamma (real x)) y) :
    Rounds (Gamma (real x)) y := by
  rcases c with l | c
  · exact listed l
  · obtain ⟨a, b⟩ := enough_sound en e
    exact comp.rounds m c a E0 b

/-! ### `1/64 ≤ |x| < 1` -/

theorem edge_rounds {neg : Bool} {s : ℕ} {L : List Plain} (whole : chain 0 L (2^23) = true) (s1 : 1 ≤ s) (s6 : s ≤ 6) (hn : neg = true → 2 ≤ s) (ok : ∀ h ∈ L, edgeOk neg s h = true)
    {x : W} (fx : finite x) (hx : real x = cond neg (-|real x|) |real x|) (lo : 1/2^s ≤ |real x|) (hi : |real x| < 2/2^s) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have G : (0:ℝ) < 2^s := by positivity
  have pw : (2:ℝ)^(23+s) = 2^23*2^s := pow_add _ _ _
  obtain ⟨m, m1, m2, e, -⟩ := word_grid (x := x) (g := 23+s) (by omega) (by rw [pw]; refine le_trans (le_of_eq ?_) lo; field_simp)
    (by rw [pw]; refine lt_of_lt_of_eq hi ?_; field_simp)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le m1
  obtain ⟨h, mem, cov⟩ := chain_mem whole (Nat.zero_le N) (by omega)
  have ok := ok h mem
  simp only [edgeOk, Bool.and_eq_true] at ok
  obtain ⟨⟨run, en⟩, pts⟩ := ok
  obtain ⟨d, hd⟩ : ∃ d, d = |real x| := ⟨_, rfl⟩
  rw [← hd] at hx lo hi e
  have two : (2:ℝ) ≤ 2^s := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) s1
  have big : (2:ℝ)^s ≤ 2^6 := pow_le_pow_right₀ (by norm_num) s6
  have d0 : 1/2^6 ≤ d := le_trans (one_div_le_one_div_of_le G big) lo
  have d0' : 0 < d := lt_of_lt_of_le (by norm_num) d0
  have d1 : d < 1 := lt_of_lt_of_le hi (by rw [div_le_one G]; exact two)
  have m := pole_near (neg := neg) d0' d1 0
  rw [show -((0:ℕ):ℝ) + cond neg (-d) d = real x by rw [hx]; simp] at m
  have en' := List.all_eq_true.mp en _ (part_mem cov)
  have half : 2 ≤ s → d < 1/2 := fun q => by
    refine lt_of_lt_of_le hi ?_
    rw [div_le_iff₀ G]
    have : (2:ℝ)^2 ≤ 2^s := pow_le_pow_right₀ (by norm_num) q
    linarith
  refine finish m (edge_clear s1 hn (by omega) run cov e) en' (E := cond (neg || Nat.beq s 1) 22.98 16.98) ?_ ?_ ?_ fun l => ?_
  · cases (neg || Nat.beq s 1) <;> norm_num
  · cases (neg || Nat.beq s 1) <;> norm_num
  · cases neg
    · have hx : real x = d := hx
      by_cases q : s = 1
      · subst q
        have lo : 1/2 ≤ d := by simpa using lo
        rw [is_plus t (by rw [hx]; exact lo) (by rw [hx]; linarith)]
        have := plus_near fx (n := 0) (by omega) (by rw [hx]; exact lo) (by rw [hx]; simpa using d0'.le) (by rw [hx]; simpa using d1)
        exact this
      · have hs := half (by omega)
        rw [is_nearPlus t (by rw [hx]; linarith) (by rw [hx]; exact hs), show (false || Nat.beq s 1) = false from beq_false_of_ne q]
        exact nearPlus_near fx (by rw [hx]; linarith) (by rw [hx]; exact hs)
    · have hx : real x = -d := hx
      have hs := half (hn rfl)
      rw [is_nearMinus t (by rw [hx]; linarith) (by rw [hx]; linarith)]
      exact nearMinus_near fx (by rw [hx]; linarith) (by rw [hx]; linarith)
  · refine point_rounds (List.all_eq_true.mp pts N (lists_hits cov l)) fx ?_
    rw [hx, e]
    cases neg <;> simp [Spot.num]
    ring

/-! ### `x ≥ 1` -/

theorem first_rounds {L : List Plain} (whole : chain 0 L (2^23) = true) (ok : ∀ h ∈ L, firstOk h = true) {x : W} (fx : finite x) (lo : 1 ≤ real x) (hi : real x < 2) (t : x ∉ hardInputs) :
    Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have ab : |real x| = real x := abs_of_nonneg (by linarith)
  obtain ⟨m, m1, m2, e, -⟩ := word_grid (x := x) (g := 23) (by omega) (by rw [ab]; norm_num; exact lo) (by rw [ab]; norm_num; exact hi)
  rw [ab] at e
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le m1
  obtain ⟨h, mem, cov⟩ := chain_mem whole (Nat.zero_le N) (by omega)
  have ok := ok h mem
  simp only [firstOk, Bool.and_eq_true] at ok
  obtain ⟨⟨run, en⟩, pts⟩ := ok
  have g := first_near lo hi.le
  rw [← abs_of_pos (Gamma_pos_of_pos (show 0 < real x by linarith))] at g
  refine finish g (first_clear run cov e) (List.all_eq_true.mp en _ (part_mem cov)) (E := 16.98) (by norm_num) (by norm_num) ?_ fun l => ?_
  · rw [is_plus t (by linarith) (by linarith)]
    have := plus_near fx (n := 1) (by omega) (by linarith) (by simpa using lo) (by push_cast; linarith)
    exact this
  · refine point_rounds (List.all_eq_true.mp pts N (lists_hits cov l)) fx ?_
    rw [e]; rfl

theorem steps_length : steps.length = 33 := by decide +kernel

theorem high_rounds {n : ℕ} (n33 : n ≤ 33) {h : Plain} (ok : highOk n h = true) {x : W} (fx : finite x) (lo : (n:ℝ) + 2 ≤ real x) (hi : real x < n + 3)
    (top : real x < 35 + 10512/2^18) (t : x ∉ hardInputs) : Rounds (Gamma (real x)) (as_if_tgammaf_cr x) := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have ab : |real x| = real x := abs_of_nonneg (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = bits (n+2) := ⟨_, rfl⟩
  have shape : ∀ n < 34, 2 ≤ bits (n+2) ∧ bits (n+2) ≤ 6 ∧ 2^(bits (n+2)) ≤ 2*(n+2) ∧ n+3 ≤ 2^(bits (n+2)) := by decide +kernel
  obtain ⟨b2, b6, l2, u2⟩ := shape n (by omega)
  simp only [highOk, Bool.and_eq_true] at ok
  rw [← hb] at b2 b6 l2 u2 ok
  obtain ⟨⟨⟨run, ch⟩, en⟩, pts⟩ := ok
  have P : (0:ℝ) < 2^(24-b) := by positivity
  have pw : (2:ℝ)^24 = 2^b*2^(24-b) := by rw [← pow_add]; congr 1; omega
  have l2' : (2:ℝ)^b ≤ 2*(n+2) := by exact_mod_cast l2
  have u2' : (n:ℝ)+3 ≤ 2^b := by exact_mod_cast u2
  obtain ⟨m, m1, m2, e, -⟩ := word_grid (x := x) (g := 24-b) (by omega)
    (by rw [ab, div_le_iff₀ P, show (2:ℝ)^23 = 2^24/2 by norm_num, pw]
        have := mul_le_mul_of_nonneg_right (show (2:ℝ)^b/2 ≤ real x by linarith) P.le
        linarith)
    (by rw [ab, lt_div_iff₀ P, pw]; exact mul_lt_mul_of_pos_right (by linarith) P)
  rw [ab, eq_div_iff P.ne'] at e
  have m3 : (n+2)*2^(24-b) ≤ m := by
    have := mul_le_mul_of_nonneg_right lo P.le
    rw [e] at this; exact_mod_cast this
  have m4 : m < (n+2)*2^(24-b) + 2^(24-b) := by
    have := mul_lt_mul_of_pos_right hi P
    rw [e] at this
    have : (m:ℝ) < (n+2)*2^(24-b) + 2^(24-b) := by linarith
    exact_mod_cast this
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le m3
  obtain ⟨h', mem, cov⟩ := chain_mem ch (Nat.zero_le N) (by omega)
  obtain rfl := List.mem_singleton.mp mem
  have ex : real x = n + 2 + (N:ℝ)/2^(24-b) := by
    rw [eq_comm, ← mul_left_inj' P.ne', add_mul, div_mul_cancel₀ _ P.ne', e]; push_cast; ring
  have len : (steps.take n).length = n := by rw [List.length_take, steps_length]; omega
  have c := high_clear run cov (d := (N:ℝ)/2^(24-b)) (by rw [show 23 - b + 1 = 24 - b by omega])
  rw [len] at c
  have N1 : (N:ℝ)/2^(24-b) ≤ 1 := by rw [div_le_one P]; exact_mod_cast (by omega : N ≤ 2^(24-b))
  have g := up_near (d := (N:ℝ)/2^(24-b)) (by positivity) N1 n
  rw [← ex, ← abs_of_pos (Gamma_pos_of_pos (show 0 < real x by linarith))] at g
  refine finish g c (List.all_eq_true.mp en _ (part_mem cov)) (E := plusError (n+2)) (plusError_bound (by omega)).1 ?_ ?_ fun l => ?_
  · refine le_of_eq (Eq.trans ?_ (left_milli (n+2)))
    simp only [plusError, leftError]
  · rw [is_plus t (by linarith) top]
    exact plus_near fx (n := n+2) (by omega) (by linarith) (by push_cast; exact lo) (by push_cast; linarith)
  · have q := List.all_eq_true.mp pts N (lists_hits cov l)
    have skip : (Nat.beq n 33 && Nat.ble 10512 N) = false := by
      by_contra big
      rw [Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at big
      obtain ⟨rfl, big⟩ := big
      rw [show bits (33+2) = 6 by decide +kernel] at hb
      subst hb
      have : (10512:ℝ) ≤ N := by exact_mod_cast big
      rw [ex] at top
      have : (10512:ℝ)/2^18 ≤ N/2^18 := by gcongr
      norm_num at top this
      linarith
    rw [skip, Bool.false_or] at q
    refine point_rounds q fx ?_
    rw [eq_div_iff P.ne', e]
    simp [Spot.num]

end AsIfReal.Tgamma
