import AsIfReal.LgammaCost
import AsIfReal.DigammaWord

/-! The error of the code for the inputs of a binade. One test of the margins stands for all branches. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma (word)
open AsIfReal.Digamma (Arg word_arg left_arg word_fin word_pos word_neg mag mag_pos mag_ge mag_lt mag_form)
open Real (log)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {w : AsIf.MathCore.W} {c i s k p r : ℕ} {q : ℝ}

/-- `linarith` after the powers are computed. The casts stay in the reals. -/
macro "lgam_lin" : tactic => `(tactic| (norm_num [-Nat.ofNat_le_cast, -Nat.cast_le_ofNat, -Nat.one_le_cast, -Nat.ofNat_lt_cast, -Nat.cast_lt_ofNat, -Nat.cast_nonneg] at *; linarith))

theorem ge_val {n : ℤ} (e : q*2^149 = n) : q ≤ real w ↔ n ≤ val w := by
  unfold real; rw [le_div_iff₀ (by positivity), e]; exact_mod_cast Iff.rfl

theorem le_val {n : ℤ} (e : q*2^149 = n) : real w ≤ q ↔ val w ≤ n := by
  unfold real; rw [div_le_iff₀ (by positivity), e]; exact_mod_cast Iff.rfl

theorem mag63 (i : ℕ) : mag 63 i = 1/2 + i/2^24 := by rw [mag_form]; ring
theorem mag64 (i : ℕ) : mag 64 i = 1 + i/2^23 := by rw [mag_form]; ring
theorem mag65 (i : ℕ) : mag 65 i = 2 + i/2^22 := by rw [mag_form]; ring
theorem mag66 (i : ℕ) : mag 66 i = 4 + i/2^21 := by rw [mag_form]; ring
theorem mag67 (i : ℕ) : mag 67 i = 8 + i/2^20 := by rw [mag_form]; ring

/-- A positive input as an argument of the code. -/
theorem arg_pos (hc : c ≤ 191) (hi : i < 2^23) : Arg (mag c i) ⟨word false c i, 0x00000000#32⟩ := by
  have h := word_arg (word_fin (neg := false) hc hi); rwa [word_pos hc hi] at h

/-! ### The margins

`fit` says that `(s*|y| + k)/2^48` covers the error for the numbers `p ≤ i < r` of binade `c`, where `edge` lists the exceptions. -/

def edge : ℕ → List ℕ
  | 63 => [62*2^17]
  | 64 => [0, 2^22]
  | 65 => [0, 2^21]
  | _ => []

def fit (c s k p r : ℕ) : Bool :=
  (decide (c < 63) && Nat.beq s 14 && (Nat.ble 35 k || (decide (c < 58) && Nat.ble 9 k))) ||
  (Nat.beq c 63 && ((Nat.ble r (62*2^17) && Nat.beq s 0 && (Nat.ble 39 k || (Nat.ble (2^17) p && Nat.ble 32 k))) || (Nat.ble (62*2^17) p && Nat.beq s 53 && Nat.beq k 0))) ||
  (Nat.beq c 64 && ((Nat.ble r (2^17) && Nat.beq s 53 && Nat.beq k 0) || (Nat.ble r (2^22) && Nat.beq s 0 && (Nat.ble 23 k || (Nat.ble r (2^20) && Nat.ble 18 k))) ||
    (Nat.ble (2^22) p && Nat.beq s 26 && Nat.beq k 0))) ||
  (Nat.beq c 65 && ((Nat.ble r (2^21) && Nat.beq s 26 && Nat.beq k 0) || (Nat.ble (2^21) p && Nat.beq s 14 && (Nat.ble 35 k || (Nat.ble r (6*2^20) && Nat.ble 29 k))))) ||
  (Nat.beq c 66 && Nat.beq s 14 && [2, 3, 4, 5, 6].any fun n => Nat.ble r ((2*n-3)*2^20) && Nat.ble (603*n+2200) (100*k)) ||
  (Nat.beq c 67 && ((Nat.ble r (2^21) && Nat.beq s 14 && Nat.ble 71 k) || (Nat.ble (2^21) p && Nat.beq s 52 && Nat.beq k 0))) ||
  (decide (68 ≤ c) && decide (c < 134) && Nat.beq k 0 && Nat.ble 28 s && Nat.ble 300000 ((s-28)*(6931*(c-64)-10320)))

theorem cost_mono {r : DF} {X : ℝ} {k' : ℕ} (h : Cost r X s k) (e : k ≤ k') : Cost r X s k' := by
  have : (k:ℝ) ≤ k' := by exact_mod_cast e
  exact Cost.of h (by linarith)

theorem fit_low (c1 : c < 63) (hi : i < 2^23) (hk : 35 ≤ k ∨ c < 58 ∧ 9 ≤ k) :
    Cost (asif_lgamma_pos_df ⟨word false c i, 0x00000000#32⟩) (mag c i) 14 k := by
  have f := word_fin (neg := false) (b := c) (by omega) hi
  have v := word_pos (b := c) (by omega) hi
  have m0 := mag_pos c i
  have m1 : mag c i < 1/2 := lt_of_lt_of_le (mag_lt (n := 63) hi c1) (by norm_num)
  obtain ⟨o, d⟩ := word_ok f
  rw [v] at d
  have ab := abs_of_pos m0
  rw [at_small f (by
    by_contra n
    exact absurd ((ge_val (q := 1/2) (n := 2^148) (by push_cast; norm_num)).mpr (not_lt.mp n)) (by rw [v]; exact not_le.mpr m1))]
  have h := cost_low (t := ⟨word false c i, 0x00000000#32⟩) (w := word false c i) (k := k) o (by rw [d, ab]; exact m1.le) (by rw [d]; exact m0.ne')
    (by rw [d, ab, v]) (by omega) (fun l => ⟨152/10, .inl ⟨by rw [d]; exact m0, rfl⟩, by
      rw [d, ab] at l ⊢
      rcases hk with hk | ⟨c2, -⟩
      · have : (35:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      · exact absurd (mag_lt (n := 58) hi c2) (not_lt.mpr (le_trans (by norm_num) l))⟩)
    (fun l => by rw [d] at l; dsimp only; rwa [v])
  rwa [d] at h

theorem fit_half (hi : i < 2^23) (hk : 39 ≤ k ∨ 2^17 ≤ i ∧ 32 ≤ k) :
    Cost (asif_lgamma_pos_df ⟨word false 63 i, 0x00000000#32⟩) (mag 63 i) 0 k := by
  have v := word_pos (b := 63) (by omega) hi
  have hi' : (i:ℝ) + 1 ≤ 2^23 := by exact_mod_cast hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have m := mag63 i
  have ab : |mag 63 i - 1| = 1/2 - i/2^24 := by rw [m, abs_of_nonpos (by lgam_lin)]; ring
  have l := (ge_val (w := word false 63 i) (q := 1/2) (n := 2^148) (by push_cast; norm_num)).mp (by rw [v, m]; linarith [show 0 ≤ (i:ℝ)/2^24 by positivity])
  have u := (le_val (w := word false 63 i) (q := 3/2) (n := 3*2^148) (by push_cast; norm_num)).mp (by rw [v, m]; lgam_lin)
  rcases hk with hk | ⟨h, hk⟩
  · have : (39:ℝ) ≤ k := by exact_mod_cast hk
    exact cost_middle (arg_pos (by omega) hi) l u (by rw [ab]; lgam_lin) (L := 309/10)
      (.inr (.inr ⟨by rw [m]; lgam_lin, rfl⟩)) (by rw [ab]; lgam_lin)
  · have : (32:ℝ) ≤ k := by exact_mod_cast hk
    have h : (2^17:ℝ) ≤ i := by exact_mod_cast h
    exact cost_middle (arg_pos (by omega) hi) l u (by rw [ab]; lgam_lin) (L := 233/10)
      (.inr (.inl ⟨by rw [m]; lgam_lin, by rw [m]; lgam_lin, rfl⟩)) (by rw [ab]; lgam_lin)

theorem fit_below (hi : i < 2^23) (h : 62*2^17 < i) : Cost (asif_lgamma_pos_df ⟨word false 63 i, 0x00000000#32⟩) (mag 63 i) 53 0 := by
  have hi' : (i:ℝ) + 1 ≤ 2^23 := by exact_mod_cast hi
  have h : (62*2^17:ℝ) + 1 ≤ i := by exact_mod_cast h
  have ab : |mag 63 i - 1| = 1/2 - i/2^24 := by rw [mag63, abs_of_nonpos (by lgam_lin)]; ring
  exact cost_one (arg_pos (by omega) hi) (by rw [ab]; lgam_lin) (by rw [ab]; lgam_lin)

theorem fit_above (i0 : 0 < i) (h : i < 2^17) : Cost (asif_lgamma_pos_df ⟨word false 64 i, 0x00000000#32⟩) (mag 64 i) 53 0 := by
  have h' : (i:ℝ) + 1 ≤ 2^17 := by exact_mod_cast h
  have i0 : (1:ℝ) ≤ i := by exact_mod_cast i0
  have ab : |mag 64 i - 1| = i/2^23 := by rw [mag64, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact cost_one (arg_pos (by omega) (by omega)) (by rw [ab]; lgam_lin) (by rw [ab]; lgam_lin)

theorem fit_mid (i0 : 0 < i) (h : i < 2^22) (hk : 23 ≤ k ∨ i < 2^20 ∧ 18 ≤ k) :
    Cost (asif_lgamma_pos_df ⟨word false 64 i, 0x00000000#32⟩) (mag 64 i) 0 k := by
  have v := word_pos (b := 64) (i := i) (by omega) (by omega)
  have h' : (i:ℝ) ≤ 2^22 := by exact_mod_cast h.le
  have i0 : (1:ℝ) ≤ i := by exact_mod_cast i0
  have m := mag64 i
  have ab : |mag 64 i - 1| = i/2^23 := by rw [m, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  refine cost_middle (arg_pos (by omega) (by omega))
    ((ge_val (q := 1/2) (n := 2^148) (by push_cast; norm_num)).mp (by rw [v, m]; lgam_lin))
    ((le_val (q := 3/2) (n := 3*2^148) (by push_cast; norm_num)).mp (by rw [v, m]; lgam_lin))
    (by rw [ab]; lgam_lin) (L := 152/10) (.inl ⟨by rw [m]; lgam_lin, rfl⟩) ?_
  rw [ab]
  rcases hk with hk | ⟨h, hk⟩
  · have : (23:ℝ) ≤ k := by exact_mod_cast hk
    lgam_lin
  · have : (18:ℝ) ≤ k := by exact_mod_cast hk
    have h : (i:ℝ) ≤ 2^20 := by exact_mod_cast h.le
    lgam_lin

theorem fit_two (hc : c = 64 ∧ 2^22 < i ∨ c = 65 ∧ 0 < i ∧ i ≤ 2^21) (hi : i < 2^23) :
    Cost (asif_lgamma_pos_df ⟨word false c i, 0x00000000#32⟩) (mag c i) 26 0 := by
  have hi' : (i:ℝ) + 1 ≤ 2^23 := by exact_mod_cast hi
  rcases hc with ⟨rfl, h⟩ | ⟨rfl, i0, h⟩
  · have v := word_pos (b := 64) (i := i) (by omega) hi
    have h : (2^22:ℝ) + 1 ≤ i := by exact_mod_cast h
    have m := mag64 i
    have ab : |mag 64 i - 2| = 1 - i/2^23 := by rw [m, abs_of_nonpos (by lgam_lin)]; ring
    refine (cost_two (arg_pos (by omega) hi) (not_le.mp fun n => ?_)
      ((le_val (q := 5/2) (n := 5*2^148) (by push_cast; norm_num)).mp (by rw [v, m]; lgam_lin)) (by rw [ab]; lgam_lin)).1
    have := (le_val (q := 3/2) (n := 3*2^148) (by push_cast; norm_num)).mpr n
    rw [v, m] at this; lgam_lin
  · have v := word_pos (b := 65) (i := i) (by omega) hi
    have h : (i:ℝ) ≤ 2^21 := by exact_mod_cast h
    have i0 : (1:ℝ) ≤ i := by exact_mod_cast i0
    have m := mag65 i
    have ab : |mag 65 i - 2| = i/2^22 := by rw [m, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    refine (cost_two (arg_pos (by omega) hi) (not_le.mp fun n => ?_)
      ((le_val (q := 5/2) (n := 5*2^148) (by push_cast; norm_num)).mp (by rw [v, m]; lgam_lin)) (by rw [ab]; lgam_lin)).1
    have := (le_val (q := 3/2) (n := 3*2^148) (by push_cast; norm_num)).mpr n
    rw [v, m] at this; lgam_lin

theorem fit_upper (c1 : c ≤ 191) (hi : i < 2^23) (l : 5/2 < mag c i) (u : mag c i < 10) {n : ℕ} (h : mag c i < n + 5/2) (hk : 603*n + 2200 ≤ 100*k) :
    Cost (asif_lgamma_pos_df ⟨word false c i, 0x00000000#32⟩) (mag c i) 14 k := by
  have v := word_pos (b := c) c1 hi
  refine (cost_upper (n := n) (arg_pos c1 hi) (not_le.mp fun g => ?_) (not_le.mp fun g => ?_) (not_le.mp fun g => ?_) ?_).1
  · have := (le_val (q := 5/2) (n := 5*2^148) (by push_cast; norm_num)).mpr g
    rw [v] at this; linarith
  · have := (ge_val (q := 10) (n := 10*2^149) (by push_cast; norm_num)).mpr g
    rw [v] at this; linarith
  · have := (ge_val (q := n + 5/2) (n := (2*n+5)*2^148) (by push_cast; ring)).mpr g
    rw [v] at this; linarith
  · have : ((603*n + 2200 : ℕ):ℝ) ≤ ((100*k : ℕ):ℝ) := by exact_mod_cast hk
    push_cast at this; linarith

theorem fit_large (c0 : 67 ≤ c) (c1 : c < 134) (hi : i < 2^23) (l : 10 ≤ mag c i) (hs : c = 67 ∧ s = 52 ∨ 28 ≤ s ∧ 300000 ≤ (s-28)*(6931*(c-64)-10320)) :
    Cost (asif_lgamma_pos_df ⟨word false c i, 0x00000000#32⟩) (mag c i) s 0 := by
  have v := word_pos (b := c) (by omega) hi
  have lv := (ge_val (w := word false c i) (q := 10) (n := 10*2^149) (by push_cast; norm_num)).mp (by rw [v]; exact l)
  have uv : val (word false c i) < 2^70*2^149 := by
    by_contra g
    have := (ge_val (q := 2^70) (n := 2^70*2^149) (by push_cast; norm_num)).mpr (not_lt.mp g)
    rw [v] at this
    exact absurd (mag_lt (n := 134) hi c1) (not_lt.mpr (le_trans (by norm_num) this))
  rcases hs with ⟨rfl, rfl⟩ | ⟨s0, hs⟩
  · exact (cost_large (arg_pos (by omega) hi) lv uv (AsIfReal.Digamma.log_large (by linarith)) (by norm_num) (by norm_num)).1
  · refine (cost_large (arg_pos (by omega) hi) lv uv (log_from (n := c-64) (le_trans (le_of_eq ?_) (mag_ge (le_refl c)))) (by exact_mod_cast s0) ?_).1
    · rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
    · obtain ⟨a, rfl⟩ : ∃ a, s = 28 + a := ⟨s-28, by omega⟩
      have big : 10320 ≤ 6931*(c-64) := by omega
      have e : (300000:ℝ) ≤ a*(6931*((c-64 : ℕ):ℝ) - 10320) := by
        have : ((300000 : ℕ):ℝ) ≤ (((28+a-28)*(6931*(c-64)-10320) : ℕ):ℝ) := by exact_mod_cast hs
        rw [Nat.add_sub_cancel_left, Nat.cast_mul, Nat.cast_sub big] at this
        push_cast at this ⊢; exact this
      push_cast at e ⊢; linarith

/-- **The error in the region of a sweep.** -/
theorem cost_fit (h : fit c s k p r = true) (hi : i < 2^23) (i0 : p ≤ i) (i1 : i < r) (e : i ∉ edge c) :
    Cost (asif_lgamma_pos_df ⟨word false c i, 0x00000000#32⟩) (mag c i) s k := by
  have hi' : (i:ℝ) + 1 ≤ 2^23 := by exact_mod_cast hi
  have n0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  unfold fit at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq, List.any_cons, List.any_nil, Bool.or_false] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h)
  · obtain ⟨⟨c1, rfl⟩, h⟩ := h
    exact fit_low c1 hi h
  · obtain ⟨rfl, ⟨⟨h, rfl⟩, h'⟩ | ⟨⟨h, rfl⟩, rfl⟩⟩ := h
    · exact fit_half hi (h'.imp id fun h => ⟨h.1.trans i0, h.2⟩)
    · exact fit_below hi (lt_of_le_of_ne (h.trans i0) fun g => e (by rw [← g]; decide))
  · obtain ⟨rfl, (⟨⟨h, rfl⟩, rfl⟩ | ⟨⟨h, rfl⟩, h'⟩) | ⟨⟨h, rfl⟩, rfl⟩⟩ := h
    · exact fit_above (Nat.pos_of_ne_zero fun g => e (by rw [g]; decide)) (by omega)
    · exact fit_mid (Nat.pos_of_ne_zero fun g => e (by rw [g]; decide)) (by omega) (h'.imp id fun h => ⟨by omega, h.2⟩)
    · exact fit_two (.inl ⟨rfl, lt_of_le_of_ne (h.trans i0) fun g => e (by rw [← g]; decide)⟩) hi
  · obtain ⟨rfl, ⟨⟨h, rfl⟩, rfl⟩ | ⟨⟨h, rfl⟩, h'⟩⟩ := h
    · exact fit_two (.inr ⟨rfl, Nat.pos_of_ne_zero fun g => e (by rw [g]; decide), by omega⟩) hi
    · have l : (2^21:ℝ) + 1 ≤ i := by exact_mod_cast lt_of_le_of_ne (h.trans i0) fun g => e (by rw [← g]; decide)
      have m := mag65 i
      rcases h' with h' | ⟨h1, h'⟩
      · exact fit_upper (by omega) hi (by rw [m]; lgam_lin) (by rw [m]; lgam_lin) (n := 2)
          (by rw [m]; lgam_lin) (by omega)
      · have u : (i:ℝ) + 1 ≤ 6*2^20 := by exact_mod_cast (by omega : i + 1 ≤ 6*2^20)
        exact fit_upper (by omega) hi (by rw [m]; lgam_lin) (by rw [m]; lgam_lin) (n := 1)
          (by rw [m]; lgam_lin) (by omega)
  · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    have m := mag66 i
    have go {n : ℕ} {R : ℝ} (hr : (r:ℝ) ≤ R) (hR : 4 + R/2^21 ≤ n + 5/2) (hk : 603*n + 2200 ≤ 100*k) :
        Cost (asif_lgamma_pos_df ⟨word false 66 i, 0x00000000#32⟩) (mag 66 i) 14 k := by
      have u : (i:ℝ) + 1 ≤ r := by exact_mod_cast i1
      refine fit_upper (by omega) hi (by rw [m]; lgam_lin) (by rw [m]; lgam_lin) (n := n) ?_ hk
      rw [m]; lgam_lin
    rcases h with h | h | h | h | h
    · exact go (n := 2) (R := 2^20) (by exact_mod_cast h.1) (by norm_num) h.2
    · exact go (n := 3) (R := 3*2^20) (by exact_mod_cast h.1) (by norm_num) h.2
    · exact go (n := 4) (R := 5*2^20) (by exact_mod_cast h.1) (by norm_num) h.2
    · exact go (n := 5) (R := 7*2^20) (by exact_mod_cast h.1) (by norm_num) h.2
    · exact go (n := 6) (R := 9*2^20) (by exact_mod_cast h.1) (by norm_num) h.2
  · have m := mag67 i
    obtain ⟨rfl, ⟨⟨h, rfl⟩, h'⟩ | ⟨⟨h, rfl⟩, rfl⟩⟩ := h
    · have u : (i:ℝ) + 1 ≤ 2^21 := by exact_mod_cast (by omega : i + 1 ≤ 2^21)
      exact fit_upper (by omega) hi (by rw [m]; lgam_lin) (by rw [m]; lgam_lin) (n := 8)
        (by rw [m]; lgam_lin) (by omega)
    · have l : (2^21:ℝ) ≤ i := by exact_mod_cast h.trans i0
      exact fit_large (by omega) (by omega) hi (by rw [m]; lgam_lin) (.inl ⟨rfl, rfl⟩)
  · obtain ⟨⟨⟨⟨c0, c1⟩, rfl⟩, s0⟩, h⟩ := h
    exact fit_large (by omega) c1 hi (le_trans (by norm_num) (mag_ge (n := 68) c0)) (.inr ⟨s0, h⟩)

/-! ### Between -1/2 and 0 -/

def fitN (c k r : ℕ) : Bool := Nat.ble 50 k || (Nat.ble 41 k && Nat.ble r (6*2^20)) || (Nat.ble 37 k && decide (c < 62)) || (Nat.ble 9 k && decide (c < 58))

theorem cost_neg (c1 : c < 63) (h : fitN c k r = true) (hi : i < 2^23) (i1 : i < r) :
    Cost (small ⟨word true c i, 0x00000000#32⟩ ⟨fneg (word true c i), 0x00000000#32⟩) (-mag c i) 14 k := by
  have f := word_fin (neg := true) (b := c) (by omega) hi
  have v := word_neg (b := c) (by omega) hi
  have m0 := mag_pos c i
  have m1 : mag c i ≤ 1/2 := (mag_lt (n := 63) hi c1).le.trans (by norm_num)
  obtain ⟨o, d⟩ := word_ok f
  rw [v] at d
  have ab : |(-mag c i)| = mag c i := by rw [abs_neg, abs_of_pos m0]
  have hk : (50 ≤ k ∨ 41 ≤ k ∧ r ≤ 6*2^20) ∨ 37 ≤ k ∧ c < 62 ∨ 9 ≤ k ∧ c < 58 := by
    simpa only [fitN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, or_assoc] using h
  have h := cost_low (t := ⟨word true c i, 0x00000000#32⟩) (w := fneg (word true c i)) (k := k) o (by rw [d, ab]; exact m1) (by rw [d]; linarith)
    (by rw [d, ab, real_neg, v, neg_neg]) (by omega) (fun l => by
      rw [d, ab] at l ⊢
      rcases hk with (hk | ⟨hk, hr⟩) | ⟨hk, c2⟩ | ⟨hk, c2⟩
      · have : (50:ℝ) ≤ k := by exact_mod_cast hk
        exact ⟨309/10, .inr (.inr ⟨by linarith, rfl⟩), by linarith⟩
      · have : (41:ℝ) ≤ k := by exact_mod_cast hk
        have q : mag c i ≤ 4375/10000 := by
          have u : (i:ℝ) ≤ 6*2^20 := by exact_mod_cast (by omega : i ≤ 6*2^20)
          have p : (2:ℝ)^c/2^64 ≤ 2^62/2^64 := div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity)
          rw [mag_form]
          calc (1 + (i:ℝ)/2^23)*(2^c/2^64) ≤ (1 + 6*2^20/2^23)*(2^62/2^64) := by gcongr
            _ ≤ _ := by norm_num
        exact ⟨233/10, .inr (.inl ⟨by linarith, by linarith, rfl⟩), by linarith⟩
      · have : (37:ℝ) ≤ k := by exact_mod_cast hk
        have q : mag c i ≤ 1/4 := (mag_lt (n := 62) hi c2).le.trans (by norm_num)
        exact ⟨233/10, .inr (.inl ⟨by linarith, by linarith, rfl⟩), by linarith⟩
      · exact absurd (mag_lt (n := 58) hi c2) (not_lt.mpr (le_trans (by norm_num) l)))
    (fun l => by rw [d] at l; dsimp only; rwa [v])
  rwa [d] at h

end AsIfReal.Lgamma
