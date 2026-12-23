import Mathlib.Analysis.Complex.ExponentialBounds
import AsIfReal.Exprel
import AsIfReal.Asin
import AsIfReal.Logf
import AsIfReal.Log2
import AsIf.MathCore.InvsoftplusTable
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The parts of the proof for `invsoftplusf`: the makers, the walk over the midpoints of the results for the inputs below 1/4, the
logarithm of a pair, and `e^x - 1`. -/

namespace AsIfReal.Invsoftplus
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (const Near Make Span pointIs pointOk of_pointRange coverOk_sound)
open AsIf.Softplus (scaled softplusAt)
open AsIf.Invsoftplus (backAt sizeAt sizeOne Walk settled besideOk beside gapOk apart edgeAt backIs codeOf edges walks edges_below edges_above walks_cover
  walkFits walks_fit all_walks floorOf lossOf hardWords outcome outcomeF_sound pair closeLow closeHigh lessOne tiny low high)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The function and its inverse -/

/-- `log(1 + e^t)` is the inverse of `size`. -/
noncomputable def soft (t : ℝ) : ℝ := Softplus.softplus t
noncomputable def size (x : ℝ) : ℝ := log (exp x - 1)

theorem soft_pos (t : ℝ) : 0 < soft t := log_pos (by linarith [exp_pos t])

theorem grow_one {x : ℝ} (h : 0 < x) : 0 < exp x - 1 := by linarith [add_one_lt_exp h.ne']

theorem soft_size {x : ℝ} (h : 0 < x) : soft (size x) = x := by
  unfold soft Softplus.softplus size
  rw [exp_log (grow_one h), show 1 + (exp x - 1) = exp x by ring, log_exp]

theorem size_soft (t : ℝ) : size (soft t) = t := by
  unfold size soft Softplus.softplus
  rw [exp_log (by positivity), add_sub_cancel_left, log_exp]

theorem soft_lt {a b : ℝ} : soft a < soft b ↔ a < b := by
  unfold soft Softplus.softplus
  rw [log_lt_log_iff (by positivity) (by positivity), add_lt_add_iff_left, exp_lt_exp]

theorem soft_le {a b : ℝ} : soft a ≤ soft b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, soft_lt]

theorem exp_near {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1/2^20) : exp d ≤ 1 + 1.00001*d := by
  have a := abs_exp_sub_one_sub_id_le (x := d) (by rw [abs_of_nonneg d0]; exact d1.trans (by norm_num))
  have b := (abs_le.mp a).2
  have : d^2 ≤ 1/2^20*d := by rw [pow_two]; gcongr
  norm_num at this ⊢; linarith

theorem soft_step {a b d : ℝ} (d0 : 0 ≤ d) (h : b ≤ a + d) : soft b ≤ exp d*soft a := by
  have p := one_add_mul_self_le_rpow_one_add (show -1 ≤ exp a by linarith [exp_pos a]) (one_le_exp d0)
  have q : log (1 + exp b) ≤ log ((1 + exp a)^(exp d)) := by
    apply log_le_log (by positivity)
    refine le_trans ?_ p
    rw [← exp_add]
    have : exp b ≤ exp (d + a) := exp_le_exp.mpr (by linarith)
    linarith
  rwa [log_rpow (by positivity)] at q

/-- A small change of the argument is a relative change of the value. -/
theorem soft_close {a b d : ℝ} (h : |a - b| ≤ d) (d1 : d ≤ 1/2^20) : |soft b - soft a| ≤ 1.0001*d*soft a := by
  have d0 := (abs_nonneg _).trans h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have e := exp_near d0 d1
  have A := soft_pos a
  have B := soft_pos b
  have s1 := (soft_step d0 (show b ≤ a + d by linarith)).trans (mul_le_mul_of_nonneg_right e A.le)
  have s2 := (soft_step d0 (show a ≤ b + d by linarith)).trans (mul_le_mul_of_nonneg_right e B.le)
  have m1 : d*soft b ≤ d*((1 + 1.00001*d)*soft a) := by gcongr
  have m2 : d*(1.00001*d*soft a) ≤ d*(1.00001*(1/2^20)*soft a) := by gcongr
  have P := mul_nonneg d0 A.le
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- The inverse at two close arguments below 1/4. -/
theorem size_step {x z d : ℝ} (x0 : 0 < x) (h : x ≤ z) (hd : z ≤ x + d*x) (d1 : d ≤ 1/2^20) (x1 : x ≤ 1/4) :
    size z - size x ≤ 2.1*d := by
  have E := grow_one x0
  have d0 : 0 ≤ d := by
    by_contra n
    have := mul_neg_of_neg_of_pos (not_le.mp n) x0
    linarith
  have w0 : 0 ≤ z - x := by linarith
  have w1 : z - x ≤ d*x := by linarith
  have w2 : d*x ≤ d*(1/4) := by gcongr
  have e := exp_near w0 (by linarith)
  have g : x ≤ exp x - 1 := by linarith [add_one_le_exp x]
  have key : exp z - 1 ≤ (1 + 2.1*d)*(exp x - 1) := by
    have a : exp z = exp (z - x)*exp x := by rw [← exp_add]; congr 1; ring
    have b : exp (z - x)*exp x ≤ (1 + 1.00001*(d*x))*exp x := by
      gcongr; exact e.trans (by linarith)
    have c : d*x ≤ d*(exp x - 1) := by gcongr
    have f : d*x*(exp x - 1) ≤ d*(1/4)*(exp x - 1) := by gcongr
    rw [a]
    have r : (1 + 1.00001*(d*x))*exp x = exp x + 1.00001*(d*x*(exp x - 1)) + 1.00001*(d*x) := by ring
    rw [r] at b
    have P := mul_nonneg d0 E.le
    norm_num at *; linarith
  have q : (exp z - 1)/(exp x - 1) ≤ 1 + 2.1*d := by rwa [div_le_iff₀ E]
  have Z : 0 < exp z - 1 := grow_one (by linarith)
  unfold size
  rw [← log_div Z.ne' E.ne']
  have := log_le_sub_one_of_pos (div_pos Z E)
  linarith

/-! ### The makers -/

theorem power_const {u k : ℤ} (h : 0 ≤ u + 100 - k) (y : ℝ) :
    Is y (const ((2^(u + 100 - k).toNat : ℕ) : ℤ)) ((2:ℝ)^u/2^k) := by
  have a := const_is ((2^(u + 100 - k).toNat : ℕ) : ℤ) y
  have e : (((2^(u + 100 - k).toNat : ℕ) : ℤ) : ℝ)/2^100 = (2:ℝ)^u/2^k := by
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num), ← zpow_sub₀ (by norm_num)]
    congr 1; push_cast; omega
  rwa [e] at a

/-- **The inverse, at the midpoints of the results.** -/
theorem back_makes {g : ℕ} (hg : g ≤ 79) (u : ℤ) (n d l : ℕ) :
    Makes (backAt g u n d l) (fun _ => True) (fun X => soft (X - 1/2^(g+1)) + 2^u) := by
  intro R z f hR h y hy _
  unfold backAt at h
  obtain ⟨m, k, hm, h⟩ := softplus_makes n d l R _ _ hR h y hy trivial
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k0, h⟩ := h
  have e : ((z - ((2^(79-g) : ℕ) : ℤ) : ℤ) : ℝ)/2^80 + y = z/2^80 + y - 1/2^(g+1) := by
    have : (2:ℝ)^80 = 2^(79-g)*2^(g+1) := by rw [← pow_add]; congr 1; omega
    rw [Int.cast_sub, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, sub_div, show (2:ℝ)^(79-g)/2^80 = 1/2^(g+1) by
      rw [this]; field_simp]
    ring
  rw [e] at hm
  obtain ⟨m', hm', h⟩ := add_is hm (power_const k0 y) h
  exact ⟨m', k, by rw [add_div]; exact hm', h⟩

/-- `|log(e^x - 1)|`. -/
noncomputable def sided (up : Bool) (x : ℝ) : ℝ := cond up (size x) (-size x)

theorem size_flip {x : ℝ} (h : 0 < x) : size x = x + log (1 - exp (-x)) := by
  have E := grow_one h
  have a : 0 < 1 - exp (-x) := by have := exp_lt_one_iff.mpr (show -x < 0 by linarith); linarith
  have : exp x - 1 = exp x*(1 - exp (-x)) := by rw [mul_sub, mul_one, ← exp_add]; simp
  unfold size
  rw [this, log_mul (exp_pos x).ne' a.ne', log_exp]

theorem size_makes (up : Bool) (n d l c : ℕ) : Makes (sizeAt up n d l c) (fun x => 0 < x) (sided up) := by
  intro R z f hR h y hy pos
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold sizeAt at h
  obtain ⟨U, k, hU, h⟩ := exp_is hy hR (negative_argument z y) h
  rw [Bool.and_eq_true, decide_eq_true_eq, hold_eq] at h
  obtain ⟨k0, h⟩ := h
  have sh := shift_is k0 y1 hU
  rw [show exp (-(z/2^80 + y))/2^k*2^k = exp (-(z/2^80 + y)) by field_simp] at sh
  obtain ⟨u, hu, h⟩ := sub_is (one_is y) sh h
  obtain ⟨-, L, hL, h⟩ := log_is hy hR hu h
  obtain ⟨F, hF, h⟩ := add_is (argument_is z y) hL h
  rw [← size_flip pos] at hF
  cases up
  · rw [cond_f, hold_eq] at h
    refine ⟨_, 0, ?_, h⟩
    rw [zpow_zero, div_one]
    unfold Is at hF ⊢
    dsimp only
    rw [line_scale]
    change |-size (z/2^80 + y)*2^100 - ((-1 : ℤ) : ℝ)*line F.p y| ≤ _
    rw [show -size (z/2^80 + y)*2^100 - ((-1 : ℤ) : ℝ)*line F.p y = -(size (z/2^80 + y)*2^100 - line F.p y) by push_cast; ring, abs_neg]
    exact hF
  · rw [cond_t] at h
    exact ⟨F, 0, by rw [zpow_zero, div_one]; exact hF, h⟩

theorem sizeOne_makes (up : Bool) (c : ℕ) : Makes (sizeOne up c) (fun x => 0 < x) (sided up) := by
  intro R z f hR h y hy pos
  obtain ⟨m, k, hm, ok⟩ := size_makes up 1 12 14 c R z _ hR h y hy pos
  have a : |sided up (z/2^80 + y)/2^k*2^200 - line (AsIf.Sigmoid1.scaleP ((2^100 : ℕ) : ℤ) m.p) y| ≤ (m.e:ℝ)*2^100 := by
    rw [line_scale, show sided up (z/2^80 + y)/2^k*2^200 - (((2^100 : ℕ) : ℤ) : ℝ)*line m.p y =
      (sided up (z/2^80 + y)/2^k*2^100 - line m.p y)*2^100 by push_cast; ring, abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  obtain ⟨m', hm', ok⟩ := trim_is hy hR a ok
  exact ⟨m', k, hm', ok⟩

/-! ### Words and midpoints -/

theorem value_next (c : ℕ) : value F.n (c+1) = value F.n c + 2^(max (c/2^23) 1 - 1) := by
  by_cases h : c < 2^23
  · rw [value_low (by omega), value_low (by omega), show max (c/2^23) 1 - 1 = 0 by omega]; rfl
  rw [value_fields (by omega), value_fields (by omega), show max (c/2^23) 1 - 1 = c/2^23 - 1 by omega]
  by_cases l : c % 2^23 = 2^23 - 1
  · rw [show (c+1)/2^23 - 1 = c/2^23 - 1 + 1 by omega, show (c+1) % 2^23 = 0 by omega, l, pow_succ]; ring
  · rw [show (c+1)/2^23 = c/2^23 by omega, show (c+1) % 2^23 = c % 2^23 + 1 by omega]; ring

theorem value_top (c : ℕ) : value F.n c < 2^24*2^(max (c/2^23) 1 - 1) := by
  by_cases h : c < 2^23
  · rw [value_low (by omega), show max (c/2^23) 1 - 1 = 0 by omega]; omega
  rw [value_fields (by omega), show max (c/2^23) 1 - 1 = c/2^23 - 1 by omega]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

theorem real_value {x : W} (h : x.toNat < 2^31) : real x = (value F.n x.toNat : ℝ)/2^149 := by
  have a := val_code x
  rw [Nat.mod_eq_of_lt h] at a
  have := a.2.1 h
  unfold real
  rw [show val x = ((value F.n x.toNat : ℕ) : ℤ) by omega, Int.cast_natCast]

/-- The midpoint after a word lies half a unit of its last place above it. -/
theorem cut_own {x : W} (h : x.toNat < 2^31) : cut x.toNat = real x + (2:ℝ)^((max (x.toNat/2^23) 1 : ℕ) - 151 : ℤ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = max (x.toNat/2^23) 1 - 1 := ⟨_, rfl⟩
  rw [real_value h, show ((max (x.toNat/2^23) 1 : ℕ) - 151 : ℤ) = (n:ℤ) - (150:ℕ) by omega, zpow_sub₀ (by norm_num), zpow_natCast,
    zpow_natCast]
  unfold cut mid
  rw [value_next, ← hn]
  push_cast
  field_simp
  ring

theorem cut_code {c g : ℕ} (h : 2^23 ≤ c) (hc : c/2^23 ≤ 149) (hg : g = 150 - c/2^23) :
    -cut c = ((-((2^23 + c%2^23 : ℕ) : ℤ) : ℤ) : ℝ)/2^g - 1/2^(g+1) := by
  obtain ⟨n, hn⟩ : ∃ n, n = c/2^23 - 1 := ⟨_, rfl⟩
  unfold cut mid
  rw [value_next, value_fields h, show max (c/2^23) 1 - 1 = n by omega, ← hn]
  have e : (2:ℝ)^150 = 2^n*2^(g+1) := by rw [← pow_add]; congr 1; omega
  rw [e]
  generalize c%2^23 = m
  push_cast
  rw [pow_succ (2:ℝ) g]
  field_simp
  ring

/-- Different positive words are not close. -/
theorem value_gap {a b : ℕ} (h : a < b) : value F.n a < 2^24*(value F.n b - value F.n a) := by
  have t := value_top a
  have n := value_next a
  have m : value F.n (a+1) ≤ value F.n b := value_le.mpr h
  have : 2^24*2^(max (a/2^23) 1 - 1) ≤ 2^24*(value F.n b - value F.n a) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem near_word {x y : W} (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) (h : |real x - real y| ≤ 1/2^26*real y) : x = y := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [real_value hx, real_value hy, ← sub_div, abs_div, abs_of_pos T, ← mul_div_assoc, div_le_div_iff_of_pos_right T] at h
  have h := abs_le.mp h
  apply BitVec.eq_of_toNat_eq
  rcases Nat.lt_trichotomy x.toNat y.toNat with l | l | l
  · exfalso
    have g := value_gap l
    have m : value F.n x.toNat ≤ value F.n y.toNat := value_le.mpr l.le
    have g : (value F.n x.toNat : ℝ) < 2^24*(value F.n y.toNat - value F.n x.toNat) := by
      have : ((value F.n x.toNat : ℕ) : ℝ) < ((2^24*(value F.n y.toNat - value F.n x.toNat) : ℕ) : ℝ) := by exact_mod_cast g
      rwa [Nat.cast_mul, Nat.cast_sub m, Nat.cast_pow, Nat.cast_ofNat] at this
    norm_num at g h; linarith [h.1]
  · exact l
  · exfalso
    have g := value_gap l
    have m : value F.n y.toNat ≤ value F.n x.toNat := value_le.mpr l.le
    have g : (value F.n y.toNat : ℝ) < 2^24*(value F.n x.toNat - value F.n y.toNat) := by
      have : ((value F.n y.toNat : ℕ) : ℝ) < ((2^24*(value F.n x.toNat - value F.n y.toNat) : ℕ) : ℝ) := by exact_mod_cast g
      rwa [Nat.cast_mul, Nat.cast_sub m, Nat.cast_pow, Nat.cast_ofNat] at this
    norm_num at g h; linarith [h.2]

/-! ### Single midpoints -/

/-- A constant model bounds its value, in units of `2^-349`. -/
theorem head_range {m : Near} {k : ℤ} {S : ℝ} (hm : Is 0 m (S/2^k)) (k0 : 0 ≤ k + 249) :
    ((m.p.headD 0 : ℝ) - m.e)*((2^(k+249).toNat : ℕ) : ℤ) ≤ S*2^349 ∧
      S*2^349 ≤ ((m.p.headD 0 : ℝ) + m.e)*((2^(k+249).toNat : ℕ) : ℤ) := by
  have head : line m.p 0 = m.p.headD 0 := by cases m.p <;> simp [line]
  unfold Is at hm
  rw [head] at hm
  obtain ⟨a, b⟩ := abs_le.mp hm
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (((2^(k+249).toNat : ℕ) : ℤ) : ℝ) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; push_cast; positivity
  have e : S*2^349 = S/2^k*2^100*P := by
    have : P = 2^k*2^249 := by
      rw [hP, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg k0, zpow_add₀ (by norm_num)]
      norm_cast
    rw [this]; field_simp
  rw [← hP, e]
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ P0.le <;> linarith

/-- The inverse at the midpoint after `c`, by one evaluation of the maker. -/
theorem back_point {d l g c : ℕ} {f : Near → ℤ → Bool} (h1 : 2^23 ≤ c) (h2 : c/2^23 ≤ 149) (hg : g = 150 - c/2^23) (g79 : g ≤ 79)
    (ok : softplusAt 1 d l 0 (-((2^23 + c%2^23 : ℕ) : ℤ)*((2^(80-g) : ℕ) : ℤ) - ((2^(79-g) : ℕ) : ℤ)) f = true) :
    ∃ m k, Is 0 m (soft (-cut c)/2^k) ∧ f m k = true := by
  obtain ⟨m, k, hm, ok⟩ := softplus_makes 1 d l 0 _ _ (Nat.zero_le _) ok 0 (by simp) trivial
  refine ⟨m, k, ?_, ok⟩
  rw [cut_code h1 h2 hg]
  have e1 : (2:ℝ)^80 = 2^(80-g)*2^g := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℝ)^80 = 2^(79-g)*2^(g+1) := by rw [← pow_add]; congr 1; omega
  have e : ((-((2^23 + c%2^23 : ℕ) : ℤ)*((2^(80-g) : ℕ) : ℤ) - ((2^(79-g) : ℕ) : ℤ) : ℤ) : ℝ)/2^80 + 0 =
      ((-((2^23 + c%2^23 : ℕ) : ℤ) : ℤ) : ℝ)/2^g - 1/2^(g+1) := by
    rw [Int.cast_sub, Int.cast_mul, add_zero, sub_div]
    congr 1
    · rw [Int.cast_natCast (2^(80-g)), Nat.cast_pow, Nat.cast_ofNat, e1]; field_simp
    · rw [Int.cast_natCast (2^(79-g)), Nat.cast_pow, Nat.cast_ofNat, e2]; field_simp
  rwa [e] at hm

theorem edge_real {d l q c v : ℕ} {over : Bool} (ok : edgeAt d l q c v over = true) :
    (over = true → (v:ℝ)/2^149*(q+1) ≤ soft (-cut c)*q) ∧ (over = false → soft (-cut c)*(q+1) ≤ (v:ℝ)/2^149*q) := by
  unfold edgeAt at ok
  simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨⟨g79, h1⟩, h2⟩, ok⟩ := ok
  obtain ⟨m, k, hm, ok⟩ := back_point h1 h2 rfl g79 ok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨-, k0⟩, ok⟩ := ok
  obtain ⟨lo, hi⟩ := head_range hm k0
  generalize soft (-cut c) = S at *
  have T : (0:ℝ) < 2^349 := by positivity
  have V : (((v*2^200 : ℕ) : ℤ) : ℝ) = (v:ℝ)/2^149*2^349 := by push_cast; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; ring
  have q0 : (0:ℝ) ≤ q := by positivity
  constructor <;> intro o <;> subst o
  · rw [cond_t, decide_eq_true_eq] at ok
    have ok := (Int.cast_le (R := ℝ)).mpr ok
    rw [Int.cast_mul, V, Int.cast_mul, Int.cast_mul, Int.cast_sub] at ok
    have b := mul_le_mul_of_nonneg_right lo q0
    refine le_of_mul_le_mul_right ?_ T
    push_cast at ok b ⊢
    linarith
  · rw [cond_f, decide_eq_true_eq] at ok
    have ok := (Int.cast_le (R := ℝ)).mpr ok
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, V, Int.cast_add] at ok
    have b := mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ q + 1)
    refine le_of_mul_le_mul_right ?_ T
    push_cast at ok b ⊢
    linarith

theorem beside_real {m : Near} {k : ℤ} {x : W} {y c : ℕ} {S : ℝ} (hm : Is 0 m (S/2^k)) (ok : beside m k x y c = true) :
    |S - real x| ≤ 1/2^28*real x ∧ ((real x < S ∧ y = c+1) ∨ (S < real x ∧ y = c)) := by
  unfold beside at ok
  dsimp only at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨-, k0⟩, n1⟩, n2⟩, side⟩ := ok
  obtain ⟨lo, hi⟩ := head_range hm k0
  have T : (0:ℝ) < 2^349 := by positivity
  have V : ((val x*((2^200 : ℕ) : ℤ) : ℤ) : ℝ) = real x*2^349 := by
    unfold real; push_cast; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; ring
  have A : (((m.p.headD 0 - m.e)*((2^(k+249).toNat : ℕ) : ℤ) : ℤ) : ℝ) = ((m.p.headD 0 : ℝ) - m.e)*((2^(k+249).toNat : ℕ) : ℤ) := by
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast m.e]
  have B : (((m.p.headD 0 + m.e)*((2^(k+249).toNat : ℕ) : ℤ) : ℤ) : ℝ) = ((m.p.headD 0 : ℝ) + m.e)*((2^(k+249).toNat : ℕ) : ℤ) := by
    rw [Int.cast_mul, Int.cast_add, Int.cast_natCast m.e]
  have n1 := (Int.cast_le (R := ℝ)).mpr n1
  have n2 := (Int.cast_le (R := ℝ)).mpr n2
  rw [Int.cast_mul, V, Int.cast_mul, A] at n1
  rw [Int.cast_mul, B, Int.cast_mul, V] at n2
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor <;> refine le_of_mul_le_mul_right ?_ T <;> push_cast at n1 n2 <;> norm_num at * <;> linarith
  · rcases side with ⟨a, b⟩ | ⟨a, b⟩
    · refine .inl ⟨?_, b⟩
      have a := (Int.cast_lt (R := ℝ)).mpr a
      rw [V, A] at a
      exact lt_of_mul_lt_mul_right (a.trans_le lo) T.le
    · refine .inr ⟨?_, b⟩
      have a := (Int.cast_lt (R := ℝ)).mpr a
      rw [V, B] at a
      exact lt_of_mul_lt_mul_right (hi.trans_lt a) T.le

theorem apart_real {m : Near} {k : ℤ} {x y : W} {S : ℝ} (hm : Is 0 m (S/2^k)) (ok : AsIf.Invsoftplus.apart m k x y = true) :
    real x*(1 + 1/2^28) ≤ S ∧ S ≤ real y*(1 - 1/2^28) ∧ y.toNat = x.toNat + 1 ∧ y.toNat < 0x7f800000 := by
  unfold AsIf.Invsoftplus.apart at ok
  dsimp only at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨-, k0⟩, n1⟩, n2⟩, next⟩ := ok
  refine and_assoc.mp ⟨?_, next⟩
  clear next
  obtain ⟨lo, hi⟩ := head_range hm k0
  have T : (0:ℝ) < 2^349 := by positivity
  have V (w : W) : ((val w*((2^200 : ℕ) : ℤ) : ℤ) : ℝ) = real w*2^349 := by
    unfold real; push_cast; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; ring
  have A : (((m.p.headD 0 - m.e)*((2^(k+249).toNat : ℕ) : ℤ) : ℤ) : ℝ) = ((m.p.headD 0 : ℝ) - m.e)*((2^(k+249).toNat : ℕ) : ℤ) := by
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast m.e]
  have B : (((m.p.headD 0 + m.e)*((2^(k+249).toNat : ℕ) : ℤ) : ℤ) : ℝ) = ((m.p.headD 0 : ℝ) + m.e)*((2^(k+249).toNat : ℕ) : ℤ) := by
    rw [Int.cast_mul, Int.cast_add, Int.cast_natCast m.e]
  have n1 := (Int.cast_le (R := ℝ)).mpr n1
  have n2 := (Int.cast_le (R := ℝ)).mpr n2
  rw [Int.cast_mul, V, Int.cast_mul, A] at n1
  rw [Int.cast_mul, B, Int.cast_mul, V] at n2
  constructor <;> refine le_of_mul_le_mul_right ?_ T <;> push_cast at n1 n2 <;> norm_num at * <;> linarith

/-- An input is not close to a value between two neighbours. -/
theorem gap_free {m : Near} {k : ℤ} {x y z : W} {S : ℝ} (hm : Is 0 m (S/2^k)) (ok : AsIf.Invsoftplus.apart m k x y = true)
    (hz : z.toNat < 0x7f800000) (z0 : 0 < real z) (near : |S - real z| ≤ 1/2^30*real z) : False := by
  obtain ⟨lo, hi, step, top⟩ := apart_real hm ok
  have near := abs_le.mp near
  have mono {a b : W} (h : a.toNat ≤ b.toNat) (hb : b.toNat < 0x7f800000) : real a ≤ real b := by
    rw [real_value (by omega), real_value (by omega)]
    have : value F.n a.toNat ≤ value F.n b.toNat := value_le.mpr h
    gcongr
  rcases Nat.lt_or_ge x.toNat z.toNat with h | h
  · have := mono (show y.toNat ≤ z.toNat by omega) hz
    norm_num at near hi; linarith [near.1]
  · have := mono h (by omega)
    norm_num at near lo; linarith [near.2]

/-! ### The walk over the midpoints -/

theorem beside_of {w : Walk} (h : settled w 0 w.r.skip.length = true) (len : w.r.skip.length ≤ w.words.length)
    {s : ℤ} (hs : (s - w.r.lo).toNat ∈ w.r.skip) (h1 : w.r.lo ≤ s) (h2 : s < w.r.hi) : ∃ z, besideOk 12 14 w.r.g s z = true ∨ AsIf.Invsoftplus.gapOk w.r.g s z = true := by
  unfold settled at h
  rw [List.drop_zero, List.take_of_length_le (by rw [List.length_zip]; omega)] at h
  obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hs
  have mem : ((s - w.r.lo).toNat, w.words[n]'(by omega)) ∈ w.r.skip.zip w.words := by
    rw [← e]
    exact List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
  have ok := List.all_eq_true.mp h _ mem
  dsimp only at ok
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, show w.r.lo + ((s - w.r.lo).toNat : ℤ) = s by omega] at ok
  exact ⟨_, ok.resolve_left (by omega)⟩

theorem code_of {c g : ℕ} (h1 : 2^23 ≤ c) (h2 : c/2^23 ≤ 149) (hg : g = 150 - c/2^23) : codeOf g (-((2^23 + c%2^23 : ℕ) : ℤ)) = c := by
  unfold codeOf AsIf.Exp.wordOf
  rw [decide_eq_true (by omega), cond_t, BitVec.toNat_ofNat, Int.natAbs_neg, Int.natAbs_natCast]
  omega

/-- The midpoints on both sides of the result, seen from the inputs. -/
theorem between {x y : W} {c : ℕ} (x0 : 0 < real x) (c0 : 0 < c) (c1 : c ≤ 0x7f800000) (hy : y.toNat = c)
    (lo : real x < soft (-cut (c-1))) (hi : soft (-cut c) < real x) : Nearest (-size (real x)) y := by
  rw [← soft_size x0, soft_lt] at lo hi
  exact AsIfReal.nearest_between (by omega) (by omega) (by rw [hy]; linarith) (by rw [hy]; linarith)

theorem edge_codes : ∀ i < 125, 0x3fa00000 ≤ edges.getD i 0 ∧ edges.getD i 0 ≤ 0x43000000 := by decide +kernel

theorem loss_range : ∀ i < 124, 0 < lossOf i ∧ lossOf i ≤ 2^13 := by decide +kernel

/-- The binade of an input below 1/4. -/
def binadeOf (x : W) : ℕ := max (x.toNat/2^23) 1 - 1

theorem binade_bounds {x : W} (x0 : 0 < real x) (x1 : x.toNat < 0x3e800000) : binadeOf x < 124 ∧
    (floorOf (binadeOf x) : ℝ)/2^149 ≤ real x ∧ real x ≤ (floorOf (binadeOf x + 1) : ℝ)/2^149 := by
  have T : (0:ℝ) < 2^149 := by positivity
  unfold binadeOf
  refine ⟨by omega, ?_, ?_⟩ <;> rw [real_value (by omega)] at * <;> rw [div_le_div_iff_of_pos_right T] <;>
    refine Nat.cast_le.mpr ?_
  · have pos : 0 < value F.n x.toNat := by
      have := (div_pos_iff_of_pos_right T).mp x0
      exact_mod_cast this
    by_cases h : x.toNat/2^23 ≤ 1
    · rw [show max (x.toNat/2^23) 1 - 1 = 0 by omega]; exact pos
    · rw [value_fields (by omega)]
      unfold floorOf
      rw [show Nat.beq (max (x.toNat/2^23) 1 - 1) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f,
        show max (x.toNat/2^23) 1 - 1 + 23 = 23 + (x.toNat/2^23 - 1) by omega, pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
  · unfold floorOf
    rw [show Nat.beq (max (x.toNat/2^23) 1 - 1 + 1) 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f,
      show max (x.toNat/2^23) 1 - 1 + 1 + 23 = 24 + (max (x.toNat/2^23) 1 - 1) by omega, pow_add]
    exact (value_top _).le

/-- The spacing of the midpoints from 1 on. -/
theorem cut_gap {c : ℕ} (h : 0x3f800000 ≤ c) : 1/2^24 ≤ cut (c+1) - cut c := by
  have n0 := value_next c
  have n1 := value_next (c+1)
  have p0 : 2^126 ≤ 2^(max (c/2^23) 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 : 2^126 ≤ 2^(max ((c+1)/2^23) 1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have g : value F.n c + 2^127 ≤ value F.n (c+1+1) := by omega
  have g : (value F.n c : ℝ) + 2^127 ≤ value F.n (c+1+1) := by exact_mod_cast g
  unfold cut mid
  rw [← sub_div, le_div_iff₀ (by positivity)]
  push_cast
  norm_num at g ⊢; linarith

theorem edge_low {q S X v : ℝ} (X0 : 0 < X) (a : q*(((2^30 : ℕ) : ℝ) + 1) ≤ v*((2^30 : ℕ) : ℝ)) (b : S ≤ q)
    (c : -(1/2^34*X) ≤ S - X) (d : v ≤ X) : False := by
  norm_num at a c; linarith

theorem edge_high {q S X v : ℝ} (X0 : 0 < X) (a : v*(((2^30 : ℕ) : ℝ) + 1) ≤ q*((2^30 : ℕ) : ℝ)) (b : q ≤ S)
    (c : S - X ≤ 1/2^34*X) (d : X ≤ v) : False := by
  norm_num at a c; linarith

set_option maxHeartbeats 1000000 in
/-- **Correct rounding below 1/4**, from an absolute error bound of the unrounded result. -/
theorem walk_rounds {x : W} (x0 : 0 < real x) (x1 : x.toNat < 0x3e800000) (ordinary : x ∉ hardWords) {V : ℝ}
    (N : Nearest V (outcome x &&& 0x7fffffff#32)) (near : |V - -size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48) :
    Nearest (-size (real x)) (outcome x &&& 0x7fffffff#32) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (lossOf (binadeOf x) : ℝ)/2^48 := ⟨_, rfl⟩
  rw [← hL] at near
  by_cases far : ∀ i, L < |-size (real x) - cut i|
  · exact nearest_of_far N near far
  simp only [not_forall, not_lt] at far
  obtain ⟨c, hc⟩ := far
  obtain ⟨i124, b1, b2⟩ := binade_bounds x0 x1
  obtain ⟨i, hi⟩ : ∃ i, i = binadeOf x := ⟨_, rfl⟩
  rw [← hi] at i124 b1 b2 hL
  obtain ⟨l0, l1⟩ := loss_range i i124
  have L0 : 0 < L := by rw [hL]; have : (0:ℝ) < lossOf i := by exact_mod_cast l0
                        positivity
  have L1 : L ≤ 1/2^35 := by
    have : (lossOf i : ℝ) ≤ ((2^13 : ℕ) : ℝ) := by exact_mod_cast l1
    rw [hL, div_le_iff₀ (by positivity)]
    exact this.trans (le_of_eq (by norm_num))
  have x4 : real x < 1/4 := by
    have T : (0:ℝ) < 2^149 := by positivity
    rw [real_value (by omega), div_lt_iff₀ T]
    have a : value F.n x.toNat < value F.n 0x3e800000 := by
      refine Nat.lt_of_le_of_ne (value_le.mpr (by omega)) fun z => ?_
      have := value_le |>.mp (le_of_eq z.symm)
      omega
    rw [show value F.n 0x3e800000 = 2^147 by decide +kernel] at a
    have : (value F.n x.toNat : ℝ) < ((2^147 : ℕ) : ℝ) := by exact_mod_cast a
    exact this.trans_le (le_of_eq (by norm_num))
  -- The input next to the midpoint.
  have cl := soft_close (a := size (real x)) (b := -cut c) (d := L) (by
    rwa [show size (real x) - -cut c = -(-size (real x) - cut c) by ring, abs_neg]) (L1.trans (by norm_num))
  rw [soft_size x0] at cl
  have Lx : L*real x ≤ 1/2^35*real x := by gcongr
  have cl' := abs_le.mp (cl.trans (show 1.0001*L*real x ≤ 1/2^34*real x by norm_num at Lx ⊢; linarith))
  have mono {a b : ℕ} (h : a ≤ b) : soft (-cut b) ≤ soft (-cut a) := soft_le.mpr (neg_le_neg (Asin.cut_mono h))
  -- The code of the midpoint.
  obtain ⟨e1, e2⟩ := edge_codes i (by omega)
  obtain ⟨e3, e4⟩ := edge_codes (i+1) (by omega)
  have c2 : c < edges.getD i 0 := by
    by_contra n
    have a := (edge_real (List.all_eq_true.mp edges_below i (List.mem_range.mpr (by omega)))).2 rfl
    have b := mono (not_lt.mp n)
    exact edge_low x0 a b cl'.1 b1
  have c1 : edges.getD (i+1) 0 ≤ c := by
    by_contra n
    have a := (edge_real (List.all_eq_true.mp edges_above (i+1) (List.mem_range.mpr (by omega)))).1 rfl
    have b := mono (show c ≤ edges.getD (i+1) 0 - 1 by omega)
    exact edge_high x0 a b cl'.2 b2
  have h1 : 2^23 ≤ c := by omega
  have h2 : c/2^23 ≤ 149 := by omega
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (List.all_eq_true.mp walks_cover i (List.mem_range.mpr i124)) c1 c2 rfl rfl
  rw [cond_t] at rlo rhi
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mem
  obtain ⟨mw, hu⟩ := List.mem_filter.mp mw
  have hu : w.u = (i:ℤ) - 150 := eq_of_beq hu
  obtain ⟨swept, points⟩ := all_walks w mw
  have fit := List.all_eq_true.mp walks_fit w mw
  simp only [walkFits, Bool.and_eq_true, Nat.ble_eq] at fit
  obtain ⟨⟨⟨sound, g79⟩, rel⟩, len⟩ := fit
  rw [hu, show ((i:ℤ) - 150 + 150).toNat = i by omega] at rel
  have rg' : w.r.g = 150 - c/2^23 := rg
  by_cases sk : (-((2^23 + c%2^23 : ℕ) : ℤ) - w.r.lo).toNat ∈ w.r.skip
  · -- One evaluation.
    obtain ⟨z, ok⟩ := beside_of points len sk rlo rhi
    rcases ok with ok | ok
    swap
    · unfold AsIf.Invsoftplus.gapOk at ok
      rw [Bool.and_eq_true, forceInt_eq] at ok
      obtain ⟨m, k, hm, ok⟩ := back_point h1 h2 rg' g79 ok.2
      have close : |soft (-cut c) - real x| ≤ 1/2^30*real x := by
        rw [abs_le]; constructor <;> norm_num at cl' ⊢ <;> linarith [cl'.1, cl'.2]
      rw [Bool.or_eq_true] at ok
      rcases ok with ok | ok <;> exact (gap_free hm ok (by omega) x0 close).elim
    unfold besideOk at ok
    rw [Bool.and_eq_true, forceNat_eq, forceInt_eq, code_of h1 h2 rg'] at ok
    obtain ⟨m, k, hm, ok⟩ := back_point h1 h2 rg' g79 ok.2
    generalize hS : soft (-cut c) = S at *
    have S0 : 0 < S := by rw [← hS]; exact soft_pos _
    have nz : |S - real z| ≤ 1/2^28*real z := by
      cases t : hardWords.contains z
      · rw [t, cond_f] at ok
        have ok := outcomeF_sound ok
        rw [Bool.and_eq_true] at ok
        exact (beside_real hm ok.2).1
      · rw [t, cond_t, Bool.or_eq_true] at ok
        rcases ok with ok | ok <;> exact (beside_real hm ok).1
    have nz' := abs_le.mp nz
    have z0 : 0 < real z := by
      by_contra n
      have := (abs_nonneg _).trans nz
      have : real z = 0 := by linarith
      rw [this] at nz'; linarith [nz'.2]
    have xz : x = z := by
      refine near_word (by omega) ((real_sign z).1 z0) ?_
      rw [abs_le]
      constructor <;> norm_num at nz' cl' ⊢ <;> linarith [nz'.1, nz'.2, cl'.1, cl'.2]
    subst xz
    rw [show hardWords.contains x = false by rw [Bool.eq_false_iff]; intro t; exact ordinary (List.contains_iff_mem.mp t), cond_f] at ok
    have ok := outcomeF_sound ok
    rw [Bool.and_eq_true] at ok
    have hy : (outcome x &&& 0x7fffffff#32).toNat = (outcome x).toNat % 2^31 := AsIf.MathCore.mag_eq _
    rcases (beside_real hm ok.2).2 with ⟨a, b⟩ | ⟨a, b⟩
    · refine between x0 (Nat.succ_pos c) (by omega) (hy.trans b) (by rw [Nat.succ_sub_one, hS]; exact a) ?_
      by_contra n
      have n := soft_le.mp ((soft_size x0).trans_le (not_lt.mp n))
      have st := size_step x0 a.le (d := 1/2^27) (by norm_num at nz' ⊢; linarith [nz'.2]) (by norm_num) x4.le
      rw [← hS, size_soft] at st
      have := cut_gap (c := c) (by omega)
      norm_num at this st; linarith
    · refine between x0 (by omega) (by omega) (hy.trans b) ?_ (by rw [hS]; exact a)
      by_contra n
      have n := soft_le.mp ((not_lt.mp n).trans (soft_size x0).ge)
      have st := size_step S0 a.le (d := 1/2^27) (by norm_num at nz' ⊢; linarith [nz'.1]) (by norm_num) (a.le.trans x4.le)
      rw [← hS, size_soft] at st
      have := cut_gap (c := c-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      norm_num at this st; linarith
  · -- The sweep.
    exfalso
    have G : (0:ℝ) < 2^w.r.g := by positivity
    obtain ⟨-, far⟩ := span_far (X := ((-((2^23 + c%2^23 : ℕ) : ℤ) : ℤ) : ℝ)/2^w.r.g) (back_makes g79 w.u w.r.n 6 8) sound swept rlo rhi sk
      (by field_simp) trivial
    have far := far x.toNat
    rw [← cut_code h1 h2 rg', cut_own (by omega), show ((max (x.toNat/2^23) 1 : ℕ) - 151 : ℤ) = w.u by
      rw [hu, hi]; unfold binadeOf; omega, add_sub_add_right_eq_sub] at far
    have U : (0:ℝ) < 2^w.u := by positivity
    have S0 := soft_pos (-cut c)
    generalize soft (-cut c) = S at *
    have rl : L*1.001 ≤ w.r.rel/2^80 := by
      have : (lossOf i : ℝ)*2^32*1001 ≤ w.r.rel*1000 := by exact_mod_cast rel
      rw [hL, le_div_iff₀ (by positivity)]
      calc (lossOf i : ℝ)/2^48*1.001*2^80 = lossOf i*2^32*1001/1000 := by norm_num; ring
        _ ≤ _ := by linarith
    have a : L*1.001*S ≤ w.r.rel/2^80*(S + 2^w.u) := mul_le_mul rl (by linarith) S0.le (by positivity)
    have b : L*((1 - 1/2^34)*real x) ≤ L*S := by gcongr; linarith [cl'.1]
    have P := mul_pos L0 x0
    norm_num at a b cl far; linarith

/-! ### The logarithm of a pair -/

section Logarithm
open Real32 AsIf.EFT AsIf.LogTools
open AsIf.Log2 (significand Decoded decode)
open AsIf.Softplus (reduced)
open AsIf.Invsoftplus (sigOf expOf lnRest lnAt ln_eq rest_near Tail total)

theorem negative_words : ∀ n : ℕ, n < 150 → finite (ofInt (BitVec.ofInt 32 (-(n:ℤ)))) ∧
    val (ofInt (BitVec.ofInt 32 (-(n:ℤ)))) = -(n:ℤ)*2^149 := by unfold finite; decide +kernel

theorem one_or (w : W) : 0x3f800000#32 ||| (w &&& 0x7fffff#32) = significand (w.toNat % 2^23) := by
  apply BitVec.eq_of_toNat_eq
  have t := AsIf.MathCore.frac_eq w
  unfold significand
  rw [or_eq_add (k := 23) (by rw [t]; omega) (by decide), t, toNat_small (by omega)]
  exact (toNat_small (by omega)).symm

/-- What the split into a significand and an exponent gives. -/
structure Parts (y : DF) (e : ℤ) (m : ℕ) : Prop where
  bound : m < 2^23
  low : -149 ≤ e
  high : e < 0
  hi : (sigOf y).hi = significand m
  lo : finite (sigOf y).lo
  tail : real (sigOf y).lo = real y.lo*2^(-e)
  head : real y.hi = (1 + (m:ℝ)/2^23)*2^e
  exp : expOf y.hi = BitVec.ofInt 32 e

theorem parts_of {y : DF} (o : Ok y) (y0 : 0 < real y.hi) (y1 : real y.hi < 1) (sub : y.hi.toNat < 2^23 → y.lo = 0#32) :
    ∃ e m, Parts y e m := by
  have T : (0:ℝ) < 2^149 := by positivity
  have s := (real_sign y.hi).1 y0
  have code : y.hi.toNat < 0x3f800000 := by
    by_contra n
    have a : value F.n 0x3f800000 ≤ value F.n y.hi.toNat := value_le.mpr (by omega)
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at a
    rw [real_value s, div_lt_one T] at y1
    have : ((2^149 : ℕ) : ℝ) ≤ value F.n y.hi.toNat := by exact_mod_cast a
    push_cast at this; linarith
  have pos : 0 < y.hi.toNat := by
    rw [real_value s] at y0
    by_contra n
    rw [show y.hi.toNat = 0 by omega, show value F.n 0 = 0 by decide +kernel] at y0
    simp at y0
  obtain ⟨e, m, d⟩ := AsIf.Log2.decoded pos (by omega)
  have e1 : e < 0 := by
    by_contra n
    have a := AsIfReal.Log2.decoded_value d
    have : (1:ℝ) ≤ 2^e := one_le_zpow₀ (by norm_num) (not_lt.mp n)
    have : 1 ≤ (1 + (m:ℝ)/2^23)*2^e := one_le_mul_of_one_le_of_one_le (by linarith [show (0:ℝ) ≤ (m:ℝ)/2^23 by positivity]) this
    linarith
  have hexp : expOf y.hi = BitVec.ofInt 32 e := by
    rw [← d.exp, BitVec.ofInt_toInt]
    unfold expOf decode
    cases BitVec.ult y.hi 0x800000#32 <;> rfl
  have fr := d.frac
  by_cases c : y.hi.toNat < 2^23
  · have u : BitVec.ult y.hi 0x800000#32 = true := by rw [BitVec.ult, decide_eq_true_eq]; exact c
    have z := sub c
    refine ⟨e, m, d.bound, d.low, e1, ?_, ?_, ?_, AsIfReal.Log2.decoded_value d, hexp⟩
    · unfold decode at fr
      unfold sigOf
      rw [u, cond_t] at fr ⊢
      dsimp only at fr ⊢
      rw [one_or]
      rw [show (127#32 <<< 23 : W) = 0x3f800000#32 by decide, one_or, AsIf.MathCore.frac_eq] at fr
      congr 1
      have b := Nat.mod_lt (y.hi <<< (clz y.hi - 8#32).toNat).toNat (show 0 < 2^23 by decide)
      unfold significand at fr
      rw [toNat_small (by omega)] at fr
      omega
    · unfold sigOf; rw [u, cond_t]; exact zero_word.1
    · unfold sigOf; rw [u, cond_t, z]
      have : real (0#32) = 0 := by unfold real; rw [zero_word.2]; simp
      dsimp only
      rw [this, zero_mul]
  · have u : BitVec.ult y.hi 0x800000#32 = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact c
    obtain ⟨E, hE⟩ : ∃ E, E = y.hi.toNat/2^23 := ⟨_, rfl⟩
    have hm : m = y.hi.toNat % 2^23 := by
      unfold decode at fr
      rw [u, cond_f, AsIf.MathCore.frac_eq] at fr
      exact fr.symm
    -- The scale.
    have w : ((127#32 - ((y.hi >>> 23) - 127#32)) <<< 23).toNat = (254 - E)*2^23 := by
      have a : (y.hi >>> 23).toNat = E := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hE]
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_sub, a, Nat.shiftLeft_eq]
      simp only [BitVec.toNat_ofNat]
      omega
    generalize hw : (127#32 - ((y.hi >>> 23) - 127#32)) <<< 23 = S at *
    have fS : finite S := by unfold finite; rw [w, F_sign, F_inf]; omega
    have vS : val S = ((2^(276-E) : ℕ) : ℤ) := by
      rw [AsIf.Log2.val_pos (by omega), w, value_fields (by omega), show (254-E)*2^23/2^23 - 1 = 253 - E by omega,
        show 2^23 + (254-E)*2^23 % 2^23 = 2^23 by omega, ← pow_add]
      congr 2; omega
    have vh : val y.hi = (((2^23+m)*2^(E-1) : ℕ) : ℤ) := by
      rw [AsIf.Log2.val_pos s, value_fields (by omega), ← hE, ← hm]
    have he : e = (E:ℤ) - 127 := by
      have := d.exp
      unfold decode at this
      rw [u, cond_f, BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (127#32 : W).toInt = 127 from rfl, Int.bmod_def] at this
      split at this <;> omega
    have sg := AsIf.Log2.significand_val d.bound
    have p1 : 2^(E-1)*2^(276-E) = 2^126*2^149 := by rw [← pow_add, ← pow_add]; congr 1; omega
    have M := mul_exact (y := ((2^23+m : ℕ) : ℤ)*2^126) o.hi fS (by
        rw [vh, vS, ← Int.natCast_mul, Nat.mul_assoc, p1]; push_cast; ring)
      (fits_of (2^23+m) 126 (by rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by have := d.bound; omega) (by omega))
    have hs : fmul y.hi S = significand m :=
      word_eq M.1 sg.1 ((show val (fmul y.hi S) = _ from M.2).trans sg.2.symm) (by
        rw [show val (fmul y.hi S) = _ from M.2]; positivity)
    have small := o.small
    -- The low word.
    obtain ⟨n, t, en, n1, n2, -⟩ := mantissa o.lo
    have t1 : t + (127 - E) ≤ 252 := by
      rcases n2 with z | n2
      · omega
      by_contra big
      have a : (((val y.lo).natAbs : ℕ) : ℝ)*2^24 ≤ (val y.hi).natAbs := by
        unfold real at small
        rw [abs_div, abs_div, abs_of_pos T, ← mul_div_assoc, div_le_div_iff_of_pos_right T, abs_int, abs_int] at small
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at small
        exact small
      have a : (val y.lo).natAbs*2^24 ≤ (val y.hi).natAbs := by exact_mod_cast a
      have b1 : 2^(E-1) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      have b2 : 2^23*2^t ≤ n*2^t := Nat.mul_le_mul_right _ n2
      have b3 : (2^23+m)*2^(E-1) ≤ 2^24*2^(E-1) := Nat.mul_le_mul_right _ (by have := d.bound; omega)
      rw [vh, Int.natAbs_natCast, en] at a
      have b4 : 0 < 2^t := Nat.pow_pos (by decide)
      omega
    obtain ⟨c', hc, cm⟩ : ∃ c' : ℤ, val y.lo = c'*2^t ∧ c'.natAbs = n := by
      have e' : ((n*2^t : ℕ) : ℤ) = (n:ℤ)*2^t := by push_cast; rfl
      rcases Int.natAbs_eq (val y.lo) with h | h
      · exact ⟨n, by rw [h, en, e'], Int.natAbs_natCast n⟩
      · exact ⟨-n, by rw [h, en, e']; ring, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
    have p2 : (2:ℤ)^t*2^(276-E) = 2^(t+(127-E))*2^149 := by rw [← pow_add, ← pow_add]; congr 1; omega
    have Lo := mul_exact (y := c'*2^(t+(127-E))) o.lo fS (by
        rw [hc, vS, Int.natCast_pow, mul_assoc]; push_cast; rw [p2]; ring)
      (fits_of n (t+(127-E)) (by rw [Int.natAbs_mul, cm, Int.natAbs_pow]; rfl) (by omega) t1)
    refine ⟨e, m, d.bound, d.low, e1, ?_, ?_, ?_, AsIfReal.Log2.decoded_value d, hexp⟩
    · unfold sigOf; rw [u, cond_f, hw]; exact hs
    · unfold sigOf; rw [u, cond_f, hw]; exact Lo.1
    · unfold sigOf; rw [u, cond_f, hw]
      change real (fmul y.lo S) = _
      unfold real
      rw [show val (fmul y.lo S) = _ from Lo.2, hc, he, show -((E:ℤ) - 127) = ((127 - E : ℕ) : ℤ) by omega, zpow_natCast, pow_add]
      push_cast; ring

theorem series_ln (z : ℚ) : ((LogTools.series AsIf.Logf.coeffs z : ℚ) : ℝ) = Log.poly AsIf.Logf.coeffs z := Logf.ln_series _ _

/-- **`asif_lgamma_log_df_pos`** of a pair below 1. `e` is the binary exponent. -/
theorem ln_real {y : DF} (o : Ok y) (y0 : 0 < real y.hi) (y1 : real y.hi < 1) (sub : y.hi.toNat < 2^23 → y.lo = 0#32) :
    ∃ e m, Parts y e m ∧ finite (asif_lgamma_log_df_pos y).hi ∧ finite (asif_lgamma_log_df_pos y).lo ∧
      (1/2^8 ≤ |dv (asif_lgamma_log_df_pos y)| → Ok (asif_lgamma_log_df_pos y)) ∧
      |dv (asif_lgamma_log_df_pos y) - log (dv y)| ≤ (total e : ℝ)/2^160 + 53/10/2^48 := by
  obtain ⟨e₀, m, P⟩ := parts_of o y0 y1 sub
  refine ⟨e₀, m, P, ?_⟩
  have m23 := P.bound
  have j65 : (m+2^16)/2^17 < 65 := by omega
  obtain ⟨fs, vs⟩ := AsIf.Log2.significand_val m23
  have hj : (((significand m &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    have t : (significand m).toNat % 2^23 = m := by unfold significand; rw [toNat_small (by omega)]; omega
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, AsIf.MathCore.frac_eq, t]
    simp only [BitVec.toNat_ofNat]
    omega
  have eq : asif_lgamma_log_df_pos y = lnRest (reduced ⟨significand m, (sigOf y).lo⟩ (ASIF_LOG2_INVC.getD ((m+2^16)/2^17) 0))
      ((m+2^16)/2^17) (ofInt (BitVec.ofInt 32 e₀)) := by
    rw [ln_eq, P.exp]
    unfold lnAt
    rw [P.hi, hj, ← P.hi]
  rw [eq]
  have wd := negative_words (-e₀).toNat (by have := P.low; omega)
  rw [show -((-e₀).toNat : ℤ) = e₀ by have := P.high; omega] at wd
  have pe : (0:ℝ) < 2^e₀ := by positivity
  have inv : (2:ℝ)^(-e₀)*2^e₀ = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have rs : real (significand m) = 1 + (m:ℝ)/2^23 := by
    refine Asin.of_val vs ?_
    push_cast; rw [show (2:ℝ)^149 = 2^23*2^126 by norm_num]; field_simp; ring
  have mb : (m:ℝ) ≤ 2^23 := by exact_mod_cast m23.le
  have M1 : 1 ≤ 1 + (m:ℝ)/2^23 := by linarith [show (0:ℝ) ≤ (m:ℝ)/2^23 by positivity]
  have M2 : 1 + (m:ℝ)/2^23 ≤ 2 := by have : (m:ℝ)/2^23 ≤ 1 := by rw [div_le_one (by positivity)]; exact mb
                                     linarith
  -- The low word stays small.
  have sm := o.small
  have hl : |real (sigOf y).lo| ≤ 1/2^24*(1 + (m:ℝ)/2^23) := by
    rw [P.tail, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(-e₀))]
    rw [P.head, abs_of_pos (by positivity : 0 < (1 + (m:ℝ)/2^23)*2^e₀)] at sm
    calc |real y.lo| *2^(-e₀) ≤ 1/2^24*((1 + (m:ℝ)/2^23)*2^e₀)*2^(-e₀) := by gcongr
      _ = 1/2^24*(1 + (m:ℝ)/2^23)*(2^(-e₀)*2^e₀) := by ring
      _ = _ := by rw [inv, mul_one]
  have hy : dv y = (1 + (m:ℝ)/2^23 + real (sigOf y).lo)*2^e₀ := by
    unfold dv
    rw [P.head, P.tail]; linear_combination (-(real y.lo))*inv
  have ol : Ok ⟨significand m, (sigOf y).lo⟩ := ⟨fs, P.lo, by dsimp only; rw [rs, abs_of_pos (by linarith : 0 < 1 + (m:ℝ)/2^23)]; exact hl⟩
  generalize (sigOf y).lo = l at *
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := AsIf.Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range _ j65
  have tab := Log.table_near j65
  have nc := AsIf.Softplus.near_center m23
  have rest := fun {z : DF} (hz : LogTools.Inside [z.hi, z.lo] AsIf.Logf.small) => rest_near hz j65 P.low P.high wd.1 wd.2
  rw [Logf.centers_eq _ j65, Logf.ln2_eq] at rest
  generalize total e₀ = gap at *
  generalize (m+2^16)/2^17 = j at *
  have rc : real (ASIF_LOG2_INVC.getD j 0) = ((AsIf.Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine Asin.of_val vc ?_
    push_cast; norm_num; ring
  generalize ASIF_LOG2_INVC.getD j 0 = c at *
  generalize AsIf.Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have near : |X*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show X*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hX]; push_cast; field_simp; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  rw [← hX] at rs M1 M2 hl hy
  obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol rs fc rc M1 M2 (by linarith) (by linarith) near
  generalize reduced ⟨significand m, l⟩ c = z at *
  have C0 : (0:ℝ) < I/256 := by linarith
  have n1 := abs_le.mp near
  have lb : |real l*((I:ℝ)/256)| ≤ 1/2^23 := by
    rw [abs_mul, abs_of_pos C0]
    have a : |real l| ≤ 1/2^24*2 := hl.trans (by gcongr)
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (a.trans (by norm_num))
  have lb := abs_le.mp lb
  have e : (X + real l)*((I:ℝ)/256) = X*(I/256) + real l*(I/256) := by ring
  have X1 : 0.9905 ≤ (X + real l)*((I:ℝ)/256) := by rw [e]; norm_num at n1 lb ⊢; linarith [n1.1, lb.1]
  have size : |dv z| ≤ 77/2^13 := by
    have a := abs_le.mp z5
    rw [abs_le]; norm_num at a n1 lb ⊢; constructor <;> linarith [a.1, a.2, n1.1, n1.2, lb.1, lb.2]
  obtain ⟨⟨S, w, eqS, fS, fw, wz, Sz⟩, fh, fl, nearR⟩ := rest (inside_small z1 z2 z3 z4)
  have U : (0:ℝ) < 2^160 := by positivity
  refine ⟨fh, fl, ?_, ?_⟩
  · intro big
    rw [eqS] at big ⊢
    refine fast_ok fS fw ?_ ?_ big
    · have := within_real wz
      rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at this
      push_cast at this
      norm_num [-abs_nonneg] at *; linarith
    · have := within_real Sz
      rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U] at this
      push_cast at this
      norm_num [-abs_nonneg] at *; linarith
  · -- The error.
    have near := within_real nearR
    rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, ← Softsign.real_rv,
      ← Softsign.real_rv, Rat.cast_add, Rat.cast_add, series_ln, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv,
      Rat.cast_natCast, ← le_div_iff₀ U, Rat.cast_div, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, Rat.cast_intCast,
      Rat.cast_pow, Rat.cast_ofNat] at near
    change |dv _ - (Log.poly AsIf.Logf.coeffs (dv z) + _ + _)| ≤ _ at near
    generalize lnRest z j (ofInt (BitVec.ofInt 32 _)) = r at *
    have p := Logf.ln_poly_near size
    have two := Log.ln2_near
    have sh := Log.log_close (B := 0.99) (by norm_num) (show 0.99 ≤ 1 + dv z by norm_num at size ⊢; linarith [(abs_le.mp size).1])
      (show 0.99 ≤ (X + real l)*((I:ℝ)/256) by linarith) (show |1 + dv z - (X + real l)*((I:ℝ)/256)| ≤ 104/10/2^49 by
        rwa [show 1 + dv z - (X + real l)*((I:ℝ)/256) = dv z - ((X + real l)*((I:ℝ)/256) - 1) by ring])
    have D : 0 < X + real l := by
      by_contra n
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp n) C0.le
      linarith
    have P2 : (0:ℝ) < 2^e₀ := by positivity
    have val : log (dv y) = log ((X + real l)*((I:ℝ)/256)) + -log ((I:ℕ)/256) + e₀*log 2 := by
      rw [hy, log_mul D.ne' P2.ne', log_mul D.ne' C0.ne', log_zpow]; ring
    have el : |(e₀:ℝ)*(log 2 - Log.ln2/2^100)| ≤ 149*(1/2^99) := by
      rw [abs_mul]
      have a := P.low
      have b := P.high
      have : |(e₀:ℝ)| ≤ 149 := by
        have : |e₀| ≤ 149 := abs_le.mpr ⟨a, by omega⟩
        exact_mod_cast this
      gcongr
    rw [val]
    generalize Log.lnTable.getD j 0 = t at *
    generalize Log.ln2 = L2 at *
    have a1 := abs_le.mp near
    have a2 := abs_le.mp p
    have a3 := abs_le.mp tab
    have a4 := abs_le.mp el
    have a5 := abs_le.mp sh
    have eqn : (e₀:ℝ)*((L2:ℝ)/2^100) = e₀*log 2 - e₀*(log 2 - L2/2^100) := by ring
    rw [eqn] at a1
    clear near p tab el sh val eqn hy
    rw [abs_le]
    constructor <;> norm_num at a2 a3 a4 a5 ⊢ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

end Logarithm

/-! ### `e^x - 1` -/

theorem fma_wide {a t c : W} {T C A ε κ M η : ℝ} (fa : finite a) (ft : finite t) (fc : finite c) (ha : |real a| ≤ A)
    (ht : |real t - T| ≤ ε) (hc : |real c - C| ≤ κ) (hM : |C + real a*T| ≤ M) (s1 : M + (A*ε + κ) ≤ 1)
    (hη : A*ε + κ + 8388609/2^47*(M + (A*ε + κ)) + 1/2^149 ≤ η) :
    finite (fmaf a t c) ∧ |real (fmaf a t c) - (C + real a*T)| ≤ η := by
  have A0 := (abs_nonneg _).trans ha
  have d : |real a*real t + real c - (C + real a*T)| ≤ A*ε + κ := by
    rw [show real a*real t + real c - (C + real a*T) = real a*(real t - T) + (real c - C) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hc)
    rw [abs_mul]; gcongr
  have s := (abs_near d).trans (add_le_add hM le_rfl)
  obtain ⟨f, e⟩ := fma_real fa ft fc ((s.trans s1).trans (by norm_num))
  refine ⟨f, ?_⟩
  have tri := abs_sub_le (real (fmaf a t c)) (real a*real t + real c) (C + real a*T)
  have : 8388609/2^47*|real a*real t + real c| ≤ 8388609/2^47*(M + (A*ε + κ)) := by gcongr
  linarith

open AsIfReal.Exprel (tailR thirdR fourthR secondR ratio ratio_ne ratio_series coefficients Rel.near)

/-- The single precision part, up to 1/16. -/
theorem tail_value {x : W} (fx : finite x) (x0 : 0 ≤ real x) (h : real x ≤ 1/2^4) :
    finite (AsIf.Invsoftplus.tail x) ∧ |real (AsIf.Invsoftplus.tail x) - fourthR (real x)| ≤ 4/10^9 ∧ 0 ≤ tailR (real x) ∧
      tailR (real x) ≤ 0.0085 := by
  have a : real 0x37d00d01#32 = 13634817/2^39 := (real_const (q := 13634817/2^39) (by decide +kernel)).trans (by norm_num)
  have b : real 0x39500d01#32 = 13634817/2^36 := (real_const (q := 13634817/2^36) (by decide +kernel)).trans (by norm_num)
  have c : real 0x3ab60b61#32 = 11930465/2^33 := (real_const (q := 11930465/2^33) (by decide +kernel)).trans (by norm_num)
  have d : real 0x3c088889#32 = 8947849/2^30 := (real_const (q := 8947849/2^30) (by decide +kernel)).trans (by norm_num)
  have e : real 0x3d2aaaab#32 = 11184811/2^28 := (real_const (q := 11184811/2^28) (by decide +kernel)).trans (by norm_num)
  have h' : |real x| ≤ 1/2^4 := by rwa [abs_of_nonneg x0]
  have m1 : 0 ≤ real x*(1/40320) ∧ real x*(1/40320) ≤ 1/2^4*(1/40320) := ⟨by positivity, by gcongr⟩
  obtain ⟨f1, e1⟩ := fma_wide (T := 1/40320) (C := 1/5040) (ε := 1/10^11) (κ := 4/10^12) (M := 0.0002) (η := 1.7/10^11) fx
    (by unfold finite; decide : finite 0x37d00d01#32) (by unfold finite; decide : finite 0x39500d01#32) h'
    (by rw [a, abs_le]; constructor <;> norm_num) (by rw [b, abs_le]; constructor <;> norm_num)
    (by rw [abs_of_nonneg (by linarith [m1.1])]; norm_num at m1 ⊢; linarith [m1.2]) (by norm_num) (by norm_num)
  have q2 : 0 ≤ 1/5040 + real x*(1/40320) ∧ 1/5040 + real x*(1/40320) ≤ 0.0002 := by
    constructor <;> norm_num at m1 ⊢ <;> linarith [m1.1, m1.2]
  have m2 : 0 ≤ real x*(1/5040 + real x*(1/40320)) ∧ real x*(1/5040 + real x*(1/40320)) ≤ 1/2^4*0.0002 :=
    ⟨mul_nonneg x0 q2.1, mul_le_mul h q2.2 q2.1 (by norm_num)⟩
  obtain ⟨f2, e2⟩ := fma_wide (C := 1/720) (κ := 3.4/10^11) (M := 0.00141) (η := 1.3/10^10) fx f1
    (by unfold finite; decide : finite 0x3ab60b61#32) h' e1 (by rw [c, abs_le]; constructor <;> norm_num)
    (by rw [abs_of_nonneg (by linarith [m2.1])]; norm_num at m2 ⊢; linarith [m2.2]) (by norm_num) (by norm_num)
  have q3 : 0 ≤ 1/720 + real x*(1/5040 + real x*(1/40320)) ∧ 1/720 + real x*(1/5040 + real x*(1/40320)) ≤ 0.00141 := by
    constructor <;> norm_num at m2 ⊢ <;> linarith [m2.1, m2.2]
  have m3 : 0 ≤ real x*(1/720 + real x*(1/5040 + real x*(1/40320))) ∧
      real x*(1/720 + real x*(1/5040 + real x*(1/40320))) ≤ 1/2^4*0.00141 :=
    ⟨mul_nonneg x0 q3.1, mul_le_mul h q3.2 q3.1 (by norm_num)⟩
  obtain ⟨f3, e3⟩ := fma_wide (C := 1/120) (κ := 4.4/10^10) (M := 0.0085) (η := 1/10^9) fx f2
    (by unfold finite; decide : finite 0x3c088889#32) h' e2 (by rw [d, abs_le]; constructor <;> norm_num)
    (by rw [abs_of_nonneg (by linarith [m3.1])]; norm_num at m3 ⊢; linarith [m3.2]) (by norm_num) (by norm_num)
  have q4 : 0 ≤ tailR (real x) ∧ tailR (real x) ≤ 0.0085 := by
    unfold tailR; constructor <;> norm_num at m3 ⊢ <;> linarith [m3.1, m3.2]
  have m4 : 0 ≤ real x*tailR (real x) ∧ real x*tailR (real x) ≤ 1/2^4*0.0085 :=
    ⟨mul_nonneg x0 q4.1, mul_le_mul h q4.2 q4.1 (by norm_num)⟩
  obtain ⟨f4, e4⟩ := fma_wide (T := tailR (real x)) (C := 1/24) (κ := 1.3/10^9) (M := 0.0423) (η := 4/10^9) fx f3
    (by unfold finite; decide : finite 0x3d2aaaab#32) h' e3 (by rw [e, abs_le]; constructor <;> norm_num)
    (by rw [abs_of_nonneg (by linarith [m4.1])]; norm_num at m4 ⊢; linarith [m4.2]) (by norm_num) (by norm_num)
  exact ⟨f4, e4, q4⟩

set_option maxHeartbeats 1600000 in
/-- **The series, for `2^-26 ≤ x ≤ T`.** -/
theorem series_near {x : W} {T δ3 δ2 δ1 : ℝ} (fx : finite x) (lo : 1/2^26 ≤ real x) (hi : real x ≤ T) (T1 : T ≤ 1/2^4)
    (h3 : 2.5 + 11200000*T ≤ δ3) (d3 : δ3 ≤ 10^6) (h2 : 3.1 + 0.34*T*(δ3 + 3.2) ≤ δ2) (d2 : δ2 ≤ 10^5)
    (h1 : 3.7 + 0.52*T*(δ2 + 3.2) ≤ δ1) (d1 : δ1 ≤ 10^4) (small : x.toNat < 0x3d800000) : Rel (lessOne x) (exp (real x) - 1) δ1 := by
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  have x4 : real x ≤ 1/2^4 := hi.trans T1
  have T0 : 0 < T := x0.trans_le hi
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  obtain ⟨ft, et, t0, t1⟩ := tail_value fx x0.le x4
  obtain ⟨-, c6, c2⟩ := coefficients
  have self (Y : ℝ) : |real x - real x| ≤ 0/2^48*Y := by simp
  -- The exact partial sums.
  have p1 : 0 ≤ X*tailR X ∧ X*tailR X ≤ 1/2^4*0.0085 := by
    rw [hX]; exact ⟨mul_nonneg x0.le t0, mul_le_mul x4 t1 t0 (by norm_num)⟩
  have F4 : 0.041 ≤ fourthR X ∧ fourthR X ≤ 0.0423 := by unfold fourthR; constructor <;> norm_num at p1 ⊢ <;> linarith [p1.1, p1.2]
  have p2 : 0 ≤ fourthR X*X ∧ fourthR X*X ≤ 0.0423*(1/2^4) := by
    rw [hX] at *; exact ⟨mul_nonneg (by linarith [F4.1]) x0.le, mul_le_mul F4.2 x4 x0.le (by norm_num)⟩
  have F3 : 0.1666 ≤ thirdR X ∧ thirdR X ≤ 0.1694 := by unfold thirdR; constructor <;> norm_num at p2 ⊢ <;> linarith [p2.1, p2.2]
  have p3 : 0 ≤ thirdR X*X ∧ thirdR X*X ≤ 0.1694*T := by
    rw [hX] at *; exact ⟨mul_nonneg (by linarith [F3.1]) x0.le, mul_le_mul F3.2 hi x0.le (by norm_num)⟩
  have F2 : 0.5 ≤ secondR X ∧ secondR X ≤ 0.5107 := by unfold secondR; constructor <;> norm_num at p3 T1 ⊢ <;> linarith [p3.1, p3.2]
  have p4 : 0 ≤ secondR X*X ∧ secondR X*X ≤ 0.5107*T := by
    rw [hX] at *; exact ⟨mul_nonneg (by linarith [F2.1]) x0.le, mul_le_mul F2.2 hi x0.le (by norm_num)⟩
  have big {S : ℝ} (hS : 0.04 ≤ S) : 1/2^59 ≤ |S*real x| := by
    rw [abs_of_pos (by have : 0 < S := by linarith
                       positivity)]
    calc (1:ℝ)/2^59 ≤ 0.04*(1/2^26) := by norm_num
      _ ≤ _ := by gcongr
  -- The product in single precision.
  have pr : |real x*real (AsIf.Invsoftplus.tail x) - real x*fourthR (real x)| ≤ real x*(4/10^9) := by
    rw [← mul_sub, abs_mul, abs_of_pos x0]; gcongr
  have top : |real x*real (AsIf.Invsoftplus.tail x)| ≤ real x*0.0424 := by
    have a := abs_near pr
    have b : |real x*fourthR (real x)| ≤ real x*0.0423 := by
      rw [abs_mul, abs_of_pos x0, ← hX, abs_of_pos (by linarith [F4.1])]; gcongr; exacts [by rw [hX]; exact x0.le, F4.2]
    norm_num at a b ⊢; linarith
  obtain ⟨fp, ep⟩ := mul_real fx ft (top.trans (by norm_num at x4 ⊢; linarith))
  have w : |real (fmul x (AsIf.Invsoftplus.tail x)) - X*fourthR X| ≤ X*(6.6/10^9) := by
    have t := abs_sub_le (real (fmul x (AsIf.Invsoftplus.tail x))) (real x*real (AsIf.Invsoftplus.tail x)) (real x*fourthR (real x))
    rw [hX]; norm_num [-abs_nonneg] at *; linarith
  have w' := abs_le.mp w
  have wX : X*(6.6/10^9) ≤ 1/2^4*(6.6/10^9) := by rw [hX]; gcongr
  have q0 : -(1/10^8) ≤ real (fmul x (AsIf.Invsoftplus.tail x)) := by
    norm_num at w' wX p2 ⊢; linarith [w'.1, mul_comm X (fourthR X)]
  have q1 : real (fmul x (AsIf.Invsoftplus.tail x)) ≤ 0.0027 := by
    norm_num at w' wX p2 ⊢; linarith [w'.2, mul_comm X (fourthR X)]
  -- `1/6 + ...`
  have a := c6.addf fp (by norm_num) (τ := 2.4)
    (by rw [abs_of_pos (by linarith : 0 < 1/6 + real (fmul x (AsIf.Invsoftplus.tail x))), abs_of_pos (by norm_num)]; norm_num at q0 ⊢; linarith)
    (by rw [abs_of_pos (show (0:ℝ) < 1/6 by norm_num)]
        have : |real (fmul x (AsIf.Invsoftplus.tail x))| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        norm_num [-abs_nonneg] at this ⊢; linarith)
    (by rw [abs_of_pos (by linarith : 0 < 1/6 + real (fmul x (AsIf.Invsoftplus.tail x))), abs_of_pos (show (0:ℝ) < 1/6 by norm_num)]
        norm_num at q0 ⊢; linarith)
  have a := Rel.near a (Y := thirdR X) (ρ := X*(6.6/10^9)) (τ := δ3) (by
      unfold thirdR
      rwa [add_sub_add_left_eq_sub, mul_comm (fourthR X)]) (by norm_num) (by
      rw [abs_of_pos (by linarith [F3.1])]
      have b : X*(6.6/10^9) ≤ T*(6.6/10^9) := by rw [hX]; gcongr
      have c : δ3/2^48*0.1666 ≤ δ3/2^48*thirdR X := by
        have : 0 ≤ δ3 := by linarith
        gcongr; exact F3.1
      norm_num at b c h3 wX ⊢; linarith [F3.2])
  change Rel (AsIf.Invsoftplus.third x) (thirdR X) δ3 at a
  -- `1/2 + x/6 + ...`
  have D3 : 0 ≤ δ3 := by linarith
  have a := a.mulf (Q := X) fx (by rw [hX]; exact self _) (by norm_num) (d3.trans (by norm_num)) (by norm_num) (by rw [hX]; exact big (by rw [← hX]; linarith [F3.1]))
    (by rw [abs_of_nonneg p3.1]; norm_num at p3 T1 ⊢; linarith [p3.2]) (τ := δ3 + 2.1) (by norm_num)
  have a := c2.add a (by norm_num) (by norm_num at d3 ⊢; linarith) (τ := δ2)
    (by change _ ≤ 2^9*|secondR X|; rw [abs_of_pos (by linarith [F2.1] : 0 < secondR X), abs_of_nonneg p3.1, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
        norm_num at p3 T1 F2 ⊢; linarith [p3.2, F2.1])
    (by rw [abs_of_nonneg p3.1, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]; norm_num at p3 T1 ⊢; linarith [p3.2])
    (by change _ + _ + 1.01*(2*|secondR X| + _ + _) ≤ δ2*|secondR X|
        have b : (δ3 + 3.2)*(thirdR X*X) ≤ (δ3 + 3.2)*(0.1694*T) := mul_le_mul_of_nonneg_left p3.2 (by linarith)
        have D2 : 0 ≤ δ2 := by have : 0 ≤ 0.34*T*(δ3 + 3.2) := by positivity
                               linarith
        have c : δ2*0.5 ≤ δ2*secondR X := by gcongr; exact F2.1
        rw [abs_of_pos (by linarith [F2.1] : 0 < secondR X), abs_of_nonneg p3.1, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
        have s : secondR X = 1/2 + thirdR X*X := rfl
        have c' : (δ2 - 3.1)*0.5 ≤ (δ2 - 3.1)*secondR X := by
          have : 0 ≤ δ2 - 3.1 := by have : 0 ≤ 0.34*T*(δ3 + 3.2) := by positivity
                                    linarith
          gcongr; exact F2.1
        norm_num at b c' h2 F2 p3 ⊢; linarith [F2.1, p3.1])
  change Rel (AsIf.Invsoftplus.second x) (secondR X) δ2 at a
  -- `1 + x/2 + ...`
  have D2 : 0 ≤ δ2 := by have : 0 ≤ 0.34*T*(δ3 + 3.2) := by positivity
                         linarith
  have a := a.mulf (Q := X) fx (by rw [hX]; exact self _) (by norm_num) (d2.trans (by norm_num)) (by norm_num) (by rw [hX]; exact big (by rw [← hX]; linarith [F2.1]))
    (by rw [abs_of_nonneg p4.1]; norm_num at p4 T1 ⊢; linarith [p4.2]) (τ := δ2 + 2.1) (by norm_num)
  obtain ⟨f1, r1⟩ := one_word
  have V0 : |secondR X*X + 1| = secondR X*X + 1 := abs_of_pos (by linarith [p4.1])
  have a := a.addf f1 (by norm_num at d2 ⊢; linarith) (τ := δ1 - 2.55)
    (by rw [r1, V0, abs_of_nonneg p4.1]; linarith [p4.1])
    (by rw [r1, abs_one, abs_of_nonneg p4.1]; norm_num at p4 T1 ⊢; linarith [p4.2])
    (by rw [r1, V0, abs_of_nonneg p4.1]
        have b : (δ2 + 3.2)*(secondR X*X) ≤ (δ2 + 3.2)*(0.5107*T) := mul_le_mul_of_nonneg_left p4.2 (by linarith)
        have g : 0 ≤ 0.52*T*(δ2 + 3.2) := by positivity
        have c : 0 ≤ (δ1 - 3.7)*(secondR X*X) := mul_nonneg (by linarith) p4.1
        norm_num at b c h1 p4 ⊢; linarith [p4.1])
  rw [r1] at a
  change Rel (AsIf.Invsoftplus.first x) _ _ at a
  -- The series.
  have e : |secondR X*X + 1 - ratio X| ≤ 1.1*(1/2^48)*(1/3) := by
    have ax : |X| ≤ 1/2^4 := by rw [hX, abs_of_pos x0]; exact x4
    have b := ratio_series (ax.trans (by norm_num)) 7
    rw [show hor X 7 2 = secondR X*X + 1 by
      simp only [hor, secondR, thirdR, fourthR, tailR]; norm_num; ring] at b
    rw [abs_sub_comm]
    refine b.trans ?_
    calc |X|^(7+1)*(2/((7+2 : ℕ).factorial : ℕ)) ≤ (1/2^4)^(7+1)*(2/((7+2 : ℕ).factorial : ℕ)) := by gcongr
      _ ≤ _ := by rw [show (7+2 : ℕ).factorial = 362880 by decide]; norm_num
  have R0 : 0.999 ≤ ratio X := by have := (abs_le.mp e).2; norm_num at this p4 ⊢; linarith [p4.1]
  have g1 : 0 ≤ 0.52*T*(δ2 + 3.2) := by positivity
  have a := Rel.near a (Y := ratio X) (τ := δ1 - 2.1) e (by linarith) (by
    rw [abs_of_pos (by linarith)]
    have u : (δ1 - 2.55)/2^48*(1.1*(1/2^48)*(1/3)) ≤ 10^4/2^48*(1.1*(1/2^48)*(1/3)) := by gcongr; linarith
    norm_num at u R0 ⊢; linarith)
  have R1 : ratio X ≤ 2 := by have := (abs_le.mp e).1; norm_num at this p4 T1 ⊢; linarith [p4.2]
  have a := a.mulf (Q := X) fx (by rw [hX]; exact self _) (by norm_num) (by norm_num at d1 ⊢; linarith) (by norm_num) (by rw [hX]; rw [hX] at R0; exact big (by linarith))
    (by rw [abs_mul, abs_of_pos (by linarith), hX, abs_of_pos x0, ← hX]
        calc ratio X*X ≤ 2*(1/2^4) := by rw [hX] at *; gcongr
          _ ≤ _ := by norm_num) (τ := δ1) (by linarith)
  have rx : ratio X*X = exp (real x) - 1 := by rw [ratio_ne (by rw [hX]; exact x0.ne'), hX]; field_simp
  rw [rx] at a
  have u : BitVec.ult x 0x3d800000#32 = true := by rw [BitVec.ult, decide_eq_true_eq]; exact small
  unfold lessOne
  rwa [u, cond_t]

/-- **The shared exponential minus 1, for `1/16 ≤ x ≤ 0.7`.** `K` bounds the cancellation. -/
theorem exp_less {x : W} {K : ℝ} (fx : finite x) (big : 0x3d800000 ≤ x.toNat) (lo : 1/2^4 ≤ real x) (hi : real x ≤ 0.7)
    (K0 : exp (real x) ≤ K*(exp (real x) - 1)) (K1 : K ≤ 18) : Rel (lessOne x) (exp (real x) - 1) ((18.012 + 2.15*real x)*K + 1.01) := by
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) lo
  have ax : |real x| = real x := abs_of_pos x0
  have I := core_word fx (by rw [ax]; linarith)
  rw [ax] at I
  obtain ⟨E0, E1⟩ := Exprel.exp_ends (X := real x) (by rw [ax]; linarith)
  obtain ⟨k1, k2⟩ := Exprel.power_exponent I (n := 44) (by norm_num) E0 E1
  have e := scaled_near I (by positivity) (by norm_num; linarith) k1 k2
  obtain ⟨f1, r1⟩ := one_neg
  have Ep := exp_pos (real x)
  have g : real x ≤ exp (real x) - 1 := by linarith [add_one_le_exp (real x)]
  have A : 0 < exp (real x) - 1 := by linarith
  have a1 : |exp (real x) - 1| = exp (real x) - 1 := abs_of_pos A
  have K2 : exp (real x) ≤ 18*(exp (real x) - 1) := K0.trans (by gcongr)
  have prod : (18.012 + 2.15*real x)*exp (real x) ≤ (18.012 + 2.15*real x)*(K*(exp (real x) - 1)) := by gcongr
  have D := e.addf f1 (by norm_num; linarith) (τ := (18.012 + 2.15*real x)*K + 1.01)
    (by rw [r1, ← sub_eq_add_neg, abs_of_pos Ep, a1]; linarith)
    (by rw [r1, abs_of_pos Ep, abs_neg, abs_one]; norm_num at E1 ⊢; linarith)
    (by
      rw [r1, ← sub_eq_add_neg, abs_of_pos Ep, a1]
      have : (17.001 + 2.15*real x + 1/2^10)*exp (real x) + 1.01*exp (real x) ≤ (18.012 + 2.15*real x)*exp (real x) := by
        rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ Ep.le; norm_num; linarith
      linarith)
  rw [r1, ← sub_eq_add_neg] at D
  have u : BitVec.ult x 0x3d800000#32 = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr big
  unfold lessOne
  rwa [u, cond_f]

end AsIfReal.Invsoftplus
