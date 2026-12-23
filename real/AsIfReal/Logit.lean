import AsIfReal.LogitLog
import AsIfReal.Atanh
import AsIf.MathCore.LogitTable

/-! Correct rounding of `as_if_logitf_cr`: `log(x/(1-x))`, the inverse of the sigmoid. Below 1/4 the proof walks over the midpoints of the
results, from there to 1/2 it sweeps over the inputs. The other half is the mirror image. -/

namespace AsIfReal.Logit
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (const Near Make Span pointIs pointOk of_pointRange coverOk_sound)
open AsIf.Invsoftplus (logPart slope total)
open AsIf.Logit (Job floorOf lossOf job hardWords outcome outcomeF_eq magF pair first low double tail series near ratio far oddsAt oddsOne Direct
  walks edges done directs all_directs directs_fit direct_cover entries_ok core found of_found)
open AsIfReal.Invsoftplus (Parts ln_real total_le exponent_low real_value binadeOf negative_sum log_rel mag_test slope_value)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The function and its inverse -/

/-- `log(x/(1-x))`. -/
noncomputable def size (x : ℝ) : ℝ := log (x/(1 - x))

theorem size_split {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : size x = log x - log (1 - x) := log_div x0.ne' (sub_pos.mpr x1).ne'

theorem sigmoid_size {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : sigmoid (size x) = x := by
  have d := sub_pos.mpr x1
  unfold size
  rw [sigmoid_def, exp_neg, exp_log (div_pos x0 d)]
  field_simp; ring

theorem size_neg {x : ℝ} (x0 : 0 < x) (x1 : x < 1/2) : size x < 0 :=
  log_neg (div_pos x0 (by linarith)) (by rw [div_lt_one (by linarith)]; linarith)

theorem size_flip {x : ℝ} : size (1 - x) = -size x := by
  unfold size
  rw [sub_sub_cancel, ← log_inv, inv_div]

/-- `2*artanh(2x-1)`. -/
theorem size_artanh {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : size x = 2*artanh (2*x - 1) := by
  rw [Atanh.double_artanh (by linarith) (by linarith)]
  unfold size
  congr 1
  rw [show 1 + (2*x - 1) = 2*x by ring, show 1 - (2*x - 1) = 2*(1 - x) by ring, mul_div_mul_left _ _ two_ne_zero]

theorem sigmoid_step {a b d : ℝ} (d0 : 0 ≤ d) (h : b ≤ a + d) : sigmoid b ≤ exp d*sigmoid a := by
  have e : exp (-a) ≤ exp d*exp (-b) := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have one := one_le_exp d0
  rw [sigmoid_def, sigmoid_def, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem inverse : Inverse sigmoid size 1.0001 where
  pos := fun _ => sigmoid_pos _
  grow := fun h hb => of_rate (S := sigmoid) (r := fun t => 1 - sigmoid t) (fun _ => sigmoid_pos _)
    (fun {t} _ => by rw [mul_comm]; exact hasDerivAt_sigmoid t)
    (fun {t} ht => by
      have : 1 ≤ exp (-t) := one_le_exp (by linarith)
      have : sigmoid t ≤ 1/2 := by
        rw [sigmoid_def, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith) h hb
  neg := fun x0 x1 => size_neg x0 (by linarith)
  back := fun x0 x1 => sigmoid_size x0 (by linarith)
  close := fun _ _ _ h d1 => of_step (fun _ => sigmoid_pos _) (fun d0 h => sigmoid_step d0 h) h d1

theorem inv_makes (n d l : ℕ) : Makes (job.inv n d l) (fun t => t < 0) sigmoid :=
  fun R z f hR h y hy _ => sigmoid_makes n d R z f hR h y hy trivial

theorem out {x : W} {f : W → Bool} (h : job.out x f = true) : f (outcome x) = true := (outcomeF_eq x f).symm.trans h

/-- **The function itself, as a maker.** -/
theorem odds_makes (n l c : ℕ) : Makes (oddsAt n l c) (fun x => 0 < x ∧ x < 1) (fun x => -size x) := by
  intro R z f hR h y hy _
  unfold oddsAt at h
  obtain ⟨u, hu, h⟩ := sub_is (one_is y) (argument_is z y) h
  obtain ⟨-, q, hq, h⟩ := div_is hy (argument_is z y) hu h
  obtain ⟨-, L, hL, h⟩ := log_is hy hR hq h
  rw [hold_eq] at h
  refine ⟨_, 0, ?_, h⟩
  rw [zpow_zero, div_one]
  unfold Is at hL ⊢
  dsimp only
  rw [line_scale]
  change |-size (z/2^80 + y)*2^100 - ((-1 : ℤ) : ℝ)*line L.p y| ≤ _
  rw [show -size (z/2^80 + y)*2^100 - ((-1 : ℤ) : ℝ)*line L.p y = -(size (z/2^80 + y)*2^100 - line L.p y) by push_cast; ring, abs_neg]
  exact hL

/-! ### Below 1/4 -/

/-- The unrounded result, next to the exact one. -/
theorem small_value {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) :
    finite (pair x).hi ∧ finite (pair x).lo ∧ dv (pair x) < 0 ∧ |dv (pair x) - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨i124, -, -⟩ := binade_bounds x0 h
  have x4 := quarter h
  obtain ⟨E, E1, ex, L1, L2, o, near⟩ := ln_word fx x0 h
  have E2 : E ≤ 150 := ex.trans (by exact_mod_cast (by (cases Nat.beq (binadeOf x) 0 <;> simp); omega : (cond (Nat.beq (binadeOf x) 0) 150 (127 - binadeOf x) : ℕ) ≤ 150))
  have split := size_split x0 (by linarith)
  have p : 0 < 1 - real x := by linarith
  have u := log_le_sub_one_of_pos p
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = -log (real x) := ⟨_, rfl⟩
  rw [← hΛ] at L1 L2
  have code {c : W} (hc : c.toNat < 2^31) : (x.toNat < c.toNat → real x ≤ real c) ∧ (c.toNat ≤ x.toNat → real c ≤ real x) := by
    rw [real_value (show x.toNat < 2^31 by omega), real_value hc]
    constructor <;> intro l
    · have : value F.n x.toNat ≤ value F.n c.toNat := value_le.mpr l.le
      gcongr
    · have : value F.n c.toNat ≤ value F.n x.toNat := value_le.mpr l
      gcongr
  unfold pair
  rw [show BitVec.ult x 0x3e800000#32 = true by rw [BitVec.ult, decide_eq_true_eq]; exact h, cond_t]
  by_cases c : x.toNat < 0x26800000
  · -- `log x` alone.
    rw [show BitVec.ult x 0x26800000#32 = true by rw [BitVec.ult, decide_eq_true_eq]; exact c, cond_t]
    have x50 : real x ≤ 1/2^50 := ((code (c := 0x26800000#32) (by decide)).1 c).trans
      (le_of_eq ((real_const (q := 1/2^50) (by decide +kernel)).trans (by push_cast; norm_num)))
    have l : -(2*real x) ≤ log (1 - real x) := by
      have a := one_sub_inv_le_log_of_pos p
      have : (1 - real x)⁻¹ ≤ 1 + 2*real x := by
        rw [inv_le_iff_one_le_mul₀ p]
        have : real x*real x ≤ 1/2^50*real x := by gcongr
        norm_num at this ⊢; linarith
      linarith
    have loss : 7.5*E + 6.6 ≤ lossOf (binadeOf x) := by
      have i75 : binadeOf x ≤ 75 := by unfold binadeOf; omega
      generalize binadeOf x = i at *
      unfold lossOf
      cases z : Nat.beq i 0
      · rw [z, cond_f] at ex
        rw [cond_f, Nat.ble_eq_true_of_le i75, cond_t]
        push_cast; norm_num at ex ⊢; linarith
      · rw [cond_t]; norm_num at E2 ⊢; linarith
    have fin : |dv (first x) - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
      rw [split]
      rw [le_div_iff₀ (by positivity)] at near ⊢
      have a := abs_add_le (dv (first x) - log (real x)) (log (1 - real x))
      rw [show dv (first x) - log (real x) + log (1 - real x) = dv (first x) - (log (real x) - log (1 - real x)) by ring] at a
      have b : |log (1 - real x)| ≤ 1/2^49 := by rw [abs_le]; constructor <;> norm_num at x50 ⊢ <;> linarith
      norm_num [-abs_nonneg] at near a b loss ⊢; linarith
    refine ⟨o.hi, o.lo, ?_, fin⟩
    have n := (abs_le.mp near).2
    have : (7.5*E + 6.06)/2^48 ≤ 1 := by rw [div_le_one (by positivity)]; norm_num; linarith
    linarith
  · -- `log x - log(1-x)`.
    rw [show BitVec.ult x 0x26800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact c, cond_f]
    obtain ⟨s, s1, s2, f1, f2, b1, b2, e⟩ := less_value fx x0 x4
    unfold low
    generalize logPart ⟨fneg x, 0#32⟩ = r at *
    have l : -(1/3) ≤ log (1 - real x) := by
      have a := one_sub_inv_le_log_of_pos p
      have : (1 - real x)⁻¹ ≤ 4/3 := by rw [inv_le_comm₀ p (by norm_num)]; norm_num; linarith
      linarith
    have dn : dv (⟨fneg r.hi, fneg r.lo⟩ : DF) = -dv r := by unfold dv; dsimp only; rw [real_neg, real_neg]; ring
    obtain ⟨A, err⟩ := ln_add (r := ⟨fneg r.hi, fneg r.lo⟩) (U := -log (1 - real x)) (σ := s) o hΛ L1 L2 E2 near
      (finite_neg f1) (finite_neg f2) (by dsimp only; rwa [real_neg, abs_neg]) (by dsimp only; rwa [real_neg, abs_neg])
      (by rw [dn, show -dv r - -log (1 - real x) = -(dv r - log (1 - real x)) by ring, abs_neg]; exact e)
    generalize asif_df_add (first x) ⟨fneg r.hi, fneg r.lo⟩ = o' at *
    have loss : 9.6*E + 5 + s ≤ lossOf (binadeOf x) := by
      have i76 : 76 ≤ binadeOf x := by unfold binadeOf; omega
      have i119 : binadeOf x ≤ 119 → s ≤ 0.51 := fun hi => s2 (by
        have a : real x ≤ real 0x3c7fffff#32 := by
          rw [real_value (show x.toNat < 2^31 by omega), real_value (by decide)]
          have : value F.n x.toNat ≤ value F.n (0x3c7fffff#32 : W).toNat := value_le.mpr (by
            change x.toNat ≤ 0x3c7fffff; unfold binadeOf at hi; omega)
          gcongr
        have b : real 0x3c7fffff#32 = 16777215/2^30 := (real_const (q := 16777215/2^30) (by decide +kernel)).trans (by push_cast; norm_num)
        rw [b] at a; norm_num at a ⊢; linarith)
      generalize binadeOf x = i at *
      unfold lossOf
      rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f, show Nat.ble i 75 = false by
        rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega, cond_f]
      rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f] at ex
      by_cases c : i ≤ 119
      · have := i119 c
        rw [Nat.ble_eq_true_of_le c, cond_t]; push_cast; norm_num at this ⊢; linarith
      · rw [show Nat.ble i 119 = false by rw [Bool.eq_false_iff]; intro t; exact c (Nat.le_of_ble_eq_true t), cond_f]
        push_cast; norm_num at s1 ⊢; linarith
    have fin : |dv o' - size (real x)| ≤ (lossOf (binadeOf x) : ℝ)/2^48 := by
      rw [split, sub_eq_add_neg (log (real x))]
      refine err.trans ?_
      gcongr
    refine ⟨A.hi, A.lo, ?_, fin⟩
    have l13 : (lossOf (binadeOf x) : ℝ) ≤ 2^13 := by exact_mod_cast (done.loss _ i124).2
    have : (lossOf (binadeOf x) : ℝ)/2^48 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; norm_num at l13 ⊢; linarith
    have := (abs_le.mp fin).2
    rw [split] at this; norm_num at l; linarith

/-- **`0 < x < 1/4`**, outside the table. -/
theorem small_rounds {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) (ordinary : x ∉ hardWords) :
    Rounds (size (real x)) (outcome x) := by
  obtain ⟨f1, f2, neg, near⟩ := small_value fx x0 h
  obtain ⟨s, N⟩ := negative_sum f1 f2 neg
  have x4 := quarter h
  refine .inr ⟨size_neg x0 (by linarith), s, walk_rounds done inverse inv_makes out (by norm_num) x0 h ordinary N
    (E := (lossOf (binadeOf x) : ℝ)/2^48) (by rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg]) ?_⟩
  change _ ≤ 1.0005*((lossOf (binadeOf x) : ℝ)/2^48)
  gcongr; norm_num

/-! ### From 1/4 to 1/2 -/

theorem fused_exact {a b c : W} (ha : finite a) (hb : finite b) (hc : finite c) {n : ℤ}
    (e : val a*val b + val c*(AsIf.EFT.Product.scale F : ℤ) = (AsIf.EFT.Product.scale F : ℤ)*n) (fit : Fits F n) :
    finite (fmaf a b c) ∧ val (fmaf a b c) = n := by
  obtain ⟨i, hi, ei⟩ := fit
  have r := fused_result ha hb hc
  rw [e] at r
  have rd : round F (AsIf.EFT.Product.scale F) ((AsIf.EFT.Product.scale F : ℤ)*n).natAbs = i := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, ← ei]
    exact round_exact F (AsIf.EFT.Product.positive F) hi.le
  have fin := r.iff.mpr (by rw [rd]; exact hi)
  refine ⟨fin, ?_⟩
  have s := r.spec fin
  have m := s.mag
  rw [rd, ei] at m
  have P : (0:ℤ) < AsIf.EFT.Product.scale F := by exact_mod_cast AsIf.EFT.Product.positive F
  rcases le_total 0 n with h | h
  · have := s.pos (mul_nonneg P.le h)
    change _ = (val (fmaf a b c)).natAbs at m
    change 0 ≤ val (fmaf a b c) at this
    omega
  · have := s.neg (mul_nonpos_of_nonneg_of_nonpos P.le h)
    change _ = (val (fmaf a b c)).natAbs at m
    change val (fmaf a b c) ≤ 0 at this
    omega

/-- `2x - 1` is exact. -/
theorem double_real {x : W} {s : ℤ} (fx : finite x) (hs : val x = s*2^124) (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    finite (double x) ∧ real (double x) = 2*real x - 1 := by
  have n1 : val (fneg 0x3f800000#32) = -2^149 := by decide +kernel
  obtain ⟨f, v⟩ := fused_exact (a := 0x40000000#32) (b := x) (c := fneg 0x3f800000#32) (n := (s - 2^24)*2^125) (by unfold finite; decide) fx
    (by unfold finite; decide +kernel) (by
      rw [show val 0x40000000#32 = 2^150 by decide +kernel, n1, show ((AsIf.EFT.Product.scale F : ℕ) : ℤ) = 2^149 by decide +kernel, hs]; ring)
    (fits_of (2^24 - s).toNat 125 (by
      rw [Int.natAbs_mul, show ((2:ℤ)^125).natAbs = 2^125 by decide +kernel]; congr 1; omega) (by omega) (by norm_num))
  refine ⟨f, ?_⟩
  change real (fmaf 0x40000000#32 x (fneg 0x3f800000#32)) = _
  unfold real
  rw [v, hs]; push_cast; norm_num; ring

/-- `TwoProd` of a word with itself is exact, for either sign. -/
theorem square_ok {a : W} (ha : finite a) (la : 1/2^40 ≤ |real a|) (ha1 : |real a| ≤ 1) :
    Ok (asif_df_2prod a a) ∧ dv (asif_df_2prod a a) = real a^2 := by
  have hp : finite (fmul a a) := (mul_real ha ha (by rw [abs_mul]; nlinarith [abs_nonneg (real a)])).1
  have r := product_result ha ha hp
  obtain ⟨x, hx⟩ : (2^86 : ℤ) ∣ val a := by
    rcases le_total 0 (real a) with s | s
    · rw [abs_of_nonneg s] at la; exact Asin.dvd_big la
    · rw [abs_of_nonpos s, ← real_neg] at la
      have := Asin.dvd_big la
      rw [show val (fneg a) = -val a from neg_val a] at this
      exact (Int.dvd_neg).mp this
  have eq := r.exact.mpr ⟨2^23*x*x, by rw [hx]; change _ = (2^149 : Int)*_; grind⟩
  change val a * val a = (2^149 : ℤ) * (val (fmul a a) + val (prodError a a)) at eq
  have bd := r.product.bound
  have mg := r.product.mag
  generalize round F (Product.scale F) (val a * val a).natAbs = i at bd mg
  change 2 * (val a * val a - ((2^149 : ℕ) : ℤ) * val (fmul a a)).natAbs ≤ 2^149 * spacing F.n i at bd
  have k : (val a * val a - ((2^149 : ℕ) : ℤ) * val (fmul a a)).natAbs = 2^149 * (val (prodError a a)).natAbs := by
    rw [eq, show (2^149 : ℤ) * (val (fmul a a) + val (prodError a a)) - ((2^149 : ℕ) : ℤ) * val (fmul a a) =
      (2^149 : ℤ) * val (prodError a a) by push_cast; ring, Int.natAbs_mul]
    rfl
  rw [k] at bd
  have two : 2 * (val (prodError a a)).natAbs ≤ spacing F.n i := by
    generalize (val (prodError a a)).natAbs = E at bd
    generalize spacing F.n i = S at bd ⊢
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^149), Nat.mul_assoc] at bd
    exact Nat.le_of_mul_le_mul_left bd (Nat.two_pow_pos 149)
  have small : 2^24 * (val (prodError a a)).natAbs ≤ (val (fmul a a)).natAbs := by
    change _ ≤ (val (mul a a)).natAbs
    rw [← mg]
    rcases Real32.spacing_le i with h | h <;> omega
  refine ⟨⟨hp, r.low, ?_⟩, ?_⟩
  · unfold real; exact natAbs_real small
  · have eqR : (val a : ℝ) * val a = 2^149 * (val (fmul a a) + val (prodError a a)) := by exact_mod_cast eq
    unfold dv real
    change (val (fmul a a) : ℝ)/2^149 + (val (prodError a a) : ℝ)/2^149 = _
    rw [div_pow, pow_two (val a : ℝ), eqR]
    field_simp

/-- `artanh t = t*(1 + t^2*(1/3 + t^2*(1/5 + t^2*(1/7 + ...))))`. -/
theorem artanh_series {T : ℝ} (h : |T| ≤ 1/16) {q : ℝ} (hq : |q - (1/7 + T^2/9 + T^4/11)| ≤ 1.02/2^26) :
    |T*(1 + T^2*(1/3 + T^2*(1/5 + T^2*q))) - artanh T| ≤ 0.35/2^48*|T| := by
  have a0 := abs_nonneg T
  have b := abs_le.mp h
  have p6 : |T|^6 ≤ (1/16)^6 := by gcongr
  have p12 : |T|^12 ≤ (1/16)^12 := by gcongr
  have p14 : |T|^14 ≤ (1/16)^14 := by gcongr
  have s1 := Real.abs_log_sub_add_sum_range_le (show |-T| < 1 by rw [abs_neg]; linarith) 14
  have s2 := Real.abs_log_sub_add_sum_range_le (show |T| < 1 by linarith) 14
  rw [abs_neg, sub_neg_eq_add] at s1
  have r : |T|^(14+1)/(1 - |T|) ≤ 1.1*(1/16)^14*|T| := by
    rw [div_le_iff₀ (by linarith), pow_succ]
    have : |T|^14*|T| ≤ (1/16)^14*|T| := by gcongr
    have u : 0 ≤ (1/16:ℝ)^14*|T| := by positivity
    have : (1/16:ℝ)^14*|T| *|T| ≤ (1/16:ℝ)^14*|T| *(1/16) := by gcongr
    norm_num [-abs_nonneg] at *; linarith
  have s1 := abs_le.mp (s1.trans r)
  have s2 := abs_le.mp (s2.trans r)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s1 s2
  have e : artanh T = (log (1 + T) - log (1 - T))/2 := by
    have := Atanh.double_artanh (x := T) (by linarith [b.1]) (by linarith [b.2])
    rw [log_div (by linarith [b.1]) (by linarith [b.2])] at this; linarith
  have q1 : |T^7*(q - (1/7 + T^2/9 + T^4/11))| ≤ 1/2^24*(1.02/2^26)*|T| := by
    rw [abs_mul, abs_pow, pow_succ]
    calc |T|^6*|T| * |q - (1/7 + T^2/9 + T^4/11)| ≤ (1/16)^6*|T| *(1.02/2^26) := by gcongr
      _ = _ := by norm_num; ring
  have q2 : |T^13/13| ≤ (1/16)^12/13*|T| := by
    rw [abs_div, abs_pow, pow_succ, abs_of_pos (show (0:ℝ) < 13 by norm_num)]
    calc |T|^12*|T|/13 ≤ (1/16)^12*|T|/13 := by gcongr
      _ = _ := by ring
  have q1 := abs_le.mp q1
  have q2 := abs_le.mp q2
  have id : T*(1 + T^2*(1/3 + T^2*(1/5 + T^2*q))) =
      T^7*(q - (1/7 + T^2/9 + T^4/11)) - T^13/13 + (T + T^3/3 + T^5/5 + T^7/7 + T^9/9 + T^11/11 + T^13/13) := by ring
  rw [id, e]
  generalize T^7*(q - (1/7 + T^2/9 + T^4/11)) = A at *
  have o3 : (-T)^3 = -T^3 := by ring
  have o5 : (-T)^5 = -T^5 := by ring
  have o7 : (-T)^7 = -T^7 := by ring
  have o9 : (-T)^9 = -T^9 := by ring
  have o11 : (-T)^11 = -T^11 := by ring
  have o13 : (-T)^13 = -T^13 := by ring
  have o4 : (-T)^4 = T^4 := by ring
  have o6 : (-T)^6 = T^6 := by ring
  have o8 : (-T)^8 = T^8 := by ring
  have o10 : (-T)^10 = T^10 := by ring
  have o12 : (-T)^12 = T^12 := by ring
  have o14 : (-T)^14 = T^14 := by ring
  rw [abs_le]
  norm_num [-abs_nonneg] at s1 s2 q1 q2 ⊢
  simp only [o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14] at s1
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, q1.1, q1.2, q2.1, q2.2]

theorem tail_near {t : W} {T : ℝ} (ft : finite t) (h0 : 0 ≤ real t) (ht : |real t - T^2| ≤ 1/2^22*T^2) (hT : T^2 ≤ 1/2^8) :
    finite (tail t) ∧ |real (tail t) - (1/7 + T^2/9 + T^4/11)| ≤ 1.02/2^26 := by
  have a : real 0x3dba2e8c#32 = 3050403/2^25 := (real_const (q := 3050403/2^25) (by decide +kernel)).trans (by push_cast; norm_num)
  have b : real 0x3de38e39#32 = 14913081/2^27 := (real_const (q := 14913081/2^27) (by decide +kernel)).trans (by push_cast; norm_num)
  have c : real 0x3e124925#32 = 9586981/2^26 := (real_const (q := 9586981/2^26) (by decide +kernel)).trans (by push_cast; norm_num)
  have ht := abs_le.mp ht
  have T0 := sq_nonneg T
  have hA : |real t| ≤ 0.00391 := by rw [abs_of_nonneg h0]; norm_num at ht hT ⊢; linarith [ht.2]
  have u1 : real t ≤ 0.00391 := (le_abs_self _).trans hA
  obtain ⟨f1, e1⟩ := Invsoftplus.fma_wide (T := 1/11) (C := 1/9) (ε := 1/10^8) (κ := 1/10^8) (M := 0.1116) (η := 1.7/10^8) ft
    (by unfold finite; decide : finite 0x3dba2e8c#32) (by unfold finite; decide : finite 0x3de38e39#32) hA
    (by rw [a, abs_le]; constructor <;> norm_num) (by rw [b, abs_le]; constructor <;> norm_num)
    (by rw [abs_of_nonneg (by linarith)]; norm_num at u1 ⊢; linarith) (by norm_num) (by norm_num)
  have m0 : 0 ≤ real t*(1/9 + real t*(1/11)) := mul_nonneg h0 (by linarith)
  have m1 : real t*(1/9 + real t*(1/11)) ≤ 0.00391*0.1116 := by
    refine mul_le_mul u1 ?_ (by linarith) (by norm_num)
    norm_num at u1 ⊢; linarith
  obtain ⟨f2, e2⟩ := Invsoftplus.fma_wide (T := 1/9 + real t*(1/11)) (C := 1/7) (κ := 6.4/10^9) (M := 0.1434) (η := 1.502/10^8) ft f1
    (by unfold finite; decide : finite 0x3e124925#32) hA e1 (by rw [c, abs_le]; constructor <;> norm_num)
    (by rw [abs_of_nonneg (by linarith)]; norm_num at m1 ⊢; linarith) (by norm_num) (by norm_num)
  have shape : tail t = fmaf t (fmaf t 0x3dba2e8c#32 0x3de38e39#32) 0x3e124925#32 := by
    unfold tail
    rw [show fdiv 0x3f800000#32 0x41300000#32 = 0x3dba2e8c#32 by decide +kernel,
      show fdiv 0x3f800000#32 0x41100000#32 = 0x3de38e39#32 by decide +kernel,
      show fdiv 0x3f800000#32 0x40e00000#32 = 0x3e124925#32 by decide +kernel]
  rw [shape]
  refine ⟨f2, ?_⟩
  have d : |(1/7 + real t*(1/9 + real t*(1/11))) - (1/7 + T^2/9 + T^4/11)| ≤ 1/2^22*(1/2^8)*0.12 := by
    have id : (1/7 + real t*(1/9 + real t*(1/11))) - (1/7 + T^2/9 + T^4/11) = (real t - T^2)*(1/9 + (real t + T^2)*(1/11)) := by ring
    rw [id, abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [abs_le]; constructor <;> norm_num at ht hT ⊢ <;> linarith [ht.1, ht.2]
    · rw [abs_of_nonneg (by linarith)]; norm_num at u1 hT ⊢; linarith
  have t := abs_sub_le (real (fmaf t (fmaf t 0x3dba2e8c#32 0x3de38e39#32) 0x3e124925#32)) (1/7 + real t*(1/9 + real t*(1/11)))
    (1/7 + T^2/9 + T^4/11)
  refine t.trans ((add_le_add e2 d).trans (by norm_num))


/-- Next to 1/2, the result is precise relative to the small value. -/
theorem near_value {x : W} {s : ℤ} (fx : finite x) (x0 : 0 < real x) (hs : val x = s*2^124) (s1 : 2^23 ≤ s) (s2 : s < 2^24)
    (small : |2*real x - 1| ≤ 1/16) : Rel (near x) (size (real x)) 3.5 := by
  obtain ⟨ft, rt⟩ := double_real fx hs s1 s2
  have rs : 2*real x - 1 = ((s - 2^24 : ℤ) : ℝ)/2^24 := by unfold real; rw [hs]; push_cast; norm_num; ring
  have lo : 1/2^24 ≤ |2*real x - 1| := by
    rw [rs, abs_div, abs_of_pos (show (0:ℝ) < 2^24 by positivity)]
    gcongr
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by omega)
  have x1 : real x < 1 := by have := (abs_le.mp small).2; linarith
  rw [size_artanh x0 x1]
  obtain ⟨T, hT⟩ : ∃ T, T = 2*real x - 1 := ⟨_, rfl⟩
  rw [← hT] at rt lo small ⊢
  unfold near
  generalize double x = t at *
  obtain ⟨fu, ru⟩ := Asin.twice_real ft (by rw [rt]; exact small.trans (by norm_num))
  rw [rt] at ru
  obtain ⟨o2, d2⟩ := square_ok ft (by rw [rt]; exact le_trans (by norm_num) lo) (by rw [rt]; exact small.trans (by norm_num))
  rw [rt] at d2
  obtain ⟨w, hw⟩ : ∃ w, w = T^2 := ⟨_, rfl⟩
  have w0 : 1/2^48 ≤ w := by
    rw [hw, ← sq_abs]
    calc (1:ℝ)/2^48 = (1/2^24)^2 := by norm_num
      _ ≤ _ := by gcongr
  have w1 : w ≤ 1/2^8 := by
    rw [hw, ← sq_abs]
    calc |T|^2 ≤ (1/16)^2 := by gcongr
      _ = _ := by norm_num
  have wp : 0 < w := lt_of_lt_of_le (by positivity) w0
  have R2 : Rel (asif_df_2prod t t) w 0 := ⟨o2, by rw [d2, ← hw]; simp⟩
  obtain ⟨b1, b2⟩ := R2.hi (by norm_num)
  have lo2 := R2.lo (by norm_num)
  rw [abs_of_pos wp] at b1 b2 lo2
  unfold AsIf.Logit.series
  dsimp only
  generalize asif_df_2prod t t = t2 at *
  have hp : 0 ≤ real t2.hi := by
    by_contra n
    have a : dv t2 = real t2.hi + real t2.lo := rfl
    rw [abs_of_neg (not_le.mp n)] at b1 b2
    have := (abs_le.mp lo2).2
    rw [d2, ← hw] at a
    norm_num at b1 a this; linarith
  rw [abs_of_nonneg hp] at b1 b2
  obtain ⟨fq, eq⟩ := tail_near (T := T) o2.hi hp (by rw [← hw, abs_le]; constructor <;> linarith) (by rw [← hw]; exact w1)
  generalize tail t2.hi = q at *
  have series := artanh_series small eq
  rw [← hw, show T^4 = w^2 by rw [hw]; ring] at eq
  rw [← hw] at series
  have eq := abs_le.mp eq
  have w2 : w^2 ≤ 1/2^8*w := by rw [pow_two]; gcongr
  have w20 := sq_nonneg w
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = real q := ⟨_, rfl⟩
  rw [← hQ] at eq series
  have q0 : 0.14 ≤ Q := by norm_num at eq ⊢; linarith [eq.1]
  have q1 : Q ≤ 0.15 := by norm_num at eq w1 w2 ⊢; linarith [eq.2]
  have Qp : 0 < Q := by linarith
  have v0 : 0 < w*Q := by positivity
  have v1 : w*Q ≤ 1/2^8*0.15 := by gcongr
  -- The polynomial.
  have a1 := R2.mulf (Q := Q) (ε := 0) (τ := 2.1) fq (by rw [hQ]; simp) (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos v0]
        calc (1:ℝ)/2^59 ≤ 1/2^48*0.14 := by norm_num
          _ ≤ _ := by gcongr)
    (by rw [abs_of_pos v0]; norm_num at v1 ⊢; linarith) (by norm_num)
  obtain ⟨c5, c3⟩ := fifth
  have a2 := c5.grow (τ := 5.2) a1 (by norm_num) (by norm_num) (by positivity)
    (by rw [abs_of_pos v0, abs_of_pos (by norm_num)]; norm_num at v1 ⊢; linarith) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = 1/5 + w*Q := ⟨_, rfl⟩
  rw [← hB] at a2
  have B0 : 0.2 ≤ B := by rw [hB]; norm_num; linarith
  have B1 : B ≤ 0.21 := by rw [hB]; norm_num at v1 ⊢; linarith
  have Bp : 0 < B := by linarith
  have v0 : 0 < B*w := by positivity
  have v1 : B*w ≤ 0.21*(1/2^8) := by gcongr
  have a3 := a2.mul (τ := 11.3) R2 (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos v0]
        calc (1:ℝ)/2^59 ≤ 0.2*(1/2^48) := by norm_num
          _ ≤ _ := by gcongr)
    (by rw [abs_of_pos v0]; norm_num at v1 ⊢; linarith) (by norm_num)
  have a4 := c3.grow (τ := 14.4) a3 (by norm_num) (by norm_num) (by positivity)
    (by rw [abs_of_pos v0, abs_of_pos (by norm_num)]; norm_num at v1 ⊢; linarith) (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C, C = 1/3 + B*w := ⟨_, rfl⟩
  rw [← hC] at a4
  have C0 : 0.33 ≤ C := by rw [hC]; norm_num; linarith
  have C1 : C ≤ 0.335 := by rw [hC]; norm_num at v1 ⊢; linarith
  have Cp : 0 < C := by linarith
  have v0 : 0 < C*w := by positivity
  have v1 : C*w ≤ 0.335*(1/2^8) := by gcongr
  have a5 := a4.mul (τ := 20.5) R2 (by norm_num) (by norm_num) (by norm_num)
    (by rw [abs_of_pos v0]
        calc (1:ℝ)/2^59 ≤ 0.33*(1/2^48) := by norm_num
          _ ≤ _ := by gcongr)
    (by rw [abs_of_pos v0]; norm_num at v1 ⊢; linarith) (by norm_num)
  obtain ⟨f1, r1⟩ := one_word
  have a6 := a5.addf (τ := 1.1) f1 (by norm_num) (by rw [r1, abs_of_pos v0, abs_of_pos (by linarith)]; norm_num; linarith)
    (by rw [r1, abs_of_pos v0, abs_one]; norm_num at v1 ⊢; linarith)
    (by rw [r1, abs_of_pos v0, abs_of_pos (by linarith)]; norm_num at v1 ⊢; linarith)
  rw [r1] at a6
  obtain ⟨D, hD⟩ : ∃ D, D = C*w + 1 := ⟨_, rfl⟩
  rw [← hD] at a6
  have D0 : 1 ≤ D := by rw [hD]; linarith
  have D1 : D ≤ 1.01 := by rw [hD]; norm_num at v1 ⊢; linarith
  have aT : |2*T| = 2*|T| := by rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have T0 := abs_nonneg T
  have DT : |D*(2*T)| = D*(2*|T|) := by rw [abs_mul, abs_of_pos (by linarith), aT]
  have DT1 : 1*(2*|T|) ≤ D*(2*|T|) := by gcongr
  have DT2 : D*(2*|T|) ≤ 1.01*(2*|T|) := by gcongr
  have a7 := a6.mulf (Q := 2*T) (ε := 0) (τ := 3.11) fu (by rw [ru]; simp) (by norm_num) (by norm_num) (by norm_num)
    (by rw [DT]; norm_num [-abs_nonneg] at lo ⊢; linarith) (by rw [DT]; norm_num [-abs_nonneg] at small ⊢; linarith) (by norm_num)
  -- The series.
  have e : |D*(2*T) - 2*artanh T| ≤ 0.7/2^48*|T| := by
    have : D*(2*T) - 2*artanh T = 2*(T*(1 + w*(1/3 + w*(1/5 + w*Q))) - artanh T) := by rw [hD, hC, hB]; ring
    rw [this, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    norm_num [-abs_nonneg] at series ⊢; linarith
  have big : 1.99*|T| ≤ |2*artanh T| := by
    have a := abs_sub_abs_le_abs_sub (D*(2*T)) (2*artanh T)
    rw [DT] at a
    norm_num [-abs_nonneg] at a e DT1 ⊢; linarith
  exact AsIfReal.Exprel.Rel.near a7 e (by norm_num) (by norm_num [-abs_nonneg] at big ⊢; linarith)

/-- Elsewhere the logarithm of the quotient is precise in absolute terms. -/
theorem far_value {x : W} (fx : finite x) (lo : 1/4 ≤ real x) (hi : real x ≤ 15/32) :
    finite (far x).hi ∧ finite (far x).lo ∧ |dv (far x) - size (real x)| ≤ 35.7/2^48 := by
  obtain ⟨f1, r1⟩ := one_word
  have x0 : 0 < real x := by linarith
  have fn : finite (fneg x) := finite_neg fx
  obtain ⟨od, ed⟩ := two_real f1 fn (by rw [r1, real_neg, abs_neg, abs_one, abs_of_pos x0]; norm_num; linarith)
  rw [r1, real_neg, ← sub_eq_add_neg] at ed
  have R := rel_word fx
  have dx : dv (⟨x, 0#32⟩ : DF) = real x := by
    have := R.err
    rw [zero_div, zero_mul] at this
    linarith [abs_nonpos_iff.mp this]
  unfold far AsIf.Logit.ratio
  generalize asif_df_2sum 0x3f800000#32 (fneg x) = d at *
  have p := ok_parts od
  have sm := od.small
  rw [ed, abs_of_pos (show 0 < 1 - real x by linarith)] at p
  have hp : 0 < real d.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at sm p
    have a := (abs_le.mp sm).2
    have b : dv d = real d.hi + real d.lo := rfl
    rw [ed] at b
    norm_num at a p b; linarith [p.1]
  rw [abs_of_pos hp] at p
  obtain ⟨oz, -, ez⟩ := div_norm R.ok od (by norm_num at p ⊢; linarith [p.1]) (by norm_num at p ⊢; linarith [p.2])
    (by dsimp only; rw [abs_of_pos x0]; norm_num; linarith) (by dsimp only; rw [abs_of_pos x0]; norm_num; linarith)
  dsimp only at ez
  rw [dx, ed, abs_of_pos x0] at ez
  generalize asif_df_div ⟨x, 0#32⟩ d = z at *
  have D0 : 0 < 1 - real x := by linarith
  have Z0 : 0 < real x/(1 - real x) := div_pos x0 D0
  have Rz : Rel z (real x/(1 - real x)) 7.05 := by
    refine ⟨oz, ?_⟩
    rw [abs_of_pos Z0, show dv z - real x/(1 - real x) = ((1 - real x)*dv z - real x)/(1 - real x) by field_simp, abs_div, abs_of_pos D0,
      ← mul_div_assoc]
    gcongr
    refine ez.trans ?_
    gcongr; norm_num
  obtain ⟨g1, g2, -, near⟩ := ln_rel Rz (by norm_num) (by norm_num) (k := 2) (by norm_num)
    (by rw [le_div_iff₀ D0]; norm_num; linarith) (by rw [div_le_iff₀ D0]; norm_num; linarith)
  exact ⟨g1, g2, near.trans (by push_cast; norm_num)⟩

theorem half_test {x : W} {s : ℤ} (fx : finite x) (hs : val x = s*2^124) (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    flt (fabsf (double x)) 0x3d800000#32 = decide (15728641 ≤ s) := by
  obtain ⟨ft, rt⟩ := double_real fx hs s1 s2
  have T : (0:ℝ) < 2^149 := by positivity
  have fm : finite (double x &&& 0x7fffffff#32) := by
    unfold finite at *
    rw [AsIf.MathCore.mag_eq]
    change (double x).toNat % 2^31 % 2^31 < F.inf
    rw [Nat.mod_mod]; exact ft
  have c : real 0x3d800000#32 = 1/2^4 := (real_const (q := 1/2^4) (by decide +kernel)).trans (by push_cast; norm_num)
  have rs : 2*real x - 1 = ((s - 2^24 : ℤ) : ℝ)/2^24 := by unfold real; rw [hs]; push_cast; norm_num; ring
  have a : flt (fabsf (double x)) 0x3d800000#32 = true ↔ |real (double x)| < 1/2^4 := by
    rw [← Hypot1.real_mag, ← c]
    refine (AsIf.Exp.flt_iff fm (by unfold finite; decide)).trans ?_
    unfold real
    rw [div_lt_div_iff_of_pos_right T, Int.cast_lt]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, a, rt, rs, abs_div, abs_of_pos (show (0:ℝ) < 2^24 by positivity), div_lt_iff₀ (by positivity),
    show (1:ℝ)/2^4*2^24 = ((2^20 : ℤ) : ℝ) by push_cast; norm_num, ← Int.cast_abs, Int.cast_lt, abs_of_nonpos (by omega)]
  omega

/-- The value from below: `2*(1-2x)`. -/
theorem size_low {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/2) : 2*(1 - 2*x) ≤ -size x := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := 1 - 2*x) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have a := le_hasSum h 0 (fun k _ => by have : 0 ≤ 1 - 2*x := by linarith
                                         positivity)
  have e : -size x = log (1 + (1 - 2*x)) - log (1 - (1 - 2*x)) := by
    rw [size_split x0 (by linarith), show 1 + (1 - 2*x) = 2*(1 - x) by ring, show 1 - (1 - 2*x) = 2*x by ring,
      log_mul two_ne_zero (by linarith), log_mul two_ne_zero x0.ne']
    ring
  rw [e]
  refine le_trans (le_of_eq ?_) a
  norm_num

/-- What a fitting span says about the errors, for the input `x = s/2^25`. -/
theorem span_value {d : Direct} (fit : d.fits = true) {x : W} (fx : finite x) (x0 : 0 < real x) {s : ℤ} (hs : val x = s*2^124)
    (s1 : 2^23 ≤ s) (s2 : s < 2^24) (lo : d.r.lo ≤ s) (hi : s < d.r.hi) (h1 : 0x3e800000 ≤ x.toNat) :
    d.r.sound = true ∧ finite (pair x).hi ∧ finite (pair x).lo ∧ 0 < -size (real x) ∧
      |dv (pair x) - size (real x)| ≤ (d.r.rel:ℝ)/2^80*(-size (real x)) := by
  have rs : real x = (s:ℝ)/2^25 := by unfold real; rw [hs]; push_cast; norm_num; ring
  have s2' : (s:ℝ) ≤ 2^24 - 1 := by exact_mod_cast (by omega : s ≤ 2^24 - 1)
  have s1' : (2:ℝ)^23 ≤ s := by exact_mod_cast s1
  have half : real x < 1/2 := by rw [rs, div_lt_iff₀ (by positivity)]; norm_num at s2' ⊢; linarith
  have low := size_low x0 half.le
  have shape : pair x = cond (decide (15728641 ≤ s)) (near x) (far x) := by
    unfold pair
    rw [show BitVec.ult x 0x3e800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr h1, cond_f,
      half_test fx hs s1 s2]
  unfold Direct.fits at fit
  simp only [Bool.and_eq_true, Nat.beq_eq] at fit
  obtain ⟨⟨⟨sound, -⟩, -⟩, fit⟩ := fit
  refine ⟨sound, ?_⟩
  rw [shape]
  cases c : decide (15728641 ≤ d.r.lo)
  · rw [c, cond_f] at fit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fit
    obtain ⟨top, num⟩ := fit
    rw [show decide (15728641 ≤ s) = false by rw [decide_eq_false_iff_not]; omega, cond_f]
    have u : (s:ℝ) ≤ 15728640 := by exact_mod_cast (by omega : s ≤ 15728640)
    obtain ⟨f1, f2, near⟩ := far_value fx (by rw [rs, le_div_iff₀ (by positivity)]; norm_num at s1' ⊢; linarith)
      (by rw [rs, div_le_iff₀ (by positivity)]; norm_num; linarith)
    refine ⟨f1, f2, lt_of_lt_of_le (by linarith) low, near.trans ?_⟩
    have num : 357*2^57 ≤ 20*(d.r.rel : ℤ)*(2^25 - 2*s) := num.trans (by
      refine mul_le_mul_of_nonneg_left (by omega) (by positivity))
    have num : (357*2^57 : ℝ) ≤ 20*(d.r.rel : ℝ)*(2^25 - 2*s) := by exact_mod_cast num
    calc (35.7:ℝ)/2^48 ≤ (d.r.rel:ℝ)/2^80*(2*(1 - 2*real x)) := by
          rw [rs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num at num ⊢; linarith
      _ ≤ _ := by gcongr
  · rw [c, cond_t] at fit
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at fit
    obtain ⟨num, -⟩ := fit
    have c := of_decide_eq_true c
    rw [show decide (15728641 ≤ s) = true by rw [decide_eq_true_eq]; omega, cond_t]
    have u : (15728641:ℝ) ≤ s := by exact_mod_cast (by omega : 15728641 ≤ s)
    have R := near_value fx x0 hs s1 s2 (by
      rw [abs_of_neg (by linarith), rs]; norm_num; linarith)
    have pos : 0 < -size (real x) := lt_of_lt_of_le (by linarith) low
    refine ⟨R.ok.hi, R.ok.lo, pos, R.err.trans ?_⟩
    rw [abs_of_neg (by linarith)]
    have num : (4*2^32 : ℝ) ≤ d.r.rel := by exact_mod_cast num
    refine mul_le_mul_of_nonneg_right ?_ pos.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith

/-- One input, computed on its own. -/
theorem point_rounds {c g : ℕ} {s : ℤ} {x : W} (x0 : 0 < real x) (x1 : real x < 1/2) (hX : real x*2^g = s) (w : AsIf.Exp.wordOf g s = x)
    (ordinary : x ∉ hardWords) (ok : pointOk (oddsOne c) hardWords magF g s = true) : Rounds (size (real x)) (outcome x) := by
  rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
  have ok := ok.resolve_left (fun c => ordinary (List.contains_iff_mem.mp c))
  unfold magF at ok
  rw [outcomeF_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  refine .inr ⟨size_neg x0 x1, ok.1, ?_⟩
  have := point_nearest (odds_makes 1 14 c) (y := outcome x &&& 0x7fffffff#32) (by rw [AsIf.MathCore.mag_eq]; exact ok.2) hX ⟨x0, by linarith⟩
  exact this

/-- Within `2^-12` of 1/2 the result is `2*(2x-1)`. -/
theorem tiny_rounds {x : W} {s : ℤ} (fx : finite x) (x0 : 0 < real x) (hs : val x = s*2^124) (s1 : 16775168 ≤ s) (s2 : s < 2^24)
    (h1 : 0x3e800000 ≤ x.toNat) : Rounds (size (real x)) (outcome x) := by
  have s1' : 2^23 ≤ s := by omega
  have rs : 2*real x - 1 = ((s - 2^24 : ℤ) : ℝ)/2^24 := by unfold real; rw [hs]; push_cast; norm_num; ring
  have a1 : (16775168:ℝ) ≤ s := by exact_mod_cast s1
  have a2 : (s:ℝ) ≤ 2^24 - 1 := by exact_mod_cast (by omega : s ≤ 2^24 - 1)
  obtain ⟨T, hT⟩ : ∃ T, T = 2*real x - 1 := ⟨_, rfl⟩
  have T1 : |T| ≤ 1/2^13 := by
    rw [hT, rs, abs_div, abs_of_pos (show (0:ℝ) < 2^24 by positivity), div_le_iff₀ (by positivity), abs_le]
    push_cast; constructor <;> norm_num at a2 ⊢ <;> linarith
  have T0 : T < 0 := by rw [hT, rs]; push_cast; refine div_neg_of_neg_of_pos (by norm_num at a2 ⊢; linarith) (by positivity)
  have R := near_value fx x0 hs s1' s2 (by rw [← hT]; exact T1.trans (by norm_num))
  have shape : outcome x = fadd (near x).hi (near x).lo := by
    unfold outcome pair
    rw [show BitVec.ult x 0x3e800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr h1, cond_f,
      half_test fx hs s1' s2, decide_eq_true (by omega), cond_t]
  rw [shape]
  obtain ⟨ft, rt⟩ := double_real fx hs s1' s2
  obtain ⟨fu, ru⟩ := Asin.twice_real ft (by rw [rt, ← hT]; exact T1.trans (by norm_num))
  rw [rt, ← hT] at ru
  have Ta : 0 < |T| := abs_pos.mpr T0.ne
  -- The exact value.
  have val : |size (real x) - 2*T| ≤ 1/2^26*|T| := by
    rw [size_artanh x0 (by rw [show real x = (T + 1)/2 by rw [hT]; ring]; linarith), ← hT]
    have a := artanh_series (T := T) (q := 1/7 + T^2/9 + T^4/11) (T1.trans (by norm_num)) (by rw [_root_.sub_self, abs_zero]; positivity)
    have t2 : T^2 ≤ 1/2^26 := by
      rw [← sq_abs]
      calc |T|^2 ≤ (1/2^13)^2 := by gcongr
        _ = _ := by norm_num
    have t0 := sq_nonneg T
    have t4 : T^4 ≤ 1 := by
      rw [show T^4 = (T^2)^2 by ring]
      calc (T^2)^2 ≤ (1/2^26)^2 := by gcongr
        _ ≤ _ := by norm_num
    have t40 : 0 ≤ T^4 := by positivity
    obtain ⟨G, hG⟩ : ∃ G, G = T^2*(1/3 + T^2*(1/5 + T^2*(1/7 + T^2/9 + T^4/11))) := ⟨_, rfl⟩
    have G0 : 0 ≤ G := by rw [hG]; positivity
    have G1 : G ≤ 1/2^26*0.4 := by
      rw [hG]
      have b1 : T^2*(1/7 + T^2/9 + T^4/11) ≤ 1/2^26*1 := mul_le_mul t2 (by norm_num at t2 ⊢; linarith) (by positivity) (by positivity)
      have b2 : T^2*(1/5 + T^2*(1/7 + T^2/9 + T^4/11)) ≤ 1/2^26*1 := mul_le_mul t2 (by norm_num at b1 ⊢; linarith) (by positivity) (by positivity)
      exact mul_le_mul t2 (by norm_num at b2 ⊢; linarith) (by positivity) (by positivity)
    rw [← hG] at a
    have b := abs_add_le (-(T*(1 + G) - artanh T)) (T*G)
    rw [abs_neg, show -(T*(1 + G) - artanh T) + T*G = artanh T - T by ring, abs_mul, abs_of_nonneg G0] at b
    have c : |T| *G ≤ |T| *(1/2^26*0.4) := by gcongr
    rw [show 2*artanh T - 2*T = 2*(artanh T - T) by ring, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    norm_num [-abs_nonneg] at a b c ⊢; linarith
  have big : |2*T| = 2*|T| := by rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have code : 0 < (fmul 0x40000000#32 (double x)).toNat % 2^31 := by
    by_contra n
    have z := (val_code (fmul 0x40000000#32 (double x))).1
    rw [show (fmul 0x40000000#32 (double x)).toNat % 2^31 = 0 by omega, show value F.n 0 = 0 by decide +kernel] at z
    unfold real at ru
    rw [Int.natAbs_eq_zero.mp z] at ru
    simp at ru; linarith
  have fin : (fmul 0x40000000#32 (double x)).toNat % 2^31 < 0x7f800000 := fu
  have A := rounds_self (y := size (real x)) code fin (by rw [ru, big]; norm_num [-abs_nonneg] at val ⊢; linarith)
  have err : |dv (near x) - 2*T| ≤ 1.1/2^26*|T| := by
    have a := abs_sub_le (dv (near x)) (size (real x)) (2*T)
    have b := R.err
    have c := abs_add_le (size (real x) - 2*T) (2*T)
    rw [sub_add_cancel, big] at c
    norm_num [-abs_nonneg] at a b c val ⊢; linarith
  have B := rounds_self (y := dv (near x)) code fin (by rw [ru, big]; norm_num [-abs_nonneg] at err ⊢; linarith)
  have neg : dv (near x) < 0 := by
    have := (abs_le.mp err).2
    rw [abs_of_neg T0] at this; norm_num at this; linarith
  obtain ⟨sg, N⟩ := negative_sum R.ok.hi R.ok.lo neg
  have neg' : size (real x) < 0 := size_neg x0 (by rw [show real x = (T + 1)/2 by rw [hT]; ring]; linarith)
  have B := B.resolve_left (fun n => absurd n.1 (not_lt.mpr neg.le))
  have A := A.resolve_left (fun n => absurd n.1 (not_lt.mpr neg'.le))
  exact .inr ⟨neg', sg, by rw [N.unique B.2.2]; exact A.2.2⟩

/-- **`1/4 ≤ x < 1/2`**, outside the table. -/
theorem direct_rounds {x : W} (fx : finite x) (x0 : 0 < real x) (h1 : 0x3e800000 ≤ x.toNat) (h2 : x.toNat < 0x3f000000)
    (ordinary : x ∉ hardWords) : Rounds (size (real x)) (outcome x) := by
  have m : x.toNat % 2^31 = x.toNat := by omega
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  rw [m] at hg hs
  have g25 : g = 25 := by omega
  subst g25
  have sp : s = ((2^23 + x.toNat % 2^23 : ℕ) : ℤ) := by omega
  have hs' : val x = s*2^124 := e
  have s2' : s < 2^24 := by omega
  have half : real x < 1/2 := by
    have : (s:ℝ) ≤ 2^24 - 1 := by exact_mod_cast (by omega : s ≤ 2^24 - 1)
    have r : real x = (s:ℝ)/2^25 := by rw [← hX]; field_simp
    rw [r, div_lt_iff₀ (by positivity)]; norm_num at this ⊢; linarith
  by_cases l : x.toNat < 0x3efff800
  · obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (s := s) direct_cover h1 l (by omega : 25 = 150 - x.toNat/2^23) (by rw [cond_f]; exact sp)
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨l, swept⟩, points⟩ := all_directs d md
    obtain ⟨sound, f1, f2, V0, near⟩ := span_value (List.all_eq_true.mp directs_fit d md) fx x0 hs' (by omega) s2' rlo rhi h1
    have hX' : real x*2^d.r.g = s := by rw [rg]; exact hX
    by_cases sk : (s - d.r.lo).toNat ∈ d.r.skip
    · exact point_rounds x0 half hX' (by rw [rg]; exact w) ordinary (of_pointRange points sk rlo rhi)
    obtain ⟨-, far⟩ := span_far (odds_makes d.r.n l d.c) sound swept rlo rhi sk hX' ⟨x0, by linarith⟩
    have rel : (d.r.rel:ℝ)/2^80 ≤ 1/2 := by
      simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
      have : (d.r.rel:ℝ) ≤ 2^53 := by exact_mod_cast sound.1.1.2
      rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)
    have small : (d.r.rel:ℝ)/2^80*(-size (real x)) ≤ 1/2*(-size (real x)) := by gcongr
    have near' := abs_le.mp near
    obtain ⟨sgn, N⟩ := negative_sum f1 f2 (by linarith [near'.2])
    refine .inr ⟨size_neg x0 half, sgn, nearest_of_far N ?_ far⟩
    rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg]
  · exact tiny_rounds fx x0 hs' (by omega) s2' h1

/-! ### The table, and the other half -/

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) (x0 : 0 < real x) : Rounds (size (real x)) (as_if_logitf_cr x) := by
  have ok := List.all_eq_true.mp entries_ok x h
  have hy : (as_if_logitf_cr x &&& 0x7fffffff#32).toNat = (as_if_logitf_cr x).toNat % 2^31 := AsIf.MathCore.mag_eq _
  rw [← hy] at ok
  generalize as_if_logitf_cr x = y at *
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨⟨x1, x2⟩, -⟩, -⟩, sgn⟩, ok⟩ := ok
  have x4 := (quarter x2).le
  refine .inr ⟨size_neg x0 (by linarith), sgn.le, ?_⟩
  unfold Job.backIs at ok
  rw [Bool.and_eq_true] at ok
  have a1 := (edge_real inv_makes ok.1).2 rfl
  have a2 := (edge_real inv_makes ok.2).1 rfl
  have vx : (((val x).toNat : ℕ) : ℝ)/2^149 = real x := by
    have : 0 ≤ val x := (val_code x).2.1 (by omega)
    unfold real
    congr 1
    have e : (((val x).toNat : ℕ) : ℤ) = val x := Int.toNat_of_nonneg this
    exact_mod_cast congrArg (Int.cast (R := ℝ)) e
  rw [vx] at a1 a2
  have code : 0 < (y &&& 0x7fffffff#32).toNat ∧ (y &&& 0x7fffffff#32).toNat ≤ 0x7f800000 := by
    have b := ok.1
    unfold Job.edgeAt at b
    simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at b
    have := b.1.1
    have := b.1.2
    omega
  have S := sigmoid_pos (-cut (y &&& 0x7fffffff#32).toNat)
  have S' := sigmoid_pos (-cut ((y &&& 0x7fffffff#32).toNat - 1))
  refine between inverse x0 x4 code.1 code.2 rfl ?_ ?_
  · push_cast at a2; norm_num at a2 ⊢; linarith
  · push_cast at a1; norm_num at a1 ⊢; linarith

theorem flip_mag {y : W} (h : 2^31 ≤ y.toNat) : y ^^^ 0x80000000#32 = y &&& 0x7fffffff#32 := by
  have top : y.getLsbD 31 = true := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have := y.isLt
    omega
  have bits : ∀ i < 31, (0x80000000#32).getLsbD i = false ∧ (0x7fffffff#32).getLsbD i = true := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  by_cases c : i = 31
  · subst c; rw [top]; decide
  · obtain ⟨a, b⟩ := bits i (by omega)
    rw [a, b, Bool.xor_false, Bool.and_true]

/-- The sign bit negates a negative result. -/
theorem flip_rounds {v : ℝ} {y : W} (neg : v < 0) (h : Rounds v y) : Rounds (-v) (y ^^^ 0x80000000#32) := by
  obtain ⟨-, s, N⟩ := h.resolve_left (fun n => absurd n.1 (not_lt.mpr neg.le))
  exact .inl ⟨by linarith, by rw [flip_mag s]; exact N⟩

/-- The two results below 1/2, with both signs. -/
theorem lower_half {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3f000000) :
    Rounds (size (real x)) (core x 0#32 (outcome x)) ∧ Rounds (-size (real x)) (core x 0x80000000#32 (outcome x)) := by
  have half : real x < 1/2 := by
    have T : (0:ℝ) < 2^149 := by positivity
    rw [real_value (by omega), div_lt_iff₀ T]
    have a : value F.n x.toNat < value F.n 0x3f000000 := by
      refine Nat.lt_of_le_of_ne (value_le.mpr (by omega)) fun z => ?_
      have := value_le |>.mp (le_of_eq z.symm)
      omega
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel] at a
    have : (value F.n x.toNat : ℝ) < ((2^148 : ℕ) : ℝ) := by exact_mod_cast a
    exact this.trans_le (le_of_eq (by norm_num))
  have neg := size_neg x0 half
  by_cases hard : x ∈ hardWords
  · have R := hard_rounds hard x0
    have ok := List.all_eq_true.mp entries_ok x hard
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨-, e1⟩, e2⟩, -⟩, -⟩ := ok
    rw [of_found e1, of_found e2]
    exact ⟨R, flip_rounds neg R⟩
  · have R : Rounds (size (real x)) (outcome x) := by
      by_cases q : x.toNat < 0x3e800000
      · exact small_rounds fx x0 q hard
      · exact direct_rounds fx x0 (by omega) h hard
    rw [AsIf.Logit.of_ordinary hard, AsIf.Logit.of_ordinary hard, BitVec.xor_zero]
    exact ⟨R, flip_rounds neg R⟩

end AsIfReal.Logit

namespace AsIfReal
open AsIf AsIf.Logit AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1

set_option maxRecDepth 10000

/-- **`as_if_logitf_cr` is correctly rounded.** For every binary32 input between 0 and 1 except 1/2, subnormals included, the result is
the binary32 number nearest to `log(x/(1-x))`, ties to even, with the sign of the exact value. -/
theorem logitf_correct {x : BitVec 32} (fx : finite x) (x0 : 0 < real x) (x1 : real x < 1) (ne : real x ≠ 1/2) :
    Rounds (log (real x/(1 - real x))) (as_if_logitf_cr x) := by
  change Rounds (AsIfReal.Logit.size (real x)) _
  have s := (AsIfReal.Softsign.real_sign x).1 x0
  have T : (0:ℝ) < 2^149 := by positivity
  have rx := AsIfReal.Invsoftplus.real_value s
  have p0 : 0 < x.toNat := by
    by_contra n
    rw [show x.toNat = 0 by omega, show value F.n 0 = 0 by decide +kernel] at rx
    simp at rx; linarith
  have p1 : x.toNat < 0x3f800000 := by
    by_contra n
    have a : value F.n 0x3f800000 ≤ value F.n x.toNat := value_le.mpr (by omega)
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at a
    have a : ((2^149 : ℕ) : ℝ) ≤ value F.n x.toNat := by exact_mod_cast a
    rw [rx, div_lt_one T] at x1
    push_cast at a; linarith
  have half : x.toNat ≠ 0x3f000000 := by
    intro h
    rw [h, show value F.n 0x3f000000 = 2^148 by decide +kernel] at rx
    exact ne (rx.trans (by push_cast; norm_num))
  rw [unfolded]
  by_cases l : x.toNat < 0x3f000000
  · rw [of_low p0 l]
    exact (AsIfReal.Logit.lower_half fx x0 l).1
  · rw [of_high (by omega) p1]
    obtain ⟨f, r, pos, lt⟩ := AsIfReal.Logit.less_exact (x := x) (by omega) p1
    have R := (AsIfReal.Logit.lower_half f pos lt).2
    rwa [r, AsIfReal.Logit.size_flip, neg_neg] at R

/-- The other inputs: zeros of both signs give `-inf`, 1/2 gives `+0`, 1 gives `+inf`, all other numbers and the infinities give the NaN
`0x7fc00000`, and a NaN gives a NaN. -/
theorem logitf_special : as_if_logitf_cr 0#32 = 0xff800000#32 ∧ as_if_logitf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_logitf_cr 0x3f000000#32 = 0#32 ∧ as_if_logitf_cr 0x3f800000#32 = 0x7f800000#32 ∧
    (∀ x : BitVec 32, 0x3f800000 < x.toNat → x.toNat ≤ 0x7f800000 → as_if_logitf_cr x = 0x7fc00000#32) ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_logitf_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_logitf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h => ?_⟩
  · rw [unfolded]
    exact of_outside (by omega) (by omega) (.inr h1) _ _
  · rw [unfolded]
    exact of_outside (by omega) (by omega) (.inl h1.le) _ _
  · rw [unfolded, of_nan h]
    exact Hypot1.nan_add h

end AsIfReal
