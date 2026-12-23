import AsIfReal.ErfcInvGuess
import AsIfReal.Logf
import AsIfReal.Hypot1

/-! The first values of the inverse error functions with all rounding errors. -/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv
open Softsign (mul_real add_real fma_real div_real real_neg)
open Erf (mills mills_pos mills_le)
open AsIf.Sweep (forceNat forceNat_eq)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

theorem fneg_finite (a : W) : finite (fneg a) ↔ finite a := by
  refine ⟨fun h => ?_, fun h => finite_neg h⟩
  have h := finite_neg h
  unfold fneg EFT.Lane.neg at h
  rwa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at h

theorem le_real {a b : W} (ha : finite a) (hb : finite b) : fle a b = decide (real a ≤ real b) := by
  have e : real a ≤ real b ↔ val a ≤ val b := by
    unfold real; rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl
  rw [Bool.eq_iff_iff, decide_eq_true_eq, e]; exact fle_iff ha hb

theorem lt_real {a b : W} (ha : finite a) (hb : finite b) : flt a b = decide (real a < real b) := by
  have e : real a < real b ↔ val a < val b := by
    unfold real; rw [div_lt_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl
  rw [Bool.eq_iff_iff, decide_eq_true_eq, e]; exact Exp.flt_iff ha hb

theorem sub_real {a b : W} (ha : finite a) (hb : finite b) (h : |real a - real b| ≤ 2^127) :
    finite (fsub a b) ∧ |real (fsub a b) - (real a - real b)| ≤ 1/2^24 * |real (fsub a b)| := by
  have fb : finite (fneg b) := (fneg_finite b).mpr hb
  have := add_real ha fb (by rwa [real_neg, ← sub_eq_add_neg])
  rwa [real_neg, ← sub_eq_add_neg] at this

/-! ### A chain of fused operations -/

/-- `f q`, with the numerator and the denominator evaluated once. -/
noncomputable def forceRat (q : ℚ) (f : ℚ → Bool) : Bool := forceInt q.num fun n => forceNat q.den fun d => f (mkRat n d)
theorem forceRat_eq (q : ℚ) (f : ℚ → Bool) : forceRat q f = f q := by rw [forceRat, forceInt_eq, forceNat_eq, Rat.mkRat_self]

/-- The error `e` of `p` and the bound `X` of its value stay below `e1` and `X1`, for `|u| ≤ U` with an error of `δ`. -/
noncomputable def errOk (U δ X1 e1 : ℚ) : List ℤ → ℚ → ℚ → Bool
  | [], X, e => decide (X ≤ X1) && decide (e ≤ e1)
  | c::l, X, e => forceRat (X*U + (c.natAbs:ℚ)/2^149) fun X' => forceRat (e*(U+δ) + X*δ) fun d =>
    decide (X'+d ≤ 2^100) && forceRat (d + 8388609/2^47*(X'+d) + 1/2^149) fun e' => errOk U δ X1 e1 l X' e'

theorem fold_near {u : W} {r : ℝ} {U δ X1 e1 : ℚ} (fu : finite u) (hU : |r| ≤ U) (hδ : |real u - r| ≤ δ) (l : List W) (fl : ∀ c ∈ l, finite c)
    {p : W} (fp : finite p) {x : ℝ} {X e : ℚ} (hx : |x| ≤ X) (he : |real p - x| ≤ e) (ok : errOk U δ X1 e1 (l.map val) X e = true) :
    finite (fold u l p) ∧ |real (fold u l p) - foldR r (l.map val) x| ≤ e1 ∧ |foldR r (l.map val) x| ≤ X1 := by
  induction l generalizing p x X e with
  | nil =>
    simp only [errOk, List.map_nil, Bool.and_eq_true, decide_eq_true_eq] at ok
    have a : (X:ℝ) ≤ X1 := by exact_mod_cast ok.1
    have b : (e:ℝ) ≤ e1 := by exact_mod_cast ok.2
    exact ⟨fp, he.trans b, hx.trans a⟩
  | cons c l ih =>
    simp only [errOk, forceRat_eq, List.map_cons, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_natAbs, Int.cast_abs] at ok
    obtain ⟨big, ok⟩ := ok
    have fc : finite c := fl c List.mem_cons_self
    have cr : (val c : ℝ)/2^149 = real c := rfl
    have X0 : (0:ℝ) ≤ X := (abs_nonneg _).trans hx
    have U0 : (0:ℝ) ≤ U := (abs_nonneg _).trans hU
    have e0 : (0:ℝ) ≤ e := (abs_nonneg _).trans he
    have δ0 : (0:ℝ) ≤ δ := (abs_nonneg _).trans hδ
    have ca : |(val c : ℝ)|/2^149 = |real c| := by rw [← cr, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
    have m : |x*r + real c| ≤ X*U + |real c| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; gcongr
    have ur : |real u| ≤ U+δ := by
      have := abs_add_le r (real u - r)
      rw [add_sub_cancel] at this; linarith
    have n : |real p*real u + real c - (x*r + real c)| ≤ e*(U+δ) + X*δ := by
      rw [show real p*real u + real c - (x*r + real c) = (real p - x)*real u + x*(real u - r) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    have s : |real p*real u + real c| ≤ X*U + |real c| + (e*(U+δ) + X*δ) := by
      have := abs_add_le (real p*real u + real c - (x*r + real c)) (x*r + real c)
      rw [sub_add_cancel] at this; linarith
    have big : (X:ℝ)*U + |real c| + (e*(U+δ) + X*δ) ≤ 2^100 := by rw [← ca]; exact_mod_cast big
    obtain ⟨f, t⟩ := fma_real fp fu fc (s.trans (big.trans (by norm_num)))
    refine ih (fun c hc => fl c (List.mem_cons_of_mem _ hc)) f (x := x*r + val c/2^149) ?_ ?_ ok
    · rw [cr]; push_cast; rw [ca]; exact m
    · rw [cr]; push_cast; rw [ca]
      have := abs_add_le (real (fmaf p u c) - (real p*real u + real c)) (real p*real u + real c - (x*r + real c))
      rw [sub_add_sub_cancel] at this
      have g : (8388609:ℝ)/2^47* |real p*real u + real c| ≤ 8388609/2^47*(X*U + |real c| + (e*(U+δ) + X*δ)) := by gcongr
      linarith

theorem fold_append (u : W) (l : List W) (c p : W) : fold u (l ++ [c]) p = fmaf (fold u l p) u c := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => exact ih _
theorem foldR_append (u : ℝ) (l : List ℤ) (c : ℤ) (p : ℝ) : foldR u (l ++ [c]) p = foldR u l p*u + c/2^149 := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => exact ih _

/-! ### The root -/

theorem int_words : ∀ n : ℕ, n < 150 → finite (ofInt (BitVec.ofInt 32 (-(n:ℤ)))) ∧ val (ofInt (BitVec.ofInt 32 (-(n:ℤ)))) = -(n:ℤ)*2^149 := by
  unfold finite; decide +kernel

/-- Neighbours below 1 have a distance of at most `2^-24`. -/
theorem value_gap {i : ℕ} (h : i < 0x3f800000) : value F.n (i+1) ≤ value F.n i + 2^125 := by
  rcases Nat.lt_or_ge i (2^23) with c | c
  · have a : value F.n i = i := value_low (by omega)
    have b : value F.n (i+1) ≤ i+2 := by
      rcases Nat.lt_or_ge (i+1) (2^23) with d | d
      · rw [value_low (by omega)]; omega
      · have e : i+1 = 2^23 := by omega
        have : value F.n (2^23) = 2^23 := by decide +kernel
        rw [e, this]; omega
    rw [a]
    exact b.trans (Nat.add_le_add_left (by norm_num) _)
  · have p : 2^(i/2^23-1) ≤ 2^125 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [value_fields c, value_fields (by omega)]
    by_cases d : (i+1)%2^23 = 0
    · have e : 2^23+i%2^23 = 2^24-1 := by omega
      rw [d, e, show (i+1)/2^23-1 = (i/2^23-1)+1 by omega, pow_succ 2 (i/2^23-1)]
      clear * - p
      generalize 2^(i/2^23-1) = q at *
      generalize 2^125 = T at *
      omega
    · rw [show (i+1)/2^23 = i/2^23 by omega, show (i+1)%2^23 = i%2^23+1 by omega, ← add_assoc, add_mul _ 1, one_mul]
      exact Nat.add_le_add_left p _

/-- The logarithm of the library for a significand. -/
theorem log_near {m : W} (fm : finite m) (m1 : 1 ≤ real m) (m2 : real m < 2) :
    finite (as_if_logf_cr m) ∧ |real (as_if_logf_cr m) - log (real m)| ≤ 1/2^25 := by
  rcases eq_or_ne (real m) 1 with one | one
  · rw [logf_one fm one, one, log_one]
    refine ⟨by decide, ?_⟩
    rw [show real 0#32 = 0 by unfold real; rw [show val 0#32 = 0 by decide]; simp]; norm_num
  have m1 : 1 < real m := lt_of_le_of_ne m1 (Ne.symm one)
  have R := logf_correct fm (by linarith) one
  have l0 := log_pos m1
  have l1 : log (real m) ≤ 0.6931471808 := (log_le_log (by linarith) m2.le).trans log_two_lt_d9.le
  have N : Nearest (log (real m)) (as_if_logf_cr m) := by
    rcases R with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · linarith
  generalize as_if_logf_cr m = w at *
  generalize log (real m) = v at *
  have T : (0:ℝ) < 2^149 := by positivity
  have val1 : value F.n 0x3f7fffff = 2^149-2^125 := by decide +kernel
  have val2 : value F.n 0x3f800000 = 2^149 := by decide +kernel
  have small : w.toNat < 0x3f800000 := by
    by_contra c
    have := (N.2 0x3f7fffff (by norm_num)).mp (by omega)
    have : cut 0x3f7fffff ≤ v := by rcases this with h | h; exacts [h.le, h.1.le]
    unfold cut mid at this
    rw [val1, val2] at this
    norm_num at this; linarith
  have rw' : real w = (value F.n w.toNat : ℝ)/2^149 := by
    rw [← real_word (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨by unfold finite; rw [F_sign, F_inf]; omega, ?_⟩
  have up := mt (N.2 w.toNat (by omega)).mpr (Nat.lt_irrefl _)
  have up : v ≤ cut w.toNat := by by_contra n; exact up (.inl (not_le.mp n))
  have g : ((value F.n (w.toNat+1) : ℕ) : ℝ) ≤ value F.n w.toNat + 2^125 := by exact_mod_cast value_gap small
  unfold cut mid at up
  push_cast at up
  rw [le_div_iff₀ (by positivity)] at up
  have q : real w*2^149 = value F.n w.toNat := by rw [rw']; field_simp
  rw [abs_le]
  constructor
  · linarith
  · rcases Nat.eq_zero_or_pos w.toNat with z | z
    · rw [z, show value F.n 0 = 0 by decide +kernel] at q
      norm_num at *; linarith
    · have lo := (N.2 (w.toNat-1) (by omega)).mp (by omega)
      have lo : cut (w.toNat-1) ≤ v := by rcases lo with h | h; exacts [h.le, h.1.le]
      have g : ((value F.n w.toNat : ℕ) : ℝ) ≤ value F.n (w.toNat-1) + 2^125 := by
        have := value_gap (i := w.toNat-1) (by omega)
        rw [show w.toNat-1+1 = w.toNat by omega] at this
        exact_mod_cast this
      unfold cut mid at lo
      rw [show w.toNat-1+1 = w.toNat by omega] at lo
      push_cast at lo
      rw [div_le_iff₀ (by positivity)] at lo
      linarith

/-- The root of `-log (m*2^-n)`. -/
theorem root_real {m : W} (fm : finite m) (m1 : 1 ≤ real m) (m2 : real m < 2) {n : ℕ} (hn : n < 150) {L : ℝ}
    (hL : L = n*log 2 - log (real m)) (L1 : 13/10 ≤ L) :
    finite (rootOf (as_if_logf_cr m) (BitVec.ofInt 32 (-(n:ℤ)))) ∧ 0 < real (rootOf (as_if_logf_cr m) (BitVec.ofInt 32 (-(n:ℤ)))) ∧
    |real (rootOf (as_if_logf_cr m) (BitVec.ofInt 32 (-(n:ℤ))))^2 - L| ≤ (4.06*L+1.24)/2^24 := by
  obtain ⟨fl, el⟩ := log_near fm m1 m2
  obtain ⟨fe, ve⟩ := int_words n hn
  have re : real (ofInt (BitVec.ofInt 32 (-(n:ℤ)))) = -n := by
    unfold real; rw [ve]; push_cast; field_simp; norm_num
  have l0 := log_nonneg m1
  have l1 : log (real m) ≤ log 2 := log_le_log (by linarith) m2.le
  have t1 := log_two_gt_d9
  have t2 := log_two_lt_d9
  have n0 : (0:ℝ) ≤ n := by positivity
  have n1 : (n:ℝ) ≤ 149 := by exact_mod_cast (show n ≤ 149 by omega)
  have c : real 0x3f317218#32 = 11629080/2^24 := by
    unfold real; rw [show val 0x3f317218#32 = 11629080*2^125 by decide +kernel]; norm_num
  have fc : finite 0x3f317218#32 := by unfold finite; decide +kernel
  have prod : |(n:ℝ)*(11629080/2^24)| = (n:ℝ)*(11629080/2^24) := abs_of_nonneg (by positivity)
  obtain ⟨fp, ep⟩ := mul_real fe fc (by rw [re, c, neg_mul, abs_neg, prod]; norm_num; linarith)
  rw [re, c, neg_mul, abs_neg, prod] at ep
  unfold rootOf
  generalize fmul (ofInt (BitVec.ofInt 32 (-(n:ℤ)))) 0x3f317218#32 = p at *
  generalize as_if_logf_cr m = l at *
  have fl' : finite (fneg l) := (fneg_finite l).mpr fl
  have N1 : (n:ℝ)*0.6931471803 ≤ n*log 2 := by gcongr
  have N2 : (n:ℝ)*log 2 ≤ n*0.6931471808 := by gcongr
  generalize (n:ℝ)*log 2 = N at *
  obtain ⟨l2, l3⟩ := abs_le.mp el
  obtain ⟨p2, p3⟩ := abs_le.mp ep
  clear el ep
  obtain ⟨fw, ew⟩ := sub_real fl' fp (by
    rw [real_neg, abs_le]; norm_num at l2 l3 p2 p3 ⊢; constructor <;> linarith)
  rw [real_neg] at ew
  generalize fsub (fneg l) p = w at *
  have w0 : 1 < real w := by
    by_contra h
    have h := not_lt.mp h
    obtain ⟨w2, w3⟩ := abs_le.mp ew
    norm_num at l2 l3 p2 p3 w2 w3
    rcases abs_cases (real w) with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at w2 <;> linarith
  rw [abs_of_pos (show 0 < real w by linarith)] at ew
  obtain ⟨w2, w3⟩ := abs_le.mp ew
  clear ew
  obtain ⟨fs, s0, es⟩ := Hypot1.sqrt_real fw (by linarith)
  refine ⟨fs, s0, ?_⟩
  rw [← sq] at es
  obtain ⟨s2, s3⟩ := abs_le.mp es
  generalize real (sqrtf w)^2 = S at *
  rw [abs_le]
  norm_num at l2 l3 p2 p3 w2 w3 s2 s3 ⊢
  constructor <;> linarith

/-! ### From a root to the inverse -/

theorem low_of_sq {a x : ℝ} (x0 : 0 ≤ x) (h : a^2 ≤ x^2) : a ≤ x := (le_abs_self a).trans (abs_le_of_sq_le_sq h x0)

/-- `log (erfc y) + y^2` falls. -/
theorem erfc_drop {a b : ℝ} (a0 : 0 < a) (h : a ≤ b) : b^2 - a^2 ≤ log (erfc a) - log (erfc b) := by
  have d (t : ℝ) : HasDerivAt (fun t => log (erfc t) + t^2) (-(1/mills 2 t) + 2*t) t := by
    refine ((hasDerivAt_logErfc t).add (hasDerivAt_pow 2 t)).congr_deriv ?_
    push_cast; ring
  have m : AntitoneOn (fun t => log (erfc t) + t^2) (Ici a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici a) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have t0 : 0 < t := a0.trans ht
    rw [(d t).deriv]
    have p := mills_pos (c := 2) (by norm_num) t
    have l := mills_le (c := 2) (by norm_num) t0
    have : 2*t ≤ 1/mills 2 t := by
      rw [le_div_iff₀ p]
      calc 2*t*mills 2 t ≤ 2*t*(1/((2:ℕ)*t)) := by gcongr
        _ = 1 := by push_cast; field_simp
    linarith
  have := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  dsimp only at this
  linarith

/-- Two numbers whose logarithms of `erfc` are close. -/
theorem erfc_close {a b E : ℝ} (a0 : 7/10 ≤ a) (b0 : 0 < b) (h : |log (erfc a) - log (erfc b)| ≤ E) (E1 : E ≤ a/2^12) :
    |a - b| ≤ E/(1.99*a) := by
  have h := abs_le.mp h
  rw [le_div_iff₀ (by linarith)]
  rcases le_total a b with c | c
  · have d := erfc_drop (by linarith) c
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith
  · have d := erfc_drop b0 c
    rw [abs_of_nonneg (by linarith)]
    have e : (a-b)*a ≤ E := by nlinarith
    have f : a - b ≤ 1/2^12 := by
      by_contra n
      have := mul_lt_mul_of_pos_right (not_le.mp n) (show 0 < a by linarith)
      linarith
    have : 1.99*a ≤ a+b := by linarith
    calc (a-b)*(1.99*a) ≤ (a-b)*(a+b) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = a^2 - b^2 := by ring
      _ ≤ E := by linarith

theorem near_last : nearT = nearT.dropLast ++ [0x3fe0f292#32] := by decide +kernel
theorem near_last_val : nearT.map val = nearT.dropLast.map val ++ [val 0x3fe0f292#32] := by
  have := congrArg (List.map val) near_last
  rwa [List.map_append, List.map_cons, List.map_nil] at this
theorem real_eq (w : W) : real w = (val w : ℝ)/2^149 := rfl

theorem near_first : errOk (92001/100000) (921/1000/2^24) (1061/1000) (1125/1000/2^24) ((nearT.dropLast).map val) ((val 0x3862fe33#32).natAbs/2^149) 0 = true := by
  decide +kernel
theorem far_first : errOk (12/100) (47/100/2^24) (101/100) (130/100/2^24) (farT.map val) ((val 0x43084d13#32).natAbs/2^149) 0 = true := by
  decide +kernel
theorem mid_first : errOk (29/100) (85/100/2^24) (111/100) (200/100/2^24) (midT.map val) ((val 0x3f3e1c68#32).natAbs/2^149) 0 = true := by
  decide +kernel
theorem all_finite {l : List W} (h : (l.all fun c => decide (finite c)) = true) : ∀ c ∈ l, finite c := fun c hc =>
  of_decide_eq_true (List.all_eq_true.mp h c hc)
theorem lists_finite : (∀ c ∈ nearT, finite c) ∧ (∀ c ∈ farT, finite c) ∧ (∀ c ∈ midT, finite c) :=
  ⟨all_finite (by decide +kernel), all_finite (by decide +kernel), all_finite (by decide +kernel)⟩

theorem abs_real (c : W) : |real c| = (((val c).natAbs/2^149 : ℚ) : ℝ) := by
  unfold real; rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]

/-- The last step of the polynomial for roots up to 3. -/
theorem near_sum {p u P r K : ℝ} (e1 : |p - P| ≤ 1125/1000/2^24) (X1 : |P| ≤ 1061/1000) (b : |r| ≤ 92001/100000) (eu : |u - r| ≤ 921/1000/2^24)
    (k : |K| ≤ 2) (pos : 0 ≤ P*r + K) : |p*u + K| ≤ 5 ∧ ∀ w, |w - (p*u + K)| ≤ 8388609/2^47* |p*u + K| + 1/2^149 →
    |w - (P*r + K)| ≤ 2.03/2^24 + 1.001/2^24*(P*r + K) := by
  have ur : |u| ≤ 0.921 := by
    have := abs_add_le r (u - r)
    rw [add_sub_cancel] at this
    norm_num at b eu ⊢; linarith
  have d : |p*u + K - (P*r + K)| ≤ 2.02/2^24 := by
    rw [show p*u + K - (P*r + K) = (p - P)*u + P*(u - r) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul e1 ur (abs_nonneg _) (by norm_num)
    have b := mul_le_mul X1 eu (abs_nonneg _) (by norm_num)
    norm_num at a b ⊢; linarith
  have t := abs_add_le (p*u + K - (P*r + K)) (P*r + K)
  rw [sub_add_cancel, abs_of_nonneg pos] at t
  have big : P*r + K ≤ 4 := by
    have a : P*r ≤ 1061/1000*(92001/100000) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    have := le_abs_self K
    norm_num at a; linarith
  generalize P*r + K = Z at *
  generalize p*u + K = A at *
  refine ⟨by norm_num at d; linarith, fun w e => ?_⟩
  have z := abs_add_le (w - A) (A - Z)
  rw [sub_add_sub_cancel] at z
  norm_num at d e ⊢; linarith

/-- The last step of the polynomial for roots above 3. -/
theorem far_sum {p s P : ℝ} (e1 : |p - P| ≤ 130/100/2^24) (X1 : |P| ≤ 101/100) (s1 : 1 ≤ s) (s2 : s ≤ 102/10) (pos : 0 ≤ P*s) :
    |p*s| ≤ 12 ∧ ∀ w, |w - p*s| ≤ 8388609/2^47* |p*s| + 1/2^149 → |w - P*s| ≤ 1.31/2^24*s + 1.001/2^24*(P*s) := by
  have s0 : 0 < s := by linarith
  have d : |p*s - P*s| ≤ 1.3/2^24*s := by
    rw [← sub_mul, abs_mul, abs_of_pos s0]
    refine mul_le_mul_of_nonneg_right (e1.trans ?_) s0.le
    norm_num
  have big : P*s ≤ 11 := by
    have : P*s ≤ 101/100*(102/10) := mul_le_mul ((le_abs_self _).trans X1) s2 s0.le (by norm_num)
    norm_num at this; linarith
  have t := abs_add_le (p*s - P*s) (P*s)
  rw [sub_add_cancel, abs_of_nonneg pos] at t
  generalize P*s = Z at *
  generalize p*s = A at *
  refine ⟨by norm_num at d; linarith, fun w e => ?_⟩
  have z := abs_add_le (w - A) (A - Z)
  rw [sub_add_sub_cancel] at z
  norm_num at d e ⊢; linarith

theorem near_code {s : W} (fs : finite s) (s1 : 1165/1000 ≤ real s) (s3 : real s ≤ 3) (pos : 0 ≤ nearP (real s)) :
    finite (startOf s) ∧ |real (startOf s) - nearP (real s)| ≤ 2.03/2^24 + 1.001/2^24*nearP (real s) := by
  have fc : finite 0x400570a4#32 := by unfold finite; decide +kernel
  have c : real 0x400570a4#32 = 8745124/2^22 := by
    unfold real; rw [show val 0x400570a4#32 = 8745124*2^127 by decide +kernel]; norm_num
  have three : fle s 0x40400000#32 = true := by
    rw [le_real fs (by unfold finite; decide +kernel), decide_eq_true_eq]
    refine s3.trans (le_of_eq ?_)
    unfold real
    rw [show val 0x40400000#32 = 3*2^149 by decide +kernel]
    norm_num
  unfold startOf
  rw [three, Bool.cond_true]
  have b : |real s - 8745124/2^22| ≤ 92001/100000 := by rw [abs_le]; norm_num at *; constructor <;> linarith
  obtain ⟨fu, eu⟩ := sub_real fs fc (by rw [c]; exact b.trans (by norm_num))
  rw [c] at eu
  generalize fsub s 0x400570a4#32 = u at *
  have eu : |real u - (real s - 8745124/2^22)| ≤ ((921/1000/2^24 : ℚ) : ℝ) := by
    refine eu.trans ?_
    have := abs_add_le (real u - (real s - 8745124/2^22)) (real s - 8745124/2^22)
    rw [sub_add_cancel] at this
    push_cast; linarith
  have f0 : finite (fneg 0x3862fe33#32) := (fneg_finite _).mpr (by unfold finite; decide +kernel)
  have v0 : real (fneg 0x3862fe33#32) = ((-val 0x3862fe33#32 : ℤ) : ℝ)/2^149 := by rw [real_neg]; unfold real; push_cast; ring
  obtain ⟨f1, e1, X1⟩ := fold_near fu (U := 92001/100000) (by push_cast; exact b) eu nearT.dropLast
    (fun c hc => lists_finite.1 c (List.dropLast_subset _ hc)) f0 (x := real (fneg 0x3862fe33#32)) (X := (val 0x3862fe33#32).natAbs/2^149) (e := 0)
    (by rw [real_neg, abs_neg]; exact (abs_real _).le) (by simp) near_first
  have splitW := fold_append u nearT.dropLast 0x3fe0f292#32 (fneg 0x3862fe33#32)
  rw [← near_last] at splitW
  rw [splitW]
  have splitR : nearP (real s) = foldR (real s - 8745124/2^22) (nearT.dropLast.map val) (real (fneg 0x3862fe33#32))*(real s - 8745124/2^22) +
      real 0x3fe0f292#32 := by
    unfold nearP; rw [c, v0, near_last_val, foldR_append, real_eq 0x3fe0f292#32]
  rw [splitR] at pos ⊢
  have fk : finite 0x3fe0f292#32 := by unfold finite; decide +kernel
  have k : |real 0x3fe0f292#32| ≤ 2 := by
    unfold real; rw [show val 0x3fe0f292#32 = 14742162*2^126 by decide +kernel]; norm_num
  clear splitR three
  generalize fold u nearT.dropLast (fneg 0x3862fe33#32) = p at *
  generalize foldR (real s - 8745124/2^22) (nearT.dropLast.map val) (real (fneg 0x3862fe33#32)) = P at *
  generalize real s - 8745124/2^22 = r at *
  generalize (0x3fe0f292#32 : W) = K at *
  push_cast at e1 X1 eu b
  obtain ⟨m, l⟩ := near_sum e1 X1 b eu k pos
  obtain ⟨f, e⟩ := fma_real f1 fu fk (m.trans (by norm_num))
  exact ⟨f, l _ e⟩

theorem far_code {s : W} (fs : finite s) (s1 : 3 < real s) (s2 : real s ≤ 102/10) (pos : 0 ≤ farP (real s)) :
    finite (startOf s) ∧ |real (startOf s) - farP (real s)| ≤ 1.31/2^24*real s + 1.001/2^24*farP (real s) := by
  have fc : finite 0x3e5eb852#32 := by unfold finite; decide +kernel
  have c : real 0x3e5eb852#32 = 14596178/2^26 := by
    unfold real; rw [show val 0x3e5eb852#32 = 14596178*2^123 by decide +kernel]; norm_num
  have one : real 0x3f800000#32 = 1 := by
    unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; norm_num
  have three : fle s 0x40400000#32 = false := by
    rw [le_real fs (by unfold finite; decide +kernel), decide_eq_false_iff_not, not_le]
    refine lt_of_eq_of_lt ?_ s1
    unfold real
    rw [show val 0x40400000#32 = 3*2^149 by decide +kernel]
    norm_num
  unfold startOf
  rw [three, Bool.cond_false]
  have s0 : 0 < real s := by linarith
  have i1 : 1/real s < 1/3 := by rw [div_lt_div_iff₀ s0 (by norm_num)]; linarith
  have i0 : 98/1000 ≤ 1/real s := by rw [le_div_iff₀ s0]; linarith
  obtain ⟨fi, ei⟩ := div_real (a := 0x3f800000#32) (by unfold finite; decide +kernel) fs s0.ne' (by
    rw [one, abs_one, abs_of_pos s0]; norm_num; linarith)
  rw [one, abs_of_pos s0] at ei
  generalize fdiv 0x3f800000#32 s = i at *
  have ei : |real i - 1/real s| ≤ 1/2^24* |real i| + 1/2^150 := by
    refine le_of_mul_le_mul_left ?_ s0
    rw [← abs_of_pos s0, ← abs_mul, abs_of_pos s0, show real s*(real i - 1/real s) = real s*real i - 1 by field_simp]
    exact ei
  have ei : |real i - 1/real s| ≤ 0.3334/2^24 := by
    have := abs_add_le (real i - 1/real s) (1/real s)
    rw [sub_add_cancel, abs_of_pos (show 0 < 1/real s by positivity)] at this
    linarith
  have b : |1/real s - 14596178/2^26| ≤ 12/100 := by rw [abs_le]; norm_num at *; constructor <;> linarith
  have near : |real i - 14596178/2^26| ≤ 0.1201 := by
    have := abs_add_le (real i - 1/real s) (1/real s - 14596178/2^26)
    rw [sub_add_sub_cancel] at this
    linarith
  obtain ⟨fu, eu⟩ := sub_real fi fc (by rw [c]; exact near.trans (by norm_num))
  rw [c] at eu
  generalize fsub i 0x3e5eb852#32 = u at *
  have eu : |real u - (1/real s - 14596178/2^26)| ≤ ((47/100/2^24 : ℚ) : ℝ) := by
    have a := abs_add_le (real u - (real i - 14596178/2^26)) (real i - 14596178/2^26)
    rw [sub_add_cancel] at a
    have b := abs_add_le (real u - (real i - 14596178/2^26)) (real i - 1/real s)
    rw [show real u - (real i - 14596178/2^26) + (real i - 1/real s) = real u - (1/real s - 14596178/2^26) by ring] at b
    push_cast; linarith
  have f0 : finite 0x43084d13#32 := by unfold finite; decide +kernel
  obtain ⟨f1, e1, X1⟩ := fold_near fu (U := 12/100) (by push_cast; exact b) eu farT lists_finite.2.1 f0 (x := real 0x43084d13#32)
    (X := (val 0x43084d13#32).natAbs/2^149) (e := 0) (abs_real _).le (by simp) far_first
  have splitR : farP (real s) = foldR (1/real s - 14596178/2^26) (farT.map val) (real 0x43084d13#32)*real s := by
    unfold farP; rw [c, real_eq 0x43084d13#32]
  rw [splitR] at pos ⊢
  clear splitR three
  generalize fold u farT 0x43084d13#32 = p at *
  generalize foldR (1/real s - 14596178/2^26) (farT.map val) (real 0x43084d13#32) = P at *
  push_cast at e1 X1
  obtain ⟨m, l⟩ := far_sum e1 X1 (by linarith) s2 pos
  obtain ⟨f, e⟩ := mul_real f1 fs (m.trans (by norm_num))
  exact ⟨f, l _ e⟩

/-- The errors of the polynomial `r/16`, of its evaluation `κ` and of the root, in units of `2^-24` of the value. -/
theorem combine {y P H G S L r κ t T : ℝ} (P0 : 3/4 ≤ P) (r0 : 0 ≤ r) (r1 : r ≤ 48) (hP : |P-H| ≤ r/2^28*P) (hS : S ≤ (48+r)/40*P^2)
    (hL : |S-L| ≤ (4.06*L+1.24)/2^24) (hy : |y-P| ≤ κ/2^24*P) (G0 : 0 < G)
    (lH : log (erfc H) = -S) (lG : log (erfc G) = -L) (L1 : L ≤ 104) (ht : 0.6233 ≤ t*P^2) (hT : κ + r/16 + (48+r)/40*2.0415 + t ≤ T) :
    |y-G| ≤ T/2^24*P := by
  have PP : 9/16 ≤ P^2 := by nlinarith
  have t0 : 0 < t := by
    by_contra n
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.mp n) (show -P^2 ≤ 0 by linarith)
    linarith
  have a : r/2^28*P ≤ P/2^22 := by
    calc r/2^28*P ≤ 48/2^28*P := by gcongr
      _ ≤ P/2^22 := by linarith
  have hP' := abs_le.mp (hP.trans a)
  have hL' := abs_le.mp hL
  have H0 : (1-1/2^22)*P ≤ H := by linarith
  have H1 : 3/4*0.999 ≤ H := by linarith
  have d := erfc_close (a := H) (b := G) (E := (4.06*L+1.24)/2^24) (by linarith) G0 (by rw [lH, lG, show -S - -L = -(S-L) by ring, abs_neg]; exact hL) (by linarith)
  have e : (4.06*L+1.24)/2^24/(1.99*H) ≤ ((48+r)/40*2.0415 + t)/2^24*P := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have R0 : 0 ≤ (48+r)/40*P^2 := by positivity
    have l : 4.06*L ≤ 4.0601*((48+r)/40*P^2) + 0.0001 := by linarith
    have q : ((48+r)/40*2.0415 + t)*(1.98999*P^2) ≤ ((48+r)/40*2.0415 + t)/2^24*P*(2^24*(1.99*H)) := by
      have c : 0 ≤ (48+r)/40*2.0415 + t := by positivity
      have : 1.98999*P^2 ≤ P*(1.99*H) := by
        have a := mul_le_mul_of_nonneg_left H0 (show 0 ≤ 1.99*P by positivity)
        rw [show 1.99*P*((1-1/2^22)*P) = 1.99*(1-1/2^22)*P^2 by ring, show 1.99*P*H = P*(1.99*H) by ring] at a
        exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg P)).trans a
      calc ((48+r)/40*2.0415 + t)*(1.98999*P^2) ≤ ((48+r)/40*2.0415 + t)*(P*(1.99*H)) := by gcongr
        _ = _ := by field_simp
    refine le_trans ?_ q
    have : ((48+r)/40*2.0415 + t)*(1.98999*P^2) = 2.0415*1.98999*((48+r)/40*P^2) + 1.98999*(t*P^2) := by ring
    rw [this]
    linarith
  have b := abs_add_le (y-P) (P-H)
  have c := abs_add_le (y-P+(P-H)) (H-G)
  rw [show y-P+(P-H)+(H-G) = y-G by ring] at c
  have f : (κ + r/16 + (48+r)/40*2.0415 + t)/2^24*P ≤ T/2^24*P := by gcongr
  have g : (κ + r/16 + (48+r)/40*2.0415 + t)/2^24*P = κ/2^24*P + r/2^28*P + ((48+r)/40*2.0415 + t)/2^24*P := by ring
  linarith

theorem log_379 : log 0.379 ≤ -0.93 := by
  rw [log_le_iff_le_exp (by norm_num), exp_neg]
  have a : exp 0.93 ≤ 2.6 := by
    have e1 := exp_one_lt_d9
    have e2 : exp 0.93*exp 0.07 = exp 1 := by rw [← exp_add]; norm_num
    have e3 := mul_le_mul_of_nonneg_left (add_one_le_exp (0.07:ℝ)) (exp_pos 0.93).le
    linarith
  calc (0.379:ℝ) ≤ (2.6)⁻¹ := by norm_num
    _ ≤ _ := inv_anti₀ (exp_pos _) a

/-- The logarithm of the input, and the size of the result. -/
theorem tail_log {m : W} (m1 : 1 ≤ real m) {n : ℕ} (hn : n < 150) {G : ℝ} (hG : erfc G = real m/2^n) (q1 : real m/2^n ≤ 1/4) :
    ∃ L, L = n*log 2 - log (real m) ∧ 1.386 ≤ L ∧ L ≤ 103.28 ∧ log (erfc G) = -L ∧ 0 < G ∧ (149/100 ≤ G → 3.15 ≤ L) ∧ G ≤ 102/10 := by
  have m0 : 0 < real m := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = n*log 2 - log (real m) := ⟨_, rfl⟩
  have lq : log (real m/2^n) = -L := by rw [log_div m0.ne' (by positivity), log_pow, hL]; ring
  have t1 := log_two_gt_d9
  have L1 : 1.386 ≤ L := by
    have := log_le_log (by positivity) q1
    rw [lq, show (1:ℝ)/4 = (2^2)⁻¹ by norm_num, log_inv, log_pow] at this
    push_cast at this; linarith
  have L2 : L ≤ 103.28 := by
    have := log_nonneg m1
    have n1 : (n:ℝ) ≤ 149 := by exact_mod_cast (show n ≤ 149 by omega)
    have := mul_le_mul n1 log_two_lt_d9.le (by linarith) (by norm_num)
    rw [hL]; linarith
  have lG : log (erfc G) = -L := by rw [hG, lq]
  have G0 : 0 < G := by
    by_contra c
    have := erfc_strictAnti.antitone (not_lt.mp c)
    rw [hG, show erfc 0 = 1 by unfold erfc; rw [Erf.erf_zero]; ring] at this
    linarith
  refine ⟨L, hL, L1, L2, lG, G0, fun h => ?_, ?_⟩
  · -- A large value has a large logarithm.
    have p := pi_gt_d2
    have s : 1.772 ≤ √π := le_sqrt_of_sq_le (by linarith)
    have x := Erf.erfcx_le_inv G0
    have y : 1/(√π*G) ≤ 0.379 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul s h (by norm_num) (sqrt_nonneg _)
      linarith
    have e : erfc G ≤ exp (-(G^2))*0.379 := by
      rw [Erf.erfc_eq_erfcx]; gcongr; linarith
    have l := log_le_log (Erf.erfc_pos G) e
    rw [lG, log_mul (exp_pos _).ne' (by norm_num), log_exp] at l
    have g := pow_le_pow_left₀ (by norm_num) h 2
    linarith [log_379]
  · rcases le_total G 1 with c | c
    · linarith
    · have d := erfc_drop one_pos c
      have e := log_le_log (Erf.erfc_pos 1) (Erf.erfc_le le_rfl)
      rw [log_exp] at e
      rw [lG] at d
      exact low_of_sq (by norm_num) (by linarith)

/-- `P` is close to `G`. -/
theorem relative {y P G κ T : ℝ} (T0 : T ≤ 15.9) (κ1 : κ ≤ 10) (P0 : 0.757 ≤ P) (hy : |y - P| ≤ κ/2^24*P) (h : |y - G| ≤ T/2^24*P) :
    3/4 ≤ G ∧ |y - G| ≤ (T*1.0001)/2^24*G := by
  have g := abs_add_le (P - y) (y - G)
  rw [sub_add_sub_cancel, abs_sub_comm P y] at g
  have k1 : κ/2^24*P ≤ 10/2^24*P := by gcongr
  have k2 : T/2^24*P ≤ 15.9/2^24*P := by gcongr
  have g := abs_le.mp (g.trans (add_le_add (hy.trans k1) (h.trans k2)))
  refine ⟨by linarith, h.trans ?_⟩
  have T1 : 0 ≤ T := by
    by_contra n
    have := (abs_nonneg _).trans h
    have := mul_neg_of_neg_of_pos (show T/2^24 < 0 by linarith [not_le.mp n]) (show 0 < P by linarith)
    linarith
  rw [show T*1.0001/2^24*G = T/2^24*(1.0001*G) by ring]
  gcongr
  linarith

theorem start_near {w : W} {L G : ℝ} (fs : finite w) (w1 : 1165/1000 ≤ real w) (c : real w ≤ 3) (es : |real w^2 - L| ≤ (4.06*L+1.24)/2^24)
    (L1 : 1.386 ≤ L) (L2 : L ≤ 103.28) (lG : log (erfc G) = -L) (G0 : 0 < G) (big : 149/100 ≤ G → 3.15 ≤ L)
    {H : ℝ} (hH : erfc H = exp (-(real w)^2)) (lH : log (erfc H) = -(real w)^2) :
    finite (startOf w) ∧ 3/4 ≤ G ∧ |real (startOf w) - G| ≤ G/2^20 ∧ (149/100 ≤ G → |real (startOf w) - G| ≤ G/2^21) := by
  obtain ⟨r, r0, r1, r2, P0, hP, hS⟩ := nearP_fit (by linarith) c hH
  obtain ⟨fy, ey⟩ := near_code fs w1 c P0.le
  have es' := (abs_le.mp es).1
  generalize nearP (real w) = P at *
  generalize real (startOf w) = y at *
  have PP : (real w)^2 ≤ 96/40*P^2 := hS.trans (by gcongr; linarith)
  have P1 : 0.757 ≤ P := low_of_sq P0.le (by linarith)
  have k {κ : ℝ} (hκ : 2.03 ≤ (κ-1.001)*P) : |y - P| ≤ κ/2^24*P := by
    refine ey.trans ?_
    rw [← sub_nonneg, show κ/2^24*P - (2.03/2^24 + 1.001/2^24*P) = ((κ-1.001)*P - 2.03)/2^24 by ring]
    exact div_nonneg (by linarith) (by positivity)
  have k1 := k (κ := 3.69) (by linarith)
  have a := combine (t := 1.088) (T := 12.7) (by linarith) r0 r1 hP hS es k1 G0 lH lG (by linarith) (by linarith) (by linarith)
  obtain ⟨g, b⟩ := relative (by norm_num) (by norm_num) P1 k1 a
  refine ⟨fy, g, b.trans ?_, fun h => ?_⟩
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · have L3 := big h
    have S3 : 3.1499 ≤ (real w)^2 := by linarith
    have r3 := r2 (lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith))
    subst r3
    have P2 : 1.4 ≤ P := low_of_sq P0.le (by linarith)
    have k2 := k (κ := 2.46) (by linarith)
    have a := combine (t := 0.32) (T := 7.05) (by linarith) r0 r1 hP hS es k2 G0 lH lG (by linarith) (by linarith) (by norm_num)
    obtain ⟨-, b⟩ := relative (by norm_num) (by norm_num) P1 k2 a
    refine b.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

theorem start_far {w : W} {L G : ℝ} (fs : finite w) (c : 3 < real w) (w2 : real w ≤ 163/16) (es : |real w^2 - L| ≤ (4.06*L+1.24)/2^24)
    (L2 : L ≤ 103.28) (lG : log (erfc G) = -L) (G0 : 0 < G)
    {H : ℝ} (hH : erfc H = exp (-(real w)^2)) (lH : log (erfc H) = -(real w)^2) :
    finite (startOf w) ∧ 3/4 ≤ G ∧ |real (startOf w) - G| ≤ G/2^21 := by
  obtain ⟨P0, hP, hS⟩ := farP_fit c.le w2 hH
  obtain ⟨fy, ey⟩ := far_code fs c (by linarith) P0.le
  generalize farP (real w) = P at *
  generalize real (startOf w) = y at *
  have S9 := pow_le_pow_left₀ (by norm_num) c.le 2
  have P1 : 2.37 ≤ P := low_of_sq P0.le (by linarith)
  have w3 : real w ≤ 1.265*P := low_of_sq (by linarith) (by rw [mul_pow]; linarith [sq_nonneg P])
  have k : |y - P| ≤ 2.66/2^24*P := by
    refine ey.trans ?_
    rw [← sub_nonneg, show 2.66/2^24*P - (1.31/2^24*real w + 1.001/2^24*P) = (1.659*P - 1.31*real w)/2^24 by ring]
    exact div_nonneg (by linarith) (by positivity)
  have a := combine (r := 16) (t := 0.112) (T := 7.05) (by linarith) (by norm_num) (by norm_num) hP hS es k G0 lH lG (by linarith)
    (by linarith) (by norm_num)
  obtain ⟨g, b⟩ := relative (by norm_num) (by norm_num) (by linarith) k a
  refine ⟨fy, g, b.trans ?_⟩
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- **The first value of the tail**, for the input `q = m*2^-n`. -/
theorem start_root {w : W} {L G : ℝ} (fs : finite w) (s0 : 0 < real w) (es : |real w^2 - L| ≤ (4.06*L+1.24)/2^24)
    (L1 : 1.386 ≤ L) (L2 : L ≤ 103.28) (lG : log (erfc G) = -L) (G0 : 0 < G) (big : 149/100 ≤ G → 3.15 ≤ L) :
    finite (startOf w) ∧ 3/4 ≤ G ∧ |real (startOf w) - G| ≤ G/2^20 ∧ (149/100 ≤ G → |real (startOf w) - G| ≤ G/2^21) := by
  have p0 : 0 < exp (-(real w)^2) := exp_pos _
  have p1 : exp (-(real w)^2) ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg (real w)])
  obtain ⟨H, hH⟩ : ∃ H, erfc H = exp (-(real w)^2) := ⟨_, erfc_erfcInv p0 (by linarith)⟩
  have lH : log (erfc H) = -(real w)^2 := by rw [hH, log_exp]
  have es' := abs_le.mp es
  have S1 : 1.3859 ≤ (real w)^2 := by linarith
  have S2 : (real w)^2 ≤ 103.2801 := by linarith
  rcases le_or_gt (real w) 3 with c | c
  · exact start_near fs (low_of_sq s0.le (by linarith)) c es L1 L2 lG G0 big hH lH
  · obtain ⟨a, b, e⟩ := start_far fs c (low_of_sq (by norm_num) (by linarith)) es L2 lG G0 hH lH
    refine ⟨a, b, e.trans ?_, fun _ => e⟩
    exact div_le_div_of_nonneg_left G0.le (by norm_num) (by norm_num)

theorem start_tail {m : W} (fm : finite m) (m1 : 1 ≤ real m) (m2 : real m < 2) {n : ℕ} (hn : n < 150) {G : ℝ}
    (hG : erfc G = real m/2^n) (q1 : real m/2^n ≤ 1/4) {w : W} (hw : rootOf (as_if_logf_cr m) (BitVec.ofInt 32 (-(n:ℤ))) = w) :
    finite (startOf w) ∧ 3/4 ≤ G ∧ G ≤ 102/10 ∧ |real (startOf w) - G| ≤ G/2^20 ∧ (149/100 ≤ G → |real (startOf w) - G| ≤ G/2^21) := by
  obtain ⟨L, hL, L1, L2, lG, G0, big, top⟩ := tail_log m1 hn hG q1
  obtain ⟨fs, s0, es⟩ := root_real fm m1 m2 hn hL (by linarith)
  rw [hw] at fs s0 es
  obtain ⟨a, b, c⟩ := start_root fs s0 es L1 L2 lG G0 big
  exact ⟨a, b, top, c⟩

/-! ### The center -/

theorem erf_rise {a b : ℝ} (a0 : 0 ≤ a) (h : a ≤ b) (b1 : b ≤ 6/5) : (b-a)/4 ≤ erf b - erf a := by
  have low {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 6/5) : 1/4 ≤ 2/√π*exp (-t^2) := by
    have e1 := exp_one_lt_d9
    have e2 : exp 0.72*exp 0.28 = exp 1 := by rw [← exp_add]; norm_num
    have e3 := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.28 by norm_num)
    have e4 := exp_pos (0.72:ℝ)
    have e5 : exp 0.72 ≤ 2.0607 := by
      have := mul_le_mul_of_nonneg_left e3 e4.le
      linarith
    have e6 : exp (t^2) ≤ 2.0607^2 := by
      calc exp (t^2) ≤ exp (0.72+0.72) := exp_le_exp.mpr (by nlinarith)
        _ = exp 0.72^2 := by rw [exp_add]; ring
        _ ≤ _ := by gcongr
    have g := Erf.factor_ge
    rw [exp_neg]
    have e7 : (2.0607^2:ℝ)⁻¹ ≤ (exp (t^2))⁻¹ := inv_anti₀ (exp_pos _) e6
    have := mul_le_mul g e7 (by positivity) (by linarith)
    refine le_trans ?_ this
    norm_num
  have m : MonotoneOn (fun t => erf t - t/4) (Icc 0 (6/5)) := by
    have d (t : ℝ) : HasDerivAt (fun t => erf t - t/4) (2/√π*exp (-t^2) - 1/4) t := by
      refine ((Erf.hasDerivAt_erf t).sub ((hasDerivAt_id t).div_const 4)).congr_deriv ?_
      simp
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(d t).deriv]
    linarith [low ht.1.le ht.2.le]
  have := m (show a ∈ Icc 0 (6/5) from ⟨a0, h.trans b1⟩) (show b ∈ Icc 0 (6/5) from ⟨a0.trans h, b1⟩) h
  dsimp only at this
  linarith

theorem erf_top : 0.76 ≤ erf (6/5) := by
  have a := Erf.erfc_le (x := 6/5) (by norm_num)
  have e1 := exp_one_gt_d9
  have e3 := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.44 by norm_num)
  have e2 : exp ((6/5:ℝ)^2) = exp 1*exp 0.44 := by rw [← exp_add]; norm_num
  have e4 : 4.17 ≤ exp ((6/5:ℝ)^2) := by
    rw [e2]
    have := mul_le_mul e1.le e3 (by norm_num) (exp_pos _).le
    linarith
  rw [exp_neg] at a
  have := inv_anti₀ (by norm_num) e4
  unfold erfc at a
  linarith

theorem mid_code {a : W} (fa : finite a) (a0 : 1/2^13 ≤ real a) (a1 : real a ≤ 3/4) (p0 : 0 ≤ midPoly (real a^2)) :
    finite (midStart a) ∧ |real (midStart a) - real a*midPoly (real a^2)| ≤ 3.2/2^24*real a := by
  have fc : finite 0x3e900000#32 := by unfold finite; decide +kernel
  have c : real 0x3e900000#32 = 9/32 := by
    unfold real; rw [show val 0x3e900000#32 = 9*2^144 by decide +kernel]; norm_num
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have s1 : real a^2 ≤ 9/16 := by nlinarith
  have s0 : 0 ≤ real a^2 := sq_nonneg _
  have sa : |real a*real a| = real a^2 := by rw [← sq, abs_of_nonneg s0]
  unfold midStart
  obtain ⟨fq, eq⟩ := mul_real fa fa (by rw [sa]; norm_num; linarith)
  rw [sa, ← sq] at eq
  generalize fmul a a = q at *
  have eq : |real q - real a^2| ≤ 0.5626/2^24 := by linarith
  have eq' := abs_le.mp eq
  obtain ⟨fu, eu⟩ := sub_real fq fc (by rw [c, abs_le]; norm_num at *; constructor <;> linarith)
  rw [c] at eu
  generalize fsub q 0x3e900000#32 = u at *
  have b : |real a^2 - 9/32| ≤ 29/100 := by rw [abs_le]; norm_num at *; constructor <;> linarith
  have eu : |real u - (real a^2 - 9/32)| ≤ ((85/100/2^24 : ℚ) : ℝ) := by
    have b' : |real q - 9/32| ≤ 0.28126 := by rw [abs_le]; norm_num at *; constructor <;> linarith
    have x := abs_add_le (real u - (real q - 9/32)) (real q - 9/32)
    rw [sub_add_cancel] at x
    have y := abs_add_le (real u - (real q - 9/32)) (real q - real a^2)
    rw [show real u - (real q - 9/32) + (real q - real a^2) = real u - (real a^2 - 9/32) by ring] at y
    push_cast; linarith
  have f0 : finite 0x3f3e1c68#32 := by unfold finite; decide +kernel
  obtain ⟨f1, e1, X1⟩ := fold_near fu (U := 29/100) (by push_cast; exact b) eu midT lists_finite.2.2 f0 (x := real 0x3f3e1c68#32)
    (X := (val 0x3f3e1c68#32).natAbs/2^149) (e := 0) (abs_real _).le (by simp) mid_first
  unfold midPoly at p0 ⊢
  rw [← real_eq 0x3f3e1c68#32] at p0 ⊢
  generalize fold u midT 0x3f3e1c68#32 = p at *
  generalize foldR (real a^2 - 9/32) (midT.map val) (real 0x3f3e1c68#32) = P at *
  push_cast at e1 X1
  rw [abs_of_nonneg p0] at X1
  have d : |real a*real p - real a*P| ≤ 2/2^24*real a := by
    rw [← mul_sub, abs_mul, abs_of_pos pos, mul_comm]
    refine mul_le_mul_of_nonneg_right (e1.trans ?_) pos.le
    norm_num
  have t := abs_add_le (real a*real p - real a*P) (real a*P)
  have aP : real a*P ≤ real a*(111/100) := by gcongr
  rw [sub_add_cancel, abs_of_nonneg (show 0 ≤ real a*P by positivity)] at t
  obtain ⟨f, e⟩ := mul_real fa f1 (by linarith)
  refine ⟨f, ?_⟩
  have z := abs_add_le (real (fmul a p) - real a*real p) (real a*real p - real a*P)
  rw [sub_add_sub_cancel] at z
  generalize real a*P = Z at *
  generalize real a*real p = A at *
  norm_num [-abs_nonneg] at *; linarith

/-- **The first value of the center**, for an input close to `a`. -/
theorem start_mid {a : W} (fa : finite a) (a0 : 1/2^13 ≤ real a) (a1 : real a ≤ 3/4) {X G : ℝ} (hX : |X - real a| ≤ real a/2^23)
    (hG : erf G = X) : finite (midStart a) ∧ 0 < G ∧ G ≤ 6/5 ∧ real a ≤ 2.01*G ∧ G ≤ 2.01*real a ∧ |real (midStart a) - G| ≤ G/2^18 := by
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have X' := abs_le.mp hX
  have top := erf_top
  have G0 : 0 < G := by
    refine Erf.erf_strictMono.lt_iff_lt.mp ?_
    rw [Erf.erf_zero, hG]; linarith
  have G1 : G ≤ 6/5 := by
    refine Erf.erf_strictMono.le_iff_le.mp ?_
    rw [hG]; linarith
  obtain ⟨p1, p2, hp⟩ := midPoly_fit pos (show real a^2 ≤ 9/16 by nlinarith)
  obtain ⟨f, e⟩ := mid_code fa a0 a1 (by linarith)
  have hp' := abs_le.mp hp
  generalize midPoly (real a^2) = p at *
  have P0 : 0 ≤ real a*p := by positivity
  have P1 : real a*p ≤ 6/5 := by
    by_contra n
    have := Erf.erf_strictMono (not_le.mp n)
    linarith
  have s : |erf (real a*p) - erf G| ≤ real a/2^22 := by
    have := abs_add_le (erf (real a*p) - real a) (real a - X)
    rw [sub_add_sub_cancel, abs_sub_comm (real a)] at this
    rw [hG]
    refine (this.trans (add_le_add hp hX)).trans (le_of_eq (by ring))
  have d : |real a*p - G| ≤ real a/2^20 := by
    have s := abs_le.mp s
    rcases le_total (real a*p) G with c | c
    · have := erf_rise P0 c G1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have := erf_rise G0.le c P1
      rw [abs_of_nonneg (by linarith)]; linarith
  have d' := abs_le.mp d
  have q1 : real a*(1/2) ≤ real a*p := by gcongr
  have q2 : real a*p ≤ real a*2 := by gcongr
  have g1 : real a ≤ 2.01*G := by linarith
  refine ⟨f, G0, G1, g1, by linarith, ?_⟩
  have := abs_add_le (real (midStart a) - real a*p) (real a*p - G)
  rw [sub_add_sub_cancel] at this
  linarith

end ErfInv
end AsIfReal
