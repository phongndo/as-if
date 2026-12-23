import AsIfReal.ErfcxNear

/-!
**The C function `as_if_erfcxf_cr` rounds `exp (x^2)*erfc x` correctly for every binary32 input.**
-/

set_option autoImplicit false

namespace AsIfReal.Erfcx
open AsIf AsIf.Erfcx AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Poly Real Softsign AsIfReal.Erf Filter Topology
open AsIfReal.Erff (code_real wordOf_eq sum_nearest segGap' seg_room)
open AsIfReal.Erfcf (sg sg_one sg_abs erfc_sign head_prod seg_pair seg_last lastErr)
open AsIf.Erf (Many Band Piece chain chain_spec total headT segT horner segSum segNo inside headNeed wordOf segErr segGap
  headGap head_ok seg_ok seg_length seg_spec kappa floorAll)
open AsIf.Erfc (tailRatio tailArg segPair headProd)
open AsIf.Arc (lineFrom)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### From 10 on: the series -/

/-- A term of the series for the argument `w*2^k/128`, without the factor `64/2^k`. -/
noncomputable def far (k n : ℕ) (w : ℝ) : ℝ := (-1)^n*(oddFact n*2^(13*n))/2^(2*k*n)*w⁻¹^(2*n+1)
noncomputable def fars (k N : ℕ) (w : ℝ) : ℝ := ∑ n ∈ Finset.range N, far k n w

theorem term_far (k n : ℕ) {w : ℝ} (hw : w ≠ 0) : 2^k*term n (w*2^k/128) = 64*far k n w := by
  unfold term far
  have P : (0:ℝ) < 2^k := by positivity
  have e : (w*2^k/128)⁻¹^(2*n+1) = 2^(14*n+7)*w⁻¹^(2*n+1)/(2^(2*k*n)*2^k) := by
    rw [show (w*2^k/128)⁻¹ = 2^7*w⁻¹/2^k by field_simp; norm_num, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
    rw [show 7*(2*n+1) = 14*n+7 by ring, show k*(2*n+1) = 2*k*n+k by ring]
  rw [e, show 14*n+7 = (13*n+6)+(n+1) by ring, pow_add 2 (13*n+6), pow_add 2 (13*n)]
  field_simp
  norm_num

theorem series_far (k N : ℕ) {w : ℝ} (hw : w ≠ 0) : 2^k*series N (w*2^k/128) = 64*fars k N w := by
  unfold series fars
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => term_far k n hw

theorem fars_succ (k N : ℕ) (w : ℝ) : fars k (N+1) w = fars k N w + far k N w := Finset.sum_range_succ _ _

theorem ev_powers (v n : ℕ) (t : ℝ) : ev (powers v n) t = (v+t)^n := by
  induction n with
  | zero => simp [powers, ev]
  | succ n ih => rw [powers, ev_times, ih, pow_succ']; simp [ev]

theorem sign_cast (n : ℕ) : ((cond (Nat.beq (n%2) 0) 1 (-1) : ℤ) : ℝ) = (-1)^n := by
  rcases Nat.even_or_odd n with h | h
  · rw [show Nat.beq (n%2) 0 = true from Nat.beq_eq.mpr (Nat.even_iff.mp h), h.neg_one_pow]; norm_num
  · rw [show Nat.beq (n%2) 0 = false by rw [Nat.odd_iff.mp h]; rfl, h.neg_one_pow]; norm_num

theorem ev_farSeries (k v n : ℕ) {t : ℝ} (hw : (v:ℝ)+t ≠ 0) :
    ev (farSeries k v n) t = 2^(2*k*n)*(v+t)^(2*n+1)*fars k (n+1) (v+t) := by
  induction n with
  | zero =>
    simp [farSeries, ev, fars, far, oddFact]
    field_simp
  | succ n ih =>
    rw [farSeries, ev_plus, ev_scaled, ev_times, ih, fars_succ k (n+1)]
    have q : ev [((v*v : ℕ) : ℤ), ((2*v : ℕ) : ℤ), 1] t = (v+t)^2 := by simp [ev]; ring
    have c : ev [(cond (Nat.beq ((n+1)%2) 0) 1 (-1) : ℤ)*((oddFact (n+1)*2^(13*(n+1)) : ℕ) : ℤ)] t =
        (-1)^(n+1)*(oddFact (n+1)*2^(13*(n+1))) := by
      simp only [ev]; rw [Int.cast_mul, sign_cast]; push_cast; ring
    rw [q, c, far]
    generalize (v:ℝ)+t = w at *
    have one : w^(2*(n+1)+1)*w⁻¹^(2*(n+1)+1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
    have P : (2:ℝ)^(2*k*(n+1)) ≠ 0 := by positivity
    rw [mul_add (2^(2*k*(n+1))*w^(2*(n+1)+1)), show 2^(2*k*(n+1))*w^(2*(n+1)+1)*((-1)^(n+1)*(oddFact (n+1)*2^(13*(n+1)))/2^(2*k*(n+1))*w⁻¹^(2*(n+1)+1)) =
      (w^(2*(n+1)+1)*w⁻¹^(2*(n+1)+1))*((-1)^(n+1)*(oddFact (n+1)*2^(13*(n+1))))*(2^(2*k*(n+1))/2^(2*k*(n+1))) by ring,
      one, div_self P]
    push_cast
    rw [show 2*k*(n+1) = 2*k+2*k*n by ring, pow_add]
    ring

theorem terms_far {k : ℕ} (h : 25 ≤ k) : termsOf k = 1 := by
  unfold termsOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by change 25 ≤ k; exact h)]; rfl
theorem terms_pos {k : ℕ} (h : 3 ≤ k) : ∃ n, termsOf k = n+1 := by
  rcases Nat.lt_or_ge k 25 with c | c
  · have all : ∀ k < 25, 3 ≤ k → termsOf k = termsOf k - 1 + 1 := by decide
    exact ⟨_, all k c h⟩
  · exact ⟨0, terms_far c⟩

/-- The polynomial of a cell is near the partial sum of the series. -/
theorem far_cell {k v : ℕ} (k3 : 3 ≤ k) (ok : farOk k v = true) {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ (v:ℝ)+t ∧ |ev (farCell k v) t/2^90 - fars k (termsOf k) (v+t)| ≤ 1/2^76 := by
  obtain ⟨b, v2⟩ := farOk_spec ok
  obtain ⟨n, hn⟩ := terms_pos k3
  have bt := ev_total (farDiff k v) ht
  generalize total (farDiff k v) = T at b bt
  have w1 : ((v-1 : ℕ) : ℝ) ≤ v+t := by
    rw [Nat.cast_sub (by omega)]; have := (abs_le.mp ht).1; push_cast; linarith
  have w0 : 1 ≤ (v:ℝ)+t := by
    refine le_trans ?_ w1
    exact_mod_cast (by omega : 1 ≤ v-1)
  refine ⟨w0, ?_⟩
  rw [farDiff, hn, ev_plus, ev_scaled, ev_scaled, ev_times, ev_powers, Nat.add_sub_cancel,
    ev_farSeries k v n (by linarith), show 2*(n+1)-1 = 2*n+1 by omega] at bt
  rw [hn, Nat.add_sub_cancel, show 2*(n+1)-1 = 2*n+1 by omega] at b
  rw [hn]
  have b : (T:ℝ)*2^76 ≤ 2^(2*k*n+90)*((v-1 : ℕ) : ℝ)^(2*n+1) := by exact_mod_cast b
  have W : ((v-1 : ℕ) : ℝ)^(2*n+1) ≤ (v+t)^(2*n+1) := pow_le_pow_left₀ (Nat.cast_nonneg _) w1 _
  have W0 : 0 < ((v:ℝ)+t)^(2*n+1) := by positivity
  generalize ((v-1 : ℕ) : ℝ)^(2*n+1) = W' at *
  generalize fars k (n+1) (v+t) = H at *
  generalize ((v:ℝ)+t)^(2*n+1) = Y at *
  generalize ev (farCell k v) t = C at *
  have P0 : (0:ℝ) < 2^(2*k*n) := by positivity
  rw [pow_add] at b
  push_cast at bt
  generalize (2:ℝ)^(2*k*n) = P at *
  have e : P*(C*Y) + -1237940039285380274899124224*(P*Y*H) = P*Y*(C - 2^90*H) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < P*Y)] at bt
  have k1 : P*Y*(|C - 2^90*H| * 2^76) ≤ P*Y*2^90 := by
    calc P*Y*(|C - 2^90*H| * 2^76) = P*Y * |C - 2^90*H| * 2^76 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right bt (by positivity)).trans b
      _ ≤ P*2^90*Y := by gcongr
      _ = _ := by ring
  have k1 := le_of_mul_le_mul_left k1 (by positivity)
  rw [show C/2^90 - H = (C - 2^90*H)/2^90 by field_simp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^90),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]; exact k1

/-- `2^k*erfcx` at the word `m*2^(k-23)`, as a function of `m`. -/
noncomputable def farValue (k : ℕ) (m : ℝ) : ℝ := 2^k*erfcx (m*2^k/2^23)

theorem farValue_eq (k : ℕ) (m : ℝ) : farValue k m = 2/√π*(2^k*mills 2 (m/2^16*2^k/128)) := by
  unfold farValue; rw [erfcx_mills, show m*2^k/2^23 = m/2^16*2^k/128 by norm_num; ring]; ring

/-- The first omitted term. -/
theorem far_omitted {k : ℕ} (k3 : 3 ≤ k) {w : ℝ} (w0 : 128 ≤ w) (w3 : k = 3 → 160 ≤ w) :
    2^k*(oddFact (termsOf k)/2^(termsOf k+1)*(w*2^k/128)⁻¹^(2*termsOf k+1)) ≤ 1/2*(((farErr k : ℕ) : ℝ)/2^326) := by
  have wp : 0 < w := by linarith
  have sg : 2^k*(oddFact (termsOf k)/2^(termsOf k+1)*(w*2^k/128)⁻¹^(2*termsOf k+1)) =
      64*((oddFact (termsOf k)*2^(13*termsOf k))/2^(2*k*termsOf k)*w⁻¹^(2*termsOf k+1)) := by
    have h := term_far k (termsOf k) wp.ne'
    unfold term far at h
    have one : ((-1:ℝ)^(termsOf k))*(-1)^(termsOf k) = 1 := by rw [← mul_pow]; norm_num
    generalize ((-1:ℝ)^(termsOf k)) = s at *
    calc _ = s*(2^k*(s*((oddFact (termsOf k):ℝ)/2^(termsOf k+1)*(w*2^k/128)⁻¹^(2*termsOf k+1)))) := by
          rw [show ∀ x : ℝ, s*(2^k*(s*x)) = (s*s)*(2^k*x) by intro x; ring, one, one_mul]
      _ = _ := by rw [h]; rw [show ∀ x y z : ℝ, s*(64*(s*x/y*z)) = (s*s)*(64*(x/y*z)) by intro x y z; ring, one, one_mul]
  rw [sg, pow_succ]
  have i1 : w⁻¹ ≤ 1/128 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) w0
  have i0 : 0 < w⁻¹ := by positivity
  rcases Nat.lt_or_ge k 25 with c | c
  · have T := far_terms k c k3
    rw [farTerm, Nat.ble_eq] at T
    have T : (oddFact (termsOf k):ℝ)*2^(13*termsOf k+64) ≤ 2^(2*k*termsOf k)*((cond (Nat.beq k 3) 160 128 : ℕ) : ℝ)^(2*termsOf k) := by exact_mod_cast T
    have cw : ((cond (Nat.beq k 3) 160 128 : ℕ) : ℝ) ≤ w := by
      by_cases h : k = 3
      · subst h; exact w3 rfl
      · rw [show Nat.beq k 3 = false by rw [Bool.eq_false_iff]; intro c; exact h (Nat.beq_eq.mp c)]; exact w0
    have e : farErr k = 2^264 := by unfold farErr; rw [Nat.blt_eq.mpr c]; rfl
    rw [e]
    have T := T.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cw (2*termsOf k)) (by positivity))
    generalize termsOf k = n at *
    rw [pow_add] at T
    have Y : 0 < w^(2*n) := by positivity
    have P : (0:ℝ) < 2^(2*k*n) := by positivity
    rw [inv_pow]
    have k1 : (oddFact n:ℝ)*2^(13*n)/2^(2*k*n)*(w^(2*n))⁻¹ ≤ 1/2^64 := by
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc 64*(oddFact n*2^(13*n)/2^(2*k*n)*((w^(2*n))⁻¹*w⁻¹)) = 64*(oddFact n*2^(13*n)/2^(2*k*n)*(w^(2*n))⁻¹*w⁻¹) := by ring
      _ ≤ 64*(1/2^64*(1/128)) := by gcongr
      _ ≤ _ := by push_cast; norm_num
  · rw [terms_far c]
    have e : farErr k = 2^275 := by
      unfold farErr; rw [show Nat.blt k 25 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega]; rfl
    have P : (2:ℝ)^50 ≤ 2^(2*k*1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e]
    have i : (2^(2*k*1):ℝ)⁻¹ ≤ (2^50)⁻¹ := inv_anti₀ (by positivity) P
    calc 64*((oddFact 1:ℝ)*2^(13*1)/2^(2*k*1)*(w⁻¹^(2*1)*w⁻¹)) = 64*(2^13*(2^(2*k*1))⁻¹*(w⁻¹^2*w⁻¹)) := by
          rw [show (oddFact 1:ℝ) = 1 by norm_num [oddFact]]; ring
      _ ≤ 64*(2^13*(2^50)⁻¹*((1/128)^2*(1/128))) := by gcongr
      _ ≤ _ := by push_cast; norm_num

theorem plus_length (l r : List ℤ) : (plus l r).length = max l.length r.length := by
  induction l generalizing r with
  | nil => simp [plus]
  | cons a l ih =>
    cases r with
    | nil => simp [plus]
    | cons b r => simp only [plus, List.length_cons, ih]; omega
theorem recip_length (v s k j : ℕ) (x : ℤ) : (recip v s k j x).length = k+1 := by
  induction k generalizing j x with
  | zero => rfl
  | succ k ih => rw [recip, List.length_cons, ih]
theorem farSum_length (k v n : ℕ) : (farSum k v n).length ≤ 10 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [farSum, plus_length, recip_length]; omega
theorem floorAll_length (M : ℕ) (l : List ℤ) : (AsIf.Erf.floorAll M l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [AsIf.Erf.floorAll, List.length_cons, ih, List.length_cons]

/-- From `2^25` on the polynomials are the same for all exponents. -/
theorem far_same {k K : ℕ} (k3 : 3 ≤ k) (hK : K = k ∨ (25 ≤ k ∧ 25 ≤ K)) :
    3 ≤ K ∧ farErr K = farErr k ∧ ∀ w, fars K (termsOf K) w = fars k (termsOf k) w := by
  rcases hK with rfl | ⟨a, b⟩
  · exact ⟨k3, rfl, fun _ => rfl⟩
  · have e {k : ℕ} (a : 25 ≤ k) : Nat.blt k 25 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
    refine ⟨by omega, by unfold farErr; rw [e a, e b], fun w => ?_⟩
    rw [terms_far a, terms_far b]
    simp [fars, far]

/-- **The polynomial of a cell against the function.** -/
theorem far_line {k K v m : ℕ} (k3 : 3 ≤ k) (hK : K = k ∨ (25 ≤ k ∧ 25 ≤ K)) (ok : farOk k v = true) (m1 : v*2^16 ≤ m+2^16) (m2 : m ≤ (v+1)*2^16)
    (m0 : 2^23 ≤ m) (m3 : k = 3 → 0xa00000 ≤ m) :
    |ev (farLine k v) (((m:ℤ)-((v*2^16 : ℕ) : ℤ) : ℤ) : ℝ)/2^326 - farValue K m| ≤ ((farErr k : ℕ) : ℝ)/2^326 := by
  obtain ⟨K3, eK, fK⟩ := far_same k3 hK
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (((m:ℤ)-((v*2^16 : ℕ) : ℤ) : ℤ) : ℝ)/2^16 := ⟨_, rfl⟩
  have t1 : |t| ≤ 1 := by
    have m1 : (v:ℝ)*2^16 ≤ m+2^16 := by exact_mod_cast m1
    have m2 : (m:ℝ) ≤ (v+1)*2^16 := by exact_mod_cast m2
    rw [ht, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; push_cast
    constructor <;> linarith
  have x : (v:ℝ)+t = m/2^16 := by rw [ht]; push_cast; field_simp; ring
  obtain ⟨-, C⟩ := far_cell k3 ok t1
  rw [x] at C
  have m0' : (2:ℝ)^23 ≤ m := by exact_mod_cast m0
  have w0 : 128 ≤ (m:ℝ)/2^16 := by rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
  have w3 : K = 3 → 160 ≤ (m:ℝ)/2^16 := fun h => by
    have : ((0xa00000:ℕ):ℝ) ≤ m := by exact_mod_cast m3 (by omega)
    rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
  have O := far_omitted K3 w0 w3
  rw [eK] at O
  rw [farValue_eq]
  generalize (m:ℝ)/2^16 = w at *
  have wp : 0 < w := by linarith
  have P : (0:ℝ) < 2^K := by positivity
  have len : (scaled ((kappa : ℕ) : ℤ) (farCell k v)).length ≤ 9+1 := by
    rw [scaled_length, farCell, floorAll_length]
    exact farSum_length k v _
  have e : ev (farLine k v) (((m:ℤ)-((v*2^16 : ℕ) : ℤ) : ℤ) : ℝ)/2^326 = kappa/2^98*(64*(ev (farCell k v) t/2^90)) := by
    rw [farLine, ev_line _ _ _ _ len, ev_scaled, ← ht, Int.cast_natCast]
    norm_num; ring
  have S := series_near (termsOf K) (x := w*2^K/128) (by positivity)
  have S := mul_le_mul_of_nonneg_left S P.le
  rw [← abs_of_pos P, ← abs_mul, abs_of_pos P, mul_sub, series_far K _ wp.ne', fK] at S
  have S := S.trans O
  have big : |2^K*mills 2 (w*2^K/128)| ≤ 1 := by
    have h := mills_le (c := 2) (by norm_num) (x := w*2^K/128) (by positivity)
    have p := mills_pos (c := 2) (by norm_num) (w*2^K/128)
    rw [abs_of_pos (by positivity)]
    calc 2^K*mills 2 (w*2^K/128) ≤ 2^K*(1/(((2:ℕ):ℝ)*(w*2^K/128))) := by gcongr
      _ = 64/w := by push_cast; field_simp; norm_num
      _ ≤ 1 := by rw [div_le_one wp]; linarith
  have err1 : ((farErr k : ℕ) : ℝ)/2^326 ≤ 1/2^51 := by
    unfold farErr; cases Nat.blt k 25 <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> norm_num
  have err0 : 1/2^62 ≤ ((farErr k : ℕ) : ℝ)/2^326 := by
    unfold farErr; cases Nat.blt k 25 <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> norm_num
  have kap := kappa_near
  have q1 := factor_ge
  have q2 := factor_le
  rw [e]
  generalize ev (farCell k v) t/2^90 = c at *
  generalize 2^K*mills 2 (w*2^K/128) = M at *
  generalize fars k (termsOf k) w = H at *
  generalize ((farErr k : ℕ) : ℝ)/2^326 = E at *
  generalize (kappa:ℝ)/2^98 = r at *
  generalize 2/√π = q at *
  have d : |64*c - M| ≤ 1/2^70 + 1/2*E := by
    have a := abs_le.mp C
    have b := abs_le.mp S
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have k' := abs_le.mp kap
  have a1 : |r*(64*c - M)| ≤ 1.16*(1/2^70 + 1/2*E) :=
    mul_le_abs (by rw [abs_le]; constructor <;> norm_num at * <;> linarith) d
  have a2 : |(q-r)*M| ≤ 1/2^97*1 := mul_le_abs kap big
  rw [show r*(64*c) - q*M = r*(64*c - M) + -((q-r)*M) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add a1 a2).trans ?_
  norm_num at *; linarith

theorem farValue_pos (k : ℕ) (m : ℝ) : 0 < farValue k m := mul_pos (by positivity) (erfcx_pos _)
theorem farValue_anti (k : ℕ) {i j : ℕ} (h : i ≤ j) : farValue k j ≤ farValue k i := by
  have : (i:ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (erfcx_anti (by positivity) (by gcongr)) (by positivity)

theorem slack_room (k : ℕ) {e : ℝ} (he : e ≤ 11) (v : ℝ) :
    ((farErr k : ℕ) : ℝ)/2^326 + e/2^48*(((farErr k : ℕ) : ℝ)/2^326) ≤ 0/2^48*v + ((farSlack k : ℕ) : ℝ)/2^(60+20) := by
  rw [zero_div, zero_mul, zero_add]
  have a : e/2^48*(((farErr k : ℕ) : ℝ)/2^326) ≤ 11/2^48*(((farErr k : ℕ) : ℝ)/2^326) := by gcongr
  refine (add_le_add le_rfl a).trans ?_
  unfold farErr farSlack
  cases Nat.blt k 25 <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> norm_num

/-- **The inputs of a patch.** `k` is the exponent of the patch and `K` that of the input. -/
theorem far_patch {k K eps m : ℕ} {p : Patch} (k3 : 3 ≤ k) (hK : K = k ∨ (k = 25 ∧ 25 ≤ K ∧ K ≤ 124)) (e11 : eps ≤ 11)
    {tk : Many} (ts : tk.Sound) (C : farClear tk k eps (-(k:ℤ)) p = true) {ks : List ℕ} {hard : List W} {code : ℕ → W → (W → Bool) → Bool}
    (R : farRuns k ks hard code p = true) (mem : K ∈ ks) (m0 : 2^23 ≤ m) (first : 2^23 ≤ p.first) (m3 : k = 3 → 0xa00000 ≤ p.first)
    (m1 : p.first ≤ m) (m2 : m < p.last) (soft : bigWord K m ∉ hard) {y : W}
    (sound : ∀ f : W → Bool, code K (bigWord K m) f = true → f y = true) {V : ℝ} (N : Nearest V y)
    (hV : |V - erfcx (m*2^K/2^23)| ≤ eps/2^48*erfcx (m*2^K/2^23)) : Nearest (erfcx (m*2^K/2^23)) y := by
  obtain ⟨i1, i2, cover, okc, ok⟩ := farClear_spec ts C
  have hK' : K = k ∨ (25 ≤ k ∧ 25 ≤ K) := by omega
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, uj, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  have P : (0:ℝ) < 2^K := by positivity
  have back : erfcx (m*2^K/2^23) = farValue K m/2^K := by unfold farValue; field_simp
  by_cases skip : m ∈ u.band.skip
  · refine inside_nearest (sound _ (farRuns_spec R hu skip uh mem soft)) ?_
    have h := far_line k3 hK' okc (by omega : p.i*2^16 ≤ m+2^16) (by omega) m0 (fun h => (m3 h).trans m1)
    rw [ev_int] at h
    have s (x : ℝ) : x/2^(326+K) = x/2^326/2^K := by rw [pow_add, div_div]
    rw [back, s, s, ← sub_div, abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_sub_comm, Int.cast_natCast]
    exact h
  have back2 (v : ℝ) : (2:ℝ)^(-(K:ℤ))*(v*2^K) = v := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have ok : u.Fine (farLine k p.i) 326 ((p.i*2^16 : ℕ) : ℤ) (-(K:ℤ))
      (needOf eps 326 20 (eval (farLine k p.i) ((u.band.lo:ℤ)-((p.i*2^16 : ℕ) : ℤ))) + farSlack k) := by
    rcases hK with rfl | ⟨a, b, c⟩
    · exact ok
    · exact ok_shift uj (by omega) c ok
  have near (j : ℕ) (j1 : u.band.lo ≤ j) (j2 : j < u.band.lo+u.band.n) :=
    far_line (m := j) k3 hK' okc (by omega) (by omega) (by omega) (fun h => (m3 h).trans (by omega))
  rw [← back2 V] at N
  rw [← back2 (erfcx _), back, div_mul_cancel₀ _ P.ne']
  have le_last : m ≤ u.band.last := by unfold Band.last; omega
  refine fine_nearest ok (f := fun j => farValue K j) (e1 := ((farErr k : ℕ) : ℝ)/2^326) (e2 := (eps-0)/2^48*farValue K u.band.lo)
    near ?_ ul uh skip (.inr ⟨farValue_anti K le_last, farValue_anti K ul⟩) ?_ N
  · rw [ug]
    have n0 := near u.band.lo le_rfl (by omega)
    rw [ev_int] at n0
    exact need_room (by norm_num) (by linarith [(abs_le.mp n0).1]) (slack_room k (by exact_mod_cast e11) _)
  · have e : V*2^K - farValue K m = (V - erfcx (m*2^K/2^23))*2^K := by rw [back]; field_simp
    rw [e, abs_mul, abs_of_pos P, _root_.sub_zero]
    refine (mul_le_mul_of_nonneg_right hV P.le).trans ?_
    rw [back, mul_assoc, div_mul_cancel₀ _ P.ne']
    exact mul_le_mul_of_nonneg_left (farValue_anti K ul) (by positivity)

/-! ### From 10 on: the code -/

theorem spi_words : finite invSpi.hi ∧ finite invSpi.lo ∧ real invSpi.hi = 9465531/2^24 ∧ real invSpi.lo = -(16504393/2^49) := by
  refine ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_, ?_⟩
  · unfold real; rw [show val invSpi.hi = 9465531*2^125 by decide +kernel]; push_cast; norm_num
  · unfold real; rw [show val invSpi.lo = -(16504393*2^100) by decide +kernel]; push_cast; norm_num

theorem spi_ok : Ok invSpi := by
  obtain ⟨a, b, c, d⟩ := spi_words
  exact ⟨a, b, by rw [c, d]; norm_num [abs_of_pos]⟩

theorem spi_near : |dv invSpi - 2/√π/2| ≤ 1/5/2^48*(2/√π/2) := by
  obtain ⟨-, -, c, d⟩ := spi_words
  have k := abs_le.mp kappa_near
  have e : dv invSpi = 9465531/2^24 + -(16504393/2^49) := by change real _ + real _ = _; rw [c, d]
  have kv : (kappa:ℝ) = 357597632113414018393641866235 := by unfold kappa; norm_num
  rw [e, abs_le]
  rw [kv] at k
  generalize 2/√π = q at *
  constructor <;> norm_num at * <;> linarith [k.1, k.2]

theorem mantissa_word {a : W} {k m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (k+126)*2^23 + m) :
    ((a &&& 0x7fffff#32) ||| 0x3f800000#32).toNat = (149-23)*2^23 + m := by
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x3f800000#32).toNat = 2^23*127 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  omega

theorem exponent_word {a : W} {k m : ℕ} (k1 : k < 128) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (k+126)*2^23 + m) :
    (-((a >>> 23) - 127#32)).toInt = -(k:ℤ) := by
  have e : a >>> 23 = BitVec.ofNat 32 (k+127) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, ea]; omega
  have all : ∀ k < 128, (-((BitVec.ofNat 32 (k+127)) - 127#32)).toInt = -(k:ℤ) := by decide +kernel
  rw [e]; exact all k k1

/-- **From `2^25` on.** -/
theorem last_near {a : W} {k m : ℕ} (k0 : 25 ≤ k) (k1 : k < 128) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (k+126)*2^23 + m) :
    ∃ V, Nearest V (lastOut a) ∧ |V - erfcx (m*2^k/2^23)| ≤ ((8:ℕ):ℝ)/2^48*erfcx (m*2^k/2^23) := by
  obtain ⟨r, fm⟩ := code_real (a := (a &&& 0x7fffff#32) ||| 0x3f800000#32) (g := 23) (by omega) (by omega) m1 m2 (mantissa_word m1 m2 ea)
  obtain ⟨-, -, sh, -⟩ := spi_words
  have near := spi_near
  have q1 := factor_ge
  have q2 := factor_le
  have m1' : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2' : (m:ℝ) < 2^24 := by exact_mod_cast m2
  -- The function.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m/2^23 := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM, le_div_iff₀ (by positivity)]; linarith
  have M2 : M < 2 := by rw [hM, div_lt_iff₀ (by positivity)]; norm_num at *; linarith
  have K : (2:ℝ)^25 ≤ 2^k := pow_le_pow_right₀ (by norm_num) k0
  have X : (m:ℝ)*2^k/2^23 = M*2^k := by rw [hM]; ring
  have S := series_near 1 (x := M*2^k) (by positivity)
  rw [X, erfcx_mills]
  have s1 : series 1 (M*2^k) = 1/(2*(M*2^k)) := by simp [series, term, oddFact]; ring
  rw [s1] at S
  have x0 : (2:ℝ)^25 ≤ M*2^k := by calc (2:ℝ)^25 = 1*2^25 := (one_mul _).symm
    _ ≤ _ := by gcongr
  have T : |2*(M*2^k)*mills 2 (M*2^k) - 1| ≤ 1/2^51 := by
    have xp : 0 < M*2^k := by positivity
    generalize M*2^k = x at *
    have e : 2*x*mills 2 x - 1 = 2*x*(mills 2 x - 1/(2*x)) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2*x)]
    refine (mul_le_mul_of_nonneg_left S (by positivity)).trans ?_
    have i : x⁻¹ ≤ (2^25)⁻¹ := inv_anti₀ (by positivity) x0
    have e : 2*x*(oddFact 1/2^(1+1)*x⁻¹^(2*1+1)) = 1/2*x⁻¹^2 := by simp [oddFact]; field_simp
    rw [e]
    calc 1/2*x⁻¹^2 ≤ 1/2*((2:ℝ)^25)⁻¹^2 := by gcongr
      _ = _ := by norm_num
  -- The quotient.
  have od : Ok (DF.mk ((a &&& 0x7fffff#32) ||| 0x3f800000#32) 0x00000000#32) := ⟨fm, zero_finite, by
    dsimp only; rw [zero_real, abs_zero]; positivity⟩
  have dd : dv (DF.mk ((a &&& 0x7fffff#32) ||| 0x3f800000#32) 0x00000000#32) = M := by
    change real _ + real _ = _; rw [zero_real, add_zero, r, hM]
  obtain ⟨-, ⟨z, pz⟩, eq⟩ := df_div_pair spi_ok od (by rw [r, ← hM]; linarith)
    (by rw [r, ← hM]; norm_num at *; linarith) (by rw [sh]; norm_num [abs_of_pos]) (by rw [sh]; norm_num [abs_of_pos])
  rw [dd, sh] at eq
  change |M*dv (lastPair a) - _| ≤ _ at eq
  change Alg.Pair z (lastPair a) at pz
  unfold lastOut
  generalize lastPair a = q at *
  have sp := abs_le.mp near
  have eq := abs_le.mp eq
  norm_num [abs_of_pos] at eq
  generalize 2/√π = c at *
  have q0 : 1/4 ≤ dv q := by
    by_contra h
    have h := not_le.mp h
    have : M*dv q ≤ M*(1/4) := mul_le_mul_of_nonneg_left h.le (by linarith)
    norm_num at *; linarith
  have q3 : dv q ≤ 1 := by
    by_contra h
    have h := not_le.mp h
    have : 1*1 ≤ M*dv q := mul_le_mul M1 h.le (by norm_num) (by linarith)
    norm_num at *; linarith
  have n := scaled_nearest (k := -((a >>> 23) - 127#32)) (pair_word pz (by linarith)) (le_trans (by norm_num) q0) (by linarith)
    (by rw [exponent_word k1 m1 m2 ea]; omega) (by rw [exponent_word k1 m1 m2 ea]; omega)
  refine ⟨_, n, ?_⟩
  rw [exponent_word k1 m1 m2 ea, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have P : (0:ℝ) < 2^k := by positivity
  have v : c*mills 2 (M*2^k) = c/2*(2*(M*2^k)*mills 2 (M*2^k))/M/2^k := by field_simp
  rw [v]
  generalize 2*(M*2^k)*mills 2 (M*2^k) = τ at *
  have M0 : 0 < M := by linarith
  have T := abs_le.mp T
  rw [← sub_div, abs_div, abs_of_pos P, ← mul_div_assoc, div_le_div_iff_of_pos_right P,
    show dv q - c/2*τ/M = (M*dv q - c/2*τ)/M by field_simp, abs_div, abs_of_pos M0, ← mul_div_assoc, div_le_div_iff_of_pos_right M0]
  have a1 : c/2*(1-1/2^51) ≤ c/2*τ := mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (by linarith)
  have a2 : c/2*τ ≤ c/2*(1+1/2^51) := mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (by linarith)
  generalize c/2*τ = u at *
  generalize M*dv q = w at *
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-! ### The continued fraction -/

theorem weigh_near {c : ℕ} (c0 : 0 < c) {z : ℝ} (hz : (c:ℝ) ≤ z) (l : List ℤ) (n : ℕ) (h : l.length ≤ n+1) :
    |ev l z| ≤ weigh c l*(z/c)^n := by
  have cp : (0:ℝ) < c := by exact_mod_cast c0
  have r1 : 1 ≤ z/c := (one_le_div cp).mpr hz
  induction l generalizing n with
  | nil => simp [ev, weigh]
  | cons a l ih =>
    have p1 : 1 ≤ (z/c)^n := one_le_pow₀ r1
    have a0 : |(a:ℝ)| = (a.natAbs : ℕ) := (abs_int a)
    have t := abs_add_le (a:ℝ) (z*ev l z)
    have k : |z*ev l z| ≤ (c*weigh c l : ℕ)*(z/c)^n := by
      cases l with
      | nil => simp [ev, weigh]
      | cons b l =>
        obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by simp only [List.length_cons] at h; omega⟩
        have := ih n (by simp only [List.length_cons] at h ⊢; omega)
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ z)]
        refine (mul_le_mul_of_nonneg_left this (by linarith)).trans (le_of_eq ?_)
        rw [pow_succ]; push_cast; field_simp
    simp only [ev, weigh]
    refine t.trans ?_
    rw [a0, Nat.cast_add, add_mul]
    refine add_le_add ?_ k
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) p1

theorem ev_ge {z : ℝ} (z0 : 0 ≤ z) (l : List ℤ) (h : l.all (0 ≤ ·) = true) (n : ℕ) : ((l.getD n 0 : ℤ) : ℝ)*z^n ≤ ev l z ∧ 0 ≤ ev l z := by
  induction l generalizing n with
  | nil => simp [ev]
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    have p := mul_nonneg z0 (ih h.2 0).2
    simp only [ev]
    refine ⟨?_, by linarith⟩
    cases n with
    | zero => simp; exact p
    | succ n =>
      have := mul_le_mul_of_nonneg_left (ih h.2 n).1 z0
      rw [List.getD_cons_succ, pow_succ]
      linarith

/-- One level with exact operations. -/
noncomputable def lev (z K w : ℝ) : ℝ := (K-1/2)/(z+K/(1+w))
/-- `P` is the fraction `1+w`. -/
def Frac (P : List ℤ × List ℤ) (z w : ℝ) : Prop := 0 < ev P.1 z ∧ 0 < ev P.2 z ∧ (1+w)*ev P.2 z = ev P.1 z

theorem lev_frac {P : List ℤ × List ℤ} {z w : ℝ} {k : ℕ} (z0 : 0 < z) (k1 : 1 ≤ k) (h : Frac P z w) : Frac (levelStep k P) z (lev z k w) := by
  obtain ⟨a0, b0, e⟩ := h
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast k1
  have d : ev (levelStep k P).2 z = 2*(z*ev P.1 z + k*ev P.2 z) := by
    simp only [levelStep, ev_plus, ev_scaled, ev]; push_cast; ring
  have c : (((2*k-1 : ℕ) : ℤ) : ℝ) = 2*k-1 := by rw [Int.cast_natCast, Nat.cast_sub (by omega)]; norm_num
  have n : ev (levelStep k P).1 z = 2*(z*ev P.1 z + k*ev P.2 z) + (2*k-1)*ev P.1 z := by
    rw [← d]; simp only [levelStep, ev_plus, ev_scaled, ev]; rw [c]
  unfold Frac
  rw [d, n]
  generalize ev P.1 z = a at *
  generalize ev P.2 z = b at *
  have w0 : 0 < 1+w := pos_of_mul_pos_left (e ▸ a0) b0.le
  have D : 0 < z*a + k*b := by positivity
  refine ⟨by nlinarith, by linarith, ?_⟩
  have q : z + k/(1+w) = (z*a+k*b)/a := by rw [← e]; field_simp
  unfold lev
  rw [q]
  field_simp

/-- The eight levels with exact operations. -/
noncomputable def lev3 (z : ℝ) : ℝ := lev z (3:ℕ) (lev z (4:ℕ) (lev z (5:ℕ) (lev z (6:ℕ) (lev z (7:ℕ) (lev z (8:ℕ) 0)))))
noncomputable def lev1 (z : ℝ) : ℝ := lev z (1:ℕ) (lev z (2:ℕ) (lev3 z))

theorem ev_shift (n : ℕ) (l : List ℤ) (z : ℝ) : ev (List.replicate n 0 ++ l) z = z^n*ev l z := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append]; simp only [ev]; rw [ih]; push_cast; ring

theorem ev_seriesPoly (n : ℕ) {x : ℝ} (hx : x ≠ 0) : ev (seriesPoly n) (x^2) = (2*x^2)^n*(2*x*series (n+1) x) := by
  have t (n : ℕ) : (2*x^2)^n*(2*x*term n x) = (-1)^n*oddFact n := by
    unfold term
    have e : x^(2*n+1)*x⁻¹^(2*n+1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    calc (2*x^2)^n*(2*x*((-1)^n*(oddFact n/2^(n+1)*x⁻¹^(2*n+1)))) =
        (-1)^n*oddFact n*(2^(n+1)/2^(n+1))*(x^(2*n+1)*x⁻¹^(2*n+1)) := by rw [mul_pow, ← pow_mul, pow_succ x (2*n), pow_succ (2:ℝ) n]; ring
      _ = _ := by rw [e, div_self (by positivity)]; ring
  induction n with
  | zero =>
    have := t 0
    rw [series_succ, series, Finset.sum_range_zero, zero_add, this]
    simp [seriesPoly, ev, oddFact]
  | succ n ih =>
    have c : ev [(cond (Nat.beq ((n+1)%2) 0) 1 (-1) : ℤ)*((oddFact (n+1) : ℕ) : ℤ)] (x^2) = (-1)^(n+1)*oddFact (n+1) := by
      simp only [ev]; rw [Int.cast_mul, sign_cast]; push_cast; ring
    rw [seriesPoly, ev_plus, c, series_succ (n+1), mul_add, mul_add, t]
    simp only [ev]
    rw [ev_scaled, ih]
    push_cast; ring

theorem lev_nonneg {z w : ℝ} {k : ℕ} (z0 : 0 < z) (k1 : 1 ≤ k) (w0 : 0 ≤ w) : 0 ≤ lev z k w := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast k1
  unfold lev; exact div_nonneg (by linarith) (by positivity)
theorem lev_le {z w : ℝ} {k : ℕ} (z0 : 100 ≤ z) (k1 : 1 ≤ k) (w0 : 0 ≤ w) : lev z k w ≤ (k-1/2)/100 := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast k1
  have : 0 ≤ (k:ℝ)/(1+w) := by positivity
  unfold lev; exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
theorem lev3_nonneg {z : ℝ} (z0 : 0 < z) : 0 ≤ lev3 z :=
  lev_nonneg z0 (by decide) (lev_nonneg z0 (by decide) (lev_nonneg z0 (by decide) (lev_nonneg z0 (by decide)
    (lev_nonneg z0 (by decide) (lev_nonneg z0 (by decide) le_rfl)))))
theorem lev1_nonneg {z : ℝ} (z0 : 0 < z) : 0 ≤ lev1 z :=
  lev_nonneg z0 le_rfl (lev_nonneg z0 (by decide) (lev3_nonneg z0))
theorem lev1_le {z : ℝ} (z0 : 100 ≤ z) : lev1 z ≤ 1/200 :=
  (lev_le z0 le_rfl (lev_nonneg (by linarith) (by decide) (lev3_nonneg (by linarith)))).trans (by norm_num)

/-- **The continued fraction gives `1/(2x*mills 2 x)`.** -/
theorem frac_near {x : ℝ} (hx : 10 ≤ x) : |(1+lev1 (x^2))*(2*x*mills 2 x) - 1| ≤ 1/2^62 ∧ 0 ≤ lev1 (x^2) := by
  have xp : 0 < x := by linarith
  have z1 : 100 ≤ x^2 := by nlinarith
  obtain ⟨w, len, len2, lead, pos⟩ := level_ok
  have F : Frac levelPolys (x^2) (lev1 (x^2)) := by
    have z0 : 0 < x^2 := by positivity
    have start : Frac ([1], [1]) (x^2) 0 := by simp [Frac, ev]
    exact lev_frac z0 (by decide) (lev_frac z0 (by decide) (lev_frac z0 (by decide) (lev_frac z0 (by decide)
      (lev_frac z0 (by decide) (lev_frac z0 (by decide) (lev_frac z0 (by decide) (lev_frac z0 (by decide) start)))))))
  obtain ⟨a0, b0, e⟩ := F
  have B := (ev_ge (z := x^2) (by positivity) _ pos 8).1
  rw [lead] at B
  have L : 0 ≤ lev1 (x^2) := lev1_nonneg (by positivity)
  have L1 : lev1 (x^2) ≤ 1/10 := (lev1_le z1).trans (by norm_num)
  refine ⟨?_, L⟩
  have D := weigh_near (c := 100) (by decide) (z := x^2) (by push_cast; exact z1) levelDiff 23 (by rw [len])
  rw [levelDiff, ev_plus, ev_shift, ev_scaled, ev_scaled, ev_times, ev_seriesPoly 15 xp.ne', ← levelDiff] at D
  have S := series_near 16 xp
  have w : ((weigh 100 levelDiff : ℕ) : ℝ)*2^63 ≤ 2^15*256*100^23 := by exact_mod_cast w
  have T := level_term
  have T : (oddFact 16 : ℝ)*2^64 ≤ 200^16 := by exact_mod_cast T
  generalize ((weigh 100 levelDiff : ℕ) : ℝ) = q at *
  generalize lev1 (x^2) = v at *
  generalize ev levelPolys.1 (x^2) = A at *
  generalize ev levelPolys.2 (x^2) = b at *
  -- The partial sum.
  have s1 : |(1+v)*(2*x*series 16 x) - 1| ≤ 1/2^63 := by
    have e1 : (x^2)^15*(((2^15 : ℤ) : ℝ)*b) + ((-1 : ℤ) : ℝ)*(A*((2*x^2)^15*(2*x*series (15+1) x))) =
        -((2^15*(x^2)^15*b)*((1+v)*(2*x*series 16 x) - 1)) := by rw [← e]; push_cast; ring
    rw [e1, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2^15*(x^2)^15*b)] at D
    have d2 : q*(x^2/((100:ℕ):ℝ))^23 ≤ 2^15*(x^2)^15*b*(1/2^63) := by
      calc q*(x^2/((100:ℕ):ℝ))^23 = (q*2^63)*((x^2)^23/(100^23*2^63)) := by push_cast; rw [div_pow]; field_simp
        _ ≤ (2^15*256*100^23)*((x^2)^23/(100^23*2^63)) := by gcongr
        _ = 2^15*(x^2)^15*(256*(x^2)^8)*(1/2^63) := by field_simp
        _ ≤ _ := by gcongr; push_cast at B; exact B
    exact le_of_mul_le_mul_left (D.trans d2) (by positivity)
  have s2 : |2*x*(mills 2 x - series 16 x)| ≤ 1/2^64 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*x)]
    refine (mul_le_mul_of_nonneg_left S (by positivity)).trans ?_
    have e : x*x⁻¹ = 1 := mul_inv_cancel₀ xp.ne'
    have i : (x^2)⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) z1
    calc 2*x*((oddFact 16:ℝ)/2^(16+1)*x⁻¹^(2*16+1)) = (oddFact 16:ℝ)*(x*x⁻¹)*((x^2)⁻¹)^16/2^16 := by ring
      _ ≤ (oddFact 16:ℝ)*1*(100⁻¹)^16/2^16 := by rw [e]; gcongr
      _ = ((oddFact 16:ℝ)*2^64)*(1/(200^16*2^64)) := by ring
      _ ≤ 200^16*(1/(200^16*2^64)) := by gcongr
      _ = _ := by norm_num
  have t := abs_add_le ((1+v)*(2*x*series 16 x) - 1) ((1+v)*(2*x*(mills 2 x - series 16 x)))
  rw [show (1+v)*(2*x*series 16 x) - 1 + (1+v)*(2*x*(mills 2 x - series 16 x)) = (1+v)*(2*x*mills 2 x) - 1 by ring] at t
  have s3 : |(1+v)*(2*x*(mills 2 x - series 16 x))| ≤ 11/10*(1/2^64) := mul_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith) s2
  refine t.trans ((add_le_add s1 s3).trans ?_)
  norm_num

/-! ### The levels of the code -/

theorem half_word {w : W} {n : ℕ} (h : val w = n*2^148) : real w = (n:ℝ)/2 := by
  unfold real; rw [h]; push_cast; rw [show (2:ℝ)^149 = 2^148*2 by norm_num]; field_simp; norm_num

/-- A quotient whose denominator has a relative error. -/
theorem div_near {a b : W} {n B e : ℝ} (fa : finite a) (fb : finite b) (ra : real a = n) (n0 : 0 ≤ n) (n1 : n ≤ 8) (B0 : 1 ≤ B)
    (e0 : 0 ≤ e) (e1 : e ≤ 1/2^20) (hb : |real b - B| ≤ e*B) :
    finite (fdiv a b) ∧ |real (fdiv a b) - n/B| ≤ (e+1/2^24)*(1001/1000)*(n/B) + 1/2^140 := by
  have hb' := abs_le.mp hb
  have eB : e*B ≤ 1/2^20*B := by gcongr
  have b0 : 9/10*B ≤ real b := by norm_num at *; linarith
  have bp : 0 < real b := by linarith
  obtain ⟨f, h⟩ := div_real fa fb bp.ne' (by rw [ra, abs_of_nonneg n0, abs_of_pos bp]; norm_num at *; linarith)
  refine ⟨f, ?_⟩
  rw [ra, abs_of_pos bp] at h
  generalize real (fdiv a b) = x at *
  have Bp : 0 < B := by linarith
  -- Everything over `B`.
  have h1 : |real b*x - n| ≤ (1+1/2^20)*B*(1/2^24 * |x| + 1/2^150) := by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)); linarith
  have h2 : |(B - real b)*x| ≤ e*B * |x| := by
    rw [abs_mul, abs_sub_comm]; gcongr
  have h3 := abs_add_le (real b*x - n) ((B - real b)*x)
  rw [show real b*x - n + (B - real b)*x = B*(x - n/B) by field_simp; ring, abs_mul, abs_of_pos Bp] at h3
  have h4 : |x - n/B| ≤ (1+1/2^20)*(1/2^24 * |x| + 1/2^150) + e * |x| := by
    refine le_of_mul_le_mul_left (h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))) Bp
    ring
  have X0 : 0 ≤ n/B := by positivity
  have h5 : |x| ≤ |x - n/B| + n/B := by
    have := abs_add_le (x - n/B) (n/B)
    rwa [sub_add_cancel, abs_of_nonneg X0] at this
  generalize |x - n/B| = d at *
  have x0 := abs_nonneg x
  generalize |x| = y at *
  generalize n/B = X at *
  have ey : e*y ≤ 1/2^20*y := by gcongr
  have h6 : y ≤ (1+1/2^18)*X + 1/2^148 := by norm_num at *; linarith
  have ey : e*y ≤ e*((1+1/2^18)*X + 1/2^148) := by gcongr
  have e2 : e*((1+1/2^18)*X + 1/2^148) = (1+1/2^18)*(e*X) + e*(1/2^148) := by ring
  have eX : 0 ≤ e*X := by positivity
  rw [e2] at ey
  rw [show (e+1/2^24)*(1001/1000)*X = 1001/1000*(e*X) + 1/2^24*(1001/1000)*X by ring]
  norm_num at *; linarith

/-- One level in single precision. -/
theorem level_step {c1 c2 zh v : W} {k : ℕ} {z w : ℝ} (f1 : finite c1) (f2 : finite c2) (r1 : real c1 = k-1/2) (r2 : real c2 = k)
    (k1 : 1 ≤ k) (k8 : k ≤ 8) (fz : finite zh) (z0 : 100 ≤ z) (z1 : z ≤ 2^51) (hz : |real zh - z| ≤ 1001/1000/2^24*z)
    (fv : finite v) (w0 : 0 ≤ w) (w1 : w ≤ 1/10) (hv : |real v - w| ≤ 1/2^24) :
    finite (fdiv c1 (fadd zh (fdiv c2 (fadd 0x3f800000#32 v)))) ∧
      |real (fdiv c1 (fadd zh (fdiv c2 (fadd 0x3f800000#32 v)))) - lev z k w| ≤ 1/2^24 ∧ 0 ≤ lev z k w ∧ lev z k w ≤ 1/10 := by
  have L0 : 0 ≤ lev z k w := lev_nonneg (by linarith) k1 w0
  have L1 := lev_le z0 k1 w0
  have K1 : (1:ℝ) ≤ k := by exact_mod_cast k1
  have K8 : (k:ℝ) ≤ 8 := by exact_mod_cast k8
  have hv' := abs_le.mp hv
  -- 1+v
  obtain ⟨fs, es⟩ := add_real fin_one fv (by rw [real_one, abs_le]; constructor <;> norm_num at * <;> linarith)
  rw [real_one] at es
  generalize fadd 0x3f800000#32 v = s at *
  have es : |real s - (1+w)| ≤ 5/2/2^24*(1+w) := by
    have t := abs_add_le (real s - (1+real v)) (1+real v)
    rw [sub_add_cancel] at t
    have t2 : |1+real v| ≤ 111/100 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    have t3 : |real s| ≤ 112/100 := by norm_num [-abs_nonneg] at *; linarith
    have es := abs_le.mp (es.trans (mul_le_mul_of_nonneg_left t3 (by positivity)))
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  -- k/(1+v)
  obtain ⟨fq, eq⟩ := div_near f2 fs r2 (by linarith) K8 (by linarith) (by positivity) (by norm_num) es
  generalize fdiv c2 s = q at *
  have Q0 : 0 ≤ (k:ℝ)/(1+w) := by positivity
  have Q1 : (k:ℝ)/(1+w) ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
  unfold lev at *
  generalize (k:ℝ)/(1+w) = Q at *
  have eq := abs_le.mp (eq.trans (show _ ≤ 29/2^24 by norm_num at *; linarith))
  have hz := abs_le.mp hz
  -- z + k/(1+v)
  obtain ⟨fd, ed⟩ := add_real fz fq (by rw [abs_le]; constructor <;> norm_num at * <;> linarith)
  generalize fadd zh q = d at *
  have ed : |real d - (z+Q)| ≤ 5/2/2^24*(z+Q) := by
    have t := abs_add_le (real d - (real zh+real q)) (real zh+real q)
    rw [sub_add_cancel] at t
    have t2 : |real zh+real q| ≤ 101/100*(z+Q) := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    have t3 : |real d| ≤ 102/100*(z+Q) := by norm_num [-abs_nonneg] at *; linarith
    have ed := abs_le.mp (ed.trans (mul_le_mul_of_nonneg_left t3 (by positivity)))
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  obtain ⟨fr, er⟩ := div_near f1 fd r1 (by linarith) (by linarith) (by linarith) (by positivity) (by norm_num) ed
  have L2 : ((k:ℝ)-1/2)/(z+Q) ≤ 3/40 := L1.trans (by linarith)
  refine ⟨fr, er.trans ?_, L0, by linarith⟩
  calc (5/2/2^24+1/2^24)*(1001/1000)*(((k:ℝ)-1/2)/(z+Q)) + 1/2^140 ≤ (5/2/2^24+1/2^24)*(1001/1000)*(3/40) + 1/2^140 := by gcongr
    _ ≤ _ := by norm_num

theorem levels_near {zh : W} {z : ℝ} (fz : finite zh) (z0 : 100 ≤ z) (z1 : z ≤ 2^51) (hz : |real zh - z| ≤ 1001/1000/2^24*z) :
    finite (levels zh) ∧ |real (levels zh) - lev3 z| ≤ 1/2^24 ∧ 0 ≤ lev3 z ∧ lev3 z ≤ 1/10 := by
  have c {w : W} (n : ℕ) (h : val w = n*2^148) : real w = (n:ℝ)/2 := half_word h
  have fin (w : W) (h : w.toNat % 2^31 < 0x7f800000) : finite w := by unfold finite; rw [F_sign, F_inf]; exact h
  have step {c1 c2 v : W} {w : ℝ} (k : ℕ) (k1 : 1 ≤ k) (k8 : k ≤ 8) (f1 : c1.toNat % 2^31 < 0x7f800000) (f2 : c2.toNat % 2^31 < 0x7f800000)
      (v1 : val c1 = ((2*k-1 : ℕ) : ℤ)*2^148) (v2 : val c2 = ((2*k : ℕ) : ℤ)*2^148)
      (h : finite v ∧ |real v - w| ≤ 1/2^24 ∧ 0 ≤ w ∧ w ≤ 1/10) :=
    level_step (zh := zh) (z := z) (fin c1 f1) (fin c2 f2)
      (by rw [c _ v1, Nat.cast_sub (by omega)]; push_cast; ring) (by rw [c _ v2]; push_cast; ring) k1 k8 fz z0 z1 hz h.1 h.2.2.1 h.2.2.2 h.2.1
  have h0 : finite 0x00000000#32 ∧ |real 0x00000000#32 - 0| ≤ 1/2^24 ∧ (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1/10 :=
    ⟨fin _ (by decide), by rw [zero_real]; norm_num, le_rfl, by norm_num⟩
  have h8 := step (c1 := 0x40f00000#32) (c2 := 0x41000000#32) 8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h0
  have h7 := step (c1 := 0x40d00000#32) (c2 := 0x40e00000#32) 7 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h8
  have h6 := step (c1 := 0x40b00000#32) (c2 := 0x40c00000#32) 6 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h7
  have h5 := step (c1 := 0x40900000#32) (c2 := 0x40a00000#32) 5 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h6
  have h4 := step (c1 := 0x40600000#32) (c2 := 0x40800000#32) 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h5
  have h3 := step (c1 := 0x40200000#32) (c2 := 0x40400000#32) 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h4
  rw [levels_fold]
  exact h3

set_option maxHeartbeats 1000000 in
/-- One level on pairs. The errors are in units of `2^-48`. -/
theorem level_pair {zz v : DF} {h c : W} {H C z w η : ℝ} (fh : finite h) (fc : finite c) (rh : real h = H) (rc : real c = C)
    (H0 : 1/2 ≤ H) (H1 : H ≤ 3/2) (C0 : 1 ≤ C) (C1 : C ≤ 2) (oz : Ok zz) (dz : dv zz = z) (z0 : 100 ≤ z) (z1 : z ≤ 2^51)
    (ov : Ok v) (w0 : 0 ≤ w) (w1 : w ≤ 1/10) (hv : |dv v - w| ≤ η/2^48) (η1 : η ≤ 2^24) :
    Ok (levelPair zz h c v) ∧ |dv (levelPair zz h c v) - H/(z+C/(1+w))| ≤ (H/9 + H*η/4700)/2^48 := by
  have r1 := real_one
  have η0 : 0 ≤ η := by
    have := (abs_nonneg _).trans hv
    by_contra c
    have : η/2^48 < 0 := div_neg_of_neg_of_pos (not_le.mp c) (by positivity)
    linarith
  have hv' := abs_le.mp (hv.trans (show η/2^48 ≤ 1/2^24 by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at *; linarith))
  have word {q : W} (fq : finite q) : Ok (DF.mk q 0x00000000#32) ∧ dv (DF.mk q 0x00000000#32) = real q :=
    ⟨⟨fq, zero_finite, by dsimp only; rw [zero_real, abs_zero]; positivity⟩,
      by change real q + real _ = _; rw [zero_real, add_zero]⟩
  unfold levelPair
  -- 1+v
  have vs := ov.small
  have vp := parts_of ov
  have vb : |dv v| ≤ 101/1000 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have vh := abs_le.mp (vp.1.trans (show _ ≤ (102/1000:ℝ) by norm_num [-abs_nonneg] at *; linarith))
  have vh' : |real v.hi| ≤ 102/1000 := abs_le.mpr vh
  obtain ⟨os, t, -, -, t3, es⟩ := addf_real (r := v) (q := 0x3f800000#32) ov.hi ov.lo (vs.trans (by gcongr <;> norm_num)) fin_one
    (by rw [r1, abs_one]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [r1, abs_of_pos (by linarith : 0 < real v.hi + 1)]; norm_num [-abs_nonneg] at *; linarith)
  rw [r1, abs_of_pos (by linarith : 0 < real v.hi + 1)] at t3
  rw [r1] at es
  generalize asif_df_add_f v 0x3f800000#32 = s at *
  have hs : |dv s - (1+w)| ≤ (13/10+η)/2^48 := by
    have t := abs_add_le (dv s - (dv v + 1)) (dv v - w)
    rw [show dv s - (dv v + 1) + (dv v - w) = dv s - (1+w) by ring] at t
    refine t.trans ((add_le_add es hv).trans ?_)
    rw [add_div]
    refine add_le_add ?_ le_rfl
    norm_num [-abs_nonneg] at *; linarith
  have hs' := abs_le.mp (hs.trans (show (13/10+η)/2^48 ≤ 1/2^23 by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at *; linarith))
  have sp := parts_of os
  have ds0 : 0 < dv s := by norm_num at *; linarith
  rw [abs_of_pos ds0] at sp
  have sl := abs_le.mp sp.2
  have sum : dv s = real s.hi + real s.lo := rfl
  have sh0 : 9/10 ≤ real s.hi := by norm_num at *; linarith
  have sh1 : real s.hi ≤ 12/10 := by norm_num at *; linarith
  -- c/(1+v)
  obtain ⟨oc, dc⟩ := word fc
  rw [rc] at dc
  obtain ⟨oq, -, eq⟩ := df_div_pair oc os (by linarith) (by norm_num at *; linarith)
    (by change _ ≤ |real c|; rw [rc, abs_of_pos (by linarith)]; norm_num at *; linarith)
    (by change |real c| ≤ _; rw [rc, abs_of_pos (by linarith)]; linarith)
  rw [dc] at eq
  change _ ≤ _ * |real c| at eq
  rw [rc, abs_of_pos (by linarith : 0 < C)] at eq
  generalize asif_df_div (DF.mk c 0x00000000#32) s = q at *
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C/(1+w) := ⟨_, rfl⟩
  have wp : 0 < 1+w := by linarith
  have QC : (1+w)*Q = C := by rw [hQ]; field_simp
  have Q0 : 9/10 ≤ Q := by rw [hQ, le_div_iff₀ wp]; linarith
  have Q1 : Q ≤ C := by rw [hQ, div_le_iff₀ wp]; nlinarith
  have q9 : |dv q| ≤ 21/10 := by
    have a : 99/100 * |dv q| ≤ |dv s*dv q| := by
      rw [abs_mul, abs_of_pos ds0]; gcongr; norm_num at *; linarith
    have b := abs_add_le (dv s*dv q - C) C
    rw [sub_add_cancel, abs_of_pos (by linarith : 0 < C)] at b
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have hq : |dv q - Q| ≤ (18+21/10*η)/2^48 := by
    have a := mul_le_abs (abs_sub_comm (dv s) (1+w) ▸ hs) q9
    have b := abs_add_le (dv s*dv q - C) (((1+w) - dv s)*dv q)
    rw [show dv s*dv q - C + ((1+w) - dv s)*dv q = (1+w)*(dv q - Q) by rw [← QC]; ring, abs_mul, abs_of_pos wp] at b
    have c : 1 * |dv q - Q| ≤ (1+w) * |dv q - Q| := by gcongr; linarith
    rw [one_mul] at c
    refine c.trans (b.trans ((add_le_add eq a).trans ?_))
    rw [show (18+21/10*η)/2^48 = 18/2^48 + 21/10*(η/2^48) by ring, show (13/10+η)/2^48*(21/10) = 273/100/2^48 + 21/10*(η/2^48) by ring]
    norm_num at *; linarith
  have hq' := abs_le.mp (hq.trans (show (18+21/10*η)/2^48 ≤ 1/2^20 by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at *; linarith))
  -- z + c/(1+v)
  have Fz : Fit ((1+1/2^20)*z) zz := Fit.of_ok (B := z) oz (by rw [dz, abs_of_pos (by linarith)]) (by norm_num at *; linarith) (by linarith)
  have Fq : Fit (22/10) q := Fit.of_ok (B := 21/10) oq q9 (by norm_num) (by norm_num)
  have zq : 0 < dv zz + dv q := by rw [dz]; norm_num at *; linarith
  obtain ⟨-, ed⟩ := add_fit Fz Fq (by norm_num at *; linarith) (by norm_num at *; linarith)
  obtain ⟨y, py⟩ := add_pair Fz Fq (by norm_num at *; linarith) (by rw [abs_of_pos zq, dz]; norm_num at *; linarith)
  rw [dz] at ed
  have od := (ok_of_pair py).1
  generalize asif_df_add zz q = d at *
  obtain ⟨D, hD⟩ : ∃ D, D = z+Q := ⟨_, rfl⟩
  have hd : |dv d - D| ≤ (4*D + 21/10*η)/2^48 := by
    have b := abs_add_le (dv d - (z + dv q)) (dv q - Q)
    rw [show dv d - (z + dv q) + (dv q - Q) = dv d - D by rw [hD]; ring] at b
    refine b.trans ((add_le_add ed hq).trans ?_)
    rw [show (18+21/10*η)/2^48 = 18/2^48 + 21/10*(η/2^48) by ring, show (4*D+21/10*η)/2^48 = 4*D/2^48 + 21/10*(η/2^48) by ring, hD]
    norm_num at *; linarith
  have D0 : 100 ≤ D := by rw [hD]; linarith
  have hd' := abs_le.mp (hd.trans (show _ ≤ 1/2^20*D by
    rw [show (4*D+21/10*η)/2^48 = 4*D/2^48 + 21/10*(η/2^48) by ring]
    have : η/2^48 ≤ 1/2^24 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at *; linarith
    norm_num at *; linarith))
  have dp := parts_of od
  have dd0 : 0 < dv d := by norm_num at *; linarith
  rw [abs_of_pos dd0] at dp
  have dl := abs_le.mp dp.2
  have sum : dv d = real d.hi + real d.lo := rfl
  have D1 : D ≤ 2^51+2 := by rw [hD]; linarith
  -- h/(z + c/(1+v))
  obtain ⟨oh, dh⟩ := word fh
  rw [rh] at dh
  obtain ⟨oo, -, eo⟩ := df_div_pair oh od (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by change _ ≤ |real h|; rw [rh, abs_of_pos (by linarith)]; norm_num at *; linarith)
    (by change |real h| ≤ _; rw [rh, abs_of_pos (by linarith)]; linarith)
  refine ⟨oo, ?_⟩
  rw [dh] at eo
  change _ ≤ _ * |real h| at eo
  rw [rh, abs_of_pos (by linarith : 0 < H)] at eo
  generalize asif_df_div (DF.mk h 0x00000000#32) d = o at *
  rw [← hQ, ← hD]
  have Dp : 0 < D := by linarith
  -- `D*o` is near `H`.
  have ob : D * |dv o| ≤ 101/100*H := by
    have dD : 999/1000*D ≤ dv d := by linarith [hd'.1]
    have a : 999/1000*D * |dv o| ≤ |dv d*dv o| := by
      rw [abs_mul, abs_of_pos dd0]; gcongr
    have b := abs_add_le (dv d*dv o - H) H
    rw [sub_add_cancel, abs_of_pos (by linarith : 0 < H)] at b
    rw [mul_assoc] at a
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have key : D*(D * |dv o - H/D|) ≤ D*((7+1/2^5)/2^48*H) + (4*D+21/10*η)/2^48*(101/100*H) := by
    have b := abs_add_le (dv d*dv o - H) ((D - dv d)*dv o)
    rw [show dv d*dv o - H + (D - dv d)*dv o = D*(dv o - H/D) by field_simp; ring, abs_mul, abs_of_pos Dp] at b
    have a : D * |(D - dv d)*dv o| ≤ (4*D+21/10*η)/2^48*(101/100*H) := by
      rw [abs_mul, abs_sub_comm]
      calc D*(|dv d - D| * |dv o|) = |dv d - D| * (D * |dv o|) := by ring
        _ ≤ _ := mul_le_mul hd ob (by positivity) ((abs_nonneg _).trans hd)
    have c := mul_le_mul_of_nonneg_left b Dp.le
    rw [mul_add] at c
    refine c.trans (add_le_add (mul_le_mul_of_nonneg_left (eo.trans (le_of_eq (by norm_num))) Dp.le) a)
  have Hη : 0 ≤ H*η := by positivity
  have p1 : 100*(D*H) ≤ D*(D*H) := by gcongr
  have p2 : 100*100*(H*η) ≤ D*D*(H*η) := by gcongr
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < D*D)
  calc D*D * |dv o - H/D| = D*(D * |dv o - H/D|) := by ring
    _ ≤ _ := key
    _ = 1/2^48*((7+1/2^5+4*(101/100))*(D*H) + 21/10*(101/100)*(H*η)) := by ring
    _ ≤ 1/2^48*(1/9*(D*(D*H)) + 1/4700*(D*D*(H*η))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have Hη : 0 ≤ D*H := by positivity
      linarith
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The continued fraction from 10 to `2^25`. -/
theorem frac_value {a : W} (fa : finite a) (x0 : 10 ≤ real a) (x1 : real a < 2^25) :
    Ok (fracPair a) ∧ |dv (fracPair a) - erfcx (real a)| ≤ ((11:ℕ):ℝ)/2^48*erfcx (real a) ∧
      1/2^28 ≤ erfcx (real a) ∧ erfcx (real a) ≤ 1 := by
  have xp : 0 < real a := by linarith
  have r1 := real_one
  obtain ⟨z, hz⟩ : ∃ z, z = real a^2 := ⟨_, rfl⟩
  have z0 : 100 ≤ z := by rw [hz]; nlinarith
  have z1 : z ≤ 2^50 := by
    rw [hz]; calc real a^2 ≤ (2^25)^2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨T, L0⟩ := frac_near x0
  have L1 := lev1_le z0
  rw [← hz] at T L0
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [← pow_two, ← hz, abs_of_pos (by linarith)]; norm_num at *; linarith)
  obtain ⟨oz, dz⟩ := Asin.prod_ok fa fa f2 (le_trans (by norm_num) x0) (le_trans (by norm_num) x0)
  rw [← pow_two, ← hz] at dz
  have zp := parts_of oz
  rw [dz, abs_of_pos (by linarith : 0 < z)] at zp
  have zl := abs_le.mp (oz.small.trans (mul_le_mul_of_nonneg_left zp.1 (by positivity)))
  have zs : z = real (asif_df_2prod a a).hi + real (asif_df_2prod a a).lo := dz.symm
  have zh : |real (asif_df_2prod a a).hi - z| ≤ 1001/1000/2^24*z := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  obtain ⟨f3, e3, l0, l1⟩ := levels_near oz.hi z0 (z1.trans (by norm_num)) zh
  -- The two levels on pairs.
  have c1 : real 0x3fc00000#32 = 3/2 := by
    have := half_word (w := 0x3fc00000#32) (n := 3) (by decide +kernel); rw [this]; norm_num
  have c2 : real 0x40000000#32 = 2 := by
    have := half_word (w := 0x40000000#32) (n := 4) (by decide +kernel); rw [this]; norm_num
  have c3 : real 0x3f000000#32 = 1/2 := by
    have := half_word (w := 0x3f000000#32) (n := 1) (by decide +kernel); rw [this]; norm_num
  have fin (w : W) (h : w.toNat % 2^31 < 0x7f800000) : finite w := by unfold finite; rw [F_sign, F_inf]; exact h
  have o3 : Ok (DF.mk (levels (asif_df_2prod a a).hi) 0x00000000#32) := ⟨f3, zero_finite, by
    dsimp only; rw [zero_real, abs_zero]; positivity⟩
  have d3 : dv (DF.mk (levels (asif_df_2prod a a).hi) 0x00000000#32) = real (levels (asif_df_2prod a a).hi) := by
    change real _ + real _ = _; rw [zero_real, add_zero]
  obtain ⟨o2, e2⟩ := level_pair (h := 0x3fc00000#32) (c := 0x40000000#32) (H := 3/2) (C := 2) (η := 2^24) (fin _ (by decide)) (fin _ (by decide)) c1 c2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) oz dz z0 (z1.trans (by norm_num)) o3 l0 l1
    (by rw [d3]; refine e3.trans (by norm_num)) le_rfl
  have w2 : lev z (2:ℕ) (lev3 z) = 3/2/(z+2/(1+lev3 z)) := by unfold lev; push_cast; norm_num
  rw [← w2] at e2
  have m0 : 0 ≤ lev z (2:ℕ) (lev3 z) := lev_nonneg (by linarith) (by decide) l0
  have m1 : lev z (2:ℕ) (lev3 z) ≤ 1/10 := (lev_le z0 (by decide) l0).trans (by norm_num)
  obtain ⟨o1, e1⟩ := level_pair (h := 0x3f000000#32) (c := 0x3f800000#32) (H := 1/2) (C := 1) (η := 5355) (fin _ (by decide)) fin_one c3 r1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) oz dz z0 (z1.trans (by norm_num)) o2 m0 m1
    (e2.trans (by norm_num)) (by norm_num)
  have w1 : lev1 z = 1/2/(z+1/(1+lev z (2:ℕ) (lev3 z))) := by unfold lev1; rw [lev]; push_cast; norm_num
  rw [← w1] at e1
  have e1 : |dv (levelPair (asif_df_2prod a a) 0x3f000000#32 0x3f800000#32 (levelPair (asif_df_2prod a a) 0x3fc00000#32 0x40000000#32
      (DF.mk (levels (asif_df_2prod a a).hi) 0x00000000#32))) - lev1 z| ≤ 63/100/2^48 := e1.trans (by norm_num)
  unfold fracPair fracDen
  generalize levelPair (asif_df_2prod a a) 0x3f000000#32 0x3f800000#32 (levelPair (asif_df_2prod a a) 0x3fc00000#32 0x40000000#32
      (DF.mk (levels (asif_df_2prod a a).hi) 0x00000000#32)) = v at *
  clear zp zl zs zh e3 l0 l1 o3 d3 o2 e2 w2 m0 m1 w1 f3 f2 oz dz c1 c2 c3
  generalize lev1 z = w at *
  -- 1+v
  have e1' := abs_le.mp e1
  have vp := parts_of o1
  have vb : |dv v| ≤ 51/10000 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have vh := vp.1.trans (show _ ≤ (52/10000:ℝ) by norm_num [-abs_nonneg] at *; linarith)
  have vh' := abs_le.mp vh
  obtain ⟨os, t, -, -, t3, es⟩ := addf_real (r := v) (q := 0x3f800000#32) o1.hi o1.lo (o1.small.trans (by gcongr <;> norm_num)) fin_one
    (by rw [r1, abs_one]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [r1, abs_of_pos (by linarith : 0 < real v.hi + 1)]; norm_num [-abs_nonneg] at *; linarith)
  rw [r1, abs_of_pos (by linarith : 0 < real v.hi + 1)] at t3
  rw [r1] at es
  have vs := o1.small
  generalize asif_df_add_f v 0x3f800000#32 = s at *
  have hs : |dv s - (1+w)| ≤ 1645/1000/2^48 := by
    have t := abs_add_le (dv s - (dv v + 1)) (dv v - w)
    rw [show dv s - (dv v + 1) + (dv v - w) = dv s - (1+w) by ring] at t
    refine t.trans ((add_le_add es e1).trans ?_)
    norm_num [-abs_nonneg] at *; linarith
  have hs' := abs_le.mp hs
  have ds0 : 0 < dv s := by norm_num at *; linarith
  have sp := parts_of os
  rw [abs_of_pos ds0] at sp
  have sh := abs_le.mp sp.1
  have sl := abs_le.mp sp.2
  have sum : dv s = real s.hi + real s.lo := rfl
  have sh0 : 99/100 ≤ real s.hi := by norm_num at *; linarith
  have sh1 : real s.hi ≤ (1+w)*(1+1/2^20) := by norm_num at *; linarith
  -- x*(1+v)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = real a*(1+w) := ⟨_, rfl⟩
  have P0 : 0 < real s.hi*real a := by positivity
  have P1 : real s.hi*real a ≤ (1+1/2^20)*Y := by
    rw [hY]; calc real s.hi*real a ≤ (1+w)*(1+1/2^20)*real a := by gcongr
      _ = _ := by ring
  have P2 : 99/10 ≤ real s.hi*real a := by calc (99:ℝ)/10 = 99/100*10 := by norm_num
    _ ≤ _ := by gcongr
  have Y0 : 10 ≤ Y := by rw [hY]; nlinarith
  have Y1 : Y ≤ 2^26 := by
    rw [hY]; calc real a*(1+w) ≤ 2^25*2 := by gcongr; linarith
      _ = _ := by norm_num
  obtain ⟨⟨y, py⟩, dh, ed⟩ := mulf_real os fa (by rw [abs_of_pos P0]; norm_num at *; linarith) (by rw [abs_of_pos P0]; norm_num at *; linarith)
  rw [abs_of_pos P0] at dh ed
  have od := (ok_of_pair py).1
  generalize asif_df_mul_f s (a) = d at *
  have hd : |dv d - Y| ≤ 3646/1000/2^48*Y := by
    have t := abs_add_le (dv d - dv s*real a) ((dv s - (1+w))*real a)
    rw [show dv d - dv s*real a + (dv s - (1+w))*real a = dv d - Y by rw [hY]; ring, abs_mul, abs_of_pos xp] at t
    have k1 : |dv s - (1+w)| * real a ≤ 1645/1000/2^48*real a := by gcongr
    have k2 : real a ≤ Y := by rw [hY]; nlinarith
    refine t.trans ((add_le_add ed k1).trans ?_)
    norm_num at *; linarith
  have hd' := abs_le.mp hd
  have dh' := abs_le.mp dh
  have dp0 : 0 < dv d := by norm_num at *; linarith
  -- The quotient.
  have S0 : 5641/10000 ≤ dv invSpi := by
    obtain ⟨-, -, c1, c2⟩ := spi_words
    change _ ≤ real _ + real _
    rw [c1, c2]; norm_num
  obtain ⟨-, -, sh, -⟩ := spi_words
  obtain ⟨oq, -, eq⟩ := df_div_pair spi_ok od (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by rw [sh]; norm_num [abs_of_pos]) (by rw [sh]; norm_num [abs_of_pos])
  rw [sh, abs_of_pos (by norm_num : (0:ℝ) < 9465531/2^24)] at eq
  generalize asif_df_div invSpi d = q at *
  have near := spi_near
  have q1 := factor_ge
  have q2 := factor_le
  have E : erfcx (real a)*Y = 2/√π/2*((1+w)*(2*real a*mills 2 (real a))) := by rw [erfcx_mills, hY]; ring
  have E0 := erfcx_pos (real a)
  generalize (1+w)*(2*real a*mills 2 (real a)) = τ at *
  generalize erfcx (real a) = R at *
  generalize 2/√π = c at *
  have n' := abs_le.mp near
  have T := abs_le.mp T
  have a1 : c/2*(1-1/2^62) ≤ c/2*τ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a2 : c/2*τ ≤ c/2*(1+1/2^62) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [← E] at a1 a2
  have Yq : Y * |dv q| ≤ 1001/1000*(c/2) := by
    have a : 9999/10000*(Y * |dv q|) ≤ |dv d*dv q| := by
      rw [abs_mul, abs_of_pos dp0, ← mul_assoc]; gcongr; norm_num at *; linarith
    have b := abs_add_le (dv d*dv q - dv invSpi) (dv invSpi)
    rw [sub_add_cancel, abs_of_pos (show 0 < dv invSpi by norm_num at *; linarith)] at b
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have key : Y * |dv q - R| ≤ 109/10/2^48*(c/2) := by
    have a : |(Y - dv d)*dv q| ≤ 3646/1000/2^48*(1001/1000*(c/2)) := by
      rw [abs_mul, abs_sub_comm]
      calc |dv d - Y| * |dv q| ≤ 3646/1000/2^48*Y * |dv q| := by gcongr
        _ = 3646/1000/2^48*(Y * |dv q|) := by ring
        _ ≤ _ := by gcongr
    have a' := abs_le.mp a
    have eq' := abs_le.mp eq
    have ay : Y * |dv q - R| = |Y*(dv q - R)| := by rw [abs_mul, abs_of_pos (by linarith : 0 < Y)]
    rw [ay, show Y*(dv q - R) = (dv d*dv q - dv invSpi) + (Y - dv d)*dv q + (dv invSpi - R*Y) by ring, abs_le]
    clear a eq hd ed es e1 hs near Yq E
    generalize (Y - dv d)*dv q = u at *
    generalize dv d*dv q = u' at *
    generalize R*Y = u'' at *
    constructor <;> norm_num at * <;> linarith [a'.1, a'.2, eq'.1, eq'.2, n'.1, n'.2]
  have err : |dv q - R| ≤ ((11:ℕ):ℝ)/2^48*R := by
    refine le_of_mul_le_mul_left (key.trans ?_) (by linarith : 0 < Y)
    rw [show Y*(((11:ℕ):ℝ)/2^48*R) = 11/2^48*(R*Y) by push_cast; ring]
    norm_num at *; linarith
  have Rl : 1/2^28 ≤ R := by
    by_contra h
    have h := not_le.mp h
    have : R*Y ≤ 1/2^28*2^26 := by gcongr
    norm_num at *; linarith
  have Rh : R ≤ 1 := by
    by_contra h
    have h := not_le.mp h
    have : 1*10 ≤ R*Y := by gcongr
    norm_num at *; linarith
  exact ⟨oq, err, Rl, Rh⟩

/-- **From 10 to `2^25`.** -/
theorem frac_code {a : W} (fa : finite a) (x0 : 10 ≤ real a) (x1 : real a < 2^25) :
    ∃ V, Nearest V (fadd (fracPair a).hi (fracPair a).lo) ∧ |V - erfcx (real a)| ≤ ((11:ℕ):ℝ)/2^48*erfcx (real a) := by
  obtain ⟨oq, err, Rl, Rh⟩ := frac_value fa x0 x1
  have err' := abs_le.mp err
  exact ⟨_, sum_nearest oq.hi oq.lo (by norm_num at *; linarith), err⟩

theorem far_scale (K : ℕ) : (3 ≤ K ∧ K ≤ 127) → ∃ k ∈ farList, (K = k ∨ (k = 25 ∧ 25 ≤ K ∧ K ≤ 124)) ∧ K ∈ farExps k ∧
    3 ≤ k ∧ Nat.blt k 25 = Nat.blt K 25 := by
  intro ⟨a, b⟩
  have all : ∀ K < 128, 3 ≤ K → (Nat.ble K 124 && Nat.ble 25 K && (farExps 25).contains K || farList.contains K && (farExps K).contains K) = true := by
    decide +kernel
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, List.contains_iff_mem, and_assoc] at all
  rcases all K (by omega) a with ⟨c, d, e⟩ | ⟨c, d⟩
  · refine ⟨25, by decide, .inr ⟨rfl, d, c⟩, e, by decide, ?_⟩
    rw [show Nat.blt K 25 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega]; rfl
  · exact ⟨K, c, .inl rfl, d, a, rfl⟩

theorem far_starts : ∀ k ∈ farList, ∀ j ∈ farGroups k, ((farPatches j).all fun p => Nat.ble (farFirst k) p.first) = true := by
  decide +kernel

/-- **Inputs from 10 on.** -/
theorem far_nearest {x : W} (lo : 0x41200000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (tab : x ∉ hardAbs false) :
    Nearest (erfcx (real x)) (main false x x) := by
  obtain ⟨K, hK⟩ : ∃ K, K = x.toNat/2^23 - 127 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  have m1 : 2^23 ≤ m := by omega
  have m2 : m < 2^24 := by omega
  have ea : x.toNat = (K+126)*2^23 + m := by omega
  have K3 : 3 ≤ K := by omega
  have K127 : K ≤ 127 := by omega
  have r : real x = m*2^K/2^23 := by
    rw [(Atan.real_code (a := x) (b := K+127) (m := m) (by omega) (by omega) (by omega) (by omega)).2, pow_add,
      show (2:ℝ)^150 = 2^127*2^23 by norm_num]
    field_simp
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have w : bigWord K m = x := by
    apply BitVec.eq_of_toNat_eq
    unfold bigWord
    rw [BitVec.toNat_ofNat, ← ea, Nat.mod_eq_of_lt x.isLt]
  obtain ⟨k, mem, rel, exps, k3, cmp⟩ := far_scale K ⟨K3, K127⟩
  obtain ⟨cover, groups⟩ := far_cover k mem
  have start : farFirst k ≤ m := by
    unfold farFirst
    by_cases c : k = 3
    · subst c; change 0xa00000 ≤ m; omega
    · rw [show Nat.beq k 3 = false by rw [Bool.eq_false_iff]; intro h; exact c (Nat.beq_eq.mp h)]; exact m1
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover start m2
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, jn⟩ := groups j hj
  obtain ⟨tk, ts, C⟩ := AsIf.Erfcx.farClears_spec (far_clears j jn) hp
  have R := List.all_eq_true.mp (far_runs j jn) p hp
  have F0 := Nat.ble_eq.mp (List.all_eq_true.mp (far_starts k mem j hj) p hp)
  rw [sk] at C R
  rw [Bool.and_eq_true] at C
  have first : 2^23 ≤ p.first := le_trans (by unfold farFirst; cases Nat.beq k 3 <;> decide) F0
  have m3 : k = 3 → 0xa00000 ≤ p.first := fun h => by subst h; exact F0
  have e11 : farEps k ≤ 11 := by unfold farEps; cases Nat.blt k 25 <;> decide
  -- The code.
  have code : (∃ V, Nearest V (main false x x) ∧ |V - erfcx (real x)| ≤ ((farEps k : ℕ) : ℝ)/2^48*erfcx (real x)) ∧
      ∀ f : W → Bool, farF K x f = true → f (main false x x) = true := by
    unfold farEps farF
    rw [cmp]
    by_cases c : K < 25
    · rw [Nat.blt_eq.mpr c, Bool.cond_true, main_frac lo (by omega)]
      refine ⟨frac_code fx ?_ ?_, fun f h => ?_⟩
      · have t : real 0x41200000#32 = 10 := by
          have := half_word (w := 0x41200000#32) (n := 20) (by decide +kernel); rw [this]; norm_num
        rw [← t, Atan.real_of_code (by decide), Atan.real_of_code (by omega)]
        have : Grid.value F.n (0x41200000#32 : W).toNat ≤ Grid.value F.n x.toNat := value_le.mpr lo
        have : (Grid.value F.n (0x41200000#32 : W).toNat : ℝ) ≤ Grid.value F.n x.toNat := by exact_mod_cast this
        gcongr
      · rw [r, div_lt_iff₀ (by positivity)]
        have : (m:ℝ) < 2^24 := by exact_mod_cast m2
        calc (m:ℝ)*2^K < 2^24*2^K := by gcongr
          _ ≤ 2^24*2^24 := by gcongr; norm_num; omega
          _ = _ := by norm_num
      · rwa [Bool.cond_true, fracF_eq] at h
    · rw [show Nat.blt K 25 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact c, Bool.cond_false, main_last (by omega)]
      refine ⟨?_, fun f h => ?_⟩
      · rw [r]; exact last_near (by omega) (by omega) m1 m2 ea
      · rw [Bool.cond_false] at h; exact lastF_sound h
  obtain ⟨⟨V, N, hV⟩, sound⟩ := code
  rw [r] at hV ⊢
  exact far_patch k3 rel e11 ts C.2 R exps m1 first m3 p1 p2 (by rw [w]; exact tab) (fun f h => by rw [w] at h; exact sound f h) N hV

/-! ### The assembly -/

theorem near_mem (g : ℕ) (h1 : g < 50) (h0 : 28 ≤ g) : (0, g) ∈ nearScales := by interval_cases g <;> decide +kernel

theorem ends_low (neg : Bool) {b g m : ℕ} (hb : b < 3) (h1 : 2^23 ≤ m) (h2 : m < 2^24) : nearFirst b g ≤ m ∧ m < nearLast neg b g := by
  obtain ⟨f, l⟩ := near_ends neg b g (by omega)
  have : Nat.beq b 3 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
  rw [f, l, this, Bool.cond_false]; exact ⟨h1, h2⟩
theorem ends_mid (neg : Bool) {m : ℕ} (h1 : 2^23 ≤ m) (h2 : m < 3*2^22) : nearFirst 3 23 ≤ m ∧ m < nearLast neg 3 23 := by
  obtain ⟨f, l⟩ := near_ends neg 3 23 (by omega)
  rw [f, l, show Nat.beq 3 3 = true from rfl, Bool.cond_true]; exact ⟨h1, h2⟩
theorem ends_high (neg : Bool) : (nearFirst 4 20 = 8388608 ∧ nearLast neg 4 20 = cond neg 9838175 10485760) ∧
    (nearFirst 4 21 = 8388608 ∧ nearLast neg 4 21 = 16777216) ∧ (nearFirst 4 22 = 8388608 ∧ nearLast neg 4 22 = 16777216) ∧
    nearFirst 4 23 = 12582912 ∧ nearLast neg 4 23 = 16777216 := by cases neg <;> decide

/-- **Inputs below 10 and above -9.4.** -/
theorem small_nearest {neg : Bool} {a x : W} (lo : 0x32800000 ≤ a.toNat) (hi : a.toNat < cond neg 0x41166666 0x41200000)
    (fx : finite x) (rx : real x = cond neg (-real a) (real a)) (wx : withSign neg a = x) (tab : a ∉ hardAbs neg) :
    Nearest (value neg (real a)) (main neg x a) := by
  have hi' : a.toNat < 0x41200000 := by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at hi <;> omega
  have go (b g m : ℕ) (t : (b, g) ∈ nearScales) (h : nearFirst b g ≤ m ∧ m < nearLast neg b g) (ea : a.toNat = (149-g)*2^23 + m) :
      Nearest (value neg (real a)) (main neg x a) := near_nearest t h.1 h.2 ea fx rx wx tab
  obtain ⟨e0, e1, e2, e3⟩ := ends_high neg
  rcases (show a.toNat < 0x3d800000 ∨ (0x3d800000 ≤ a.toNat ∧ a.toNat < 0x3e000000) ∨ (0x3e000000 ≤ a.toNat ∧ a.toNat < 0x3e800000) ∨
      (0x3e800000 ≤ a.toNat ∧ a.toNat < 0x3f000000) ∨ (0x3f000000 ≤ a.toNat ∧ a.toNat < 0x3f800000) ∨
      (0x3f800000 ≤ a.toNat ∧ a.toNat < 0x3fc00000) ∨ (0x3fc00000 ≤ a.toNat ∧ a.toNat < 0x40000000) ∨
      (0x40000000 ≤ a.toNat ∧ a.toNat < 0x40800000) ∨ (0x40800000 ≤ a.toNat ∧ a.toNat < 0x41000000) ∨ 0x41000000 ≤ a.toNat by omega)
    with h | h | h | h | h | h | h | h | h | h
  · exact go 0 (150 - a.toNat/2^23) (2^23 + a.toNat%2^23) (near_mem _ (by omega) (by omega)) (ends_low neg (by decide) (by omega) (by omega)) (by omega)
  · exact go 1 27 (a.toNat - 122*2^23) (by decide +kernel) (ends_low neg (by decide) (by omega) (by omega)) (by omega)
  · exact go 1 26 (a.toNat - 123*2^23) (by decide +kernel) (ends_low neg (by decide) (by omega) (by omega)) (by omega)
  · exact go 1 25 (a.toNat - 124*2^23) (by decide +kernel) (ends_low neg (by decide) (by omega) (by omega)) (by omega)
  · exact go 2 24 (a.toNat - 125*2^23) (by decide +kernel) (ends_low neg (by decide) (by omega) (by omega)) (by omega)
  · exact go 3 23 (a.toNat - 126*2^23) (by decide +kernel) (ends_mid neg (by omega) (by omega)) (by omega)
  · exact go 4 23 (a.toNat - 126*2^23) (by decide +kernel) ⟨by rw [e3.1]; omega, by rw [e3.2]; omega⟩ (by omega)
  · exact go 4 22 (a.toNat - 127*2^23) (by decide +kernel) ⟨by rw [e2.1]; omega, by rw [e2.2]; omega⟩ (by omega)
  · exact go 4 21 (a.toNat - 128*2^23) (by decide +kernel) ⟨by rw [e1.1]; omega, by rw [e1.2]; omega⟩ (by omega)
  · cases neg
    · exact go 4 20 (a.toNat - 129*2^23) (by decide +kernel) ⟨by rw [e0.1]; omega, by rw [e0.2, Bool.cond_false]; omega⟩ (by omega)
    · rcases Nat.lt_or_ge (a.toNat - 129*2^23) 9838175 with c | c
      · exact go 4 20 (a.toNat - 129*2^23) (by decide +kernel) ⟨by rw [e0.1]; omega, by rw [e0.2, Bool.cond_true]; exact c⟩ (by omega)
      · exact over_nearest (m := a.toNat - 129*2^23) (by unfold overFrom; exact c) hi' (by omega)

theorem one_nearest' {x : ℝ} (h : |x| < 1/2^26) : Nearest (erfcx x) 0x3f800000#32 := by
  have b : |erf x| ≤ 6/10/2^25 := by
    have e : |erf x| = erf |x| := by
      rcases le_total 0 x with c | c
      · rw [abs_of_nonneg c, abs_of_nonneg (erf_zero ▸ erf_strictMono.monotone c)]
      · rw [abs_of_nonpos c, erf_neg, abs_of_nonpos (erf_zero ▸ erf_strictMono.monotone c)]
    rw [e]
    have a0 := abs_nonneg x
    have l := (abs_le.mp (erf_linear a0)).2
    have k := factor_le
    have k0 := factor_ge
    have cube : |x|^3/3 ≤ |x| * (1/100) := by
      have : |x|^2 ≤ 1/100 := by
        calc |x|^2 ≤ (1/2^26)^2 := by gcongr
          _ ≤ _ := by norm_num
      nlinarith
    have m1 : 2/√π*(|x|^3/3) ≤ 1.15*(|x| * (1/100)) := mul_le_mul k cube (by positivity) (by norm_num)
    have m2 : 2/√π*|x| ≤ 1.15*|x| := mul_le_mul_of_nonneg_right k a0
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨c1, c2, -, -⟩ := AsIfReal.Erfcf.word_cuts
  have b := abs_le.mp b
  have sq : x^2 ≤ 1/2^52 := by
    rw [← sq_abs]
    calc |x|^2 ≤ (1/2^26)^2 := by gcongr
      _ = _ := by norm_num
  have X0 : 1 ≤ exp (x^2) := one_le_exp (by positivity)
  have X1 : exp (x^2) ≤ 1 + 1/2^51 := by
    have g := (abs_le.mp (growth_near (z := x^2) (by positivity) (sq.trans (by norm_num)))).1
    have z0 : 0 ≤ x^2 := by positivity
    have b1 : x^2*(1 + x^2*(1/2 + x^2*(1/6 + x^2/24))) ≤ 1/2^52*(1 + 1/2^52*(1/2 + 1/2^52*(1/6 + 1/2^52/24))) := by gcongr
    have b2 : (x^2)^5/119 ≤ (1/2^52)^5/119 := by gcongr
    norm_num at *; linarith
  have e : erfcx x = exp (x^2)*(1 - erf x) := rfl
  rw [e]
  generalize exp (x^2) = X at *
  generalize erf x = r at *
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [c1]
    have : 1*(1-r) ≤ X*(1-r) := mul_le_mul_of_nonneg_right X0 (by norm_num at *; linarith)
    norm_num at *; linarith
  · rw [c2]
    have : X*(1-r) ≤ (1+1/2^51)*(1+6/10/2^25) := mul_le_mul X1 (by linarith) (by norm_num at *; linarith) (by norm_num)
    norm_num at *; linarith

theorem table_near : ASIF_HARD_ERFCX.map (fun l => (at1 l 0#32, at1 l 1#32)) = [(0x3e723653#32, 0x3f47cc43#32), (0x3f3a8ed5#32, 0x3f03ce3d#32),
    (0x3f704786#32, 0x3ee3d215#32), (0x3f8fce4e#32, 0x3ecac84d#32), (0x3febd466#32, 0x3e8bf17d#32), (0x40322af2#32, 0x3e4423bf#32),
    (0x40576047#32, 0x3e24ed83#32), (0x40d1ea77#32, 0x3dae295d#32), (0x41016f41#32, 0x3d8dc3b9#32), (0x419972ac#32, 0x3cf0a21f#32),
    (0x4a1d88b1#32, 0x346ab5a7#32), (0x4a4ecf8b#32, 0x3432c90d#32), (0x4a7a083a#32, 0x3413e141#32), (0xbe925671#32, 0x3fb67ff7#32),
    (0xc003ef23#32, 0x430bea17#32), (0xc0c7d8c1#32, 0x5c1a3a24#32), (0xc0ce56a8#32, 0x5dfd2b58#32), (0xc0edeed2#32, 0x67d8b906#32),
    (0xc0f3f19d#32, 0x69e5370b#32), (0xc113d26a#32, 0x7d8d68be#32), (0xc1157561#32, 0x7eec79d1#32)] := by decide +kernel

theorem hard_big {k v m : ℕ} {x y : W} (h : farAt k v m y = true) (k3 : 3 ≤ k) (k1 : k ≤ 127) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (m3 : k = 3 → 0xa00000 ≤ m) (ea : x.toNat = (k+126)*2^23 + m) : Nearest (erfcx (real x)) y := by
  obtain ⟨i1, i2, ok, ins⟩ := farAt_spec h
  have r : real x = m*2^k/2^23 := by
    rw [(Atan.real_code (a := x) (b := k+127) (m := m) (by omega) (by omega) (by omega) (by omega)).2, pow_add,
      show (2:ℝ)^150 = 2^127*2^23 by norm_num]
    field_simp
  have L := far_line k3 (.inl rfl) ok i1 i2 m1 m3
  have P : (0:ℝ) < 2^k := by positivity
  have back : erfcx (m*2^k/2^23) = farValue k m/2^k := by unfold farValue; field_simp
  rw [r]
  refine inside_nearest ins ?_
  rw [ev_int] at L
  have s (x : ℝ) : x/2^(326+k) = x/2^326/2^k := by rw [pow_add, div_div]
  rw [back, s, s, ← sub_div, abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_sub_comm, Int.cast_natCast]
  exact L

theorem hard_nearest {l : List W} (hl : l ∈ ASIF_HARD_ERFCX) : Nearest (erfcx (real (at1 l 0#32))) (at1 l 1#32) := by
  have near := hard_near
  have far := hard_far
  simp only [Bool.and_eq_true] at near far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := near
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := far
  have mem := List.mem_map_of_mem (f := fun l => (at1 l 0#32, at1 l 1#32)) hl
  rw [table_near] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h.1, h.2]
  · exact hard_word h1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word n8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem main_nearest {x : W} (lo : 0x32800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x41166666) (tab : x ∉ ASIF_HARD_ERFCX.map fun l => at1 l 0#32) :
    Nearest (erfcx (real x)) (main (decide (2^31 ≤ x.toNat)) x (AsIf.Atan.mag x)) := by
  have ma := AsIf.Atan.mag_toNat x
  have ha := hard_abs tab
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; exact hi
  have sr : real x = cond (decide (2^31 ≤ x.toNat)) (-real (AsIf.Atan.mag x)) (real (AsIf.Atan.mag x)) := by
    have : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := AsIfReal.real_sign x
    rw [this, show AsIf.Sincos.neg? x = decide (2^31 ≤ x.toNat) from rfl]
    cases decide (2^31 ≤ x.toNat)
    · rw [ite_eq_right Bool.false_ne_true, Bool.cond_false]
    · rw [ite_eq_left rfl, Bool.cond_true]
  have wx : withSign (decide (2^31 ≤ x.toNat)) (AsIf.Atan.mag x) = x := by
    apply BitVec.eq_of_toNat_eq
    unfold withSign
    have := x.isLt
    rw [BitVec.toNat_ofNat, ma]
    by_cases c : 2^31 ≤ x.toNat
    · rw [decide_eq_true c, Bool.cond_true]; omega
    · rw [decide_eq_false c, Bool.cond_false]; omega
  by_cases c : 2^31 ≤ x.toNat
  · have t := small_nearest (a := AsIf.Atan.mag x) (neg := decide (2^31 ≤ x.toNat)) (by rw [ma]; exact lo)
      (by rw [ma, decide_eq_true c]; exact neg c) fx sr wx ha
    have e : value (decide (2^31 ≤ x.toNat)) (real (AsIf.Atan.mag x)) = erfcx (real x) := (value_at sr).symm
    rwa [e] at t
  · have ax : AsIf.Atan.mag x = x := by apply BitVec.eq_of_toNat_eq; rw [ma]; omega
    rcases Nat.lt_or_ge x.toNat 0x41200000 with d | d
    · have t := small_nearest (a := AsIf.Atan.mag x) (neg := decide (2^31 ≤ x.toNat)) (by rw [ma]; exact lo)
        (by rw [ma, decide_eq_false c]; change _ < 0x41200000; omega) fx sr wx ha
      have e : value (decide (2^31 ≤ x.toNat)) (real (AsIf.Atan.mag x)) = erfcx (real x) := (value_at sr).symm
      rwa [e] at t
    · rw [decide_eq_false c, ax] at ha ⊢
      exact far_nearest d (by omega) ha

end AsIfReal.Erfcx

namespace AsIfReal
open AsIf AsIf.Erfcx AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real Softsign AsIfReal.Erf

set_option maxRecDepth 10000

/-- **`erfcxf` is correctly rounded.** `erfcx x = exp (x^2)*erfc x`. Results above the last midpoint are infinite. -/
theorem erfcxf_correct {x : BitVec 32} (fx : finite x) : Nearest (erfcx (real x)) (as_if_erfcxf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := AsIfReal.real_sign x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x32800000 with a | a
  · rw [AsIf.Erfcx.eq_one a]
    refine Erfcx.one_nearest' ?_
    have b : real (AsIf.Atan.mag x) < 1/2^26 := by
      have r : real 0x32800000#32 = 1/2^26 := by unfold real; rw [show val 0x32800000#32 = 2^123 by decide +kernel]; norm_num
      rw [← r, rm, Atan.real_of_code (by decide)]
      have : value F.n (AsIf.Atan.mag x).toNat < value F.n (0x32800000#32 : BitVec 32).toNat :=
        Nat.lt_of_not_le fun c => by have := value_le.mp c; change 0x32800000 ≤ _ at this; omega
      have : (value F.n (AsIf.Atan.mag x).toNat : ℝ) < value F.n (0x32800000#32 : BitVec 32).toNat := by exact_mod_cast this
      gcongr
    have b0 : 0 ≤ real (AsIf.Atan.mag x) := by rw [rm]; positivity
    rw [sg]; split
    · rw [abs_neg, abs_of_nonneg b0]; exact b
    · rw [abs_of_nonneg b0]; exact b
  by_cases c : 2^31 ≤ x.toNat ∧ 0x41166666 ≤ x.toNat % 2^31
  · rw [AsIf.Erfcx.eq_large c.1 c.2 f, sg, show AsIf.Sincos.neg? x = true from decide_eq_true c.1, ite_eq_left rfl]
    have r : real 0x41166666#32 = 4928307/2^19 := by
      unfold real; rw [show val 0x41166666#32 = 4928307*2^130 by decide +kernel]; push_cast; norm_num
    have le : 4928307/2^19 ≤ real (AsIf.Atan.mag x) := by
      rw [← r, rm, Atan.real_of_code (by decide)]
      have : value F.n (0x41166666#32 : BitVec 32).toNat ≤ value F.n (AsIf.Atan.mag x).toNat := value_le.mpr (by rw [m]; exact c.2)
      have : (value F.n (0x41166666#32 : BitVec 32).toNat : ℝ) ≤ value F.n (AsIf.Atan.mag x).toNat := by exact_mod_cast this
      gcongr
    have o := Erfcx.over_value (x := real (AsIf.Atan.mag x)) (le_trans (by unfold AsIf.Erfcx.overFrom; norm_num) le)
    have p := Erfcx.value_pos true (real (AsIf.Atan.mag x))
    exact Erfcx.nearest_over (v := Erfcx.value true (real (AsIf.Atan.mag x))) (by norm_num at *; linarith)
  · rcases AsIf.Erfcx.eq_main a f (fun h => by omega) with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · rw [r, e]; exact Erfcx.hard_nearest hl
    · rw [r]; exact Erfcx.main_nearest a f (fun h => by omega) n

/-- The infinities give the limits 0 and infinity. -/
theorem erfcxf_infinity : as_if_erfcxf_cr 0x7f800000#32 = 0#32 ∧ as_if_erfcxf_cr 0xff800000#32 = 0x7f800000#32 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A NaN gives the default NaN. -/
theorem erfcxf_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_erfcxf_cr x = 0x7fc00000#32 := by
  rw [AsIf.Erfcx.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **The remaining inputs.** Both zeros give 1, and the infinities give 0 and infinity. A NaN gives the default NaN. -/
theorem erfcxf_special : as_if_erfcxf_cr 0x00000000#32 = 0x3f800000#32 ∧ as_if_erfcxf_cr 0x80000000#32 = 0x3f800000#32 ∧
    as_if_erfcxf_cr 0x7f800000#32 = 0#32 ∧ as_if_erfcxf_cr 0xff800000#32 = 0x7f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_erfcxf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, erfcxf_infinity.1, erfcxf_infinity.2, fun _ h => erfcxf_nan h⟩

end AsIfReal
