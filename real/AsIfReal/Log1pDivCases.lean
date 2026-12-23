import AsIfReal.Log1pDivLow
import AsIfReal.Log1pDivMid
import AsIfReal.Log1pDivFar
import AsIfReal.Log1pDivBig

/-! The separation that `enough` asks for exceeds the error of the arithmetic, in each branch. -/

namespace AsIfReal.Log1pDiv
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Softsign
open AsIf.Log1pDiv

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W} {E m k a b r : ℕ} {neg : Bool}

theorem quot_low {X : ℝ} (X1 : -1 < X) (X0 : X ≠ 0) : 1 - |X| ≤ quot X := by
  unfold quot
  rcases lt_or_gt_of_ne X0 with n | p
  · rw [le_div_iff_of_neg n]
    have := log_le_sub_one_of_pos (show 0 < 1 + X by linarith)
    rw [abs_of_neg n]; nlinarith
  · rw [le_div_iff₀ p, abs_of_pos p]
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + X by linarith)
    have e : 1 - (1 + X)⁻¹ = X/(1 + X) := by field_simp; ring
    have : (1 - X)*X ≤ X/(1 + X) := by rw [le_div_iff₀ (by linarith)]; nlinarith [pow_pos p 3]
    linarith

/-- The first two terms of the logarithm below 1. -/
theorem neg_log_ge {X : ℝ} (h : X < 0) (X1 : -1 < X) : -X + X^2/2 ≤ -log (1 + X) := by
  have p : 0 ≤ -X := by linarith
  have s := Real.hasSum_pow_div_log_of_abs_lt_one (x := -X) (by rw [abs_neg, abs_of_neg h]; linarith)
  have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  rw [sub_neg_eq_add] at this
  norm_num at this; linarith

/-- The last addition. -/
theorem pair_nearest {r : DF} (o : Ok r) (p : 0 < dv r) : Nearest (dv r) (fadd r.hi r.lo) := by
  rcases nearest_sum o.hi o.lo (show real r.hi + real r.lo ≠ 0 from p.ne') with h | h
  · exact h.2
  · exact absurd h.1 (not_lt.mpr p.le)

/-- The size of an input below 1. -/
theorem Field.below (f : Field x E neg m) (e : E < 127) : |real x| = (m:ℝ)/2^(150-E) := by
  have := f.e1
  rw [f.mag, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]; congr 2; omega

theorem Field.sign (f : Field x E neg m) : if neg then real x < 0 else 0 < real x := by
  have m0 : (0:ℤ) < m := by have := f.m1; omega
  have T : (0:ℝ) < 2^149 := by positivity
  have p : (0:ℤ) < (m:ℤ)*2^(E-1) := by positivity
  unfold real
  rw [f.val]
  cases neg
  · rw [cond_f, one_mul]; exact div_pos (by exact_mod_cast p) T
  · rw [cond_t, neg_one_mul]; exact div_neg_of_neg_of_pos (by exact_mod_cast neg_neg_of_pos p) T

theorem Field.above (f : Field x E neg m) (e : 127 ≤ E) : neg = false ∧ real x = (m:ℝ)/2^23*2^(E-127) := by
  have n : neg = false := by by_contra n; have := f.side (by simpa using n); omega
  refine ⟨n, ?_⟩
  have := f.arg
  rw [this]; unfold place unitOf; rw [ite_eq_left e, Nat.ble_eq.mpr e, cond_t]; ring

theorem Field.one (f : Field x E neg m) : -1 < real x := by
  by_cases e : 127 ≤ E
  · have s := f.sign; rw [(f.above e).1] at s; have s : 0 < real x := s; linarith
  · have a := f.below (by omega)
    have M : (m:ℝ) < 2^24 := by exact_mod_cast f.m2
    have : |real x| < 1 := by
      rw [a, div_lt_one (by positivity)]
      exact M.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (abs_lt.mp this).1

theorem low_case (f : Field x E neg m) (e : E ≤ 112) (h : 2^12 + 2^174/2^(4*(150-E)) ≤ r) :
    ∃ V, Nearest V (outcome x) ∧ |V - quot (real x)| ≤ (r:ℝ)/2^80*quot (real x) := by
  have e1 := f.e1; have m1 := f.m1; have m2 := f.m2; have lt := f.lt
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have M1 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have mag := f.below (by omega)
  obtain ⟨g, hg⟩ : ∃ g, g = 150-E := ⟨_, rfl⟩
  rw [← hg] at h mag
  have G : (0:ℝ) < 2^g := by positivity
  have lo : 1/2^25 ≤ |real x| := by
    rw [mag, div_le_div_iff₀ (by positivity) G]
    calc (1:ℝ)*2^g ≤ 1*2^48 := by gcongr <;> first | omega | norm_num
      _ = 2^23*2^25 := by norm_num
      _ ≤ _ := by gcongr
  have hi : |real x| ≤ 1/2^14 := by
    rw [mag, div_le_div_iff₀ G (by positivity)]
    calc (m:ℝ)*2^14 ≤ 2^24*2^14 := by gcongr
      _ = 1*2^38 := by norm_num
      _ ≤ _ := by gcongr <;> first | omega | norm_num
  have d : (2^2 : ℤ) ∣ val x := by
    rw [f.val]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _) _
  obtain ⟨V, N, near⟩ := low_near f.fin lo hi d
  rw [outcome_low (by omega)]
  refine ⟨V, N, near.trans ?_⟩
  have q := quot_low f.one (abs_pos.mp (lt_of_lt_of_le (by positivity) lo))
  have q1 : (0.9999:ℝ) ≤ quot (real x) := by norm_num at hi ⊢; linarith
  have x4 : real x^4 ≤ 2^96/2^(4*g) := by
    rw [show real x^4 = |real x|^4 by rw [← abs_pow, abs_of_nonneg (by positivity)], mag, div_pow, ← pow_mul, mul_comm g 4]
    gcongr
    calc (m:ℝ)^4 ≤ (2^24)^4 := by gcongr
      _ = _ := by norm_num
  have fl := floor_div (a := 2^174) (b := 2^(4*g)) (by positivity)
  have h' : ((2^12 : ℕ) : ℝ) + ((2^174/2^(4*g) : ℕ) : ℝ) ≤ r := by exact_mod_cast h
  generalize 2^174/2^(4*g) = z at fl h'
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^174/2^(4*g) = 2^78*(2^96/2^(4*g)) by rw [← mul_div_assoc]; norm_num] at fl
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2^96/2^(4*g) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  rw [← hy] at fl x4
  have R : 4095 + 2^78*y ≤ (r:ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat] at h'; norm_num at h' fl ⊢; linarith
  calc 1/2^69 + 0.2001*real x^4 ≤ 1/2^69 + 0.2001*y := by gcongr
    _ ≤ (4095 + 2^78*y)/2^80*0.9999 := by norm_num; linarith
    _ ≤ _ := by gcongr

theorem mid_case (f : Field x E neg m) (e : 113 ≤ E) (e' : E ≤ 126) (mb : m ≤ b) (h : b ≤ 2^((150-E)-2))
    (hr : cond (neg && Nat.blt (3*2^((150-E)-4)) b) 46 18*2^32 ≤ r) :
    ∃ V, Nearest V (outcome x) ∧ |V - quot (real x)| ≤ (r:ℝ)/2^80*quot (real x) := by
  have m1 := f.m1; have m2 := f.m2; have lt := f.lt; have s := f.sign
  have mag := f.below (by omega)
  have E125 : E ≤ 125 := by
    by_contra n
    have : 2^((150-E)-2) ≤ 2^22 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨g, hg⟩ : ∃ g, g = 150-E := ⟨_, rfl⟩
  rw [← hg] at h mag hr
  have G : (0:ℝ) < 2^g := by positivity
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have g2 : (2:ℝ)^g = 2^(g-2)*4 := by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have g4 : (2:ℝ)^g = 2^(g-4)*16 := by rw [show (16:ℝ) = 2^4 by norm_num, ← pow_add]; congr 1; omega
  have lo : 1/2^14 ≤ |real x| := by
    rw [mag, div_le_div_iff₀ (by positivity) G]
    calc (1:ℝ)*2^g ≤ 1*2^37 := by gcongr <;> first | omega | norm_num
      _ = 2^23*2^14 := by norm_num
      _ ≤ _ := by gcongr
  have hi : |real x| ≤ 1/4 := by
    have : (m:ℝ) ≤ 2^(g-2) := by exact_mod_cast mb.trans h
    rw [mag, div_le_div_iff₀ G (by positivity), g2]; linarith
  have x31 : x.toNat % 2^31 ≤ 0x3e800000 := by
    have hm : E = 125 → m ≤ 2^23 := fun c => by rw [hg, c] at h; exact mb.trans h
    clear h hr hg
    rw [lt]
    by_cases c : E = 125
    · have := hm c; omega
    · omega
  obtain ⟨U, hU, o, p, near⟩ := mid_near f.fin lo hi
  rw [outcome_mid (by omega) x31]
  refine ⟨_, pair_nearest o p, near.trans ?_⟩
  have Q := f.pos
  refine mul_le_mul_of_nonneg_right ?_ Q.le
  have bb := abs_le.mp hi
  have D : 0 < 2 + real x := by linarith [bb.1]
  have low14 {c : ℝ} (hc : |U| ≤ c) : lack U ≤ c^14/14.5 + 3.6/10^8*c^8 := by
    have e14 : U^14 = |U|^14 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    have e8 : U^8 = |U|^8 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    unfold lack; rw [e14, e8]; gcongr
  have R : ((cond (neg && Nat.blt (3*2^(g-4)) b) 46 18 : ℕ) : ℝ)*2^32 ≤ r := by exact_mod_cast hr
  have scale {c : ℕ} (h : (c : ℝ)*2^32 ≤ r) : (c : ℝ)/2^48 ≤ (r:ℝ)/2^80 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), show (2:ℝ)^80 = 2^32*2^48 by norm_num, ← mul_assoc]; gcongr
  have wide : |U| ≤ 1/7 := by
    rw [hU, abs_le]; constructor
    · rw [le_div_iff₀ D]; linarith [bb.1]
    · rw [div_le_iff₀ D]; linarith [bb.2]
  cases c : neg && Nat.blt (3*2^(g-4)) b
  · rw [c, cond_f] at R
    have small : |U| ≤ 1/9 := by
      have : -(3/16) ≤ real x := by
        cases neg
        · have s : 0 < real x := s; linarith
        · rw [Bool.true_and, Bool.eq_false_iff, Ne, Nat.blt_eq, not_lt] at c
          have : (m:ℝ) ≤ 3*2^(g-4) := by exact_mod_cast mb.trans c
          have : |real x| ≤ 3/16 := by rw [mag, div_le_div_iff₀ G (by positivity), g4]; linarith
          linarith [(abs_le.mp this).1]
      rw [hU, abs_le]; constructor
      · rw [le_div_iff₀ D]; linarith
      · rw [div_le_iff₀ D]; linarith [bb.2]
    have := low14 small
    refine le_trans ?_ (scale R)
    norm_num at this ⊢; linarith
  · rw [c, cond_t] at R
    have := low14 wide
    refine le_trans ?_ (scale R)
    norm_num at this ⊢; linarith

/-- The result of the far branch from the error of the logarithm. -/
theorem far_case (f : Field x E neg m) (e : 125 ≤ E) (e' : E ≤ 183) (big : 2^((150-E)-2) < m ∨ 127 ≤ E) {K : ℝ} (K1 : K ≤ 2^16)
    (near : Ok (logOf x) ∧ |dv (logOf x) - log (1 + real x)| ≤ K/2^48)
    (hr : K + 7.11*|log (1 + real x)| ≤ (r:ℝ)/2^32*|log (1 + real x)|) :
    ∃ V, Nearest V (outcome x) ∧ |V - quot (real x)| ≤ (r:ℝ)/2^80*quot (real x) := by
  have m1 := f.m1; have m2 := f.m2; have lt := f.lt; have X1 := f.one
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have M1 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have l2 := Real.log_two_lt_d9
  have l1 := Real.log_two_gt_d9
  have x31 : 0x3e800000 < x.toNat % 2^31 := by
    rw [lt]
    by_cases c : E = 125
    · subst c; norm_num at big; omega
    · omega
  have lo : 1/2^2 ≤ |real x| := by
    by_cases c : 127 ≤ E
    · rw [(f.above c).2, abs_of_pos (by positivity)]
      calc (1:ℝ)/2^2 ≤ 1*1 := by norm_num
        _ ≤ _ := by
          refine mul_le_mul ?_ (one_le_pow₀ (by norm_num)) (by norm_num) (by positivity)
          rw [le_div_iff₀ (by positivity)]; linarith
    · rw [f.below (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
      calc (1:ℝ)*2^(150-E) ≤ 1*2^25 := by gcongr <;> first | omega | norm_num
        _ = 2^23*2^2 := by norm_num
        _ ≤ _ := by gcongr
  have hi : |real x| ≤ 2^57 := by
    by_cases c : 127 ≤ E
    · rw [(f.above c).2, abs_of_pos (by positivity)]
      calc (m:ℝ)/2^23*2^(E-127) ≤ 2^24/2^23*2^56 := by gcongr <;> first | omega | norm_num
        _ = _ := by norm_num
    · have : |real x| < 1 := by
        rw [f.below (by omega), div_lt_one (by positivity)]
        have M : (m:ℝ) < 2^24 := by exact_mod_cast m2
        exact M.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      exact this.le.trans (by norm_num)
  have pos (p : 0 < real x) : real x/(1 + real x) ≤ log (1 + real x) := by
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + real x by linarith)
    have e : 1 - (1 + real x)⁻¹ = real x/(1 + real x) := by field_simp; ring
    linarith
  have l0 : 1/2^3 ≤ |log (1 + real x)| := by
    rcases lt_or_ge (real x) 0 with n | p
    · have := log_le_sub_one_of_pos (show 0 < 1 + real x by linarith)
      rw [abs_of_neg n] at lo
      rw [abs_of_neg (by linarith)]; norm_num at lo ⊢; linarith
    · rw [abs_of_nonneg p] at lo
      have := pos (lt_of_lt_of_le (by positivity) lo)
      have : 1/2^3 ≤ real x/(1 + real x) := by rw [le_div_iff₀ (by linarith)]; norm_num at lo ⊢; linarith
      have p : 0 < log (1 + real x) := lt_of_lt_of_le (by positivity) (this.trans ‹_›)
      rw [abs_of_pos p]; linarith
  have l1' : |log (1 + real x)| ≤ 2^10 := by
    have up : log (1 + real x) ≤ 2^10 := by
      have a : 1 + real x ≤ 2^58 := by have := (abs_le.mp hi).2; norm_num at this ⊢; linarith
      have := log_le_log (by linarith) a
      rw [Real.log_pow] at this
      norm_num at this ⊢; linarith
    have down : -2^10 ≤ log (1 + real x) := by
      by_cases c : 127 ≤ E
      · have p : 0 < real x := by have s := f.sign; rw [(f.above c).1] at s; exact s
        have := pos p
        have : 0 ≤ real x/(1 + real x) := by positivity
        have : (0:ℝ) < 2^10 := by positivity
        linarith
      · have a : (1:ℝ)/2^25 ≤ 1 + real x := by
          have b := f.below (by omega)
          have : |real x| ≤ 1 - 1/2^25 := by
            have G : (0:ℝ) < 2^(150-E) := by positivity
            have t : m + 1 ≤ 2^(150-E) := by
              have : 2^24 ≤ 2^(150-E) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            have t : (m:ℝ) + 1 ≤ 2^(150-E) := by exact_mod_cast t
            have t2 : (2:ℝ)^(150-E) ≤ 2^25 := by gcongr <;> first | omega | norm_num
            rw [b, div_le_iff₀ G, sub_mul]
            have : 1/2^25*(2:ℝ)^(150-E) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
            linarith
          linarith [(abs_le.mp this).1]
        have := log_le_log (by positivity) a
        rw [log_div (by norm_num) (by positivity), log_one, Real.log_pow] at this
        norm_num at this ⊢; linarith
    exact abs_le.mpr ⟨down, up⟩
  have half : 2^56 ≤ |real x| → 1 ≤ |log (1 + real x)| := by
    intro b
    have p : 0 < real x := by
      by_contra n
      rw [abs_of_nonpos (not_lt.mp n)] at b; norm_num at b; linarith
    rw [abs_of_pos p] at b
    have := log_le_log (by positivity) (show (2:ℝ)^56 ≤ 1 + real x by linarith)
    rw [Real.log_pow] at this
    refine le_trans ?_ (le_abs_self _)
    norm_num at this ⊢; linarith
  obtain ⟨o, p, q⟩ := quotient_near f.fin X1 lo hi near.1 K1 near.2 l0 l1' half hr
  have oc : 2^31 ≤ x.toNat ∨ x.toNat < 0x5c000000 := by
    by_cases s : 2^31 ≤ x.toNat
    · exact .inl s
    · right; have : x.toNat % 2^31 = x.toNat := by omega
      omega
  rw [outcome_far x31 oc]
  rw [div_div, ← pow_add] at q
  exact ⟨_, pair_nearest o p, q⟩

/-- From 1/4 to 1, and down to -1. -/
theorem side_case (f : Field x E neg m) (e' : E ≤ 126) (am : a ≤ m) (mb : m ≤ b) (h : 2^((150-E)-2) < a)
    (hr : cond neg
      (Nat.ble (1001*2^(150-E)) (1000*2^k*(2^(150-E) - b)) && Nat.ble k 60 &&
        (Nat.ble (2^32*(((k+1)*750 + 606)*2^(2*(150-E)+1) + 711*(2*a*2^(150-E) + a*a))) (r*100*(2*a*2^(150-E) + a*a)) ||
          (Nat.ble ((2^(150-E) - a)*2^(k-2)) (2^(150-E)) && Nat.ble 3 k && Nat.ble (2^32*(((k+1)*750 + 606)*10000 + 711*6931*(k-2))) (r*100*6931*(k-2)))))
      (Nat.ble 1 k && Nat.ble k 2 && Nat.ble (1000*(2^(150-E) + b)) (999*2^k*2^(150-E)) &&
        Nat.ble (2^32*((750*k + 616)*(2^((150-E)+1) + a) + 711*(2*a))) (r*100*(2*a))) = true) :
    ∃ V, Nearest V (outcome x) ∧ |V - quot (real x)| ≤ (r:ℝ)/2^80*quot (real x) := by
  have m1 := f.m1; have m2 := f.m2; have s := f.sign; have X1 := f.one
  have e : 125 ≤ E := by
    by_contra n
    have : 2^24 ≤ 2^((150-E)-2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have mag := f.below (by omega)
  have big : 2^((150-E)-2) < m ∨ 127 ≤ E := .inl (by omega)
  obtain ⟨g, hg⟩ : ∃ g, g = 150-E := ⟨_, rfl⟩
  rw [← hg] at h mag hr
  have G : (0:ℝ) < 2^g := by positivity
  have g2 : (2:ℝ)^g = 2^(g-2)*4 := by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega
  have A0 : (2:ℝ)^(g-2) < a := by exact_mod_cast h
  have AM : (a:ℝ) ≤ m := by exact_mod_cast am
  have MB : (m:ℝ) ≤ b := by exact_mod_cast mb
  -- The endpoints as numbers.
  obtain ⟨A, hA⟩ : ∃ A, A = (a:ℝ)/2^g := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (b:ℝ)/2^g := ⟨_, rfl⟩
  have aA : (a:ℝ) = A*2^g := by rw [hA]; field_simp
  have bB : (b:ℝ) = B*2^g := by rw [hB]; field_simp
  have A1 : 1/4 < A := by rw [hA, lt_div_iff₀ G, g2]; linarith
  have xA : A ≤ |real x| := by rw [mag, hA]; gcongr
  have xB : |real x| ≤ B := by rw [mag, hB]; gcongr
  cases neg
  · have s : 0 < real x := s
    rw [abs_of_pos s] at xA xB
    rw [cond_f, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hr
    obtain ⟨⟨⟨k1, k2⟩, h1⟩, h2⟩ := hr
    have h1' : 1000*((2:ℝ)^g + b) ≤ 999*2^k*2^g := by exact_mod_cast h1
    have h2' : (2:ℝ)^32*((750*k + 616)*(2^(g+1) + a) + 711*(2*a)) ≤ r*100*(2*a) := by exact_mod_cast h2
    rw [bB] at h1'
    rw [aA, pow_succ (2:ℝ) g] at h2'
    have c1 : 1 + B ≤ 0.999*2^k := by
      refine le_of_mul_le_mul_right ?_ G
      linarith
    have c2 : (2:ℝ)^32*((7.5*k + 6.16)*(2 + A) + 7.11*(2*A)) ≤ r*(2*A) := by
      refine le_of_mul_le_mul_right ?_ G
      linarith
    have L := plus_log f.fin k1 (by omega) (by norm_num; linarith) (by linarith)
    refine far_case f e (by omega) big ?_ L ?_
    · have : (k:ℝ) ≤ 2 := by exact_mod_cast k2
      norm_num; linarith
    · have lb : 2*A/(2+A) ≤ log (1 + real x) := by
        have := log_le_log (by linarith) (show 1 + A ≤ 1 + real x by linarith)
        have := Real.le_log_one_add_of_nonneg (show 0 ≤ A by linarith)
        rw [show A + 2 = 2 + A by ring] at this
        linarith
      have L0 : 0 < 2*A/(2+A) := by positivity
      rw [abs_of_pos (by linarith)]
      refine le_trans ?_ (show (r:ℝ)/2^32*log (1 + real x) - 7.11*log (1 + real x) + 7.11*log (1 + real x) ≤ _ by linarith)
      gcongr
      rw [← sub_mul]
      have c3 : (7.5*(k:ℝ) + 6.16) ≤ (r/2^32 - 7.11)*(2*A/(2+A)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith), sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        linarith
      have c4 : 0 ≤ (r:ℝ)/2^32 - 7.11 := by
        by_contra n
        have := mul_neg_of_neg_of_pos (not_le.mp n) L0
        have : (0:ℝ) ≤ 7.5*k + 6.16 := by positivity
        linarith
      exact c3.trans (by gcongr)
  · have s : real x < 0 := s
    rw [abs_of_neg s] at xA xB
    rw [cond_t, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq,
      Nat.ble_eq, Nat.ble_eq] at hr
    obtain ⟨⟨h1, k60⟩, h2⟩ := hr
    have bg : b < 2^g := by
      by_contra n
      rw [show 2^g - b = 0 by omega, Nat.mul_zero] at h1
      have : 0 < 1001*2^g := by positivity
      omega
    have h1' : 1001*(2:ℝ)^g ≤ 1000*2^k*(2^g - b) := by
      have : ((2^g - b : ℕ) : ℝ) = 2^g - b := by rw [Nat.cast_sub bg.le]; push_cast; rfl
      rw [← this]; exact_mod_cast h1
    rw [bB] at h1'
    have K : (0:ℝ) < 2^k := by positivity
    have c1 : 1.001/2^k ≤ 1 - B := by
      rw [div_le_iff₀ K]
      refine le_of_mul_le_mul_right ?_ G
      linarith
    have L := minus_log f.fin k60 (c1.trans (by linarith)) (by norm_num; linarith)
    have k60' : (k:ℝ) ≤ 60 := by exact_mod_cast k60
    refine far_case f e (by omega) big ?_ L ?_
    · norm_num; linarith
    -- A lower bound of the logarithm.
    have use {lam : ℝ} (l0 : 0 < lam) (lb : lam ≤ -log (1 + real x)) (c : (7.5*(1 + (k:ℝ)) + 6.06) + 7.11*lam ≤ r/2^32*lam) :
        7.5*(1 + (k:ℝ)) + 6.06 + 7.11*|log (1 + real x)| ≤ (r:ℝ)/2^32*|log (1 + real x)| := by
      rw [abs_of_neg (by linarith)]
      have c4 : 0 ≤ (r:ℝ)/2^32 - 7.11 := by
        by_contra n
        have := mul_neg_of_neg_of_pos (not_le.mp n) l0
        have : (0:ℝ) ≤ 7.5*(1 + k) + 6.06 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left lb c4
      linarith
    rcases h2 with h2 | ⟨⟨h3, k3⟩, h2⟩
    · have h2' : (2:ℝ)^32*(((k+1)*750 + 606)*2^(2*g+1) + 711*(2*a*2^g + a*a)) ≤ r*100*(2*a*2^g + a*a) := by exact_mod_cast h2
      rw [aA, pow_succ (2:ℝ) (2*g), show (2:ℝ)^(2*g) = 2^g*2^g by rw [← pow_add]; congr 1; omega] at h2'
      refine use (lam := A + A^2/2) (by positivity) ?_ ?_
      · have : A + A^2/2 ≤ -real x + real x^2/2 := by nlinarith
        have u := neg_log_ge s X1
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        refine le_of_mul_le_mul_right ?_ (mul_pos G G)
        linarith
    · have h2' : (2:ℝ)^32*(((k+1)*750 + 606)*10000 + 711*6931*((k-2 : ℕ) : ℝ)) ≤ r*100*6931*((k-2 : ℕ) : ℝ) := by exact_mod_cast h2
      have j0 : (1:ℝ) ≤ ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k-2 by omega)
      have ag : a < 2^g := by omega
      have h3' : ((2:ℝ)^g - a)*2^(k-2) ≤ 2^g := by
        have : ((2^g - a : ℕ) : ℝ) = 2^g - a := by rw [Nat.cast_sub ag.le]; push_cast; rfl
        rw [← this]; exact_mod_cast h3
      rw [aA] at h3'
      generalize k-2 = j at *
      have J : (0:ℝ) < 2^j := by positivity
      have c5 : (1 - A)*2^j ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ G
        linarith
      refine use (lam := 0.6931*j) (by positivity) ?_ ?_
      · have l1 := Real.log_two_gt_d9
        have p : 0 < 1 + real x := by linarith
        have : 1 + real x ≤ 1/2^j := by rw [le_div_iff₀ J]; exact le_trans (by gcongr; linarith) c5
        have := log_le_log p this
        rw [log_div (by norm_num) J.ne', log_one, Real.log_pow] at this
        have : 0.6931*(j:ℝ) ≤ j*log 2 := by rw [mul_comm]; gcongr; norm_num at l1 ⊢; linarith
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        norm_num at h2' ⊢; linarith

/-- From 1 on, below `2^57`. -/
theorem wide_case (f : Field x E neg m) (e : 127 ≤ E) (e' : E ≤ 183)
    (hr : cond (Nat.ble 130 E) (Nat.ble ((18*(E-127)+20)*2^32) (r*(E-127))) (Nat.ble ((38 - 4*(E-127))*2^32) r) = true) :
    ∃ V, Nearest V (outcome x) ∧ |V - quot (real x)| ≤ (r:ℝ)/2^80*quot (real x) := by
  obtain ⟨-, rx⟩ := f.above e
  have m1 := f.m1; have m2 := f.m2
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have M1 : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
  have l1 := Real.log_two_gt_d9
  obtain ⟨n, hn⟩ : ∃ n, n = E-127 := ⟨_, rfl⟩
  rw [← hn] at rx hr
  have N : (0:ℝ) < 2^n := by positivity
  have lo : 2^n ≤ real x := by
    rw [rx]; calc (2:ℝ)^n = 1*2^n := by ring
              _ ≤ _ := by gcongr; rw [le_div_iff₀ (by positivity)]; linarith
  have hi : real x ≤ 2*2^n := by rw [rx]; gcongr; rw [div_le_iff₀ (by positivity)]; norm_num at M1 ⊢; linarith
  have n1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have xp : 0 < real x := by linarith
  have lg : 0 < log (1 + real x) := log_pos (by linarith)
  -- `log(1 + x)` is at least a multiple of `log 2`.
  have ln : 0.6931*(n:ℝ) ≤ log (1 + real x) := by
    have := log_le_log N (show 2^n ≤ 1 + real x by linarith)
    rw [Real.log_pow] at this
    have : 0.6931*(n:ℝ) ≤ n*log 2 := by rw [mul_comm]; gcongr; norm_num at l1 ⊢; linarith
    linarith
  by_cases c : 130 ≤ E
  · rw [Nat.ble_eq.mpr c, cond_t, Nat.ble_eq] at hr
    have h : (18*(n:ℝ) + 20)*2^32 ≤ r*n := by exact_mod_cast hr
    have n3 : 3 ≤ n := by omega
    have n3' : (3:ℝ) ≤ n := by exact_mod_cast n3
    have x8 : 8 ≤ real x := by
      have : (2:ℝ)^3 ≤ 2^n := pow_le_pow_right₀ (by norm_num) n3
      norm_num at this; linarith
    have x57 : real x ≤ 2^57 := by
      have : (2:ℝ)^n ≤ 2^56 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this ⊢; linarith
    refine far_case f (by omega) e' (.inr e) ?_ (large_log f.fin x8 x57) ?_
    · have a := log_le_log (by linarith) (show 1 + real x ≤ 2^58 by norm_num at x57 ⊢; linarith)
      have l2 := Real.log_two_lt_d9
      rw [Real.log_pow] at a
      norm_num at a ⊢; linarith
    · rw [abs_of_pos lg]
      have np : (0:ℝ) < n := by linarith
      have r0 : 18 + 20/(n:ℝ) ≤ (r:ℝ)/2^32 := by
        rw [show 18 + 20/(n:ℝ) = (18*n + 20)/n by field_simp, div_le_div_iff₀ np (by positivity)]; exact h
      have a := mul_le_mul_of_nonneg_right r0 lg.le
      have b : 20*0.6931 ≤ 20/(n:ℝ)*log (1 + real x) := by
        calc (20:ℝ)*0.6931 = 20/(n:ℝ)*(0.6931*n) := by field_simp
          _ ≤ _ := by gcongr
      rw [add_mul] at a
      norm_num at a b ⊢; linarith
  · rw [show Nat.ble 130 E = false by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact c, cond_f, Nat.ble_eq] at hr
    have go {K : ℝ} {lam c : ℝ} (c0 : 7.11 ≤ c) (rc : c ≤ (r:ℝ)/2^32) (low : lam ≤ log (1 + real x)) (l0 : 0 < lam) (hK : K ≤ (c - 7.11)*lam) :
        K + 7.11*|log (1 + real x)| ≤ (r:ℝ)/2^32*|log (1 + real x)| := by
      rw [abs_of_pos lg]
      have a : (c - 7.11)*lam ≤ (c - 7.11)*log (1 + real x) := mul_le_mul_of_nonneg_left low (by linarith)
      have b := mul_le_mul_of_nonneg_right rc lg.le
      linarith
    have l3 : 1.0986 ≤ log (3:ℝ) := by have := Real.log_three_gt_d9; norm_num at this ⊢; linarith
    have l5 : 1.609 ≤ log (5:ℝ) := by have := Real.log_five_gt_d9; norm_num at this ⊢; linarith
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with z | z | z
    · rw [z] at hr lo hi
      have R : (38:ℝ) ≤ r/2^32 := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hr
      norm_num at lo hi
      refine far_case f (by omega) e' (.inr e) ?_ (plus_log f.fin (j := 2) (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)) ?_
      · norm_num
      · have := log_le_log (by norm_num) (show (2:ℝ) ≤ 1 + real x by linarith)
        exact go (by norm_num) R (le_trans (show (0.6931:ℝ) ≤ log 2 by norm_num at l1 ⊢; linarith) this) (by norm_num) (by norm_num)
    · rw [z] at hr lo hi
      have R : (34:ℝ) ≤ r/2^32 := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hr
      norm_num at lo hi
      refine far_case f (by omega) e' (.inr e) ?_ (plus_log f.fin (j := 3) (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)) ?_
      · norm_num
      · have := log_le_log (by norm_num) (show (3:ℝ) ≤ 1 + real x by linarith)
        exact go (by norm_num) R (l3.trans this) (by norm_num) (by norm_num)
    · rw [z] at hr lo hi
      have R : (30:ℝ) ≤ r/2^32 := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast hr
      norm_num at lo hi
      refine far_case f (by omega) e' (.inr e) ?_ (plus_log f.fin (j := 4) (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)) ?_
      · norm_num
      · have := log_le_log (by norm_num) (show (5:ℝ) ≤ 1 + real x by linarith)
        exact go (by norm_num) R (l5.trans this) (by norm_num) (by norm_num)

/-- **The result is the rounding of a number close to the function**, closer than the separation of the sweeps. -/
theorem outcome_near (f : Field x E neg m) (am : a ≤ m) (mb : m ≤ b) (h : enough E neg k a b r = true) :
    ∃ V, Nearest V (outcome x) ∧ |V - quot (real x)| ≤ (r:ℝ)/2^80*quot (real x) := by
  have e1 := f.e1; have e2 := f.e2; have lt := f.lt; have m1 := f.m1; have m2 := f.m2
  have no {p q : ℕ} (c : ¬p ≤ q) : Nat.ble p q = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact c
  unfold enough at h
  dsimp only at h
  by_cases c : 127 ≤ E
  · rw [Nat.ble_eq.mpr c, cond_t] at h
    by_cases c2 : 184 ≤ E
    · rw [Nat.ble_eq.mpr c2, cond_t, Nat.ble_eq] at h
      have n := (f.above c).1
      have code := f.code
      rw [n, cond_f] at code
      have h' : (18*((E-127 : ℕ) : ℝ) + 34)*2^32 ≤ r*((E-127 : ℕ) : ℝ) := by exact_mod_cast h
      obtain ⟨V, N, near⟩ := big_near (x := x) (k := E-127) (m := m) (by omega) (by omega) m1 m2 (by omega) (ρ := (r:ℝ)/2^32)
        (by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact h')
      rw [outcome_big (by clear h; omega) (by omega)]
      rw [div_div, ← pow_add] at near
      exact ⟨V, N, near⟩
    · rw [no c2, cond_f] at h
      exact wide_case f c (by omega) h
  rw [no c, cond_f] at h
  by_cases c2 : 38 ≤ 150-E
  · rw [Nat.ble_eq.mpr c2, cond_t, Nat.ble_eq] at h
    exact low_case f (by omega) h
  rw [no c2, cond_f] at h
  by_cases c3 : b ≤ 2^((150-E)-2)
  · rw [Nat.ble_eq.mpr c3, cond_t, Nat.ble_eq] at h
    exact mid_case f (by omega) (by omega) mb c3 h
  rw [no c3, cond_f, Bool.and_eq_true, Nat.blt_eq] at h
  exact side_case f (by omega) am mb h.1 h.2

end AsIfReal.Log1pDiv
