import AsIfReal.TgammaTiny
import AsIf.MathCore.CauchyCore

/-!
`Γ(x)` for `2^-53 ≤ |x| < 2^-26`: the quotient `1/x`, whose last bit follows from the signs of `|x| *(|Γ(x)| - c)` for the
midpoints `c` next to it.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.Grid AsIf.Alg AsIfReal.Erf Softsign

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Distances from the midpoints -/

theorem nearest_cut {i : ℕ} (hi : i < 0x7f800000) : ∃ y : W, Nearest (cut i) y ∧ y.toNat = i + i%2 := by
  have e : (BitVec.ofNat 32 (i + i%2)).toNat = i + i%2 := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨BitVec.ofNat 32 (i + i%2), ⟨by rw [e]; omega, fun j hj => ?_⟩, e⟩
  rw [e]
  rcases Nat.lt_trichotomy j i with h | h | h
  · exact ⟨fun _ => .inl (cut_strict h), fun _ => by omega⟩
  · subst h
    exact ⟨fun q => .inr ⟨rfl, by omega⟩, fun q => q.elim (fun a => absurd a (lt_irrefl _)) (fun a => by omega)⟩
  · have := cut_strict h
    exact ⟨fun q => by omega, fun q => q.elim (fun a => absurd a (not_lt.mpr this.le)) (fun a => absurd a.1 this.ne')⟩

theorem clear_cut {need : ℕ} {V : ℝ} (c : Clear need V) (small : need ≤ 2^30) {i : ℕ} (hi : i < 0x7f800000) : need/2^60*V ≤ |V - cut i| := by
  obtain ⟨Q, far⟩ := c
  by_contra h
  have h := not_le.mp h
  obtain ⟨ε, hε⟩ : ∃ ε, ε = need/2^60*V - |V - cut i| := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨y, n, ey⟩ := nearest_cut hi
  have near : |cut i - V| ≤ need/2^60*V := by rw [abs_sub_comm]; exact h.le
  have shift (s : ℝ) (hs : |s| ≤ ε) : |cut i + s - V| ≤ need/2^60*V := by
    have := abs_add_le (cut i - V) s
    rw [abs_sub_comm (cut i) V] at this
    rw [show cut i + s - V = cut i - V + s by ring]; linarith
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have m := nearest_across small far near (shift ε (abs_of_pos e0).le) n
    have := (m.2 i hi).mpr (.inl (by linarith))
    omega
  · have m := nearest_across small far near (shift (-ε) (by rw [abs_neg]; exact (abs_of_pos e0).le)) n
    rcases (m.2 i hi).mp (by omega) with q | q
    · linarith
    · linarith [q.1]

/-! ### The words -/

theorem two64 : finite 0x5f800000#32 ∧ val 0x5f800000#32 = 2^213 := by unfold finite; decide +kernel

theorem parts_small {x : W} (lo : 1/2^53 ≤ |real x|) (hi : |real x| < 1/2^26) : ∃ c m, 73 ≤ c ∧ c ≤ 100 ∧ 2^23 ≤ m ∧ m < 2^24 ∧ (val x).natAbs = m*2^c := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [real_mag] at lo hi
  rw [div_le_div_iff₀ (by positivity) T] at lo
  rw [div_lt_div_iff₀ T (by positivity)] at hi
  have lo : 2^96 ≤ (val x).natAbs := by
    have : (2:ℝ)^96 ≤ (val x).natAbs := by norm_num at lo ⊢; linarith
    exact_mod_cast this
  have hi : (val x).natAbs < 2^123 := by
    have : ((val x).natAbs : ℝ) < 2^123 := by norm_num at hi ⊢; linarith
    exact_mod_cast this
  obtain ⟨c, m, m1, m2, e⟩ := word_parts (le_trans (by norm_num) lo)
  refine ⟨c, m, ?_, ?_, m1, m2, e⟩
  · by_contra h
    have : 2^c ≤ 2^72 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_lt_mul_of_lt_of_le m2 this (by positivity)
    rw [e] at lo; omega
  · by_contra h
    have : 2^101 ≤ 2^c := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul m1 this
    rw [e] at hi; omega

theorem finite_minus {w : W} (h : finite w) : finite (fneg w) := finite_neg h

/-- Products with a power of two. -/
theorem mul_pow {a b : W} (fa : finite a) (fb : finite b) {i j m : ℕ} (va : val a = 2^i) (vb : (val b).natAbs = m*2^j) (m1 : m ≤ 2^24) (lo : 149 ≤ i+j)
    (hi : i+j ≤ 401) : finite (fmul a b) ∧ real (fmul a b) = real a*real b ∧ val (fmul a b)*2^149 = 2^i*val b := by
  have dv : ((2^j : ℕ) : ℤ) ∣ val b := by rw [← Int.dvd_natAbs, vb]; exact_mod_cast Dvd.intro_left _ rfl
  obtain ⟨n, hn⟩ := dv
  have nm : n.natAbs = m := by
    rw [hn, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm] at vb
    exact Nat.eq_of_mul_eq_mul_right (by positivity) vb
  have e : val a*val b = (n*2^(i+j-149))*2^149 := by
    rw [va, hn, mul_assoc, ← pow_add, Nat.sub_add_cancel lo, pow_add]; push_cast; ring
  obtain ⟨f, v⟩ := mul_exact fa fb e (fits_of m (i+j-149) (by rw [Int.natAbs_mul, Int.natAbs_pow, nm]; rfl) m1 (by omega))
  have v : val (fmul a b) = n*2^(i+j-149) := v
  have v' : val (fmul a b)*2^149 = 2^i*val b := by rw [v, ← e, va]
  refine ⟨f, ?_, v'⟩
  have : (val (fmul a b) : ℝ)*2^149 = 2^i*val b := by exact_mod_cast v'
  unfold real
  rw [va, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  linear_combination 2^149*this

/-- The sign tests after the last addition. -/
theorem add_sign {n : DF} {b : W} (f1 : finite n.hi) (f2 : finite n.lo) (fb : finite b) (h1 : |real n.hi| ≤ 1/2^20) (h2 : |real n.lo| ≤ 1/2^40)
    (h3 : |real b| ≤ 1/2^20) (h : 1/2^55 ≤ |dv n + real b|) :
    (flt 0#32 (asif_df_add_f n b).hi || (feq (asif_df_add_f n b).hi 0#32 && flt 0#32 (asif_df_add_f n b).lo)) = decide (0 < dv n + real b) ∧
    (flt (asif_df_add_f n b).hi 0#32 || (feq (asif_df_add_f n b).hi 0#32 && flt (asif_df_add_f n b).lo 0#32)) = decide (dv n + real b < 0) := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨o1, e1⟩ := two_real f1 fb (by norm_num at *; linarith)
  have hs : (asif_df_add_f n b).hi = fadd (asif_df_2sum n.hi b).hi (fadd (asif_df_2sum n.hi b).lo n.lo) := rfl
  generalize asif_df_2sum n.hi b = s at *
  have ss := o1.small
  have t0 := abs_add_le (real n.hi) (real b)
  have t1 : |real s.hi| ≤ 1/2^18 := by
    have := abs_add_le (dv s) (-real s.lo)
    rw [abs_neg, show dv s + -real s.lo = real s.hi by unfold dv; ring, e1] at this
    norm_num at *; linarith
  have t2 := abs_add_le (real s.lo) (real n.lo)
  obtain ⟨g1, d1⟩ := add_real o1.lo f2 (by norm_num at *; linarith)
  have l1 := abs_near d1
  generalize fadd s.lo n.lo = l at *
  have l2 : |real l| ≤ 1/2^38 := by norm_num at *; linarith
  have t3 := abs_add_le (real s.hi) (real l)
  obtain ⟨g2, d2⟩ := add_real o1.hi g1 (by norm_num at *; linarith)
  rw [← hs] at g2 d2
  generalize (asif_df_add_f n b).hi = H at *
  have total : |(real s.hi + real l) - (dv n + real b)| ≤ 1/2^62 := by
    rw [show (real s.hi + real l) - (dv n + real b) = real l - (real s.lo + real n.lo) by
      have : real s.hi = real n.hi + real b - real s.lo := by rw [← e1]; unfold dv; ring
      rw [this]; unfold dv; ring]
    norm_num at *; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = dv n + real b := ⟨_, rfl⟩
  rw [← hZ] at h total ⊢
  have zf : finite 0#32 ∧ val 0#32 = 0 := by unfold finite; decide +kernel
  have hr : real H = (val H : ℝ)/2^149 := rfl
  have a1 := abs_le.mp total
  have hh := abs_le.mp d2
  rcases le_abs.mp h with z | z
  · have p : 0 < real H := by
      by_contra q
      rw [abs_of_nonpos (not_lt.mp q)] at hh
      norm_num at *; linarith [hh.1, a1.1]
    have p : 0 < val H := by rw [hr] at p; exact_mod_cast (div_pos_iff_of_pos_right T).mp p
    have r1 : flt 0#32 H = true := (flt_iff zf.1 g2).mpr (by rw [zf.2]; exact p)
    have r2 : flt H 0#32 = false := by rw [Bool.eq_false_iff, ne_eq, flt_iff g2 zf.1, zf.2]; omega
    have r3 : feq H 0#32 = false := by rw [Bool.eq_false_iff, ne_eq, feq_iff g2 zf.1, zf.2]; omega
    rw [r1, r2, r3, decide_eq_true (by linarith [show (0:ℝ) < 1/2^55 by positivity]), decide_eq_false (by linarith [show (0:ℝ) < 1/2^55 by positivity])]
    exact ⟨rfl, rfl⟩
  · have p : real H < 0 := by
      by_contra q
      rw [abs_of_nonneg (not_lt.mp q)] at hh
      norm_num at *; linarith [hh.2, a1.2]
    have p : val H < 0 := by
      rw [hr] at p
      by_contra q
      have : (0:ℝ) ≤ val H := by exact_mod_cast not_lt.mp q
      exact absurd p (not_lt.mpr (div_nonneg this T.le))
    have r1 : flt 0#32 H = false := by rw [Bool.eq_false_iff, ne_eq, flt_iff zf.1 g2, zf.2]; omega
    have r2 : flt H 0#32 = true := (flt_iff g2 zf.1).mpr (by rw [zf.2]; exact p)
    have r3 : feq H 0#32 = false := by rw [Bool.eq_false_iff, ne_eq, feq_iff g2 zf.1, zf.2]; omega
    rw [r1, r2, r3, decide_eq_false (by linarith [show (0:ℝ) < 1/2^55 by positivity]), decide_eq_true (by linarith [show (0:ℝ) < 1/2^55 by positivity])]
    exact ⟨rfl, rfl⟩

/-! ### The rest -/

/-- The second word of the constant is not that of Euler's constant (it has the wrong sign), so the pair is only good to `1.6*10^-8`. -/
theorem gamma_words : Ok ⟨0x3f13c468#32, 0x32127677#32⟩ ∧ real 0x3f13c468#32 = 9684072/2^24 ∧ |dv ⟨0x3f13c468#32, 0x32127677#32⟩ - 5772156649/10^10| ≤ 16/10^9 ∧
    finite 0x3f7d32c6#32 ∧ real 0x3f7d32c6#32 = 16593606/2^24 := by
  have v1 : val 0x3f13c468#32 = 9684072*2^125 := by decide +kernel
  have v2 : val 0x32127677#32 = 9598583*2^99 := by decide +kernel
  have v3 : val 0x3f7d32c6#32 = 16593606*2^125 := by decide +kernel
  have r1 : real 0x3f13c468#32 = 9684072/2^24 := by unfold real; rw [v1]; push_cast; norm_num
  have r2 : real 0x32127677#32 = 9598583/2^50 := by unfold real; rw [v2]; push_cast; norm_num
  have r3 : real 0x3f7d32c6#32 = 16593606/2^24 := by unfold real; rw [v3]; push_cast; norm_num
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, r1, ?_, by unfold finite; decide +kernel, r3⟩
  · dsimp only; rw [r1, r2]; norm_num [abs_of_pos]
  · unfold dv; dsimp only; rw [r1, r2, abs_le]; constructor <;> norm_num

/-- `num` is `r - γ x` up to the quadratic term. -/
theorem rest_near {x r : W} (fx : finite x) (hx : |real x| ≤ 1/2^26) (fr : finite r) (hr : |real r| ≤ 1/2^23)
    (e : fmaf (fneg (fdiv 0x3f800000#32 (fmul x 0x5f800000#32))) (fmul x 0x5f800000#32) 0x3f800000#32 = r) :
    finite (AsIf.Tgamma.rest x).hi ∧ finite (AsIf.Tgamma.rest x).lo ∧ |real (AsIf.Tgamma.rest x).hi| ≤ 1/2^20 ∧ |real (AsIf.Tgamma.rest x).lo| ≤ 1/2^40 ∧
      |dv (AsIf.Tgamma.rest x) - (real r - 5772156649/10^10*real x)| ≤ 9/2^54 := by
  obtain ⟨og, g1, g2, fc, c1⟩ := gamma_words
  have sizes : |real 0x3f13c468#32*real x| ≤ 6/10*(1/2^26) := by
    rw [g1, abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul (by norm_num) hx (abs_nonneg _) (by norm_num)
  obtain ⟨m1, m2, m3, m4, m5⟩ := mulf_crude og fx (by dsimp only; refine sizes.trans (by norm_num))
  dsimp only at m3 m4 m5
  unfold AsIf.Tgamma.rest
  dsimp only
  rw [e]
  generalize asif_df_mul_f ⟨0x3f13c468#32, 0x32127677#32⟩ x = eg at *
  have h1 : |real eg.hi| ≤ 1/2^26 := by refine m3.trans ?_; norm_num at sizes ⊢; linarith
  have h2 : |real eg.lo| ≤ 1/2^45 := by refine m4.trans ?_; norm_num at sizes ⊢; linarith
  have h3 : |dv eg - dv ⟨0x3f13c468#32, 0x32127677#32⟩*real x| ≤ 1/2^60 := by refine m5.trans ?_; norm_num at sizes ⊢; linarith
  obtain ⟨o1, d1⟩ := two_real fr (finite_minus m1) (by rw [real_neg, abs_neg]; norm_num at *; linarith)
  rw [real_neg] at d1
  generalize asif_df_2sum r (fneg eg.hi) = s at *
  have s1 : |dv s| ≤ 1/2^22 := by
    rw [d1]; have := abs_add_le (real r) (-real eg.hi); rw [abs_neg] at this; norm_num at *; linarith
  have s0 := o1.small
  have s2 : |real s.hi| ≤ 1/2^21 := by
    have := abs_add_le (dv s) (-real s.lo)
    rw [abs_neg, show dv s + -real s.lo = real s.hi by unfold dv; ring] at this
    norm_num at *; linarith
  have z0 : finite 0#32 ∧ real 0#32 = 0 := ⟨by unfold finite; decide +kernel, by unfold real; rw [show val 0#32 = 0 by decide +kernel]; simp⟩
  obtain ⟨a1, a2, a3, a4⟩ := add_crude (r := s) (s := ⟨fneg eg.lo, 0#32⟩) (M := 1/2^21) o1.hi o1.lo (finite_minus m2) z0.1 s2
    (by norm_num at *; linarith) (by dsimp only; rw [real_neg, abs_neg]; norm_num at *; linarith) (by dsimp only; rw [z0.2]; norm_num) (by norm_num)
  have de : dv ⟨fneg eg.lo, 0#32⟩ = -real eg.lo := by unfold dv; dsimp only; rw [real_neg, z0.2, add_zero]
  rw [de] at a3 a4
  generalize asif_df_add s ⟨fneg eg.lo, 0#32⟩ = u at *
  have sum1 : |dv s + -real eg.lo| ≤ 1/2^21 := by have := abs_add_le (dv s) (-real eg.lo); rw [abs_neg] at this; norm_num at *; linarith
  have u2 : |real u.lo| ≤ 1/2^42 := by norm_num at *; linarith
  have u1 : |real u.hi| ≤ 1/2^20 := by
    have t1 := abs_near a3
    have t2 := abs_add_le (dv u) (-real u.lo)
    rw [abs_neg, show dv u + -real u.lo = real u.hi by unfold dv; ring] at t2
    norm_num at *; linarith
  have q1 : |real 0x3f7d32c6#32*real x| ≤ 9891/10^4*(1/2^26) := by
    rw [c1, abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul (by norm_num) hx (abs_nonneg _) (by norm_num)
  obtain ⟨p1, p2⟩ := mul_real fc fx (q1.trans (by norm_num))
  have p3 := abs_near p2
  generalize fmul 0x3f7d32c6#32 x = c at *
  have p4 : |real c| ≤ 9892/10^4*(1/2^26) := by norm_num at *; linarith
  have p5 : |real c*real x| ≤ 9892/10^4*(1/2^52) := by
    rw [abs_mul]
    calc _ ≤ 9892/10^4*(1/2^26)*(1/2^26) := mul_le_mul p4 hx (abs_nonneg _) (by positivity)
      _ = _ := by norm_num
  obtain ⟨w1, w2, w3, w4, -⟩ := prod_real p1 fx (p5.trans (by norm_num))
  generalize asif_df_2prod c x = v at *
  have v1 := abs_near w4
  have v2 := abs_near w3
  have v3 : |real v.lo| ≤ 1/2^50 := by
    have := abs_add_le (dv v) (-real v.hi)
    rw [abs_neg, show dv v + -real v.hi = real v.lo by unfold dv; ring] at this
    norm_num at *; linarith
  obtain ⟨b1, b2, b3, b4⟩ := add_crude (r := u) (s := v) (M := 1/2^20) a1 a2 w1 w2 u1 (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by norm_num at *; linarith) (by norm_num)
  generalize asif_df_add u v = n at *
  have sum2 : |dv u + dv v| ≤ 1/2^21 + 1/2^40 := by
    have := abs_add_le (dv u) (dv v); have := abs_near a3; norm_num at *; linarith
  have n2 : |real n.lo| ≤ 1/2^40 := by norm_num at *; linarith
  refine ⟨b1, b2, ?_, n2, ?_⟩
  · have t1 := abs_near b3
    have t2 := abs_add_le (dv n) (-real n.lo)
    rw [abs_neg, show dv n + -real n.lo = real n.hi by unfold dv; ring] at t2
    norm_num at *; linarith
  · have g3 : |(dv ⟨0x3f13c468#32, 0x32127677#32⟩ - 5772156649/10^10)*real x| ≤ 27/100/2^50 := by
      rw [abs_mul]
      calc _ ≤ 16/10^9*(1/2^26) := mul_le_mul g2 hx (abs_nonneg _) (by positivity)
        _ ≤ _ := by norm_num
    have split : dv n - (real r - 5772156649/10^10*real x) = (dv n - (dv u + dv v)) + (dv u - (dv s + -real eg.lo)) + dv v
        - (dv eg - dv ⟨0x3f13c468#32, 0x32127677#32⟩*real x) - (dv ⟨0x3f13c468#32, 0x32127677#32⟩ - 5772156649/10^10)*real x := by
      rw [d1]; unfold dv; ring
    rw [split]
    rw [abs_le] at *
    constructor <;> norm_num at * <;> linarith [b3.1, b3.2, a3.1, a3.2, h3.1, h3.2, g3.1, g3.2, v2.1, v2.2]

end AsIfReal.Tgamma
