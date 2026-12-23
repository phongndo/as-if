import AsIfReal.SeluConst
import AsIfReal.Asin
import AsIfReal.Expm1
import AsIf.MathCore.SeluMain

/-! The computed value of `as_if_seluf_cr` for `-20 < x ≤ -2^-51`. -/

namespace AsIfReal.Selu
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Selu Real
open AsIfReal.Softsign

set_option maxRecDepth 10000

/-- `c + x*p` for a computed `p`. -/
theorem horner {x p c : W} {P C a B : ℝ} (fx : finite x) (fp : finite p) (fc : finite c) (ha : |real x| ≤ a) (a1 : a ≤ 1/32)
    {ep ec e : ℝ} (hp : |real p - P| ≤ ep/2^24) (hc : |real c - C| ≤ ec/2^24) (ep1 : ep ≤ 1) (ec1 : ec ≤ 1)
    (hB : |C| + a*|P| ≤ B) (B1 : B ≤ 2) (he : 1.0001*(B + ec) + 1.0001*(ep/32) + 1/2^100 ≤ e) :
    finite (fmaf x p c) ∧ |real (fmaf x p c) - (C + real x*P)| ≤ e/2^24 := by
  have a0 := (abs_nonneg _).trans ha
  have ep0 : 0 ≤ ep := by have := (abs_nonneg _).trans hp; linarith
  have ec0 : 0 ≤ ec := by have := (abs_nonneg _).trans hc; linarith
  have x1 : |real x*(real p - P)| ≤ 1/32*(ep/2^24) := by
    rw [abs_mul]; exact mul_le_mul (ha.trans a1) hp (abs_nonneg _) (by norm_num)
  have x2 : |real x*P| ≤ a*|P| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have t3 := abs_add_le C (real x*P)
  obtain ⟨V, hV⟩ : ∃ V, V = C + real x*P := ⟨_, rfl⟩
  have sum : real x*real p + real c = V + ((real c - C) + real x*(real p - P)) := by rw [hV]; ring
  have t1 := abs_add_le V ((real c - C) + real x*(real p - P))
  have t2 := abs_add_le (real c - C) (real x*(real p - P))
  rw [← hV] at t3 ⊢
  have V1 : |V| ≤ B := t3.trans (by linarith)
  have V0 := abs_nonneg V
  obtain ⟨f, n⟩ := fma_real fx fp fc (by rw [sum]; norm_num at *; linarith)
  refine ⟨f, ?_⟩
  rw [sum] at n
  have t4 := abs_add_le (real (fmaf x p c) - (V + ((real c - C) + real x*(real p - P)))) ((real c - C) + real x*(real p - P))
  rw [show real (fmaf x p c) - (V + ((real c - C) + real x*(real p - P))) + ((real c - C) + real x*(real p - P)) =
    real (fmaf x p c) - V by ring] at t4
  generalize |V + ((real c - C) + real x*(real p - P))| = v at *
  generalize |real (fmaf x p c) - (V + ((real c - C) + real x*(real p - P)))| = n1 at *
  generalize |(real c - C) + real x*(real p - P)| = n2 at *
  crunch

/-- A product with `2^-q`. It is exact unless the first factor is small. -/
theorem mul_down {a w : W} {q : ℕ} (fa : finite a) (fw : finite w) (vw : val w = 2^(149-q)) (hq : q ≤ 70)
    (hi : |real a| ≤ 4) : finite (fmul a w) ∧ |real (fmul a w) - real a/2^q| ≤ 1/2^77 ∧
      (1/2^50 ≤ |real a| → real (fmul a w) = real a/2^q) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have r : |real a| = (value F.n (a.toNat % 2^31) : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, abs_int, (val_code a).1]
  have rw' : real w = 1/2^q := by
    unfold real
    rw [vw, div_eq_div_iff T.ne' (by positivity)]
    push_cast
    rw [← pow_add, one_mul]; congr 1; omega
  by_cases h : (q+1)*2^23 ≤ a.toNat % 2^31
  · have f := value_fields (c := a.toNat % 2^31) (by omega)
    obtain ⟨s, hs⟩ : ∃ s, a.toNat % 2^31/2^23 - 1 = q + s := ⟨a.toNat % 2^31/2^23 - 1 - q, by omega⟩
    have fin : a.toNat % 2^31 ≤ 0x40800000 := by
      by_contra n
      have : value F.n 0x40800000 < value F.n (a.toNat % 2^31) := value_strict (by omega)
      rw [show value F.n 0x40800000 = 2^151 by decide +kernel] at this
      rw [r, div_le_iff₀ T] at hi
      rw [show (4:ℝ)*2^149 = 2^151 by norm_num] at hi
      have : value F.n (a.toNat % 2^31) ≤ 2^151 := by exact_mod_cast hi
      omega
    rw [hs] at f
    obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + a.toNat % 2^31 % 2^23 := ⟨_, rfl⟩
    rw [← hm] at f
    obtain ⟨c, hc, cm⟩ : ∃ c : ℤ, val a = c*2^(q+s) ∧ c.natAbs = m := by
      have e := (val_code a).1
      rw [f] at e
      have e' : ((m*2^(q+s) : ℕ) : ℤ) = (m:ℤ)*2^(q+s) := by push_cast; rfl
      rcases Int.natAbs_eq (val a) with h | h
      · exact ⟨m, by rw [h, e, e'], Int.natAbs_natCast m⟩
      · exact ⟨-m, by rw [h, e, e']; ring, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
    obtain ⟨f', v⟩ := mul_exact (y := c*2^s) fa fw
      (by rw [hc, vw, show (2:ℤ)^149 = 2^q*2^(149-q) by rw [← pow_add]; congr 1; omega, pow_add]; ring)
      (fits_of m s (by rw [Int.natAbs_mul, cm, Int.natAbs_pow]; rfl) (by omega) (by omega))
    have g : real (fmul a w) = real a/2^q := by
      change real (mul a w) = _
      unfold real
      rw [v, hc]
      push_cast
      rw [pow_add]; field_simp
    exact ⟨f', by rw [g, _root_.sub_self, abs_zero]; positivity, fun _ => g⟩
  · have small : |real a| ≤ 1/2^54 := by
      have : value F.n (a.toNat % 2^31) ≤ value F.n (71*2^23) := value_le.mpr (by omega)
      rw [show value F.n (71*2^23) = 2^93 by decide +kernel] at this
      rw [r, div_le_iff₀ T]
      have : (value F.n (a.toNat % 2^31) : ℝ) ≤ ((2^93 : ℕ) : ℝ) := by exact_mod_cast this
      exact this.trans (by norm_num)
    have w1 : (1:ℝ)/2^q ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have p : |real a*(1/2^q)| ≤ 1/2^54 := by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/2^q by positivity)]
      exact (mul_le_mul small w1 (by positivity) (by positivity)).trans (by norm_num)
    obtain ⟨f, g⟩ := mul_real fa fw (by rw [rw']; exact p.trans (by norm_num))
    rw [rw', mul_one_div] at g
    rw [mul_one_div] at p
    refine ⟨f, by crunch, fun h => absurd (h.trans small) (by norm_num)⟩

/-- The end of the series, up to the factor `x`. -/
noncomputable def tailP (X : ℝ) : ℝ := 1/24 + X*(1/120 + X*(1/720 + X*(1/5040)))

theorem tail_near {x : W} (fx : finite x) (ha : |real x| ≤ 1/32) :
    finite (fmaf x (fmaf x (fmaf x 0x39500d01#32 0x3ab60b61#32) 0x3c088889#32) 0x3d2aaaab#32) ∧
    |real (fmaf x (fmaf x (fmaf x 0x39500d01#32 0x3ab60b61#32) 0x3c088889#32) 0x3d2aaaab#32) - tailP (real x)| ≤ (64/1000)/2^24 ∧
    |tailP (real x)| ≤ 42/1000 := by
  have c7 : real 0x39500d01#32 = (0xd00d01*2^113 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have c6 : real 0x3ab60b61#32 = (0xb60b61*2^116 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have c5 : real 0x3c088889#32 = (0x888889*2^119 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have c4 : real 0x3d2aaaab#32 = (0xaaaaab*2^121 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have fin (w : W) (h : w.toNat % 2^31 < 0x7f800000) : finite w := by unfold finite; rwa [F_sign, F_inf]
  have X0 := abs_nonneg (real x)
  have b7 : |(1/5040:ℝ)| = 1/5040 := abs_of_pos (by norm_num)
  obtain ⟨f1, n1⟩ := horner (P := 1/5040) (C := 1/720) (B := 14/10000) (ep := 1/1000) (ec := 1/1000) (e := 3/1000) fx (fin 0x39500d01#32 (by decide)) (fin 0x3ab60b61#32 (by decide)) ha le_rfl
    (by rw [c7, abs_le]; norm_num) (by rw [c6, abs_le]; norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos])
    (by norm_num) (by norm_num)
  have m1 : |1/720 + real x*(1/5040)| ≤ 14/10000 := by
    have := abs_add_le (1/720) (real x*(1/5040))
    rw [abs_mul, b7, abs_of_pos (by norm_num : (0:ℝ) < 1/720)] at this
    linarith
  obtain ⟨f2, n2⟩ := horner (C := 1/120) (B := 84/10000) (ep := 3/1000) (ec := 8/1000) (e := 17/1000) fx f1 (fin 0x3c088889#32 (by decide)) ha le_rfl
    n1 (by rw [c5, abs_le]; norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/120)]; linarith)
    (by norm_num) (by norm_num)
  have m2 : |1/120 + real x*(1/720 + real x*(1/5040))| ≤ 84/10000 := by
    have := abs_add_le (1/120) (real x*(1/720 + real x*(1/5040)))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/120)] at this
    have := mul_le_mul ha m1 (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨f3, n3⟩ := horner (C := 1/24) (B := 42/1000) (ep := 17/1000) (ec := 21/1000) (e := 64/1000) fx f2 (fin 0x3d2aaaab#32 (by decide)) ha le_rfl
    n2 (by rw [c4, abs_le]; norm_num) (by norm_num) (by norm_num) (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/24)]; linarith)
    (by norm_num) (by norm_num)
  refine ⟨f3, n3, ?_⟩
  have := abs_add_le (1/24) (real x*(1/120 + real x*(1/720 + real x*(1/5040))))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/24)] at this
  have := mul_le_mul ha m2 (abs_nonneg _) (by norm_num)
  unfold tailP
  linarith

/-- One more term of the series: `r` is `y` with an error `e/2^48`, so `r*x` is `y*x`. -/
theorem step_mul {r : DF} {x : W} {y a e H d : ℝ} (hr : Ok r) (fx : finite x) (ha : |real x| = a) (a1 : a ≤ 1/32) (a2 : 1/2^51 ≤ a)
    (near : |dv r - y| ≤ e/2^48) (hH : |real r.hi| ≤ H) (H1 : H ≤ 2) (low : 1/2^9 ≤ |real r.hi|) (hd : (e + 2.0001*H)*a ≤ d) :
    Ok (asif_df_mul_f r x) ∧ |dv (asif_df_mul_f r x) - y*real x| ≤ d/2^48 ∧ |real (asif_df_mul_f r x).hi| ≤ 1.0001*(H*a) := by
  have a0 : 0 ≤ a := ha ▸ abs_nonneg _
  have H0 : 0 ≤ H := (abs_nonneg _).trans hH
  have m : |real r.hi*real x| ≤ H*a := by rw [abs_mul, ha]; exact mul_le_mul_of_nonneg_right hH a0
  have Ha : H*a ≤ 2*(1/32) := mul_le_mul H1 a1 a0 (by norm_num)
  have lo : 1/2^60 ≤ |real r.hi*real x| := by
    rw [abs_mul, ha]
    calc (1:ℝ)/2^60 = 1/2^9*(1/2^51) := by norm_num
      _ ≤ _ := mul_le_mul low a2 (by positivity) (abs_nonneg _)
  obtain ⟨⟨X, p⟩, h, n⟩ := mulf_real hr fx (by norm_num at *; linarith) lo
  refine ⟨(ok_of_pair p).1, ?_, ?_⟩
  · have t := abs_add_le (dv (asif_df_mul_f r x) - dv r*real x) ((dv r - y)*real x)
    rw [show dv (asif_df_mul_f r x) - dv r*real x + (dv r - y)*real x = dv (asif_df_mul_f r x) - y*real x by ring, abs_mul, ha] at t
    have := mul_le_mul_of_nonneg_right near a0
    have e1 : e/2^48*a = e*a/2^48 := by ring
    have c := mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ 2/2^48 + 1/2^68)
    rw [add_mul] at hd
    norm_num at *; linarith
  · have := abs_near h
    norm_num at *; linarith

/-- `X*(1 + X/2 + ...)`, the series that the code sums. -/
noncomputable def headP (X : ℝ) : ℝ := (1 + (1/2 + (1/6 + X*tailP X)*X)*X)*X

/-- The end of the series does not matter. -/
theorem head_near {X z : ℝ} (hz : |X| = z) (h : |X| ≤ 1/32) : |headP X - (exp X - 1)| ≤ z*(7500*z^3)/2^48 := by
  have b := exp_bound (h.trans (by norm_num)) (show 0 < 8 by norm_num)
  have e : ∑ m ∈ Finset.range 8, X^m/(m.factorial : ℝ) = headP X + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, headP, tailP]
    push_cast; ring
  rw [e, abs_sub_comm] at b
  rw [show headP X - (exp X - 1) = headP X + 1 - exp X by ring]
  rw [hz] at b h
  have z0 : 0 ≤ z := hz ▸ abs_nonneg _
  refine b.trans ?_
  have p : z^4 ≤ (1/32)^4 := pow_le_pow_left₀ z0 h 4
  calc z^8*((Nat.succ 8 : ℕ)/((Nat.factorial 8 : ℕ)*(8:ℕ)) : ℝ) = z*z^3*(z^4*((Nat.succ 8 : ℕ)/((Nat.factorial 8 : ℕ)*(8:ℕ)) : ℝ)) := by ring
    _ ≤ z*z^3*((1/32)^4*((Nat.succ 8 : ℕ)/((Nat.factorial 8 : ℕ)*(8:ℕ)) : ℝ)) := by gcongr
    _ ≤ z*z^3*(7500/2^48) := by gcongr; norm_num [Nat.factorial]
    _ = _ := by ring

/-- `dv la` against `lambda*alpha`. -/
theorem la_pair : Ok la ∧ |dv la - lam*alpha| ≤ (68/1000)/2^48 ∧ |real la.hi| ≤ 17581/10000 ∧ 17580/10000 ≤ |real la.hi| ∧
    17580/10000 ≤ lam*alpha ∧ lam*alpha ≤ 17581/10000 := by
  have h : real la.hi = (0xe10966*2^126 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have l : real la.lo = (0xc81e06*2^100 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have n := abs_le.mp la_near
  unfold laQ at n
  have hp : 0 < real la.hi := by rw [h]; norm_num
  have lp : 0 < real la.lo := by rw [l]; norm_num
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos hp, abs_of_pos lp, h, l]; norm_num
  · unfold dv; rw [h, l, abs_le]; norm_num at *; constructor <;> linarith
  · rw [abs_of_pos hp, h]; norm_num
  · rw [abs_of_pos hp, h]; norm_num
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- The first sum of the series, `1/6 + x*(1/24 + ...)`. -/
theorem first_sum {x q : W} {a : ℝ} (ha : |real x| = a) (a1 : a ≤ 1/32) (fq : finite q)
    (n : |real q - real x*tailP (real x)| ≤ (107/1000)*a/2^24) (T : |tailP (real x)| ≤ 42/1000) :
    Ok (asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q) ∧
    |dv (asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q) - (1/6 + real x*tailP (real x))| ≤ (1795163*a + 32/100)/2^48 ∧
    |real (asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q).hi| ≤ 17/100 ∧
    1/2^9 ≤ |real (asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q).hi| := by
  have h : real 0x3e2aaaab#32 = (0xaaaaab*2^123 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have l : real 0xb1aaaaab#32 = (-0xaaaaab*2^98 : ℤ)/2^149 := Asin.real_of (by decide +kernel)
  have a0 : 0 ≤ a := ha ▸ abs_nonneg _
  have hp : 0 < real 0x3e2aaaab#32 := by rw [h]; norm_num
  have ln : real 0xb1aaaaab#32 < 0 := by rw [l]; norm_num
  have XT : |real x*tailP (real x)| ≤ 1/32*(42/1000) := by
    rw [abs_mul, ha]; exact mul_le_mul a1 T (abs_nonneg _) (by norm_num)
  generalize real x*tailP (real x) = Y at *
  have n' := abs_le.mp n
  have XT' := abs_le.mp XT
  have qs : |real q| ≤ 14/10000 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have qs' := abs_le.mp qs
  have hs : 0 < real 0x3e2aaaab#32 + real q := by rw [h]; norm_num at *; linarith
  obtain ⟨o, t, -, -, t1, t2⟩ := addf_real (r := ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩) (q := q)
    (by unfold finite; decide +kernel) (by unfold finite; decide +kernel)
    (by dsimp only; rw [abs_of_pos hp, abs_of_neg ln, h, l]; norm_num) fq
    (by dsimp only; rw [abs_of_pos hp, h]; norm_num at *; linarith)
    (by dsimp only; rw [abs_of_pos hp, abs_of_pos hs, h]; norm_num at *; linarith)
  dsimp only at t1 t2
  rw [abs_of_pos hs] at t1
  rw [abs_of_neg ln] at t2
  have c : |dv ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ - 1/6| ≤ (625/10000)/2^48 := by
    unfold dv; dsimp only; rw [h, l, abs_le]; constructor <;> norm_num
  generalize asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q = r at *
  have main : |dv r - (1/6 + Y)| ≤ (1795163*a + 32/100)/2^48 := by
    have t2 := abs_le.mp t2
    have c := abs_le.mp c
    rw [h] at t1
    rw [l] at t2
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have m := abs_le.mp main
  have o3 := abs_le.mp o.small
  have dr : dv r = real r.hi + real r.lo := rfl
  have rp : 0 < real r.hi := by
    by_contra neg
    rw [abs_of_nonpos (not_lt.mp neg)] at o3
    norm_num at *; linarith
  rw [abs_of_pos rp] at o3 ⊢
  refine ⟨o, main, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-- The high word of a pair near a number between 0.4 and 1.1. -/
theorem high_word {r : DF} {y d H : ℝ} (o : Ok r) (n : |dv r - y| ≤ d) (y0 : 4/10 ≤ y) (d1 : d ≤ 1/2^30) (h : (y + d)*(1 + 1/2^23) ≤ H) :
    0 < real r.hi ∧ |real r.hi| ≤ H ∧ 1/2^9 ≤ |real r.hi| := by
  have u := abs_le.mp n
  have s := abs_le.mp o.small
  have d : dv r = real r.hi + real r.lo := rfl
  have rp : 0 < real r.hi := by
    by_contra neg
    rw [abs_of_nonpos (not_lt.mp neg)] at s
    norm_num at *; linarith
  rw [abs_of_pos rp] at s ⊢
  refine ⟨rp, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-- `1/2 + p`. -/
theorem half_step {p : DF} {Y a k : ℝ} (o : Ok p) (a0 : 0 ≤ a) (a1 : a ≤ 1/32)
    (n : |dv p - Y| ≤ (k + 67/100*a)/2^48) (hp : |real p.hi| ≤ 1.0001*(17/100*a)) :
    Ok (asif_df_add ⟨0x3f000000#32, 0x00000000#32⟩ p) ∧
    |dv (asif_df_add ⟨0x3f000000#32, 0x00000000#32⟩ p) - (1/2 + Y)| ≤ (k + 12/10*a + 1001/1000)/2^48 := by
  have half : real 0x3f000000#32 = 1/2 := by rw [Asin.real_of (k := 2^148) (by decide +kernel)]; norm_num
  have zero : real 0x00000000#32 = 0 := by rw [Asin.real_of (k := 0) (by decide +kernel)]; norm_num
  have h2' := abs_le.mp hp
  have sp : 0 < real 0x3f000000#32 + real p.hi := by rw [half]; norm_num at h2' ⊢; linarith [h2'.1]
  obtain ⟨o3, n3⟩ := Asin.df_add_real (r := ⟨0x3f000000#32, 0x00000000#32⟩) (s := p) (L := 1/2^24*(1.0001*(17/100*a)))
    (by unfold finite; decide +kernel) (by unfold finite; decide +kernel) o.hi o.lo
    (by dsimp only; rw [zero, abs_zero, zero_add]; exact o.small.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
    (by dsimp only; rw [abs_of_pos sp, half]; norm_num at h2' ⊢; linarith [h2'.1])
    (by dsimp only; rw [half, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num at hp ⊢; linarith)
  dsimp only at n3
  rw [abs_of_pos sp, half, show dv ⟨0x3f000000#32, 0x00000000#32⟩ = 1/2 by unfold dv; dsimp only; rw [half, zero, add_zero]] at n3
  refine ⟨o3, ?_⟩
  have u := abs_le.mp n3
  have v := abs_le.mp n
  have h := h2'.2
  clear n3 n h2' sp hp half zero o3 o
  generalize dv (asif_df_add ⟨0x3f000000#32, 0x00000000#32⟩ p) = z at *
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith [u.1, u.2, v.1, v.2]

/-- `p + 1`. -/
theorem one_step {p : DF} {Y a k : ℝ} (o : Ok p) (a0 : 0 ≤ a) (a1 : a ≤ 1/32)
    (n : |dv p - Y| ≤ (k + 206/100*a)/2^48) (hp : |real p.hi| ≤ 1.0001*(506/1000*a)) :
    Ok (asif_df_add_f p 0x3f800000#32) ∧
    |dv (asif_df_add_f p 0x3f800000#32) - (1 + Y)| ≤ (k + 31/10*a + 10001/10000)/2^48 := by
  have one : real 0x3f800000#32 = 1 := by rw [Asin.real_of (k := 2^149) (by decide +kernel)]; norm_num
  have h4' := abs_le.mp hp
  have sp : 0 < real p.hi + real 0x3f800000#32 := by rw [one]; norm_num at h4' ⊢; linarith [h4'.1]
  obtain ⟨o5, u, -, -, t1, t2⟩ := addf_real (r := p) (q := 0x3f800000#32) o.hi o.lo
    (o.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) (by unfold finite; decide +kernel)
    (by rw [one, abs_one]; norm_num at hp ⊢; linarith)
    (by rw [abs_of_pos sp, one]; norm_num at hp h4' ⊢; linarith [h4'.1])
  rw [abs_of_pos sp, one] at t1
  rw [one] at t2
  have lo4 := o.small.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  refine ⟨o5, ?_⟩
  have u := abs_le.mp t2
  have v := abs_le.mp n
  have h := h4'.2
  clear t2 n h4' sp hp one o5 o
  generalize dv (asif_df_add_f p 0x3f800000#32) = z at *
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith [u.1, u.2, v.1, v.2]

/-- The last product. -/
theorem last_step {p : DF} {M a E e : ℝ} (o : Ok p) (a0 : 0 ≤ a) (a1 : a ≤ 2) (a2 : 1/2^55 ≤ |real p.hi|)
    (n : |dv p - M| ≤ E/2^48) (hp : |real p.hi| ≤ a) (e1 : E + 608/100*a ≤ e) :
    Ok (asif_df_mul la p) ∧ |dv (asif_df_mul la p) - lam*alpha*M| ≤ lam*alpha*(e/2^48) := by
  obtain ⟨ol, l1, l2, l3, l4, l5⟩ := la_pair
  have m : |real la.hi*real p.hi| ≤ 17581/10000*a := by rw [abs_mul]; exact mul_le_mul l2 hp (abs_nonneg _) (by norm_num)
  have lo : 1/2^60 ≤ |real la.hi*real p.hi| := by
    rw [abs_mul]
    calc (1:ℝ)/2^60 ≤ 1*(1/2^55) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) a2 (by positivity) (abs_nonneg _)
  obtain ⟨r1, r2⟩ := Hypot1.df_mul_real ol.hi ol.lo o.hi o.lo
    (ol.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (o.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) (m.trans (by norm_num; linarith)) lo
  refine ⟨r1, ?_⟩
  have dp : |dv p| ≤ (1 + 1/2^24)*a := by
    have := abs_add_le (real p.hi) (real p.lo)
    have s := o.small
    have : dv p = real p.hi + real p.lo := rfl
    rw [this]; norm_num at *; linarith
  have r3 := r2.trans (mul_le_mul_of_nonneg_left m (by positivity))
  have t1 : |(dv la - lam*alpha)*dv p| ≤ (68/1000)/2^48*((1 + 1/2^24)*a) := by
    rw [abs_mul]; exact mul_le_mul l1 dp (abs_nonneg _) (by positivity)
  have t2 : |lam*alpha*(dv p - M)| ≤ lam*alpha*(E/2^48) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < lam*alpha)]; exact mul_le_mul_of_nonneg_left n (by linarith)
  have e3 : lam*alpha*(E/2^48) + lam*alpha*(608/100*a/2^48) ≤ lam*alpha*(e/2^48) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← add_div]; gcongr
  have e4 : 17580/10000*(608/100*a/2^48) ≤ lam*alpha*(608/100*a/2^48) := mul_le_mul_of_nonneg_right l4 (by positivity)
  have split : dv (asif_df_mul la p) - lam*alpha*M = (dv (asif_df_mul la p) - dv la*dv p) + ((dv la - lam*alpha)*dv p + lam*alpha*(dv p - M)) := by ring
  rw [split]
  have q1 := abs_add_le (dv (asif_df_mul la p) - dv la*dv p) ((dv la - lam*alpha)*dv p + lam*alpha*(dv p - M))
  have q2 := abs_add_le ((dv la - lam*alpha)*dv p) (lam*alpha*(dv p - M))
  refine q1.trans ?_
  clear q1 split r2 m lo l1 l2 l3 dp n hp a2
  generalize (dv la - lam*alpha)*dv p = u at *
  generalize lam*alpha*(dv p - M) = w at *
  generalize dv (asif_df_mul la p) - dv la*dv p = z at *
  norm_num at r3 t1 e4 ⊢
  linarith

/-- **The value of the series branch.** -/
theorem near_value {x : W} (fx : finite x) {a : ℝ} (ha : |real x| = a) (a1 : a ≤ 1/32) (a2 : 1/2^51 ≤ a) :
    Ok (near x) ∧ |dv (near x) - lam*alpha*(exp (real x) - 1)| ≤ lam*alpha*(a*(912/100 + 74/10*a + 1803000*a^3)/2^48) := by
  have a0 : 0 ≤ a := ha ▸ abs_nonneg _
  obtain ⟨ft, nt, bt⟩ := tail_near fx (ha.trans_le a1)
  unfold near AsIf.Selu.ratio
  dsimp only
  generalize fmaf x (fmaf x (fmaf x 0x39500d01#32 0x3ab60b61#32) 0x3c088889#32) 0x3d2aaaab#32 = t at *
  -- The product with the end of the series.
  have tb : |real t| ≤ 421/10000 := by have := abs_near nt; norm_num at this ⊢; linarith
  have xt : |real x*real t| ≤ a*(421/10000) := by rw [abs_mul, ha]; exact mul_le_mul_of_nonneg_left tb a0
  obtain ⟨fq, nq⟩ := mul_real fx ft (xt.trans (by norm_num; linarith))
  have nq' : |real (fmul x t) - real x*tailP (real x)| ≤ (107/1000)*a/2^24 := by
    have s := abs_sub_le (real (fmul x t)) (real x*real t) (real x*tailP (real x))
    rw [← mul_sub, abs_mul (real x), ha] at s
    have := mul_le_mul_of_nonneg_left nt a0
    clear nt bt ft fq fx tb
    norm_num at nq xt a2 s this ⊢; linarith
  obtain ⟨o1, n1, h1, l1⟩ := first_sum ha a1 fq nq' bt
  have XT : |real x*tailP (real x)| ≤ 1/32*(42/1000) := by
    rw [abs_mul, ha]; exact mul_le_mul a1 bt (abs_nonneg _) (by norm_num)
  have hhead : headP (real x) = (1 + (1/2 + (1/6 + real x*tailP (real x))*real x)*real x)*real x := rfl
  have trunc := head_near ha (ha.trans_le a1)
  rw [hhead] at trunc
  clear hhead nq nq' nt bt xt tb ft
  generalize asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (fmul x t) = p1 at *
  generalize real x*tailP (real x) = T at *
  have aa : a*a ≤ 1/32*a := mul_le_mul_of_nonneg_right a1 a0
  have aa0 : 0 ≤ a*a := mul_nonneg a0 a0
  have a3 : a*a*a ≤ 1/32*(a*a) := by rw [mul_comm (1/32:ℝ)]; exact mul_le_mul_of_nonneg_left a1 aa0
  have a30 : 0 ≤ a*a*a := mul_nonneg aa0 a0
  -- `x/6 + ...`
  obtain ⟨o2, n2, h2⟩ := step_mul (d := 1795163*(a*a) + 67/100*a) o1 fx ha a1 a2 n1 h1 (by norm_num) l1
    (by clear * - aa a0; linarith)
  have P1 : |(1/6 + T)*real x| ≤ 17/100*a := by
    rw [abs_mul, ha]
    refine mul_le_mul_of_nonneg_right ?_ a0
    have := abs_le.mp XT
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  generalize asif_df_mul_f p1 x = p2 at *
  generalize (1/6 + T)*real x = Y1 at *
  have Y1' := abs_le.mp P1
  -- `1/2 + ...`
  obtain ⟨o3, n3⟩ := half_step o2 a0 a1 n2 h2
  obtain ⟨-, h3, l3⟩ := high_word (H := 506/1000) o3 n3 (by linarith [Y1'.1]) (by clear * - aa a1 a0; norm_num; linarith)
    (by clear * - aa a1 a0 Y1'; norm_num at *; linarith [Y1'.2])
  generalize asif_df_add ⟨0x3f000000#32, 0x00000000#32⟩ p2 = p3 at *
  -- `x/2 + ...`
  obtain ⟨o4, n4, h4⟩ := step_mul (d := 1795163*(a*a*a) + 206/100*a) o3 fx ha a1 a2 n3 h3 (by norm_num) l3
    (by clear * - aa a0; linarith)
  have P3 : |(1/2 + Y1)*real x| ≤ 506/1000*a := by
    rw [abs_mul, ha]
    refine mul_le_mul_of_nonneg_right ?_ a0
    rw [abs_le]; constructor <;> linarith [Y1'.1, Y1'.2]
  clear n2 h2 n3 h3 l3 n1 h1 l1 XT P1 Y1'
  generalize asif_df_mul_f p3 x = p4 at *
  generalize (1/2 + Y1)*real x = Y3 at *
  have Y3' := abs_le.mp P3
  -- `1 + ...`
  obtain ⟨o5, n5⟩ := one_step o4 a0 a1 n4 h4
  obtain ⟨-, h5, l5⟩ := high_word (H := 1002/1000 + 51/100*a) o5 n5 (by linarith [Y3'.1]) (by clear * - aa a3 a1 a0; norm_num; linarith)
    (by clear * - aa a3 a1 a0 Y3'; norm_num at *; linarith [Y3'.2])
  generalize asif_df_add_f p4 0x3f800000#32 = p5 at *
  obtain ⟨o6, n6, h6⟩ := step_mul (d := a*(1795163*(a*a*a) + 42/10*a + 3007/1000)) o5 fx ha a1 a2 n5 h5 (by linarith) l5
    (by
      have : (1795163*(a*a*a) + 31/10*a + 10001/10000 + 2.0001*(1002/1000 + 51/100*a))*a ≤ (1795163*(a*a*a) + 42/10*a + 3007/1000)*a :=
        mul_le_mul_of_nonneg_right (by linarith) a0
      linarith)
  generalize asif_df_mul_f p5 x = p6 at *
  have six : 1795163*(a*a*a) + 42/10*a + 3007/1000 ≤ 60 := by clear * - aa a3 a1 a0; linarith
  have E60 : a*(1795163*(a*a*a) + 42/10*a + 3007/1000) ≤ a*60 := mul_le_mul_of_nonneg_left six a0
  -- The size of the last factor.
  have low : 9/10*a ≤ |(1 + Y3)*real x| := by
    rw [abs_mul, ha]
    refine mul_le_mul_of_nonneg_right ?_ a0
    rw [le_abs]; left; linarith [Y3'.1]
  have hl : 1/2^55 ≤ |real p6.hi| := by
    have t1 := abs_add_le (dv p6) ((1 + Y3)*real x - dv p6)
    rw [abs_sub_comm ((1 + Y3)*real x), add_sub_cancel] at t1
    have t2 := abs_add_le (real p6.hi) (real p6.lo)
    rw [show real p6.hi + real p6.lo = dv p6 from rfl] at t2
    have t3 := o6.small
    clear * - t1 t2 t3 low n6 E60 a2
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  have aq : a*a*(51/100) ≤ a*(1/32)*(51/100) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) a0
  obtain ⟨o7, n7⟩ := last_step (a := 1.0001*((1002/1000 + 51/100*a)*a)) (e := a*(911/100 + 74/10*a + 1795163*(a*a*a))) o6 (by positivity)
    (by clear * - aq a1 a0; norm_num at *; linarith) hl n6 h6 (by clear * - aa0 a0; norm_num; linarith)
  refine ⟨o7, ?_⟩
  have A0 : 0 < lam*alpha := mul_pos lam_pos alpha_pos
  have t := abs_sub_le (dv (asif_df_mul la p6)) (lam*alpha*((1 + Y3)*real x)) (lam*alpha*(exp (real x) - 1))
  rw [← mul_sub (lam*alpha), abs_mul (lam*alpha), abs_of_pos A0] at t
  have s := mul_le_mul_of_nonneg_left trunc A0.le
  refine t.trans ((add_le_add n7 s).trans ?_)
  rw [← mul_add, ← add_div]
  refine mul_le_mul_of_nonneg_left ?_ A0.le
  gcongr
  rw [show a^3 = a*a*a by ring, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) a0

/-- `2^k` for the exponents that occur. -/
theorem power_word {q : ℕ} (hq : q ≤ 40) : finite ((BitVec.ofInt 32 (-(q:ℤ)) + 127#32) <<< 23) ∧
    val ((BitVec.ofInt 32 (-(q:ℤ)) + 127#32) <<< 23) = 2^(149-q) := by
  have all : ((List.range 41).all fun q => decide (((BitVec.ofInt 32 (-(q:ℤ)) + 127#32) <<< 23 : W).toNat % 2^31 < F.inf ∧
      val ((BitVec.ofInt 32 (-(q:ℤ)) + 127#32) <<< 23) = 2^(149-q))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all q (List.mem_range.mpr (by omega)))

/-- `e^x - 1` from the pair for `e^x`. -/
theorem less_value {v : DF} {k : W} {q : ℕ} {E ε : ℝ} (o : Ok v) (hk : k.toInt = -(q:ℤ)) (hq : q ≤ 30)
    (n : |dv v - E*2^q| ≤ ε*(E*2^q)) (lo : 98/100 ≤ E*2^q) (hi : E*2^q ≤ 202/100) (E1 : E ≤ 97/100) (ε1 : ε ≤ 1/2^38) :
    Ok (less v k) ∧ |dv (less v k) - (E - 1)| ≤ (ε*2^48*E + 1001/1000)/2^48 := by
  obtain ⟨fw, vw⟩ := power_word (q := q) (by omega)
  have ek : k = BitVec.ofInt 32 (-(q:ℤ)) := by rw [← hk, BitVec.ofInt_toInt]
  have Q0 : (0:ℝ) < 2^q := by positivity
  have Q1 : (1:ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have Q2 : (2:ℝ)^q ≤ 2^30 := pow_le_pow_right₀ (by norm_num) hq
  have E0 : 0 < E := by
    by_contra neg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp neg) Q0.le
    linarith
  have small : ε*(E*2^q) ≤ 1/2^38*(202/100) := mul_le_mul ε1 hi (by positivity) (by positivity)
  have u := abs_le.mp n
  have s := abs_le.mp o.small
  have d : dv v = real v.hi + real v.lo := rfl
  have H0 : 0 < real v.hi := by
    by_contra neg
    rw [abs_of_nonpos (not_lt.mp neg)] at s
    norm_num at s small; linarith [s.1, s.2, u.1]
  rw [abs_of_pos H0] at s
  have h1 : 96/100 ≤ real v.hi := by norm_num at s small; linarith [s.1, s.2, u.1]
  have h2 : real v.hi ≤ 204/100 := by norm_num at s small; linarith [s.1, s.2, u.2]
  have l1 : |real v.lo| ≤ 1 := by rw [abs_le]; norm_num at s ⊢; constructor <;> linarith [s.1, s.2]
  obtain ⟨fh, -, eh⟩ := mul_down o.hi fw vw (by omega) (by rw [abs_of_pos H0]; linarith)
  have eh := eh (by rw [abs_of_pos H0]; norm_num; linarith)
  obtain ⟨fl, el, -⟩ := mul_down o.lo fw vw (by omega) (by linarith)
  unfold less
  rw [ek]
  generalize fmul v.hi ((BitVec.ofInt 32 (-(q:ℤ)) + 127#32) <<< 23) = H at *
  generalize fmul v.lo ((BitVec.ofInt 32 (-(q:ℤ)) + 127#32) <<< 23) = L at *
  have one : real (fneg 0x3f800000#32) = -1 := by
    rw [real_neg, Asin.real_of (k := 2^149) (by decide +kernel)]; norm_num
  -- Everything divided by `2^q`.
  obtain ⟨g, hg⟩ : ∃ g, g = real v.lo/2^q := ⟨_, rfl⟩
  have g1 : |g| ≤ 1/2^24*real H := by
    rw [hg, eh, abs_div, abs_of_pos Q0, ← mul_div_assoc]
    have := o.small
    rw [abs_of_pos H0] at this
    gcongr
  have Hl : 96/100/2^30 ≤ real H := by
    rw [eh]; exact div_le_div₀ H0.le h1 Q0 Q2
  have near : |real H + g - E| ≤ ε*E := by
    have e : real H + g - E = (dv v - E*2^q)/2^q := by rw [eh, hg, d]; field_simp
    rw [e, abs_div, abs_of_pos Q0, div_le_iff₀ Q0]
    linarith
  rw [← hg] at el
  have εE : ε*E ≤ 1/2^38*1 := mul_le_mul ε1 (by linarith) E0.le (by positivity)
  clear u s d H0 h1 h2 l1 n lo hi small hg eh vw fw o Q0 Q1 Q2
  have g' := abs_le.mp g1
  have n' := abs_le.mp near
  have el' := abs_le.mp el
  have Ls : |real L| ≤ 1/2^24*real H + 1/2^77 := by
    have := abs_near el; linarith
  have Hp : 0 < real H := by norm_num at Hl; linarith
  have Hu : real H ≤ 971/1000 := by norm_num at g' n' εE; linarith [g'.1, n'.2]
  have neg : real H + real (fneg 0x3f800000#32) < 0 := by rw [one]; linarith
  have f1 : finite (fneg 0x3f800000#32) := by unfold finite; decide +kernel
  obtain ⟨r, t, -, -, t1, t2⟩ := addf_real (r := ⟨H, L⟩) (q := fneg 0x3f800000#32) fh fl
    (by dsimp only; rw [abs_of_pos Hp]; norm_num at Ls Hl ⊢; linarith) f1
    (by dsimp only; rw [abs_of_pos Hp, one]; norm_num; linarith)
    (by dsimp only; rw [abs_of_pos Hp, abs_of_neg neg, one]; norm_num; linarith)
  dsimp only at t1 t2
  rw [abs_of_neg neg, one] at t1
  rw [one, show dv ⟨H, L⟩ = real H + real L from rfl] at t2
  refine ⟨r, ?_⟩
  have t2' := abs_le.mp t2
  generalize dv (asif_df_add_f ⟨H, L⟩ (fneg 0x3f800000#32)) = z at *
  have e : (ε*2^48*E + 1001/1000)/2^48 = ε*E + 1001/1000/2^48 := by ring
  rw [e, abs_le]
  generalize ε*E = w at *
  clear t2 near g1 el neg f1 fh fl one r e ε1
  constructor <;> norm_num at * <;> linarith [t2'.1, t2'.2, n'.1, n'.2, el'.1, el'.2]

/-- **The value of the branch with the exponential function.** -/
theorem far_value {x : W} (fx : finite x) {e : ℕ} (he : e ≤ 7) (h : (val x).natAbs ≤ 2^(149+e))
    (lo : -20 < real x) (hi : real x ≤ -(1/32)) :
    Ok (far x) ∧ |dv (far x) - lam*alpha*(exp (real x) - 1)| ≤
      lam*alpha*((((1095/100 + 5*2^e)*exp (real x) + 71/10))/2^48) := by
  have C := computed fx he h
  have q1 := tiny_error he
  unfold far
  generalize real x = X at *
  generalize asif_exp_df_scaled ⟨x, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨pair, -, -, err, low, high⟩ := C
  have l := ln2_bounds
  have E0 := exp_pos X
  -- The exponent.
  have e1 : exp X ≤ 97/100 := by
    have a := add_one_le_exp (-X)
    have b : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
    by_contra m
    have m := mul_lt_mul_of_pos_right (not_le.mp m) (exp_pos (-X))
    rw [b] at m
    linarith
  have k0 : k.toInt ≤ 0 := by
    by_contra n
    have a : (2:ℝ)^(-k.toInt) ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul e1 a (by positivity) (by norm_num)
    norm_num at this low; linarith
  have k1 : -30 ≤ k.toInt := by
    by_contra n
    have a : (2:ℝ)^(31:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b : (2:ℝ)^(31:ℤ) = exp (31*log 2) := by
      rw [show (31:ℝ)*log 2 = log 2*(31:ℕ) by push_cast; ring, exp_mul, exp_log (by norm_num), rpow_natCast]
      norm_cast
    have c := add_one_le_exp (X + 31*log 2)
    have d : exp X*(2:ℝ)^(31:ℤ) ≤ 2.02 := le_trans (mul_le_mul_of_nonneg_left a E0.le) high
    rw [b, ← exp_add] at d
    linarith [l.1]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, k.toInt = -(q:ℤ) := ⟨(-k.toInt).toNat, by omega⟩
  have pw : (2:ℝ)^(-k.toInt) = 2^q := by rw [hq, neg_neg, zpow_natCast]
  rw [pw] at err low high
  have o : Ok v := by
    have := Expm1.pair_ratio pair
    exact ⟨pair.hi, pair.lo, by rw [one_div, inv_mul_eq_div]; exact this⟩
  obtain ⟨s, n⟩ := less_value (ε := (17 + 5*2^e)/2^48) o hq (by omega) err (by norm_num at low ⊢; exact low) (by norm_num at high ⊢; exact high) e1 q1
  have ee : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have e0 : (0:ℝ) ≤ 2^e := by positivity
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^48 ≠ 0)] at n
  have eb : (17 + 5*2^e)*exp X ≤ (17 + 5*2^7)*1 := mul_le_mul (by linarith) (by linarith) E0.le (by norm_num)
  have n1 := abs_le.mp n
  have n2 := abs_le.mp s.small
  have dd : dv (less v k) = real (less v k).hi + real (less v k).lo := rfl
  have neg : real (less v k).hi < 0 := by
    by_contra m
    rw [abs_of_nonneg (not_lt.mp m)] at n2
    norm_num at n1 n2 eb; linarith [n1.2, n2.1]
  rw [abs_of_neg neg] at n2
  refine last_step (a := 1.0001*(1 - exp X)) (E := (17 + 5*2^e)*exp X + 1001/1000) s (by linarith) (by linarith) ?_ n ?_ ?_
  · rw [abs_of_neg neg]; norm_num at n1 n2 eb ⊢; linarith [n1.2, n2.1]
  · rw [abs_of_neg neg]; norm_num at n1 n2 eb ⊢; linarith [n1.1, n2.2]
  · linarith

end AsIfReal.Selu
