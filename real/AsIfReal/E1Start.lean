import AsIfReal.E1Walk
import AsIfReal.E1Series
import AsIf.MathCore.E1Start

/-! The starting values of the walks for `E_1`: at 100, and where `E_1` is 9/64. -/

namespace AsIfReal.E1
open AsIf AsIf.E1 AsIf.MathCore Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

theorem convs_sound {A s : ℕ} {x : ℝ} (hx : x = (A:ℝ)/2^s) (m i : ℕ) {a b c d : ℤ} {k : ℤ → ℤ → Bool}
    (ha : (a:ℝ) = num i x*2^(s*i)) (hb : (b:ℝ) = num (i+1) x*2^(s*(i+1))) (hc : (c:ℝ) = den i x*2^(s*i))
    (hd : (d:ℝ) = den (i+1) x*2^(s*(i+1))) (ok : convs A s m i a b c d k = true) :
    ∃ b d : ℤ, (b:ℝ) = num (i+1+m) x*2^(s*(i+1+m)) ∧ (d:ℝ) = den (i+1+m) x*2^(s*(i+1+m)) ∧ k b d = true := by
  have S0 : (0:ℝ) < 2^s := by positivity
  have hA : (A:ℝ) = x*2^s := by rw [hx]; field_simp
  induction m generalizing i a b c d with
  | zero => exact ⟨b, d, hb, hd, ok⟩
  | succ m ih =>
    rw [convs, AsIf.Program.forceNat_eq, AsIf.Program.forceNat_eq, AsIf.Program.forceNat_eq, AsIf.EFT.Lane.forceInt_eq,
      AsIf.EFT.Lane.forceInt_eq] at ok
    have two : (2:ℝ)^(2*s) = 2^s*2^s := by rw [two_mul, pow_add]
    have p1 : (2:ℝ)^(s*(i+1)) = 2^(s*i)*2^s := by rw [mul_add, mul_one, pow_add]
    have p2 : (2:ℝ)^(s*(i+1+1)) = 2^(s*i)*2^s*2^s := by rw [mul_add, mul_one, pow_add, p1]
    obtain ⟨b', d', e1, e2, e3⟩ := ih (i+1) hb (by
      rw [show num (i+1+1) x = (x+2*i+3)*num (i+1) x - (i+1)^2*num i x from rfl]
      push_cast; rw [ha, hb, hA, two, p2, p1]; ring) hd (by
      rw [show den (i+1+1) x = (x+2*i+3)*den (i+1) x - (i+1)^2*den i x from rfl]
      push_cast; rw [hc, hd, hA, two, p2, p1]; ring) ok
    refine ⟨b', d', ?_, ?_, e3⟩
    · rw [e1, show i+1+1+m = i+1+(m+1) by omega]
    · rw [e2, show i+1+1+m = i+1+(m+1) by omega]

/-- The value of `G` at a rational point. -/
theorem gOk_sound {A s n lo k j : ℕ} (ok : gOk A s n lo k j = true) :
    0 < A ∧ (lo:ℝ)/2^k ≤ G ((A:ℝ)/2^s) ∧ G ((A:ℝ)/2^s) ≤ ((lo:ℝ)+1)/2^k + 1/2^j := by
  obtain ⟨x, hx⟩ : ∃ x, x = (A:ℝ)/2^s := ⟨_, rfl⟩
  have S0 : (0:ℝ) < 2^s := by positivity
  obtain ⟨b, d, eb, ed, ok⟩ := convs_sound hx n 0 (by simp [num]) (by simp [num]) (by simp [den])
    (by rw [hx]; simp only [den, zero_add, mul_one]; push_cast; field_simp) ok
  simp only [factN_eq, fact_eq, Nat.one_mul, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at ok
  obtain ⟨o1, o2, A0, o3⟩ := ok
  have x0 : 0 < x := by rw [hx]; exact div_pos (by exact_mod_cast A0) S0
  obtain ⟨c1, c2⟩ := conv_near x0 n
  rw [show 0+1+n = n+1 by omega] at eb ed
  have p := den_pos x0 (n+1)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2^(s*(n+1)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  rw [← hq] at eb ed
  have d0 : (0:ℝ) < d := by rw [ed]; positivity
  have r : num (n+1) x/den (n+1) x = (b:ℝ)/d := by rw [eb, ed, mul_div_mul_right _ _ q0.ne']
  have g : gap n x ≤ 1/2^j := by
    unfold gap
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have o3 : (((n+1).factorial : ℕ) : ℝ)^2*2^((2*(n+1)+1)*s+j) ≤ A*(d*d) := by exact_mod_cast o3
    have e : (2:ℝ)^((2*(n+1)+1)*s+j) = q*q*2^s*2^j := by
      rw [hq, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [e, ed, show (A:ℝ) = x*2^s by rw [hx]; field_simp] at o3
    refine le_of_mul_le_mul_right ?_ (show 0 < q*q*2^s by positivity)
    linarith
  have o1 : (lo:ℝ)*d ≤ b*2^k := by exact_mod_cast o1
  have o2 : (b:ℝ)*2^k ≤ (lo+1)*d := by exact_mod_cast o2
  rw [r] at c1 c2
  rw [← hx]
  refine ⟨A0, le_trans ?_ c1, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) d0]; exact o1
  · have : (b:ℝ)/d ≤ ((lo:ℝ)+1)/2^k := by rw [div_le_div_iff₀ d0 (by positivity)]; exact o2
    linarith

/-! ### At 100 -/

theorem exp_100 : ∃ r : ℝ, r = (363916618873/133877442384)^100 ∧ |exp 100 - r| ≤ 1/2^60*r := by
  refine ⟨_, rfl, ?_⟩
  have h := abs_le.mp exp_one_near_20
  have e : exp 100 = exp 1^100 := by rw [exp_one_pow]; norm_num
  have lo : ((363916618873:ℝ)/133877442384 - 1/10^20)^100 ≤ exp 1^100 := pow_le_pow_left₀ (by norm_num) (by linarith [h.1]) _
  have hi : exp 1^100 ≤ ((363916618873:ℝ)/133877442384 + 1/10^20)^100 := pow_le_pow_left₀ (exp_pos 1).le (by linarith [h.2]) _
  have lo' : (1 - 1/2^60)*(363916618873/133877442384:ℝ)^100 ≤ ((363916618873:ℝ)/133877442384 - 1/10^20)^100 := by norm_num
  have hi' : ((363916618873:ℝ)/133877442384 + 1/10^20)^100 ≤ (1 + 1/2^60)*(363916618873/133877442384:ℝ)^100 := by norm_num
  rw [e, abs_le]
  constructor <;> linarith

/-- The state at 100. -/
theorem start_high : Holds 330 100 f100 y100 128 := by
  obtain ⟨r, hr, h⟩ := exp_100
  have h := abs_le.mp h
  have r0 : 0 < r := by rw [hr]; positivity
  have E0 := exp_pos (100:ℝ)
  constructor
  · have a : |100*r*(f100:ℝ) - 2^330| ≤ 1/2^62*2^330 := by rw [hr]; unfold f100; push_cast; rw [abs_le]; constructor <;> norm_num
    have a := abs_le.mp a
    have f0 : (0:ℝ) ≤ 100*f100 := by positivity
    have b1 := mul_le_mul_of_nonneg_left h.1 f0
    have b2 := mul_le_mul_of_nonneg_left h.2 f0
    obtain ⟨u, hu⟩ : ∃ u, u = 100*r*(f100:ℝ) := ⟨_, rfl⟩
    rw [← hu] at a
    have e1 : 100*(f100:ℝ)*(-(1/2^60*r)) = -(1/2^60*u) := by rw [hu]; ring
    have e2 : 100*(f100:ℝ)*(1/2^60*r) = 1/2^60*u := by rw [hu]; ring
    have e3 : 100*(f100:ℝ)*(exp 100 - r) = 100*exp 100*f100 - u := by rw [hu]; ring
    rw [e1, e3] at b1
    rw [e2, e3] at b2
    rw [abs_le]
    norm_num at a ⊢
    constructor <;> linarith [a.1, a.2]
  · obtain ⟨-, g1, g2⟩ := gOk_sound g100_ok
    rw [show ((100:ℕ):ℝ)/2^0 = 100 by norm_num] at g1 g2
    have eG : E1 100 = G 100/exp 100 := by unfold G; field_simp
    rw [eG]
    generalize G 100 = g at *
    have a1 : (1 - 1/2^62)*(2^330*g) ≤ y100*r := by
      have : g ≤ ((g100:ℝ)+1)/2^100 + 1/2^100 := g2
      have n : (1 - 1/2^62)*(2^330*(((g100:ℝ)+1)/2^100 + 1/2^100)) ≤ y100*r := by
        rw [hr]; unfold g100 y100; push_cast; norm_num
      refine le_trans ?_ n
      have : (0:ℝ) ≤ 1 - 1/2^62 := by norm_num
      gcongr
    have a2 : y100*r ≤ (1 + 1/2^62)*(2^330*g) := by
      have n : y100*r ≤ (1 + 1/2^62)*(2^330*((g100:ℝ)/2^100)) := by
        rw [hr]; unfold g100 y100; push_cast; norm_num
      refine n.trans ?_
      gcongr
    have y0 : (0:ℝ) ≤ y100 := by positivity
    have b1 := mul_le_mul_of_nonneg_left h.1 y0
    have b2 := mul_le_mul_of_nonneg_left h.2 y0
    obtain ⟨v, hv⟩ : ∃ v, v = 2^330*g := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, u = (y100:ℝ)*r := ⟨_, rfl⟩
    rw [← hv, ← hu] at a1 a2
    have v0 : 0 ≤ v := by
      have : (0:ℝ) ≤ g := le_trans (by positivity) g1
      rw [hv]; positivity
    have e1 : (y100:ℝ)*(-(1/2^60*r)) = -(1/2^60*u) := by rw [hu]; ring
    have e2 : (y100:ℝ)*(1/2^60*r) = 1/2^60*u := by rw [hu]; ring
    have e3 : (y100:ℝ)*(exp 100 - r) = y100*exp 100 - u := by rw [hu]; ring
    rw [e1, e3] at b1
    rw [e2, e3] at b2
    have key : |(y100:ℝ)*exp 100 - v| ≤ 128/2^66*v := by
      rw [abs_le]
      norm_num at a1 a2 b1 b2 ⊢
      constructor <;> linarith
    have e4 : (y100:ℝ) - 2^330*(g/exp 100) = (y100*exp 100 - v)/exp 100 := by rw [hv]; field_simp
    have e5 : ((128:ℕ):ℝ)/2^66*(2^330*(g/exp 100)) = (128/2^66*v)/exp 100 := by rw [hv]; push_cast; ring
    rw [e4, e5, abs_div, abs_of_pos E0]
    gcongr

/-! ### Where `E_1` is 9/64 -/

/-- `e^x` at `xe/2^60`. -/
theorem exp_xe : |(ee:ℝ)/2^240*exp ((xe:ℝ)/2^60) - 1| ≤ 1/2^62 := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (xe:ℝ)/2^60 - 1 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; unfold xe; push_cast; norm_num
  have d1 : d ≤ 1 := by rw [hd]; unfold xe; push_cast; norm_num
  have e : exp ((xe:ℝ)/2^60) = exp 1*exp d := by rw [← exp_add, hd]; congr 1; ring
  have h := abs_le.mp exp_one_near_20
  have b1 := sum_le_exp_of_nonneg d0 16
  have b2 := exp_bound' d0 d1 (n := 16) (by norm_num)
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ m ∈ Finset.range 16, d^m/(m.factorial:ℝ) := ⟨_, rfl⟩
  rw [← hp] at b1 b2
  have tail : d^16*((16:ℕ)+1)/(((16:ℕ).factorial:ℝ)*(16:ℕ)) ≤ 1/2^70 := by
    rw [hd]; unfold xe; simp only [Nat.factorial]; push_cast; norm_num
  have ex : p = ∑ m ∈ Finset.range 16, ((xe:ℝ)/2^60 - 1)^m/(m.factorial:ℝ) := by rw [hp, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, xe] at ex
  push_cast at ex
  have E0 : (0:ℝ) ≤ (ee:ℝ)/2^240 := by positivity
  have p1 : 1 ≤ p := by rw [ex]; norm_num
  rw [e]
  have lo : (363916618873/133877442384 - 1/10^20)*p ≤ exp 1*exp d :=
    mul_le_mul (by linarith [h.1]) b1 (by linarith) (exp_pos 1).le
  have hi : exp 1*exp d ≤ (363916618873/133877442384 + 1/10^20)*(p + 1/2^70) :=
    mul_le_mul (by linarith [h.2]) (by linarith) (exp_pos d).le (by norm_num)
  have lo := mul_le_mul_of_nonneg_left lo E0
  have hi := mul_le_mul_of_nonneg_left hi E0
  have n1 : 1 - 1/2^62 ≤ (ee:ℝ)/2^240*((363916618873/133877442384 - 1/10^20)*p) := by
    rw [ex]; unfold ee; push_cast; norm_num
  have n2 : (ee:ℝ)/2^240*((363916618873/133877442384 + 1/10^20)*(p + 1/2^70)) ≤ 1 + 1/2^62 := by
    rw [ex]; unfold ee; push_cast; norm_num
  rw [abs_le]; constructor <;> linarith

/-- The state where the walk over the results begins. -/
theorem start_low : Start true E1 240 11 288 (xe*2^180) ee (2^178) (2^181) := by
  have x : ((xe*2^180 : ℕ) : ℝ)/2^240 = (xe:ℝ)/2^60 := by
    rw [show (2:ℝ)^240 = 2^180*2^60 by rw [← pow_add]]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  unfold Start
  rw [x]
  have E := exp_xe
  refine ⟨?_, fun _ => E.trans (by norm_num)⟩
  obtain ⟨-, g1, g2⟩ := gOk_sound gxe_ok
  have eG : E1 ((xe:ℝ)/2^60) = G ((xe:ℝ)/2^60)*exp (-((xe:ℝ)/2^60)) := G_eq _
  rw [eG]
  obtain ⟨z, hz⟩ : ∃ z, z = (xe:ℝ)/2^60 := ⟨_, rfl⟩
  rw [← hz] at E g1 g2 ⊢
  clear eG x hz
  obtain ⟨v, hv⟩ : ∃ v, v = exp (-z) := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; exact exp_pos _
  have inv : exp z = 1/v := by rw [hv, exp_neg]; simp
  rw [← hv]
  rw [inv, mul_one_div] at E
  have E := abs_le.mp E
  -- `v` against `ee`
  have a1 : (ee:ℝ)/2^240 ≤ (1 + 1/2^62)*v := by
    have := E.2; rw [sub_le_iff_le_add, div_le_iff₀ v0] at this; linarith
  have a2 : (1 - 1/2^62)*v ≤ (ee:ℝ)/2^240 := by
    have : 1 - 1/2^62 ≤ (ee:ℝ)/2^240/v := by linarith [E.1]
    rwa [le_div_iff₀ v0] at this
  have b1 : v ≤ (1 + 1/2^61)*((ee:ℝ)/2^240) := by norm_num at a2 ⊢; linarith
  have b2 : (1 - 1/2^61)*((ee:ℝ)/2^240) ≤ v := by norm_num at a1 ⊢; linarith
  have g0 : 0 ≤ G z := le_trans (by positivity) g1
  have hi : G z*v ≤ (((gxe:ℝ)+1)/2^90 + 1/2^73)*((1 + 1/2^61)*((ee:ℝ)/2^240)) := mul_le_mul g2 b1 v0.le (by positivity)
  have lo : (gxe:ℝ)/2^90*((1 - 1/2^61)*((ee:ℝ)/2^240)) ≤ G z*v := mul_le_mul g1 b2 (mul_nonneg (by norm_num) (by positivity)) g0
  have n1 : (((gxe:ℝ)+1)/2^90 + 1/2^73)*((1 + 1/2^61)*((ee:ℝ)/2^240)) ≤ 9/64 + 1/2^59 := by
    unfold gxe ee; push_cast; norm_num
  have n2 : 9/64 - 1/2^59 ≤ (gxe:ℝ)/2^90*((1 - 1/2^61)*((ee:ℝ)/2^240)) := by
    unfold gxe ee; push_cast; norm_num
  have e1 : ((288:ℕ):ℝ)/2^11 = 9/64 := by norm_num
  have e2 : ((2^181 : ℕ) : ℝ)/2^240 = 1/2^59 := by
    push_cast; norm_num
  rw [e1, e2, abs_le]
  constructor <;> linarith

end AsIfReal.E1
