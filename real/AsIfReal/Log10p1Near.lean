import AsIfReal.Log1pNear
import AsIfReal.Log10p1Tiny
import AsIf.MathCore.Log10p1Runs

/-! `log10p1f` from `2^-51` to 1/8: the arithmetic, the Taylor polynomial of the sweeps, and the step from the sweeps to correct rounding.
The polynomial of the C code is that of `log1pf`. -/

namespace AsIfReal.Log10p1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Log AsIfReal.Softsign
open AsIf.Model (Within)
open AsIf.LogTools (Inside)
open AsIf.Log2p1 (p1C p2C a1_near a2_near rangeA1 rangeA2 rangeB coefA1 pairU)
open AsIf.Log10p1 (smallC log10eDF b_near coeffs clearWith needOf lgE kap)
open AsIf.Erf (Piece chain_spec)
open AsIfReal.Asinh (within_real unit_real)
open AsIfReal.Erf (ev piece_nearest)
open AsIfReal.Log1p (F F_mono sg sg_abs ev_range line_ev chain_le poly_real poly_near)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

/-! ### The arithmetic -/

theorem pair_real (h l : W) : ((pairU h l : ℤ) : ℝ)/2^160 = real h + real l := by
  unfold pairU real; push_cast; field_simp; ring

/-- The last stage of the C code, for `|x| ≤ 2^(1-k)`. -/
theorem product_real {x : W} (fx : finite x) {k : ℕ} (k1 : 4 ≤ k) (k2 : k ≤ 51) (hx : |real x| ≤ 2/2^k) :
    finite (smallC x).hi ∧ finite (smallC x).lo ∧
      |dv (smallC x) - (real x + real x*real x*dv (p2C x (p1C x)))*dv log10eDF| ≤ 9/2^47*(1/2^k) := by
  have U : (0:ℝ) < 2^160 := by positivity
  have go {w : W} {c : ℤ} {r : ℕ} (h : |real w*2^160 - (c:ℝ)| ≤ (r:ℝ)) :
      Within (Real32.rv w*AsIf.Model.unit - (c : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv] at h
    have h' : |Real32.rv w*2^160 - (c:ℚ)| ≤ (r:ℚ) := by exact_mod_cast h
    exact abs_le.mp h'
  have two : ((2^(161-k) : ℕ) : ℝ) = 2/2^k*2^160 := by
    have : (2:ℝ)^161 = 2^(161-k)*2^k := by rw [← pow_add]; congr 1; omega
    rw [Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div, eq_div_iff (by positivity), ← this]; norm_num
  have h8 : |real x| ≤ 1/8 := by
    refine hx.trans ?_
    have : (2:ℝ)^4 ≤ 2^k := by gcongr; norm_num
    rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
  have X : Within (Real32.rv x*AsIf.Model.unit - ((0:ℤ) : ℚ)) ((2^157 : ℕ) : ℚ) := go (by
    rw [Int.cast_zero, _root_.sub_zero, abs_mul, abs_of_pos U]; push_cast; norm_num [-abs_nonneg] at *; linarith)
  have Xk : Within (Real32.rv x*AsIf.Model.unit - ((0:ℤ) : ℚ)) ((2^(161-k) : ℕ) : ℚ) := go (by
    rw [Int.cast_zero, _root_.sub_zero, abs_mul, abs_of_pos U, two]; gcongr)
  have shift {a : W} {c : ℤ} {r : ℕ} (h : Within ((Real32.rv a + (c:ℚ)/AsIf.Model.unit)*AsIf.Model.unit) (r:ℚ)) :
      Within (Real32.rv a*AsIf.Model.unit - ((-c : ℤ) : ℚ)) (r:ℚ) := by
    rw [Rat.add_mul, Rat.div_mul_cancel (by decide +kernel)] at h
    rw [Int.cast_neg, sub_neg_eq_add]
    exact h
  have low {a : W} {r : ℕ} (h : Within (Real32.rv a*AsIf.Model.unit) (r:ℚ)) :
      Within (Real32.rv a*AsIf.Model.unit - ((0:ℤ) : ℚ)) (r:ℚ) := by rw [Int.cast_zero, _root_.sub_zero]; exact h
  obtain ⟨f1, f2, s1, s2, -⟩ := a1_near (x := x) ⟨⟨fx, X⟩, trivial⟩
  obtain ⟨g1, g2, t1, t2, -⟩ := a2_near (x := x) (a := (p1C x).hi) (b := (p1C x).lo) ⟨⟨fx, X⟩, ⟨f1, shift s1⟩, ⟨f2, low s2⟩, trivial⟩
  obtain ⟨r1, r2, n⟩ := b_near k1 k2 (x := x) (a := (p2C x (p1C x)).hi) (b := (p2C x (p1C x)).lo)
    ⟨⟨fx, Xk⟩, ⟨g1, shift t1⟩, ⟨g2, low t2⟩, trivial⟩
  refine ⟨r1, r2, ?_⟩
  have n := within_real n
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, unit_real, pair_real,
    ← Softsign.real_rv] at n
  rw [abs_mul, abs_of_pos U, ← le_div_iff₀ U] at n
  refine le_trans (le_of_eq ?_) (n.trans (le_of_eq ?_))
  · rfl
  · push_cast
    rw [show (2:ℝ)^160 = 2^(113-k)*2^k*2^47 by rw [← pow_add, ← pow_add]; congr 1; omega]
    field_simp

/-- The error of the branch for `|x| ≤ 2^(1-k)`. -/
noncomputable def errB (k : ℕ) : ℝ := 9/2^47*(1/2^k) + 252/2^60*(1/2^k) + 1.63/2^42*(1/2^k)^2

/-- **The pair of the C code** is `log10 (1+x)` up to `errB k`. -/
theorem value_near {x : W} (fx : finite x) {k : ℕ} (k1 : 4 ≤ k) (k2 : k ≤ 51) (hx : |real x| ≤ 2/2^k) :
    finite (smallC x).hi ∧ finite (smallC x).lo ∧ |dv (smallC x) - log (1 + real x)/log 10| ≤ errB k := by
  obtain ⟨r1, r2, n⟩ := product_real fx k1 k2 hx
  refine ⟨r1, r2, ?_⟩
  have t4 : (1:ℝ)/2^k ≤ 1/16 := by
    have : (2:ℝ)^4 ≤ 2^k := by gcongr; norm_num
    gcongr; norm_num at this; exact this
  have t0 : (0:ℝ) < 1/2^k := by positivity
  rw [show (2:ℝ)/2^k = 2*(1/2^k) by ring] at hx
  unfold errB
  generalize (1:ℝ)/2^k = t at *
  have h8 : |real x| ≤ 1/8 := by linarith
  obtain ⟨-, a, -, b⟩ := poly_real fx h8
  have c := Log1p.poly_near h8
  obtain ⟨-, -, -, d⟩ := stored_near
  obtain ⟨K1, K2⟩ := inv_bounds
  rw [show log (1 + real x)/log 10 = log (1 + real x)*(1/log 10) by ring]
  generalize Log.poly coefA1 (real x)*real x + ((pairU 0x3eaaaaab#32 0xb22aaaab#32 : ℤ) : ℝ)/2^160 = q at *
  generalize dv (p2C x (p1C x)) = p at *
  generalize dv log10eDF = C at *
  generalize dv (smallC x) = V at *
  generalize real x = x at *
  generalize log (1 + x) = L at *
  generalize 1/log 10 = K at *
  have x2 : x^2 ≤ 4*t^2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have x3 : x^2 ≤ 1/4*t := by nlinarith
  have x0 := sq_nonneg x
  have e1 : |x + x*x*p - L| ≤ x^2*(0.9375/2^42) := by
    have m : |x^2*(p - (q*x - 1/2))| ≤ x^2*(3/2^46) := by rw [abs_mul, abs_of_nonneg x0]; gcongr
    have s := abs_add_le (x^2*(p - (q*x - 1/2))) (x^2*(q*x - 1/2) - (L - x))
    rw [show x^2*(p - (q*x - 1/2)) + (x^2*(q*x - 1/2) - (L - x)) = x + x*x*p - L by ring] at s
    refine s.trans ((add_le_add m c).trans (le_of_eq (by ring)))
  have e2 : |x + x*x*p| ≤ 2*t + 1/6*t := by
    refine (abs_add_le _ _).trans (add_le_add hx ?_)
    rw [show x*x*p = x^2*p by ring, abs_mul, abs_of_nonneg x0]
    calc x^2*|p| ≤ 1/4*t*(2/3) := by gcongr
      _ = _ := by ring
  have m1 : |(x + x*x*p)*(C - K)| ≤ (2*t + 1/6*t)*(116/2^60) := by rw [abs_mul]; gcongr
  have m2 : |K*(x + x*x*p - L)| ≤ 0.4343*(4*t^2*(0.9375/2^42)) := by
    rw [abs_mul, abs_of_pos (show 0 < K by linarith)]
    gcongr
    exact e1.trans (by gcongr)
  have s1 := abs_add_le (V - (x + x*x*p)*C) ((x + x*x*p)*(C - K))
  have s2 := abs_add_le (V - (x + x*x*p)*C + (x + x*x*p)*(C - K)) (K*(x + x*x*p - L))
  rw [show V - (x + x*x*p)*C + (x + x*x*p)*(C - K) + K*(x + x*x*p - L) = V - L*K by ring] at s2
  have t2 : 0 ≤ t^2 := sq_nonneg t
  norm_num [-abs_nonneg] at *; linarith

/-! ### The sweeps -/

/-- The series with exact coefficients. -/
theorem series_F (neg : Bool) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1/8) :
    |∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1) - F neg X| ≤ X*(5/10^20) := by
  have p (n : ℕ) : X^n ≤ (1/8)^n := pow_le_pow_left₀ X0 X1 n
  have t20 : X^21/21 ≤ X*((1/8)^20/21) := by rw [pow_succ', mul_div_assoc]; have := p 20; gcongr
  have t21 : X^22/22 ≤ X*((1/8)^21/22) := by rw [pow_succ', mul_div_assoc]; have := p 21; gcongr
  have t22 : X^23/23 ≤ X*((1/8)^22/23) := by rw [pow_succ', mul_div_assoc]; have := p 22; gcongr
  have tail : X^(23+1)/(1 - X) ≤ X*((1/8)^23*(8/7)) := by
    have := p 23
    rw [div_le_iff₀ (by linarith), pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (this.trans ?_) X0
    calc ((1:ℝ)/8)^23 = (1/8)^23*(8/7)*(1 - 1/8) := by norm_num
      _ ≤ _ := by gcongr
  have b20 : 0 ≤ X^21/21 := by positivity
  have b21 : 0 ≤ X^22/22 := by positivity
  have b22 : 0 ≤ X^23/23 := by positivity
  have num : X*((1/8)^20/21) + X*((1/8)^21/22) + X*((1/8)^22/23) + X*((1/8)^23*(8/7)) ≤ X*(5/10^20) := by
    rw [← mul_add, ← mul_add, ← mul_add]; gcongr; norm_num
  cases neg
  · have t := abs_log_sub_add_sum_range_le (x := -X) (by rw [abs_neg, abs_of_nonneg X0]; linarith) 23
    rw [abs_neg, abs_of_nonneg X0, sub_neg_eq_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at t
    have s (i : ℕ) : (sg false i : ℝ)*X^(i+1)/((i:ℝ)+1) = -((-X)^(i+1)/((i:ℝ)+1)) := by
      rw [neg_pow]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have o : Odd (i+1) := by rw [Nat.odd_iff]; omega
        simp only [sg, h, o.neg_one_pow, Bool.not_false, Bool.true_and]
        norm_num
        ring
      · have o : Even (i+1) := by rw [Nat.even_iff]; omega
        simp only [sg, h, o.neg_one_pow, Bool.not_false, Bool.true_and]
        norm_num
        ring
    rw [Finset.sum_congr rfl fun i _ => s i, Finset.sum_neg_distrib]
    unfold AsIfReal.Log1p.F
    rw [Bool.cond_false]
    generalize ∑ i ∈ Finset.range 20, (-X)^(i+1)/((i:ℝ)+1) = S at *
    have t := abs_le.mp (t.trans tail)
    rw [show (-X)^(20+1)/(((20:ℕ):ℝ)+1) = -(X^21/21) by norm_num; ring, show (-X)^(21+1)/(((21:ℕ):ℝ)+1) = X^22/22 by norm_num; ring,
      show (-X)^(22+1)/(((22:ℕ):ℝ)+1) = -(X^23/23) by norm_num; ring] at t
    rw [abs_le]; constructor <;> linarith [t.1, t.2]
  · have t := abs_log_sub_add_sum_range_le (x := X) (by rw [abs_of_nonneg X0]; linarith) 23
    rw [abs_of_nonneg X0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at t
    have s (i : ℕ) : (sg true i : ℝ)*X^(i+1)/((i:ℝ)+1) = X^(i+1)/((i:ℝ)+1) := by
      unfold sg
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, Int.cast_one, one_mul]
    rw [Finset.sum_congr rfl fun i _ => s i]
    unfold AsIfReal.Log1p.F
    rw [Bool.cond_true]
    generalize ∑ i ∈ Finset.range 20, X^(i+1)/((i:ℝ)+1) = S at *
    have t := abs_le.mp (t.trans tail)
    rw [show X^(20+1)/(((20:ℕ):ℝ)+1) = X^21/21 by norm_num, show X^(21+1)/(((21:ℕ):ℝ)+1) = X^22/22 by norm_num,
      show X^(22+1)/(((22:ℕ):ℝ)+1) = X^23/23 by norm_num] at t
    rw [abs_le]; constructor <;> linarith [t.1, t.2]

/-- **The polynomial of the sweeps** is the function up to `X/2^65`. -/
theorem taylor_near (neg : Bool) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1/8) : |ev (coeffs neg) X/2^100 - F neg X/log 10| ≤ X/2^65 := by
  obtain ⟨K1, K2⟩ := inv_bounds
  have K0 : (0:ℝ) < 1/log 10 := by linarith
  have kn := inv_near
  rw [show (kap : ℝ) = (lgE : ℝ) by rfl] at kn
  have S : |1/log 10*(∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1)) - F neg X/log 10| ≤ 0.4343*(X*(5/10^20)) := by
    rw [show F neg X/log 10 = 1/log 10*F neg X by ring, ← mul_sub, abs_mul, abs_of_pos K0]
    exact mul_le_mul K2 (series_F neg X0 X1) (abs_nonneg _) (by norm_num)
  have P : |ev (coeffs neg) X/2^100 - 1/log 10*(∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1))| ≤ X/2^95 := by
    rw [show coeffs neg = 0 :: (List.range 20).map fun i => sg neg i * ((lgE/(i+1) : ℕ) : ℤ) from rfl, ev, ev_range, Int.cast_zero,
      zero_add, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have term (i : ℕ) : |X*(((sg neg i * ((lgE/(i+1) : ℕ) : ℤ) : ℤ) : ℝ)*X^i)/2^100 - 1/log 10*((sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1))| ≤
        X/2^96*(1/8)^i := by
      have i0 : (0:ℝ) < (i:ℝ)+1 := by positivity
      have i1 : (1:ℝ) ≤ (i:ℝ)+1 := by have : (0:ℝ) ≤ i := Nat.cast_nonneg i
                                      linarith
      have c : |((lgE/(i+1) : ℕ) : ℝ)/2^100 - 1/log 10/((i:ℝ)+1)| ≤ 1/2^96 := by
        have h1 := Nat.div_mul_le_self lgE (i+1)
        have h2 := Nat.lt_div_mul_add (a := lgE) (show 0 < i+1 by omega)
        generalize lgE/(i+1) = q at *
        have h1 : (q:ℝ)*((i:ℝ)+1) ≤ lgE := by exact_mod_cast h1
        have h2 : (lgE:ℝ) < q*((i:ℝ)+1) + ((i:ℝ)+1) := by exact_mod_cast h2
        have a1 : (q:ℝ) ≤ lgE/((i:ℝ)+1) := by rwa [le_div_iff₀ i0]
        have a2 : lgE/((i:ℝ)+1) < (q:ℝ)+1 := by rw [div_lt_iff₀ i0]; linarith
        have b1 : |(q:ℝ)/2^100 - lgE/2^100/((i:ℝ)+1)| ≤ 1/2^100 := by
          rw [show (lgE:ℝ)/2^100/((i:ℝ)+1) = lgE/((i:ℝ)+1)/2^100 by field_simp, ← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
          gcongr
          rw [abs_le]; constructor <;> linarith
        have b2 : |(lgE:ℝ)/2^100/((i:ℝ)+1) - 1/log 10/((i:ℝ)+1)| ≤ 1/2^97 := by
          rw [← sub_div, abs_div, abs_of_pos i0, abs_sub_comm]
          exact (div_le_self (abs_nonneg _) i1).trans kn
        have t := abs_add_le ((q:ℝ)/2^100 - lgE/2^100/((i:ℝ)+1)) ((lgE:ℝ)/2^100/((i:ℝ)+1) - 1/log 10/((i:ℝ)+1))
        rw [sub_add_sub_cancel] at t
        refine t.trans ((add_le_add b1 b2).trans (by norm_num))
      have e : X*(((sg neg i * ((lgE/(i+1) : ℕ) : ℤ) : ℤ) : ℝ)*X^i)/2^100 - 1/log 10*((sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1)) =
          (sg neg i : ℝ)*X^(i+1)*(((lgE/(i+1) : ℕ) : ℝ)/2^100 - 1/log 10/((i:ℝ)+1)) := by
        rw [Int.cast_mul, Int.cast_natCast, pow_succ]; ring
      rw [e, abs_mul, abs_mul, sg_abs, one_mul, abs_of_nonneg (by positivity)]
      have xi : X^i ≤ (1/8)^i := pow_le_pow_left₀ X0 X1 i
      calc X^(i+1)*|_| ≤ (X*(1/8)^i)*(1/2^96) := by
            rw [pow_succ']
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun i _ => term i).trans ?_
    rw [← Finset.mul_sum]
    have g : ∑ i ∈ Finset.range 20, (1/8:ℝ)^i ≤ 2 := by norm_num [Finset.sum_range_succ]
    calc X/2^96*∑ i ∈ Finset.range 20, (1/8:ℝ)^i ≤ X/2^96*2 := by gcongr
      _ = X/2^95 := by ring
  have t := abs_sub_le (ev (coeffs neg) X/2^100) (1/log 10*(∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/((i:ℝ)+1))) (F neg X/log 10)
  have : X/2^95 + 0.4343*(X*(5/10^20)) ≤ X/2^65 := by
    rw [show X/2^95 + 0.4343*(X*(5/10^20)) = X*(1/2^95 + 0.4343*(5/10^20)) by ring, show X/2^65 = X*(1/2^65) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) X0
  linarith

/-- The polynomial at `m/2^g`. -/
theorem line_near (neg : Bool) {g m : ℕ} (hm : m ≤ 2^24) (X1 : (m:ℝ)/2^g ≤ 1/8) :
    |ev (Arc.lineFrom g 20 (coeffs neg)) (m:ℝ)/2^(100+20*g) - F neg ((m:ℝ)/2^g)/log 10| ≤ 1/2^(41+g) := by
  rw [line_ev _ _ _ (by simp [coeffs]), Log1p.shape]
  refine (taylor_near neg (by positivity) X1).trans ?_
  have : (m:ℝ) ≤ 2^24 := by exact_mod_cast hm
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  calc (m:ℝ)*(2^41*2^g) ≤ 2^24*(2^41*2^g) := by gcongr
    _ = _ := by ring

/-- The room of the sweeps holds both errors. -/
theorem room_ok {k : ℕ} (k2 : k ≤ 51) : 1/(2:ℝ)^(41+(k+23)) + errB k ≤ ((needOf k : ℕ) : ℝ)/2^(60+(k+23)) := by
  unfold errB needOf
  rw [show 41+(k+23) = k+64 by omega, show 60+(k+23) = k+83 by omega, pow_add, pow_add]
  have t0 : (0:ℝ) < 1/2^k := by positivity
  have e (a : ℝ) : a/(2^k*2^83) = a/2^83*(1/2^k) := by field_simp
  have e' : (1:ℝ)/(2^k*2^64) = 1/2^64*(1/2^k) := by field_simp
  have e3 : ((9*2^36 + 2^32 + 2^(42-k) : ℕ) : ℝ) = (9*2^36 + 2^32) + 2^(42-k) := by push_cast; ring
  rw [e, e', e3]
  have q : 1.63/2^42*(1/2^k:ℝ) ≤ 2^(42-k)/2^83 := by
    rcases Nat.lt_or_ge k 42 with h | h
    · have : (2:ℝ)^42 = 2^(42-k)*2^k := by rw [← pow_add]; congr 1; omega
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have P : (0:ℝ) < 2^(42-k)*2^k := by positivity
      calc (1.63:ℝ)*1*2^83 ≤ 2*2^83 := by norm_num
        _ = 2^42*2^42 := by norm_num
        _ = 2^(42-k)*(2^42*2^k) := by rw [show (2:ℝ)^42*2^42 = 2^42*(2^(42-k)*2^k) by rw [← this]]; ring
    · have : (1:ℝ)/2^k ≤ 1/2^42 := by gcongr; norm_num
      rw [show 42-k = 0 by omega]
      calc 1.63/2^42*(1/2^k:ℝ) ≤ 1.63/2^42*(1/2^42) := by gcongr
        _ ≤ _ := by norm_num
  have q' := mul_le_mul_of_nonneg_right q t0.le
  have n : (1:ℝ)/2^64 + 9/2^47 + 252/2^60 ≤ (9*2^36 + 2^32)/2^83 := by norm_num
  have n' := mul_le_mul_of_nonneg_right n t0.le
  rw [add_div, add_mul]
  calc _ = (1/2^64 + 9/2^47 + 252/2^60)*(1/2^k) + 1.63/2^42*(1/2^k)*(1/2^k:ℝ) := by ring
    _ ≤ _ := add_le_add n' q'

/-- **From a sweep to correct rounding**: `V` is the value of the C code before the last rounding. -/
theorem sweep_nearest {ps : List Piece} {k : ℕ} {neg : Bool} (ok : clearWith ps k neg = true) (k1 : 4 ≤ k) (k2 : k ≤ 51) {m : ℕ}
    (m1 : 2^23 ≤ m) (m2 : m < 2^24 + cond (k == 4) 1 0) {V : ℝ} (hV : |V - F neg (m/2^(k+23))/log 10| ≤ errB k) {y : W}
    (N : Nearest V y) :
    Nearest (F neg (m/2^(k+23))/log 10) y ∨ ∃ u ∈ ps, u.g = k+23 ∧ m ∈ u.band.skip ∧ m < u.band.lo + u.band.n := by
  unfold clearWith at ok
  simp only [AsIf.Sweep.forceNat_eq, AsIf.Cell.forceInts_eq, Bool.and_eq_true] at ok
  obtain ⟨cover, all⟩ := ok
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  have a := List.all_eq_true.mp all u hu
  rw [Bool.and_eq_true, Nat.beq_eq] at a
  obtain ⟨ug, a⟩ := a
  by_cases skip : m ∈ u.band.skip
  · exact .inr ⟨u, hu, ug, skip, uh⟩
  left
  have G : (0:ℝ) < 2^(k+23) := by positivity
  have L0 : 0 < log 10 := by linarith [Log10.ln10_bounds.1]
  have end24 : u.band.lo + u.band.n ≤ 2^24 + 1 := by
    have := (chain_le cover).2 u hu
    cases h : k == 4 <;> rw [h] at this <;> simp only [Bool.cond_true, Bool.cond_false] at this <;> omega
  have small (i : ℕ) (hi : i < u.band.lo + u.band.n) : (i:ℝ)/2^(k+23) ≤ 1/8 := by
    have : (i:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : i ≤ 2^24)
    calc (i:ℝ)/2^(k+23) ≤ 2^24/2^(4+23) := by gcongr; norm_num
      _ = _ := by norm_num
  have mono {i j : ℕ} (h : i ≤ j) (hj : j < u.band.lo + u.band.n) :
      F neg ((i:ℝ)/2^(k+23))/log 10 ≤ F neg ((j:ℝ)/2^(k+23))/log 10 := by
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    exact div_le_div_of_nonneg_right (F_mono neg (by positivity) (by gcongr) (small j hj)) L0.le
  have near (i : ℕ) (hi : i < u.band.lo + u.band.n) :
      |ev (Arc.lineFrom (k+23) 20 (coeffs neg)) (((i:ℤ)-0 : ℤ) : ℝ)/2^(100+20*(k+23)) - F neg ((i:ℝ)/2^(k+23))/log 10| ≤
        1/2^(41+(k+23)) := by
    rw [_root_.sub_zero, Int.cast_natCast]
    exact line_near neg (by omega) (small i hi)
  have room : 1/(2:ℝ)^(41+(k+23)) + errB k ≤ ((needOf k : ℕ) : ℝ)/2^(60+u.g) := by rw [ug]; exact room_ok k2
  have N : Nearest ((2:ℝ)^(0:ℤ)*V) y := by simpa using N
  suffices h : Nearest ((2:ℝ)^(0:ℤ)*(F neg ((m:ℝ)/2^(k+23))/log 10)) y by simpa using h
  have last : u.band.last < u.band.lo + u.band.n := by unfold AsIf.Erf.Band.last; omega
  exact piece_nearest a (f := fun i => F neg ((i:ℝ)/2^(k+23))/log 10) (e2 := errB k) (fun i _ hi => near i hi) room ul uh skip
    (.inl ⟨mono ul uh, mono (by unfold AsIf.Erf.Band.last; omega) last⟩) hV N

end AsIfReal.Log10p1
