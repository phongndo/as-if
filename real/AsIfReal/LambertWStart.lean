import AsIfReal.LambertWGuess
import AsIfReal.LambertWChain
import AsIfReal.LambertWDomain
import AsIfReal.Logf
import AsIfReal.Rsqrt

/-!
The first guess of `lambert_w0f` with its rounding errors. For every input that reaches the loop it is
within an eighth of `W(x)`, which is close enough for the iteration.
-/

namespace AsIfReal.LambertW
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Tools -/

theorem lt_iff {a b : W} (fa : finite a) (fb : finite b) : flt a b = true ↔ real a < real b := by
  rw [flt_iff fa fb]
  unfold real
  rw [div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^149), Int.cast_lt]

theorem not_lt_iff {a b : W} (fa : finite a) (fb : finite b) : flt a b = false ↔ real b ≤ real a := by
  rw [← Bool.not_eq_true, lt_iff fa fb, not_lt]

/-- The error of a rounded number away from the ends of the format. -/
theorem nearest_error {v : ℝ} {y : W} (N : Nearest v y) (lo : 1/2^100 ≤ v) (hi : v ≤ 2^100) :
    finite y ∧ |real y - v| ≤ 1/2^22*v := by
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) lo
  have c1 : 2^23 < y.toNat := by
    refine (N.2 (2^23) (by norm_num)).mpr (.inl (lt_of_lt_of_le ?_ lo))
    unfold cut
    rw [show mid (2^23) = 2^24 + 1 by decide +kernel, div_lt_iff₀ (by positivity)]
    norm_num
  have c2 : y.toNat < 0x7f800000 := by
    by_contra n
    have c : (2:ℝ)^100 < cut 0x7f000000 := by
      unfold cut
      rw [show mid 0x7f000000 = 2^277+2^253 by decide +kernel, lt_div_iff₀ (by positivity)]
      norm_num
    rcases (N.2 0x7f000000 (by norm_num)).mp (by omega) with h | h
    · linarith
    · linarith [h.1]
  obtain ⟨c, hc⟩ : ∃ c, c = y.toNat := ⟨_, rfl⟩
  have ry : real y = (value F.n c : ℝ)/2^149 := by
    rw [hc, ← real_word (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have fy : finite y := by
    unfold finite; rw [F_sign, F_inf]; omega
  have below : cut (c-1) ≤ v := by
    rcases (N.2 (c-1) (by omega)).mp (by omega) with h | h
    exacts [h.le, h.1.le]
  have above : v ≤ cut c := by
    by_contra n
    exact absurd ((N.2 c (by omega)).mpr (.inl (not_le.mp n))) (by omega)
  -- The words around `c` in units of the last place.
  have words (i : ℕ) (h : 2^23 ≤ i) : ∃ m k : ℕ, 2^23 ≤ m ∧ value F.n i = m*2^k ∧ value F.n (i+1) = (m+1)*2^k := by
    refine ⟨i % 2^23 + 2^23, i/2^23 - 1, by omega, ?_, ?_⟩
    · rw [← value_at (k := i/2^23 - 1) (m := i % 2^23 + 2^23) (by omega) (by omega)]
      congr 1; omega
    · rw [← value_at (k := i/2^23 - 1) (m := i % 2^23 + 2^23 + 1) (by omega) (by omega)]
      congr 1; omega
  have half (i : ℕ) : cut i = ((value F.n i : ℝ)/2^149 + (value F.n (i+1) : ℝ)/2^149)/2 := by
    unfold cut mid; push_cast; ring
  have grow (i : ℕ) (h : 2^23 ≤ i) : (value F.n (i+1) : ℝ)/2^149 ≤ (1 + 1/2^23)*((value F.n i : ℝ)/2^149) ∧
      (value F.n i : ℝ)/2^149 ≤ (value F.n (i+1) : ℝ)/2^149 := by
    obtain ⟨m, k, m1, e1, e2⟩ := words i h
    have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
    rw [e1, e2]; push_cast
    constructor
    · rw [← mul_div_assoc, ← mul_assoc]
      gcongr
      linarith
    · gcongr; linarith
  obtain ⟨g1, g2⟩ := grow (c-1) (by omega)
  obtain ⟨g3, -⟩ := grow c (by omega)
  rw [half, show c-1+1 = c by omega] at below
  rw [show c-1+1 = c by omega] at g1 g2
  rw [half] at above
  refine ⟨fy, ?_⟩
  rw [ry, abs_le]
  generalize (value F.n c : ℝ)/2^149 = V at *
  generalize (value F.n (c-1) : ℝ)/2^149 = U at *
  constructor <;> linarith

/-- A constant of the program. -/
theorem constant {c : W} {n : ℤ} {r e : ℝ} (fin : c.toNat % 2^31 < 0x7f800000) (hv : val c = n*2^100)
    (h : |(n:ℝ)/2^49 - r| ≤ e) : finite c ∧ |real c - r| ≤ e := by
  refine ⟨by unfold finite; rwa [F_sign, F_inf], ?_⟩
  have : real c = (n:ℝ)/2^49 := by
    unfold real; rw [hv, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [show (2:ℝ)^149 = 2^49*2^100 by rw [← pow_add], mul_div_mul_right _ _ (by positivity)]
  rwa [this]

/-- One step of Horner's rule. -/
theorem horner {c a b : W} {γ ϖ E0 E1 : ℝ} (hc : finite c ∧ |real c - γ| ≤ E0) (fa : finite a) (fb : finite b)
    (h : |real a*real b - ϖ| ≤ E1) (g : |γ| ≤ 4) (p : |ϖ| ≤ 48) (e0 : E0 ≤ 1) (e1 : E1 ≤ 1) :
    finite (fadd c (fmul a b)) ∧ |real (fadd c (fmul a b)) - (γ + ϖ)| ≤ E1 + E0 + 1/2^16 := by
  obtain ⟨fc, hc⟩ := hc
  have pab : |real a*real b| ≤ 49 := (abs_near h).trans (by linarith)
  obtain ⟨fm, em⟩ := mul_real fa fb (pab.trans (by norm_num))
  have em : |real (fmul a b) - real a*real b| ≤ 1/2^17 := em.trans (by
    have t : (8388609:ℝ)/2^47*|real a*real b| ≤ 8388609/2^47*49 := by gcongr
    refine le_trans (add_le_add t le_rfl) ?_
    norm_num)
  have pm : |real (fmul a b)| ≤ 50 := (abs_near em).trans (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  have pc : |real c| ≤ 5 := (abs_near hc).trans (by linarith)
  have sum := abs_add_le (real c) (real (fmul a b))
  obtain ⟨fs, es⟩ := add_real fc fm (le_trans sum (le_trans (add_le_add pc pm) (by norm_num)))
  refine ⟨fs, ?_⟩
  have ps := abs_near es
  have small : |real (fadd c (fmul a b))| ≤ 56 := by norm_num at ps ⊢; linarith
  have es : |real (fadd c (fmul a b)) - (real c + real (fmul a b))| ≤ 1/2^17 := es.trans (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  have a1 := abs_le.mp hc; have a2 := abs_le.mp h; have a3 := abs_le.mp em; have a4 := abs_le.mp es
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- The start of the iteration. -/
theorem iter_of {y : W} {W : ℝ} (fy : finite y) (pos : 0 < 1 + real y)
    (ka : (real y+2)*|real y - W| ≤ 0.2*(1+real y)) (qu : |real y - W| ≤ 1/8*|real y|) :
    Iter W ⟨y, 0x00000000#32⟩ 0.2 (1/8) := by
  have z : real 0x00000000#32 = 0 := by unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; simp
  have d : dv ⟨y, 0x00000000#32⟩ = real y := by unfold dv; dsimp only; rw [z, add_zero]
  have fz : finite 0x00000000#32 := by unfold finite; decide +kernel
  exact ⟨⟨fy, fz, by dsimp only; rw [z, abs_zero]; positivity⟩,
    by rwa [d], by rwa [d], by rwa [d]⟩

/-! ### The rational guess -/

theorem ratio_error {w R x P Q D N : ℝ} (hQ : 0.3118 ≤ Q) (hP : 0.52 ≤ P) (hR : R*Q = x*P)
    (hD : |D - Q| ≤ 2.1/10^4) (hN : |N - x*P| ≤ 7.1/10^5*|x|)
    (hw : |D*w - N| ≤ 1.7/10^6*|w| + 1/10^7*|x|) : |w - R| ≤ |R|/1000 := by
  have Q0 : 0 < Q := by linarith
  have P0 : 0 < P := by linarith
  have w0 := abs_nonneg w
  have x0 := abs_nonneg x
  have R0 := abs_nonneg R
  have d0 := abs_nonneg (w - R)
  have e : (w-R)*Q = -(w*(D-Q)) + (D*w - N) + (N - x*P) := by linear_combination -hR
  have a : |w-R| * Q ≤ |w| * (2.1/10^4) + (1.7/10^6*|w| + 1/10^7*|x|) + 7.1/10^5*|x| := by
    have t1 := abs_add_le (-(w*(D-Q)) + (D*w - N)) (N - x*P)
    have t2 := abs_add_le (-(w*(D-Q))) (D*w - N)
    have t3 : |-(w*(D-Q))| ≤ |w| * (2.1/10^4) := by rw [abs_neg, abs_mul]; gcongr
    calc |w-R| * Q = |(w-R)*Q| := by rw [abs_mul, abs_of_pos Q0]
      _ ≤ _ := by rw [e]; linarith
  have b : |x| * 0.52 ≤ |R| * Q := by
    calc |x| * 0.52 ≤ |x| * P := by gcongr
      _ = |x*P| := by rw [abs_mul, abs_of_pos P0]
      _ = |R*Q| := by rw [hR]
      _ = _ := by rw [abs_mul, abs_of_pos Q0]
  have c : |w| ≤ |R| + |w-R| := by
    have := abs_add_le R (w-R); rwa [add_sub_cancel] at this
  have r1 : |R| * 0.3118 ≤ |R| * Q := by gcongr
  have r2 : |w-R| * 0.3118 ≤ |w-R| * Q := by gcongr
  refine le_of_mul_le_mul_right ?_ Q0
  linarith

theorem plain_near {x : W} (fx : finite x) (lo : -0.32 ≤ real x) (hi : real x ≤ 3) (low : 1/2^26 ≤ |real x|) :
    finite (Lam.plain x) ∧
    |real (Lam.plain x) - real x*top (real x)/bot (real x)| ≤ |real x*top (real x)/bot (real x)|/1000 := by
  have P0 := top_low lo
  have Q0 := bot_low lo
  have X3 : |real x| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  have one : finite 0x3f800000#32 ∧ |real 0x3f800000#32 - 1| ≤ 0 :=
    ⟨Hypot1.real_one.1, by rw [Hypot1.real_one.2]; simp⟩
  have c1 : finite 0x3eb33333#32 ∧ |real 0x3eb33333#32 - 0.35| ≤ 1/10^7 :=
    constant (n := 0xb33333*2^24) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have c2 : finite 0x3fcccccd#32 ∧ |real 0x3fcccccd#32 - 1.6| ≤ 1/10^7 :=
    constant (n := 0xcccccd*2^26) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have c3 : finite 0x3e0f5c29#32 ∧ |real 0x3e0f5c29#32 - 0.14| ≤ 1/10^7 :=
    constant (n := 0x8f5c29*2^23) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have c4 : finite 0x3fb9999a#32 ∧ |real 0x3fb9999a#32 - 1.45| ≤ 1/10^7 :=
    constant (n := 0xb9999a*2^26) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have c5 : finite 0x40266666#32 ∧ |real 0x40266666#32 - 2.6| ≤ 1/10^7 :=
    constant (n := 0xa66666*2^27) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have times {a α E : ℝ} (h : |a - α| ≤ E) : |real x*a - real x*α| ≤ 3*E := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul X3 h (abs_nonneg _) (by norm_num)
  have times' {a α E : ℝ} (h : |a - α| ≤ E) : |a*real x - α*real x| ≤ 3*E := by
    rw [mul_comm a, mul_comm α]; exact times h
  have size {a : ℝ} (h : |a| ≤ 16) : |real x*a| ≤ 48 := by
    rw [abs_mul]; exact (mul_le_mul X3 h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have size' {a : ℝ} (h : |a| ≤ 16) : |a*real x| ≤ 48 := by rw [mul_comm]; exact size h
  -- the numerator
  obtain ⟨f1, e1⟩ := horner c2 c1.1 fx (times' c1.2) (by norm_num [abs_le]) (size' (by norm_num [abs_le]))
    (by norm_num) (by norm_num)
  have e1 := e1.trans (show (3*(1/10^7) + 1/10^7 + 1/2^16 : ℝ) ≤ 1.6/10^5 by norm_num)
  obtain ⟨f2, e2⟩ := horner one fx f1 (times e1) (by norm_num) (size (by rw [abs_le]; constructor <;> linarith))
    (by norm_num) (by norm_num)
  have e2 := e2.trans (show (3*(1.6/10^5) + 0 + 1/2^16 : ℝ) ≤ 6.4/10^5 by norm_num)
  -- the denominator
  obtain ⟨g1, h1⟩ := horner c4 c3.1 fx (times' c3.2) (by norm_num [abs_le]) (size' (by norm_num [abs_le]))
    (by norm_num) (by norm_num)
  have h1 := h1.trans (show (3*(1/10^7) + 1/10^7 + 1/2^16 : ℝ) ≤ 1.6/10^5 by norm_num)
  have b1 : |1.45 + 0.14*real x| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨g2, h2⟩ := horner c5 fx g1 (times h1) (by norm_num [abs_le]) (size (b1.trans (by norm_num)))
    (by norm_num) (by norm_num)
  have h2 := h2.trans (show (3*(1.6/10^5) + 1/10^7 + 1/2^16 : ℝ) ≤ 6.4/10^5 by norm_num)
  have b2 : |2.6 + real x*(1.45 + 0.14*real x)| ≤ 8.6 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2.6 by norm_num)]
    have := mul_le_mul X3 b1 (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨g3, h3⟩ := horner one fx g2 (times h2) (by norm_num) (size (b2.trans (by norm_num)))
    (by norm_num) (by norm_num)
  have h3 := h3.trans (show (3*(6.4/10^5) + 0 + 1/2^16 : ℝ) ≤ 2.1/10^4 by norm_num)
  change |real (fadd _ (fmul x _)) - top (real x)| ≤ _ at e2
  change |real (Lam.den x) - bot (real x)| ≤ _ at h3
  change finite (Lam.den x) at g3
  have x0 := abs_nonneg (real x)
  have P1 : top (real x) ≤ 9 := by
    unfold top
    have : real x*(1.6 + 0.35*real x) ≤ 8 := by
      have := le_abs_self (real x*(1.6 + 0.35*real x))
      rw [abs_mul] at this
      have b : |1.6 + 0.35*real x| ≤ 2.66 := by rw [abs_le]; constructor <;> linarith
      have := mul_le_mul X3 b (abs_nonneg _) (by norm_num)
      linarith
    linarith
  have Q1 : bot (real x) ≤ 26.8 := by
    unfold bot
    have := le_abs_self (real x*(2.6 + real x*(1.45 + 0.14*real x)))
    rw [abs_mul] at this
    have := mul_le_mul X3 b2 (abs_nonneg _) (by norm_num)
    linarith
  -- the outer product
  set n := fadd 0x3f800000#32 (fmul x (fadd 0x3fcccccd#32 (fmul 0x3eb33333#32 x))) with hn
  have n1 : |real n| ≤ 9.1 := by
    have := abs_near e2
    rw [abs_of_pos (show 0 < top (real x) by linarith)] at this
    linarith
  have xn : |real x*real n| ≤ 9.1*|real x| := by rw [abs_mul, mul_comm]; gcongr
  obtain ⟨fN, eN⟩ := mul_real fx f2 (xn.trans (by linarith))
  change finite (Lam.num x) at fN
  change |real (Lam.num x) - real x*real n| ≤ _ at eN
  have tiny : (1:ℝ)/2^149 ≤ 1/10^8*|real x| := by linarith
  have eN : |real (Lam.num x) - real x*top (real x)| ≤ 7.1/10^5*|real x| := by
    have t1 : |real x*real n - real x*top (real x)| ≤ |real x| * (6.4/10^5) := by
      rw [← mul_sub, abs_mul]; gcongr
    have t2 := abs_sub_le (real (Lam.num x)) (real x*real n) (real x*top (real x))
    norm_num [-abs_nonneg, -abs_pos, -abs_mul] at xn eN t1 t2 tiny ⊢
    linarith
  -- the quotient
  have d1 := abs_le.mp h3
  have Dpos : 0 < real (Lam.den x) := by linarith
  have Dabs : |real (Lam.den x)| = real (Lam.den x) := abs_of_pos Dpos
  have N1 : |real (Lam.num x)| ≤ 10*|real x| := by
    have := abs_near eN
    rw [abs_mul, abs_of_pos (show 0 < top (real x) by linarith)] at this
    have : |real x| * top (real x) ≤ |real x| * 9 := by gcongr
    linarith
  obtain ⟨fw, ew⟩ := div_real fN g3 Dpos.ne' (by
    rw [Dabs]
    have : (0.3:ℝ)*2^100 ≤ real (Lam.den x)*2^100 := by gcongr; linarith
    refine le_trans N1 (le_trans ?_ this)
    linarith)
  change finite (Lam.plain x) at fw
  change |real (Lam.den x)*real (Lam.plain x) - real (Lam.num x)| ≤ _ at ew
  refine ⟨fw, ratio_error Q0 (by linarith) (by field_simp) h3 eN (ew.trans ?_)⟩
  rw [Dabs]
  have w0 := abs_nonneg (real (Lam.plain x))
  have D1 : real (Lam.den x) ≤ 27 := by linarith
  calc real (Lam.den x)*(1/2^24*|real (Lam.plain x)| + 1/2^150) ≤ 27*(1/2^24*|real (Lam.plain x)| + 1/2^150) := by gcongr
    _ ≤ _ := by linarith

theorem plain_room {w R W : ℝ} (a : |w - R| ≤ |R|/1000) (b : |R - W| ≤ |R|/9) (lo : -0.5385 ≤ R)
    (hi : R ≤ 1.15) : 0 < 1 + w ∧ (w+2)*|w - W| ≤ 0.2*(1+w) ∧ |w - W| ≤ 1/8*|w| := by
  have t := abs_sub_le w R W
  have s := abs_sub_abs_le_abs_sub R w
  rw [abs_sub_comm R w] at s
  have R0 := abs_nonneg R
  have q : |w - W| ≤ 0.1123*|w| := by linarith
  have a' := abs_le.mp a
  rcases le_total 0 R with r | r
  · rw [abs_of_nonneg r] at a' R0
    have w0 : 0 ≤ w := by linarith [a'.1]
    rw [abs_of_nonneg w0] at q ⊢
    have w1 : w ≤ 1.1512 := by linarith [a'.2]
    refine ⟨by linarith, ?_, by linarith⟩
    calc (w+2)*|w - W| ≤ (w+2)*(0.1123*w) := by gcongr
      _ ≤ (1.1512+2)*(0.1123*w) := by gcongr
      _ ≤ _ := by linarith
  · rw [abs_of_nonpos r] at a' R0
    have w0 : w ≤ 0 := by linarith [a'.2]
    rw [abs_of_nonpos w0] at q ⊢
    have w1 : -0.5391 ≤ w := by linarith [a'.1]
    refine ⟨by linarith, ?_, by linarith⟩
    calc (w+2)*|w - W| ≤ (w+2)*(0.1123*-w) := by gcongr; linarith
      _ ≤ _ := by nlinarith [sq_nonneg (w + 0.5391)]

/-! ### The guess near the branch point -/

/-- `2*(1 + e*x)`. The second word of `e` in the C code is off by 8 percent, which moves the sum by up
to `2.7e-9`. That is 5 percent at the last input before `-1/e`. -/
theorem gap_near {x : W} (fx : finite x) (lo : -0.3678794206 ≤ real x) (hi : real x ≤ -0.3199) :
    finite (Lam.gap x) ∧
    1 + exp 1*real x - (1/10^10 + (1 + exp 1*real x)/10^6) ≤ real (Lam.gap x)/2 ∧
    real (Lam.gap x)/2 ≤ 1 + exp 1*real x + (2.7/10^9 + (1 + exp 1*real x)/10^6) ∧
    5.58/10^8 ≤ 1 + exp 1*real x ∧ 1 + exp 1*real x ≤ 0.13043 := by
  have E1 := exp_one_gt_d9
  have E2 := exp_one_lt_d9
  have k1 : finite 0x402df854#32 ∧ |real 0x402df854#32 - 2.7182817459| ≤ 1.1/10^11 :=
    constant (n := 0xadf854*2^27) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have k2 : finite 0x33a2bb56#32 ∧ |real 0x33a2bb56#32 - 7.57779/10^8| ≤ 1/10^13 :=
    constant (n := 0xa2bb56*2^2) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have two : finite 0x40000000#32 ∧ |real 0x40000000#32 - 2| ≤ 0 :=
    constant (n := 0x800000*2^27) (by decide) (by decide +kernel) (by norm_num)
  have two' : real 0x40000000#32 = 2 := by
    have := abs_nonpos_iff.mp two.2; linarith
  have a1 := abs_le.mp k1.2
  have a2 := abs_le.mp k2.2
  have fair : Fair ⟨0x402df854#32, 0x33a2bb56#32⟩ 3 :=
    ⟨k1.1, k2.1, by dsimp only; rw [abs_le]; constructor <;> linarith [a1.1, a1.2],
      by dsimp only; rw [abs_le]; constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [a2.1, a2.2]⟩
  have X1 : |real x| = -real x := abs_of_neg (by linarith)
  obtain ⟨fm, em⟩ := fair.mulw (P := 2) fx (by rw [X1]; linarith) (by norm_num) (by norm_num)
  obtain ⟨fs, es⟩ := (fm.mono (show (1 + 1/2^15)*2 ≤ (3:ℝ) by norm_num)).addw Hypot1.real_one.1
    (by rw [Hypot1.real_one.2]; norm_num) (by norm_num)
  rw [Hypot1.real_one.2] at es
  unfold Lam.gap
  dsimp only
  generalize asif_df_add_f (asif_df_mul_f ⟨0x402df854#32, 0x33a2bb56#32⟩ x) 0x3f800000#32 = s at *
  have de : dv ⟨0x402df854#32, 0x33a2bb56#32⟩ = real 0x402df854#32 + real 0x33a2bb56#32 := rfl
  rw [de] at em
  have c1 : 2.7182818216 ≤ real 0x402df854#32 + real 0x33a2bb56#32 := by
    norm_num [-abs_nonneg, -abs_pos] at *; linarith [a1.1, a2.1]
  have c2 : real 0x402df854#32 + real 0x33a2bb56#32 ≤ 2.7182818217 := by
    norm_num [-abs_nonneg, -abs_pos] at *; linarith [a1.2, a2.2]
  have ds : dv s = real s.hi + real s.lo := rfl
  generalize real 0x402df854#32 + real 0x33a2bb56#32 = c at *
  generalize dv (asif_df_mul_f ⟨0x402df854#32, 0x33a2bb56#32⟩ x) = m at *
  generalize real x = X at *
  generalize exp 1 = E at *
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = 1 + E*X := ⟨_, rfl⟩
  rw [← hϖ]
  have p1 : 0 ≤ (E-c)*(-X) := mul_nonneg (by linarith) (by linarith)
  have p2 : (E-c)*(-X) ≤ 7/10^9*0.3678794206 :=
    mul_le_mul (by norm_num [-abs_nonneg, -abs_pos] at *; linarith) (by linarith) (by linarith) (by norm_num)
  have p3 : E*(-X) ≤ 2.7182818286*0.3678794206 := mul_le_mul E2.le (by linarith) (by linarith) (by norm_num)
  have p4 : (2.7182818283:ℝ)*0.3199 ≤ E*(-X) := mul_le_mul E1.le (by linarith) (by norm_num) (by linarith)
  have ϖ0 : 5.58/10^8 ≤ ϖ := by rw [hϖ]; norm_num at p3 ⊢; linarith
  have ϖ1 : ϖ ≤ 0.13043 := by rw [hϖ]; norm_num at p4 ⊢; linarith
  have b1 := abs_le.mp em
  have b2 := abs_le.mp es
  have low : ϖ - 7.3/10^11 ≤ dv s := by
    have := b1.1; have := b2.1
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have high : dv s ≤ ϖ + 2.65/10^9 := by
    have := b1.2; have := b2.2
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  clear b1 b2 em es p1 p2 p3 p4 a1 a2
  have S0 : 0 < dv s := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have S1 : dv s ≤ 1.05*ϖ := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
  obtain ⟨ff, ef⟩ := add_real fs.hi fs.lo (by rw [← ds, abs_of_pos S0]; norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  rw [← ds] at ef
  have n1 := abs_near ef
  rw [abs_of_pos S0] at n1
  generalize dv s = S at *
  have n1 : |real (fadd s.hi s.lo)| ≤ 1.0000001*S := by norm_num at n1 ⊢; linarith
  have ef : |real (fadd s.hi s.lo) - S| ≤ 6/10^8*S := ef.trans (by norm_num at n1 ⊢; linarith)
  have n2 : |real 0x40000000#32*real (fadd s.hi s.lo)| ≤ 2.0000002*S := by
    rw [two', abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; linarith
  obtain ⟨fg, eg⟩ := mul_real two.1 ff (n2.trans (by norm_num [-abs_nonneg, -abs_pos] at *; linarith))
  have eg : |real (fmul 0x40000000#32 (fadd s.hi s.lo)) - real 0x40000000#32*real (fadd s.hi s.lo)| ≤ 1.3/10^7*S :=
    eg.trans (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  rw [two'] at eg
  have e1 := abs_le.mp ef
  have e2 := abs_le.mp eg
  clear ef eg n1 n2
  refine ⟨fg, ?_, ?_, ϖ0, ϖ1⟩
  · have := e1.1; have := e2.1
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  · have := e1.2; have := e2.2
    norm_num [-abs_nonneg, -abs_pos] at *; linarith

theorem root_near {x : W} (fg : finite (Lam.gap x)) (lo : 1/2^26 ≤ real (Lam.gap x)) (hi : real (Lam.gap x) ≤ 1) :
    finite (Lam.root x) ∧ |real (Lam.root x) - √(real (Lam.gap x))| ≤ √(real (Lam.gap x))/10^6 := by
  have z : finite 0x00000000#32 ∧ real 0x00000000#32 = 0 :=
    ⟨by unfold finite; decide +kernel, by unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; simp⟩
  have pos : 0 < real (Lam.gap x) := lt_of_lt_of_le (by positivity) lo
  have t : flt 0x00000000#32 (Lam.gap x) = true := by rw [lt_iff z.1 fg, z.2]; exact pos
  unfold Lam.root
  rw [t, cond_t]
  generalize Lam.gap x = g at *
  have N := rsqrtf_correct fg pos
  have s0 : 0 < √(real g) := sqrt_pos.mpr pos
  have sq : √(real g)*√(real g) = real g := mul_self_sqrt pos.le
  have s1 : √(real g) ≤ 1 := sqrt_le_one.mpr hi
  have s2 : 1/2^13 ≤ √(real g) := le_sqrt_of_sq_le (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  generalize √(real g) = s at *
  obtain ⟨fr, er⟩ := nearest_error N (by rw [div_le_div_iff₀ (by positivity) s0]; norm_num; linarith)
    (by rw [div_le_iff₀ s0]; norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  generalize as_if_rsqrtf_cr g = r at *
  have e : real g*real r - s = s*(s*(real r - 1/s)) := by
    rw [← sq]; field_simp
  have e1 : |real g*real r - s| ≤ 1/2^22*s := by
    rw [e, abs_mul, abs_mul, abs_of_pos s0]
    calc s*(s*|real r - 1/s|) ≤ s*(s*(1/2^22*(1/s))) := by gcongr
      _ = _ := by field_simp
  have n := abs_near e1
  rw [abs_of_pos s0] at n
  obtain ⟨fp, ep⟩ := mul_real fg fr (n.trans (by norm_num [-abs_nonneg, -abs_pos] at *; linarith))
  refine ⟨fp, (abs_sub_le _ (real g*real r) _).trans ?_⟩
  norm_num [-abs_nonneg, -abs_pos] at *
  linarith

theorem edge_error {p : W} (fp : finite p) (p0 : 1/2^13 ≤ real p) (p1 : real p ≤ 0.52) :
    finite (Lam.edge p) ∧ |real (Lam.edge p) - (series (real p) - 1)| ≤ series (real p)/1000 := by
  have pos : 0 < real p := lt_of_lt_of_le (by positivity) p0
  have ap : |real p| = real p := abs_of_pos pos
  obtain ⟨s1, s2⟩ := series_size pos p1
  have c1 : finite (fneg 0x3eaaaaab#32) ∧ |real (fneg 0x3eaaaaab#32) - (-1/3)| ≤ 1/10^7 :=
    constant (n := -(0xaaaaab*2^24)) (by decide +kernel) (by decide +kernel)
      (by rw [abs_le]; constructor <;> norm_num)
  have c2 : finite 0x3e1c71c7#32 ∧ |real 0x3e1c71c7#32 - 11/72| ≤ 1/10^7 :=
    constant (n := 0x9c71c7*2^23) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have one : finite 0x3f800000#32 ∧ |real 0x3f800000#32 - 1| ≤ 0 :=
    ⟨Hypot1.real_one.1, by rw [Hypot1.real_one.2]; simp⟩
  have times {a α E : ℝ} (h : |a - α| ≤ E) : |real p*a - real p*α| ≤ E := by
    rw [← mul_sub, abs_mul, ap]
    calc real p*|a - α| ≤ 1*|a - α| := by gcongr; linarith
      _ ≤ _ := by linarith
  have size {a : ℝ} (h : |a| ≤ 48) : |real p*a| ≤ 48 := by
    rw [abs_mul, ap]
    calc real p*|a| ≤ 1*|a| := by gcongr; linarith
      _ ≤ _ := by linarith
  obtain ⟨f1, e1⟩ := horner c1 fp c2.1 (times c2.2) (by norm_num [abs_le]) (size (by norm_num [abs_le]))
    (by norm_num) (by norm_num)
  have e1 := e1.trans (show (1/10^7 + 1/10^7 + 1/2^16 : ℝ) ≤ 1.6/10^5 by norm_num)
  obtain ⟨f2, e2⟩ := horner one fp f1 (times e1) (by norm_num)
    (size (by rw [abs_le]; constructor <;> linarith)) (by norm_num) (by norm_num)
  have e2 := e2.trans (show (1.6/10^5 + 0 + 1/2^16 : ℝ) ≤ 3.2/10^5 by norm_num)
  have ser : real p*(1 + real p*(-1/3 + real p*(11/72))) = series (real p) := by unfold series; ring
  unfold Lam.edge
  generalize fadd 0x3f800000#32 (fmul p (fadd (fneg 0x3eaaaaab#32) (fmul p 0x3e1c71c7#32))) = h at *
  have e3 : |real p*real h - series (real p)| ≤ real p*(3.2/10^5) := by
    rw [← ser, ← mul_sub, abs_mul, ap]; gcongr
  have S0 : 0.8*real p ≤ series (real p) := by
    refine le_trans ?_ s1
    calc 0.8*real p = real p*0.8 := by ring
      _ ≤ _ := by gcongr; linarith
  have S1 : series (real p) ≤ real p := by
    refine s2.trans ?_
    calc real p*(1 - real p/4) ≤ real p*1 := by gcongr; linarith
      _ = _ := mul_one _
  generalize series (real p) = S at *
  have n := abs_near e3
  rw [abs_of_pos (show 0 < S by linarith)] at n
  obtain ⟨fm, em⟩ := mul_real fp f2 (n.trans (by norm_num [-abs_nonneg, -abs_pos] at *; linarith))
  have em : |real (fmul p h) - S| ≤ 3.3/10^5*real p := by
    refine (abs_sub_le _ (real p*real h) _).trans ?_
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have m1 : real (fneg 0x3f800000#32) = -1 := by rw [real_neg, Hypot1.real_one.2]
  have fm1 : finite (fneg 0x3f800000#32) := finite_neg Hypot1.real_one.1
  have a := abs_le.mp em
  obtain ⟨fs, es⟩ := add_real fm1 fm (by
    rw [m1, abs_le]; constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [a.1, a.2])
  rw [m1] at es
  refine ⟨fs, ?_⟩
  have ns := abs_near es
  have w1 : |-1 + real (fmul p h)| ≤ 1 := by
    rw [abs_le]; constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [a.1, a.2]
  have w2 : |real (fadd (fneg 0x3f800000#32) (fmul p h))| ≤ 1.001 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have b := abs_le.mp (es.trans (show _ ≤ 1/2^24*(1.001:ℝ) by gcongr))
  rw [abs_le]
  constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [a.1, a.2, b.1, b.2]

theorem edge_room {w S W : ℝ} (a : |w - (S - 1)| ≤ S/1000) (b : |S - (1 + W)| ≤ S/10) (S0 : 0 < S)
    (S1 : S ≤ 0.4525) : 0 < 1 + w ∧ (w+2)*|w - W| ≤ 0.2*(1+w) ∧ |w - W| ≤ 1/8*|w| := by
  have a := abs_le.mp a
  have b := abs_le.mp b
  have q : |w - W| ≤ 0.101*S := by rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have w0 : w ≤ 0 := by linarith [a.2]
  refine ⟨by linarith [a.1], ?_, by rw [abs_of_nonpos w0]; linarith [a.2]⟩
  calc (w+2)*|w - W| ≤ 1.46*(0.101*S) := by
        gcongr
        linarith [a.2]
    _ ≤ _ := by linarith [a.1]

/-! ### The guess from logarithms -/

theorem far_error {A L M S D w : ℝ} (hA : 1.09 ≤ A) (hA' : A ≤ 90) (hL : |L - A| ≤ 1/2^22*A)
    (hM : |M - log L| ≤ 1/2^22*log L) (hS : |S - (L - M)| ≤ 1/2^24*|S|)
    (hD : |L*D - M| ≤ L*(1/2^24*|D| + 1/2^150)) (hw : |w - (S + D)| ≤ 1/2^24*|w|) :
    |w - (A - log A + log A/A)| ≤ 1/1000 := by
  have A0 : 0 < A := by linarith
  have l1 := abs_le.mp hL
  have L1 : 1.08 ≤ L := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [l1.1]
  have L0 : 0 < L := by linarith
  obtain ⟨n0, -, n2, -⟩ := log_small (show 1 ≤ A by linarith)
  have near : |log L - log A| ≤ 1/2^21 := by
    have u := log_le_sub_one_of_pos (div_pos L0 A0)
    have v := log_le_sub_one_of_pos (div_pos A0 L0)
    rw [log_div L0.ne' A0.ne'] at u
    rw [log_div A0.ne' L0.ne'] at v
    have u' : L/A ≤ 1 + 1/2^22 := by rw [div_le_iff₀ A0]; linarith [l1.2]
    have v' : A/L ≤ 1 + 1/2^21 := by
      rw [div_le_iff₀ L0]
      have := l1.1
      norm_num [-abs_nonneg, -abs_pos] at *; linarith
    rw [abs_le]
    constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith
  obtain ⟨q, hq⟩ : ∃ q, q = log A/A := ⟨_, rfl⟩
  have qA : q*A = log A := by rw [hq]; field_simp
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 0.368 := by rw [hq, div_le_iff₀ A0]; exact n2
  rw [← hq]
  generalize log A = l at *
  generalize log L = l' at *
  have nl := abs_le.mp near
  have eM : |M - l| ≤ 1/10^5 := by
    have m := abs_le.mp hM
    rw [abs_le]
    constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [m.1, m.2, nl.1, nl.2]
  have m := abs_le.mp eM
  have M1 : |M| ≤ 34 := by rw [abs_le]; constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [m.1, m.2]
  have L2 : |L - A| ≤ 2.2/10^5 := hL.trans (by norm_num; linarith)
  have l2 := abs_le.mp L2
  have eS : |S - (L - M)| ≤ 1/10^5 := by
    have n := abs_near hS
    have k : |L - M| ≤ 125 := by
      have := abs_le.mp M1
      rw [abs_le]; constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [l2.1, l2.2]
    refine hS.trans ?_
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have D0 := abs_nonneg D
  have D1 : |D| ≤ 35 := by
    have n := abs_near hD
    rw [abs_mul, abs_of_pos L0] at n
    by_contra c
    push Not at c
    have : L*35 < L*|D| := by gcongr
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have eD : |D - q| ≤ 3/10^5 := by
    have e : L*(D - q) = (L*D - M) + (M - l) - q*(L - A) := by rw [← qA]; ring
    have t : |q*(L - A)| ≤ 0.368*(2.2/10^5) := by rw [abs_mul, abs_of_nonneg q0]; gcongr
    have r : L*(1/2^24*|D| + 1/2^150) ≤ L*(1/10^5) := by gcongr; norm_num [-abs_nonneg, -abs_pos] at *; linarith
    have t1 := abs_sub ((L*D - M) + (M - l)) (q*(L - A))
    have t2 := abs_add_le (L*D - M) (M - l)
    refine le_of_mul_le_mul_left ?_ L0
    calc L*|D - q| = |L*(D - q)| := by rw [abs_mul, abs_of_pos L0]
      _ ≤ _ := by rw [e]; norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have ew : |w - (S + D)| ≤ 1/10^5 := by
    have n := abs_near hw
    have k : |S + D| ≤ 165 := by
      have a1 := abs_le.mp eS; have a2 := abs_le.mp D1; have a3 := abs_le.mp M1
      rw [abs_le]; constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, l2.1, l2.2]
    refine hw.trans ?_
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have a1 := abs_le.mp eS; have a2 := abs_le.mp eD; have a3 := abs_le.mp ew
  rw [abs_le]
  constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, l2.1, l2.2, m.1, m.2]

theorem far_room {w g W : ℝ} (a : |w - g| ≤ 1/1000) (b : |g - W| ≤ 0.13) (g1 : 1.08 ≤ g) :
    0 < 1 + w ∧ (w+2)*|w - W| ≤ 0.2*(1+w) ∧ |w - W| ≤ 1/8*|w| := by
  have t := (abs_sub_le w g W).trans (add_le_add a b)
  have a := (abs_le.mp a).1
  have w1 : 1.079 ≤ w := by linarith
  refine ⟨by linarith, ?_, by rw [abs_of_nonneg (show 0 ≤ w by linarith)]; linarith⟩
  calc (w+2)*|w - W| ≤ (w+2)*(1/1000 + 0.13) := by gcongr
    _ ≤ _ := by linarith

/-! ### All inputs -/

theorem real_top (x : W) (fx : finite x) : |real x| ≤ 2^128 := by
  rw [Hypot1.abs_code, div_le_iff₀ (by positivity)]
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have : value F.n (x.toNat % 2^31) ≤ value F.n 0x7f7fffff := value_le.mpr (by omega)
  have : value F.n (x.toNat % 2^31) ≤ 2^277 := this.trans (by decide +kernel)
  rw [← pow_add]
  exact_mod_cast this

/-- The last input of the domain, with more digits than `edge_values`. -/
theorem domain_low {x : W} (h : x.toNat < 0xbebc5ab2) : -0.3678794206 ≤ real x := by
  by_cases s : 2^31 ≤ x.toNat
  · have a : value F.n (x.toNat % 2^31) ≤ value F.n 0x3ebc5ab1 := value_le.mpr (by omega)
    have a : (value F.n (x.toNat % 2^31) : ℝ) ≤ value F.n 0x3ebc5ab1 := by exact_mod_cast a
    have b : (value F.n 0x3ebc5ab1 : ℝ)/2^149 ≤ 0.3678794206 := by
      rw [show value F.n 0x3ebc5ab1 = 0xbc5ab1*2^124 by decide +kernel]; norm_num
    have c : |real x| ≤ 0.3678794206 := by
      rw [Hypot1.abs_code]; exact le_trans (by gcongr) b
    exact (abs_le.mp c).1
  · have : 0 ≤ real x := by
      unfold real; rw [val_signed, ite_eq_right s]; positivity
    linarith

theorem dom_of {X w : ℝ} (hw : -1 ≤ w) (e : w*exp w = X) (lo : -0.3678794206 ≤ X) (hi : X ≤ 2^128)
    (small : 1/2^26 ≤ |X|) : Dom w := by
  change back w = X at e
  refine ⟨?_, ?_, ?_⟩
  · have b := (branch_bounds (v := 1.2/2^12) (by positivity) (by norm_num)).2
    rw [← branch] at b
    have E := exp_one_lt_d9
    have E0 := exp_pos 1
    have p : exp 1*(-X) ≤ 2.7182818286*0.3678794206 := by
      calc exp 1*(-X) ≤ exp 1*0.3678794206 := by gcongr; linarith
        _ ≤ _ := by gcongr
    have c : exp 1*back (1.2/2^12 - 1) ≤ exp 1*back w := by
      rw [e]; norm_num at b p ⊢; linarith
    have := le_of_back hw (le_of_mul_le_mul_left c E0) (by norm_num)
    linarith
  · refine le_of_back (by norm_num) ?_ hw
    rw [e]
    refine hi.trans ?_
    unfold back
    have a : (2:ℝ)^128 ≤ 2.7^97 := by norm_num
    have b : (2.7:ℝ)^97 ≤ exp 97 := by
      rw [show (97:ℝ) = ((97:ℕ):ℝ) by norm_num, ← exp_one_pow]
      have := exp_one_gt_d9
      gcongr
      linarith
    have := exp_pos 97
    linarith
  · by_contra c
    push Not at c
    have w1 : w ≤ 1 := by
      have := le_abs_self w
      norm_num at c; linarith
    have x1 : exp w ≤ 2.7182818286 := (exp_le_exp.mpr w1).trans exp_one_lt_d9.le
    have : |X| ≤ 1/2^29*2.7182818286 := by
      rw [← e]; unfold back
      rw [abs_mul, abs_of_pos (exp_pos w)]
      gcongr
    norm_num [-abs_nonneg, -abs_pos] at *; linarith

/-- **The first guess is close enough** for every input that reaches the loop. -/
theorem start {x : W} (fx : finite x) (h1 : 0x32800000 ≤ x.toNat % 2^31) (h2 : x.toNat < 0xbebc5ab2) :
    Dom (lambertW (real x)) ∧ Iter (lambertW (real x)) ⟨Lam.guess x, 0x00000000#32⟩ 0.2 (1/8) := by
  have lo := domain_low h2
  have top' := real_top x fx
  have low : 1/2^26 ≤ |real x| := by
    rw [Hypot1.abs_code, le_div_iff₀ (by positivity)]
    have : value F.n 0x32800000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr h1
    have : 2^123 ≤ value F.n (x.toNat % 2^31) := le_trans (by decide +kernel) this
    have : (2:ℝ)^123 ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast this
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  obtain ⟨w1, e⟩ := lambertW_spec ((domain_iff fx).mpr h2)
  have dom := dom_of w1 e lo ((le_abs_self _).trans top') low
  refine ⟨dom, ?_⟩
  generalize lambertW (real x) = W at *
  have c1 : finite 0x3ea3d70a#32 ∧ |real 0x3ea3d70a#32 - 0.32| ≤ 1/10^8 :=
    constant (n := 0xa3d70a*2^24) (by decide) (by decide +kernel) (by rw [abs_le]; constructor <;> norm_num)
  have c1' : real 0x3ea3d70a#32 ≤ 0.32 := by
    unfold real; rw [show val 0x3ea3d70a#32 = 0xa3d70a*2^124 by decide +kernel]; push_cast; norm_num
  have c2 : finite 0x40400000#32 ∧ |real 0x40400000#32 - 3| ≤ 0 :=
    constant (n := 0xc00000*2^27) (by decide) (by decide +kernel) (by norm_num)
  have c2' : real 0x40400000#32 = 3 := by have := abs_nonpos_iff.mp c2.2; linarith
  have fc : finite (fneg 0x3ea3d70a#32) := finite_neg c1.1
  unfold Lam.guess
  cases b : flt x (fneg 0x3ea3d70a#32) with
  | true =>
    rw [cond_t]
    rw [lt_iff fx fc, real_neg] at b
    have hi : real x ≤ -0.3199 := by
      have := (abs_le.mp c1.2).1
      norm_num [-abs_nonneg, -abs_pos] at *; linarith
    obtain ⟨fg, g1, g2, ϖ0, ϖ1⟩ := gap_near fx lo hi
    rw [← e] at g1 g2 ϖ0 ϖ1
    generalize hϖ : 1 + exp 1*(W*exp W) = ϖ at *
    have k1 : 1/2^26 ≤ real (Lam.gap x) := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
    have k2 : real (Lam.gap x) ≤ 1 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
    obtain ⟨fp, ep⟩ := root_near fg k1 k2
    have g0 : 0 < real (Lam.gap x) := lt_of_lt_of_le (by positivity) k1
    have s0 := sqrt_pos.mpr g0
    have sq := sq_sqrt g0.le
    have s2 : 1/2^13 ≤ √(real (Lam.gap x)) := le_sqrt_of_sq_le (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
    generalize √(real (Lam.gap x)) = s at *
    have ep := abs_le.mp ep
    -- The least square root: `gap` is at least `1.1e-7`.
    have s3 : 1/2^12 ≤ s := by
      refine (abs_le_of_sq_le_sq' ?_ s0.le).2
      rw [sq]; norm_num [-abs_nonneg, -abs_pos] at *; linarith
    have p0 : 1/2^13 ≤ real (Lam.root x) := by have := ep.1; norm_num [-abs_nonneg, -abs_pos] at *; linarith
    have pp : 0 < real (Lam.root x) := lt_of_lt_of_le (by positivity) p0
    have q1 : real (Lam.root x)^2 ≤ ((1 + 1/10^6)*s)^2 := by gcongr; linarith [ep.2]
    have q2 : ((1 - 1/10^6)*s)^2 ≤ real (Lam.root x)^2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) s0.le) (by linarith [ep.1]) 2
    rw [mul_pow, sq] at q1 q2
    have p1 : real (Lam.root x) ≤ 0.52 := by
      refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
      norm_num [-abs_nonneg, -abs_pos] at *; linarith
    obtain ⟨fy, ey⟩ := edge_error fp p0 p1
    have near := edge_near pp p1 w1 (by rw [hϖ]; norm_num [-abs_nonneg, -abs_pos] at *; linarith) (by rw [hϖ]; norm_num [-abs_nonneg, -abs_pos] at *; linarith)
    obtain ⟨s1, s2'⟩ := series_size pp p1
    have S0 : 0 < series (real (Lam.root x)) := lt_of_lt_of_le (mul_pos pp (by linarith)) s1
    have S1 : series (real (Lam.root x)) ≤ 0.4525 := s2'.trans (by nlinarith)
    obtain ⟨r1, r2, r3⟩ := edge_room ey near S0 S1
    exact iter_of fy r1 r2 r3
  | false =>
    rw [cond_f]
    rw [not_lt_iff fx fc, real_neg] at b
    have lo' : -0.32 ≤ real x := by linarith
    cases d : flt x 0x40400000#32 with
    | true =>
      rw [cond_t]
      rw [lt_iff fx c2.1, c2'] at d
      obtain ⟨fy, ey⟩ := plain_near fx lo' d.le low
      have Q0 := bot_low lo'
      obtain ⟨n1, n2, n3⟩ := ratio_near lo' d.le
        (R := real x*top (real x)/bot (real x)) (div_mul_cancel₀ _ (by linarith)) w1 e
      obtain ⟨r1, r2, r3⟩ := plain_room ey n1 n2 n3
      exact iter_of fy r1 r2 r3
    | false =>
      rw [cond_f]
      rw [not_lt_iff fx c2.1, c2'] at d
      have x0 : 0 < real x := by linarith
      have eA : exp (log (real x)) = real x := exp_log x0
      have A1 : 1.09 ≤ log (real x) := by
        rw [le_log_iff_exp_le x0]
        have a := exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 0.09 by norm_num) (by norm_num)
        have E := exp_one_lt_d9
        have : exp (1.09:ℝ) = exp 1*exp 0.09 := by rw [← exp_add]; norm_num
        rw [this]
        have : exp 1*exp 0.09 ≤ 2.7182818286*(1/(1-0.09)) := by gcongr
        norm_num [-abs_nonneg, -abs_pos] at *; linarith
      have A2 : log (real x) ≤ 90 := by
        have t := log_le_log x0 ((le_abs_self _).trans top')
        rw [log_pow] at t
        have := log_two_lt_d9
        norm_num [-abs_nonneg, -abs_pos] at *; linarith
      have R := logf_correct fx x0 (by linarith)
      generalize as_if_logf_cr x = l at *
      have N : Nearest (log (real x)) l := by
        rcases R with ⟨-, R⟩ | ⟨neg, -⟩
        · exact R
        · linarith
      obtain ⟨fl, el⟩ := nearest_error N (by norm_num [-abs_nonneg, -abs_pos] at *; linarith) (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
      have l1 : 1.08 ≤ real l := by have := (abs_le.mp el).1; norm_num [-abs_nonneg, -abs_pos] at *; linarith
      have l2 : real l ≤ 91 := by have := (abs_le.mp el).2; norm_num [-abs_nonneg, -abs_pos] at *; linarith
      have l0 : 0 < real l := by linarith
      have R := logf_correct fl l0 (by linarith)
      generalize as_if_logf_cr l = m at *
      have low1 : 1/2^10 ≤ log (real l) := by
        have a := one_sub_inv_le_log_of_pos l0
        have b : (real l)⁻¹ ≤ 1/1.08 := by rw [inv_eq_one_div]; gcongr
        norm_num [-abs_nonneg, -abs_pos] at *; linarith
      have top1 : log (real l) ≤ 90 := (log_le_sub_one_of_pos l0).trans (by linarith)
      have N : Nearest (log (real l)) m := by
        rcases R with ⟨-, R⟩ | ⟨neg, -⟩
        · exact R
        · norm_num [-abs_nonneg, -abs_pos] at *; linarith
      obtain ⟨fm, em⟩ := nearest_error N (by norm_num [-abs_nonneg, -abs_pos] at *; linarith) (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
      have m0 : |real m| ≤ 91 := (abs_near em).trans (by
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) low1)]; norm_num [-abs_nonneg, -abs_pos] at *; linarith)
      have m1 := abs_le.mp m0
      have fnm : finite (fneg m) := finite_neg fm
      obtain ⟨fs, es⟩ := add_real fl fnm (by
        rw [real_neg, abs_le]; constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith [m1.1, m1.2])
      rw [real_neg, ← sub_eq_add_neg] at es
      obtain ⟨fd, ed⟩ := div_real fm fl l0.ne' (by
        rw [abs_of_pos l0]; norm_num [-abs_nonneg, -abs_pos] at *; linarith)
      rw [abs_of_pos l0] at ed
      have s1 : |real (fadd l (fneg m))| ≤ 200 := by
        have := abs_near es
        have k : |real l - real m| ≤ 185 := by rw [abs_le]; constructor <;> linarith [m1.1, m1.2]
        norm_num [-abs_nonneg, -abs_pos] at *; linarith
      have d1 : |real (fdiv m l)| ≤ 100 := by
        have n := abs_near ed
        rw [abs_mul, abs_of_pos l0] at n
        by_contra c
        push Not at c
        have : real l*100 < real l*|real (fdiv m l)| := by gcongr
        norm_num [-abs_nonneg, -abs_pos] at *; linarith
      obtain ⟨fy, ey⟩ := add_real fs fd (by
        refine (abs_add_le _ _).trans ((add_le_add s1 d1).trans ?_); norm_num)
      have err := far_error A1 A2 el em es ed ey
      obtain ⟨n1, n2⟩ := far_near A1 w1 (e.trans eA.symm)
      obtain ⟨r1, r2, r3⟩ := far_room err n1 n2
      exact iter_of fy r1 r2 r3

end AsIfReal.LambertW
