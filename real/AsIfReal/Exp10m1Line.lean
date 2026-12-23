import AsIfReal.Exp10m1Real
import AsIfReal.Exp2m1Line
import AsIf.MathCore.Exp10m1Left

/-!
The lines of `as_if_exp10m1f_cr`: for `|x| = m/2^g` with `g ≥ 61` the value `|10^x - 1|*2^g` is
`a ± a^2/2^(g+1)` for `a = m*ln 10`, up to the cubic term. The sweeps of `line0` and `line1` serve
`g < 149`; at `g = 149` the line `low` serves results below `2^-125`, and `mid0`, `mid1` the others.
-/

namespace AsIfReal.Exp10m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIfReal.Exp2m1 (bent_real line_nearest low_nearest exp_bent)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- The distance of a line in real numbers: the exact value `F` against the odd multiples of `2^h/2^100`. -/
theorem line_sep {g m h S : ℕ} {neg : Bool} {t F : ℝ}
    (hS : ∀ z : ℤ, z % 2 = 1 →
      S*2^(101+g) ≤ (Power.bent (AsIf.Exp10m1.rate*m) g neg - z*((2^(h+101+g) : ℕ) : ℤ)).natAbs)
    (ht : t = m*log 10/2^g) (t1 : t ≤ 1) (hF : F = if neg then 1 - exp (-t) else exp t - 1) {z : ℤ}
    (hz : z % 2 = 1) :
    (S:ℝ)/2^100 - (2/9*t^3*2^g + (m:ℝ)/2^101 + (m:ℝ)^2/2^(100+g)) ≤ |F*2^g - z*2^h/2^100| := by
  have b := bent_real (hS z hz)
  have v := line_value neg ht t1 hF
  generalize (((AsIf.Exp10m1.rate*m : ℕ) : ℝ))/2^100 +
    (if neg then -1 else 1)*(((((AsIf.Exp10m1.rate*m : ℕ) : ℝ))/2^100)^2/2^(g+1)) = B at b v
  have := abs_sub_abs_le_abs_sub (B - z*2^h/2^100) (F*2^g - z*2^h/2^100)
  rw [show B - z*2^h/2^100 - (F*2^g - z*2^h/2^100) = -(F*2^g - B) by ring, abs_neg] at this
  linarith

/-! The five lines. -/

theorem line0_apart {g m : ℕ} {neg : Bool} (g1 : 61 ≤ g) (g2 : g < 149) (m1 : 2^23 ≤ m) (m2 : m < 14572505)
    (soft : Power.key g m neg ∉ AsIf.Exp10m1.left) {z : ℤ} (hz : z % 2 = 1) :
    (if g < 77 then 755578637259143234191360 else 240840690406637829462280)*2^(101+g) ≤
      (Power.bent (AsIf.Exp10m1.rate*m) g neg - z*((2^(100+101+g) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp10m1.line0) (g0 := 61) (g1 := 77) (top := 149)
    (D := 755578637259143234191360) (E := 245563057109221551112192) (E' := 240840690406637829462280)
    (exc := AsIf.Exp10m1.left) (by decide +kernel) AsIf.Exp10m1.line0_clear AsIf.Exp10m1.line0_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := g) (neg := neg) (by rw [show AsIf.Exp10m1.line0.lo = 8388608 from rfl]; omega)
    (by rw [show AsIf.Exp10m1.line0.hi = 14572505 from rfl]; omega) g1 g2 soft hz
  rwa [show AsIf.Exp10m1.line0.mul = AsIf.Exp10m1.rate from rfl, show AsIf.Exp10m1.line0.h = 100 from rfl] at k

theorem line1_apart {g m : ℕ} {neg : Bool} (g1 : 61 ≤ g) (g2 : g < 149) (m1 : 14572505 ≤ m) (m2 : m < 2^24)
    (soft : Power.key g m neg ∉ AsIf.Exp10m1.left) {z : ℤ} (hz : z % 2 = 1) :
    (if g < 77 then 1511157274518286468382720 else 484866737735314829708030)*2^(101+g) ≤
      (Power.bent (AsIf.Exp10m1.rate*m) g neg - z*((2^(101+101+g) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp10m1.line1) (g0 := 61) (g1 := 77) (top := 149)
    (D := 1511157274518286468382720) (E := 491126114218443102224384) (E' := 484866737735314829708030)
    (exc := AsIf.Exp10m1.left) (by decide +kernel) AsIf.Exp10m1.line1_clear AsIf.Exp10m1.line1_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := g) (neg := neg) (by rw [show AsIf.Exp10m1.line1.lo = 14572505 from rfl]; omega)
    (by rw [show AsIf.Exp10m1.line1.hi = 16777216 from rfl]; omega) g1 g2 soft hz
  rwa [show AsIf.Exp10m1.line1.mul = AsIf.Exp10m1.rate from rfl, show AsIf.Exp10m1.line1.h = 101 from rfl] at k

set_option exponentiation.threshold 400 in
theorem low_apart {m : ℕ} {neg : Bool} (m1 : 1 ≤ m) (m2 : m < 7286253)
    (soft : Power.key 149 m neg ∉ AsIf.Exp10m1.lowLeft) {z : ℤ} (hz : z % 2 = 1) :
    755578637259143234191359*2^(101+149) ≤
      (Power.bent (AsIf.Exp10m1.rate*m) 149 neg - z*((2^(99+101+149) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp10m1.low) (g0 := 149) (g1 := 149) (top := 150)
    (D := 755578637259143234191360) (E := 755578637259143234191360) (E' := 755578637259143234191359)
    (exc := AsIf.Exp10m1.lowLeft) (by decide +kernel) AsIf.Exp10m1.low_clear AsIf.Exp10m1.low_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := 149) (neg := neg) (by rw [show AsIf.Exp10m1.low.lo = 1 from rfl]; omega)
    (by rw [show AsIf.Exp10m1.low.hi = 7286253 from rfl]; omega) le_rfl (by norm_num) soft hz
  rwa [show AsIf.Exp10m1.low.mul = AsIf.Exp10m1.rate from rfl, show AsIf.Exp10m1.low.h = 99 from rfl,
    ite_eq_right (show ¬ (149 < 149) by norm_num)] at k

set_option exponentiation.threshold 400 in
theorem mid0_apart {m : ℕ} {neg : Bool} (m1 : 7286253 ≤ m) (m2 : m < 14572505)
    (soft : Power.key 149 m neg ∉ AsIf.Exp10m1.lowLeft) {z : ℤ} (hz : z % 2 = 1) :
    755578637259143234191358*2^(101+149) ≤
      (Power.bent (AsIf.Exp10m1.rate*m) 149 neg - z*((2^(100+101+149) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp10m1.mid0) (g0 := 149) (g1 := 149) (top := 150)
    (D := 755578637259143234191360) (E := 755578637259143234191360) (E' := 755578637259143234191358)
    (exc := AsIf.Exp10m1.lowLeft) (by decide +kernel) AsIf.Exp10m1.mid0_clear AsIf.Exp10m1.mid0_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := 149) (neg := neg) (by rw [show AsIf.Exp10m1.mid0.lo = 7286253 from rfl]; omega)
    (by rw [show AsIf.Exp10m1.mid0.hi = 14572505 from rfl]; omega) le_rfl (by norm_num) soft hz
  rwa [show AsIf.Exp10m1.mid0.mul = AsIf.Exp10m1.rate from rfl, show AsIf.Exp10m1.mid0.h = 100 from rfl,
    ite_eq_right (show ¬ (149 < 149) by norm_num)] at k

set_option exponentiation.threshold 400 in
theorem mid1_apart {m : ℕ} {neg : Bool} (m1 : 14572505 ≤ m) (m2 : m < 2^24)
    (soft : Power.key 149 m neg ∉ AsIf.Exp10m1.lowLeft) {z : ℤ} (hz : z % 2 = 1) :
    1511157274518286468382718*2^(101+149) ≤
      (Power.bent (AsIf.Exp10m1.rate*m) 149 neg - z*((2^(101+101+149) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp10m1.mid1) (g0 := 149) (g1 := 149) (top := 150)
    (D := 1511157274518286468382720) (E := 1511157274518286468382720) (E' := 1511157274518286468382718)
    (exc := AsIf.Exp10m1.lowLeft) (by decide +kernel) AsIf.Exp10m1.mid1_clear AsIf.Exp10m1.mid1_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := 149) (neg := neg) (by rw [show AsIf.Exp10m1.mid1.lo = 14572505 from rfl]; omega)
    (by rw [show AsIf.Exp10m1.mid1.hi = 16777216 from rfl]; omega) le_rfl (by norm_num) soft hz
  rwa [show AsIf.Exp10m1.mid1.mul = AsIf.Exp10m1.rate from rfl, show AsIf.Exp10m1.mid1.h = 101 from rfl,
    ite_eq_right (show ¬ (149 < 149) by norm_num)] at k

/-! One step for all lines. -/

/-- `m*ln 10` at the ends of the lines: `2^25` between 14572504 and 14572505, `2^24` between 7286252 and
7286253. -/
theorem rate_ends : (AsIf.Exp10m1.rate:ℝ)/2^100*14572504 ≤ 2^25 - 1/10 ∧
    2^25 + 1/10 ≤ (AsIf.Exp10m1.rate:ℝ)/2^100*14572505 ∧
    (AsIf.Exp10m1.rate:ℝ)/2^100*7286252 ≤ 2^24 - 1/10 ∧ 2^24 + 1/10 ≤ (AsIf.Exp10m1.rate:ℝ)/2^100*7286253 := by
  unfold AsIf.Exp10m1.rate; rw [Nat.cast_ofNat]; norm_num

/-- A line with normal results: `F*2^g` lies between `2^L` and `2^(L+1)`, and the midpoints there are the odd
multiples of `2^h/2^(100+g)` with `h = L + 76`. -/
theorem normal_step {g m L h S : ℕ} {neg : Bool} {t F W e2 c : ℝ} {w : BitVec 32} (hL : -126 ≤ (L:ℤ) - g)
    (hh : h = L + 76)
    (hS : ∀ z : ℤ, z % 2 = 1 →
      S*2^(101+g) ≤ (Power.bent (AsIf.Exp10m1.rate*m) g neg - z*((2^(h+101+g) : ℕ) : ℤ)).natAbs)
    (ht : t = m*log 10/2^g) (t1 : t ≤ 1) (hF : F = if neg then 1 - exp (-t) else exp t - 1)
    (lo : 2^L ≤ F*2^g) (hi : F*2^g ≤ 2*2^L) (small : c*m/2^48 ≤ 2^L/2^27) (room : e2*2^g ≤ c*m/2^48)
    (c3 : 2/9*t^3*2^g + (m:ℝ)/2^101 + (m:ℝ)^2/2^(100+g) ≤ m/2^70) (sep : c*m/2^48 + m/2^70 < (S:ℝ)/2^100)
    (hW : |W - F| ≤ e2) (N : Nearest W w) : Nearest F w := by
  subst hh
  have G : (0:ℝ) < 2^g := by positivity
  have z1 : (2:ℝ)^((L:ℤ) - g)*2^g = 2^L := by
    rw [← zpow_natCast (2:ℝ) g, ← zpow_add₀ (by norm_num), sub_add_cancel, zpow_natCast]
  have grid : (2:ℝ)^((L:ℤ) - g)*half ((L:ℤ) - g) = 2^(L+76)/2^(100+g) := by
    rw [half_normal hL, pow_add, pow_add, eq_div_iff (by positivity)]
    calc (2:ℝ)^((L:ℤ) - g)*(1/2^24)*(2^100*2^g) = 2^((L:ℤ) - g)*2^g*2^76 := by ring
      _ = _ := by rw [z1]
  have z2 : (2:ℝ)^((L:ℤ) - g + 1)*2^g = 2*2^L := by
    rw [zpow_add_one₀ (by norm_num), mul_right_comm, z1]; ring
  have sp := fun (z : ℤ) (hz : z % 2 = 1) => line_sep (h := L+76) hS ht t1 hF (z := z) hz
  refine line_nearest (g := g) (h := L+76) (K := (L:ℤ) - g) N ?_ ?_ grid hW ?_ ?_ sp
  · exact le_of_mul_le_mul_right (by rw [z1]; exact lo) G
  · exact le_of_mul_le_mul_right (by rw [z2]; exact hi) G
  · have : e2*2^g ≤ 2^((L:ℤ) - g)/2^27*2^g := by
      rw [show (2:ℝ)^((L:ℤ) - g)/2^27*2^g = 2^((L:ℤ) - g)*2^g/2^27 by ring, z1]; linarith
    exact le_of_mul_le_mul_right this G
  · linarith

/-- **A step of the lines**: a value `W` close to `|10^x - 1|` for `|x| = m/2^g`, `g ≥ 61`, rounds
as `|10^x - 1|`, unless the input is in the lists `left` or `lowLeft`. The error `e2` is in units of
`2^-g`: the near branch has `11.31*m/2^48`, the tiny one `3.34*m/2^48`. -/
theorem line_step {g m : ℕ} {neg : Bool} {X W e2 : ℝ} {w : BitVec 32} (g1 : 61 ≤ g) (g2 : g ≤ 149) (m1 : 1 ≤ m)
    (m2 : m < 2^24) (big : g < 149 → 2^23 ≤ m) (hX : X = (if neg then -(m:ℝ) else m)*log 10/2^g)
    (soft : g < 149 → Power.key g m neg ∉ AsIf.Exp10m1.left)
    (soft' : g = 149 → Power.key g m neg ∉ AsIf.Exp10m1.lowLeft)
    (room : e2*2^g ≤ (if g < 77 then 1131/100 else 334/100)*m/2^48)
    (hW : |W - mixAt (AsIf.Expm1.mixOf neg) X| ≤ e2) (N : Nearest W w) :
    Nearest (mixAt (AsIf.Expm1.mixOf neg) X) w := by
  have l := ln10_bounds
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have M1 : (1:ℝ) ≤ m := by exact_mod_cast m1
  have M2 : (m:ℝ) < 2^24 := by exact_mod_cast m2
  have G61 : (2:ℝ)^61 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
  have M0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have mL : (0:ℝ) ≤ m*log 10 := mul_nonneg M0 L0.le
  have m4 : (m:ℝ)*log 10 ≤ 2^24*4 := mul_le_mul M2.le (by linarith [l.2]) L0.le (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m*log 10/2^g := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg mL G.le
  have tg : t*2^g = m*log 10 := by rw [ht]; exact div_mul_cancel₀ _ G.ne'
  have tb : t ≤ 1/2^35 := by
    rw [ht, div_le_iff₀ G]
    calc (m:ℝ)*log 10 ≤ 2^24*4 := m4
      _ = 1/2^35*2^61 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left G61 (by norm_num)
  have hF : mixAt (AsIf.Expm1.mixOf neg) X = if neg then 1 - exp (-t) else exp t - 1 := by
    cases neg
    · rw [mix_pos, hX, ht, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    · rw [mix_neg, hX, ht, ite_eq_left (rfl : true = true), ite_eq_left (rfl : true = true), neg_mul, neg_div]
  generalize mixAt (AsIf.Expm1.mixOf neg) X = F at hW hF ⊢
  -- `F*2^g` is `m*ln 10` up to `2^-9`.
  have q : t^2*2^g ≤ 1/2^9 := by
    have e : t^2*2^g = (m*log 10)*t := by rw [sq, mul_assoc, tg]; ring
    rw [e]
    calc (m:ℝ)*log 10*t ≤ 2^24*4*(1/2^35) := mul_le_mul m4 tb t0 (by norm_num)
      _ = _ := by norm_num
  have t3 : t^3*2^g ≤ 1/2^9 := by
    have e : t^3*2^g = t^2*2^g*t := by ring
    rw [e]
    calc t^2*2^g*t ≤ 1/2^9*1 := mul_le_mul q (tb.trans (by norm_num)) t0 (by norm_num)
      _ = _ := by ring
  have q0 : 0 ≤ t^2*2^g := by positivity
  have Fb : |F*2^g - m*log 10| ≤ 1/2^9 := by
    have bnd := exp_bent t0 (tb.trans (by norm_num))
    rw [← tg]
    have g0 : (0:ℝ) ≤ 2^g := G.le
    cases neg
    · rw [ite_eq_right Bool.false_ne_true] at hF
      rw [hF, show (exp t - 1)*2^g - t*2^g = (exp t - 1 - (t + t^2/2))*2^g + t^2*2^g/2 by ring]
      have h := abs_le.mp bnd.1
      have p1 := mul_le_mul_of_nonneg_right h.2 g0
      have p2 := mul_le_mul_of_nonneg_right h.1 g0
      rw [abs_le]; constructor <;> linarith
    · rw [ite_eq_left rfl] at hF
      rw [hF, show (1 - exp (-t))*2^g - t*2^g = (1 - exp (-t) - (t - t^2/2))*2^g - t^2*2^g/2 by ring]
      have h := abs_le.mp bnd.2
      have p1 := mul_le_mul_of_nonneg_right h.2 g0
      have p2 := mul_le_mul_of_nonneg_right h.1 g0
      rw [abs_le]; constructor <;> linarith
  obtain ⟨Fa1, Fa2⟩ := abs_le.mp Fb
  have ml : (m:ℝ)*2.3025 ≤ m*log 10 := mul_le_mul_of_nonneg_left l.1.le M0
  have m3 : (m:ℝ)*log 10 ≤ 2^24*2.3026 := mul_le_mul M2.le l.2.le L0.le (by norm_num)
  have F0 : 0 < F := by
    have : 0 < F*2^g := by linarith
    have e : F = F*2^g/2^g := (mul_div_cancel_right₀ F G.ne').symm
    rw [e]; exact div_pos this G
  -- The cubic and `ln 10` terms.
  have c3b : 2/9*t^3*2^g + (m:ℝ)/2^101 + (m:ℝ)^2/2^(100+g) ≤ (m:ℝ)/2^70 := by
    have tt : t^2 ≤ 1/2^70 := by
      calc t^2 = t*t := sq t
        _ ≤ (1/2^35)*(1/2^35) := mul_le_mul tb tb t0 (by positivity)
        _ = 1/2^70 := by norm_num
    have a : t^3*2^g ≤ 1/2^70*(m*log 10) := by
      rw [show t^3*2^g = t^2*(t*2^g) by ring, tg]
      exact mul_le_mul_of_nonneg_right tt mL
    have mg : (m:ℝ)/2^g ≤ 1/2^37 := by
      rw [div_le_iff₀ G]
      calc (m:ℝ) ≤ 2^24 := M2.le
        _ = 1/2^37*2^61 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left G61 (by norm_num)
    have b : (m:ℝ)^2/2^(100+g) ≤ m/2^137 := by
      calc (m:ℝ)^2/2^(100+g) = (m:ℝ)*((m:ℝ)/2^g)/2^100 := by rw [pow_add]; ring
        _ ≤ (m:ℝ)*(1/2^37)/2^100 := by gcongr
        _ = _ := by ring
    have c : (m:ℝ)*log 10 ≤ m*3 := mul_le_mul_of_nonneg_left (by linarith [l.2]) M0
    linarith
  obtain ⟨rb1, rb2, rb3, rb4⟩ := rate_ends
  obtain ⟨rr1, rr2⟩ := abs_le.mp rate_tight
  have R0 : (0:ℝ) ≤ (AsIf.Exp10m1.rate:ℝ)/2^100 := by positivity
  -- `m*ln 10` against `m*rate`.
  have up (B : ℝ) (hm : (m:ℝ) ≤ B) (B0 : 0 ≤ B) :
      (m:ℝ)*log 10 ≤ B*((AsIf.Exp10m1.rate:ℝ)/2^100) + B*(3/10/2^100) := by
    have : log 10 ≤ (AsIf.Exp10m1.rate:ℝ)/2^100 + 3/10/2^100 := by linarith
    calc (m:ℝ)*log 10 ≤ m*((AsIf.Exp10m1.rate:ℝ)/2^100 + 3/10/2^100) :=
          mul_le_mul_of_nonneg_left this M0
      _ ≤ B*((AsIf.Exp10m1.rate:ℝ)/2^100 + 3/10/2^100) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  have dn (B : ℝ) (hm : B ≤ (m:ℝ)) :
      B*((AsIf.Exp10m1.rate:ℝ)/2^100) - m*(3/10/2^100) ≤ (m:ℝ)*log 10 := by
    have : (AsIf.Exp10m1.rate:ℝ)/2^100 - 3/10/2^100 ≤ log 10 := by linarith
    have a := mul_le_mul_of_nonneg_right hm R0
    have b := mul_le_mul_of_nonneg_left this M0
    linarith
  have M3 : (m:ℝ)*(3/10/2^100) ≤ 1/2^70 := by
    calc (m:ℝ)*(3/10/2^100) ≤ 2^24*(3/10/2^100) := mul_le_mul_of_nonneg_right M2.le (by norm_num)
      _ ≤ _ := by norm_num
  rcases Nat.lt_or_ge g 149 with g149 | g149
  · have m23 := big g149
    have sft := soft g149
    have M23 : (2:ℝ)^23 ≤ m := by exact_mod_cast m23
    have d23 := dn (2^23) M23
    by_cases c : m < 14572505
    · have M4 : (m:ℝ) ≤ 14572504 := by exact_mod_cast (by omega : m ≤ 14572504)
      have u := up 14572504 M4 (by norm_num)
      refine normal_step (L := 24) (h := 100) (S := if g < 77 then 755578637259143234191360 else 240840690406637829462280)
        (c := if g < 77 then 1131/100 else 334/100) (by omega) rfl (fun z hz => line0_apart g1 g149 m23 c sft hz)
        ht (tb.trans (by norm_num)) hF ?_ ?_ ?_ room c3b ?_ hW N
      · linarith
      · linarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]; split_ifs <;> linarith
      · split_ifs <;> rw [Nat.cast_ofNat] <;> linarith
    · have M4 : (14572505:ℝ) ≤ m := by exact_mod_cast (by omega : 14572505 ≤ m)
      have d := dn 14572505 M4
      refine normal_step (L := 25) (h := 101) (S := if g < 77 then 1511157274518286468382720 else 484866737735314829708030)
        (c := if g < 77 then 1131/100 else 334/100) (by omega) rfl
        (fun z hz => line1_apart g1 g149 (by omega) m2 sft hz) ht (tb.trans (by norm_num)) hF ?_ ?_ ?_ room c3b ?_ hW N
      · linarith
      · linarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]; split_ifs <;> linarith
      · split_ifs <;> rw [Nat.cast_ofNat] <;> linarith
  · have g149' : g = 149 := by omega
    subst g149'
    have sft := soft' rfl
    rw [ite_eq_right (show ¬ (149 < 77) by norm_num)] at room
    by_cases c0 : m < 7286253
    · -- `low`: results below `2^-125`.
      have M4 : (m:ℝ) ≤ 7286252 := by exact_mod_cast (by omega : m ≤ 7286252)
      have u := up 7286252 M4 (by norm_num)
      have hS := fun (z : ℤ) (hz : z % 2 = 1) => low_apart m1 c0 sft hz
      have sep := fun (z : ℤ) (hz : z % 2 = 1) =>
        line_sep (h := 99) (S := 755578637259143234191359) hS ht (tb.trans (by norm_num)) hF (z := z) hz
      refine low_nearest N F0 ?_ hW ?_ ?_ sep
      · have : F*2^149 < 2^24 := by linarith
        have e : (2:ℝ)^(-125:ℤ) = 2^24/2^149 := by norm_num
        rw [e, lt_div_iff₀ (by positivity)]; exact this
      · rw [le_div_iff₀ (by positivity)]
        linarith
      · rw [Nat.cast_ofNat]
        linarith
    by_cases c : m < 14572505
    · have M4 : (m:ℝ) ≤ 14572504 := by exact_mod_cast (by omega : m ≤ 14572504)
      have M5 : (7286253:ℝ) ≤ m := by exact_mod_cast (by omega : 7286253 ≤ m)
      have u := up 14572504 M4 (by norm_num)
      have d := dn 7286253 M5
      refine normal_step (L := 24) (h := 100) (S := 755578637259143234191358) (c := 334/100) (by omega) rfl
        (fun z hz => mid0_apart (by omega) c sft hz) ht (tb.trans (by norm_num)) hF ?_ ?_ ?_ room c3b ?_ hW N
      · linarith
      · linarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      · rw [Nat.cast_ofNat]; linarith
    · have M4 : (14572505:ℝ) ≤ m := by exact_mod_cast (by omega : 14572505 ≤ m)
      have d := dn 14572505 M4
      refine normal_step (L := 25) (h := 101) (S := 1511157274518286468382718) (c := 334/100) (by omega) rfl
        (fun z hz => mid1_apart (by omega) m2 sft hz) ht (tb.trans (by norm_num)) hF ?_ ?_ ?_ room c3b ?_ hW N
      · linarith
      · linarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      · rw [Nat.cast_ofNat]; linarith

end AsIfReal.Exp10m1
