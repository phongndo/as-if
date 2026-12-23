import AsIfReal.Exp2m1Real
import AsIf.MathCore.Exp2m1Left
import Mathlib.Data.Int.Log

/-!
The lines of `as_if_exp2m1f_cr`: for `|x| = m/2^g` with `g ≥ 60` the value `|2^x - 1| *2^g` is
`a ± a^2/2^(g+1)` for `a = m*ln 2`, up to the cubic term, and the sweeps of `AsIf.Exp2m1.line0`,
`line1` and `low` keep it away from the midpoints.
-/

namespace AsIfReal.Exp2m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIf.Exp (gapOf)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- The distance of a line in real numbers: the exact value `F` against the odd multiples of `2^h/2^100`. -/
theorem line_sep {g m h S : ℕ} {neg : Bool} {t F : ℝ}
    (hS : ∀ z : ℤ, z % 2 = 1 →
      S*2^(101+g) ≤ (Power.bent (AsIf.Exp2m1.rate*m) g neg - z*((2^(h+101+g) : ℕ) : ℤ)).natAbs)
    (ht : t = m*log 2/2^g) (t1 : t ≤ 1) (hF : F = if neg then 1 - exp (-t) else exp t - 1) {z : ℤ}
    (hz : z % 2 = 1) :
    (S:ℝ)/2^100 - (2/9*t^3*2^g + (m:ℝ)/2^102 + (m:ℝ)^2/2^(102+g)) ≤ |F*2^g - z*2^h/2^100| := by
  have b := bent_real (hS z hz)
  have v := line_value neg ht t1 hF
  generalize (((AsIf.Exp2m1.rate*m : ℕ) : ℝ))/2^100 +
    (if neg then -1 else 1)*(((((AsIf.Exp2m1.rate*m : ℕ) : ℝ))/2^100)^2/2^(g+1)) = B at b v
  have := abs_sub_abs_le_abs_sub (B - z*2^h/2^100) (F*2^g - z*2^h/2^100)
  rw [show B - z*2^h/2^100 - (F*2^g - z*2^h/2^100) = -(F*2^g - B) by ring, abs_neg] at this
  linarith

/-- A value `W` near `F` rounds as `F` when the midpoints near `F`, the odd multiples of
`2^h/2^(100+g)`, are farther from `F` than `W`. -/
theorem line_nearest {F W e2 S c3 : ℝ} {g h : ℕ} {K : ℤ} {w : BitVec 32} (N : Nearest W w)
    (lo : 2^K ≤ F) (hi : F ≤ 2^(K+1)) (grid : (2:ℝ)^K*half K = 2^h/2^(100+g))
    (hW : |W - F| ≤ e2) (close : e2 ≤ 2^K/2^27) (room : e2*2^g + c3 < S)
    (far : ∀ z : ℤ, z % 2 = 1 → S - c3 ≤ |F*2^g - z*2^h/2^100|) : Nearest F w := by
  refine grid_transfer N lo hi (hW.trans close) fun z hz => ?_
  have G : (0:ℝ) < 2^g := by positivity
  have f := far z hz
  have e : F*2^g - z*2^h/2^100 = (F - 2^K*(z*half K))*2^g := by
    rw [show (2:ℝ)^K*(z*half K) = z*(2^K*half K) by ring, grid, pow_add]
    field_simp
  rw [e, abs_mul, abs_of_pos G] at f
  have a : |W - F| *2^g ≤ e2*2^g := mul_le_mul_of_nonneg_right hW G.le
  have b : |W - F| *2^g < |F - 2^K*(z*half K)| *2^g := by linarith
  exact lt_of_mul_lt_mul_right b G.le

/-- The same below `2^-125`, where the midpoints are the odd multiples of `2^-150`. -/
theorem low_nearest {F W e2 S c3 : ℝ} {w : BitVec 32} (N : Nearest W w) (F0 : 0 < F) (F1 : F < 2^(-125:ℤ))
    (hW : |W - F| ≤ e2) (close : e2 ≤ F/2^28) (room : e2*2^149 + c3 < S)
    (far : ∀ z : ℤ, z % 2 = 1 → S - c3 ≤ |F*2^149 - z*2^99/2^100|) : Nearest F w := by
  obtain ⟨K, lo, hi⟩ : ∃ K : ℤ, (2:ℝ)^K ≤ F ∧ F < 2^(K+1) := by
    refine ⟨Int.log 2 F, ?_, ?_⟩
    · have := Int.zpow_log_le_self (b := 2) (by norm_num) F0
      exact_mod_cast this
    · have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) F
      exact_mod_cast this
  have K1 : K ≤ -126 := by
    by_contra n
    have : (2:ℝ)^(-125:ℤ) ≤ 2^K := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  refine line_nearest (h := 99) (g := 149) N lo hi.le ?_ hW ?_ room far
  · rw [half_low K1]; norm_num
  · have two : (2:ℝ)^(K+1) = 2*2^K := by rw [zpow_add_one₀ (by norm_num)]; ring
    calc e2 ≤ F/2^28 := close
      _ = (F/2)/2^27 := by ring
      _ ≤ 2^K/2^27 := by gcongr; linarith

/-! The three lines. -/

theorem line0_apart {g m : ℕ} {neg : Bool} (g1 : 60 ≤ g) (g2 : g < 149) (m1 : 2^23 ≤ m) (m2 : m < 12102204)
    (soft : Power.key g m neg ∉ AsIf.Exp2m1.left) {z : ℤ} (hz : z % 2 = 1) :
    (if g < 75 then 188894659314785808547840 else 50765439527266319147627)*2^(101+g) ≤
      (Power.bent (AsIf.Exp2m1.rate*m) g neg - z*((2^(98+101+g) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp2m1.line0) (g0 := 60) (g1 := 75) (top := 149)
    (D := 188894659314785808547840) (E := 51946031311566097350656) (E' := 50765439527266319147627)
    (exc := AsIf.Exp2m1.left) (by decide +kernel) AsIf.Exp2m1.line0_clear AsIf.Exp2m1.line0_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := g) (neg := neg) (by rw [show AsIf.Exp2m1.line0.lo = 8388608 from rfl]; omega)
    (by rw [show AsIf.Exp2m1.line0.hi = 12102204 from rfl]; omega) g1 g2 soft hz
  rwa [show AsIf.Exp2m1.line0.mul = AsIf.Exp2m1.rate from rfl, show AsIf.Exp2m1.line0.h = 98 from rfl] at k

theorem line1_apart {g m : ℕ} {neg : Bool} (g1 : 60 ≤ g) (g2 : g < 149) (m1 : 12102204 ≤ m) (m2 : m < 2^24)
    (soft : Power.key g m neg ∉ AsIf.Exp2m1.left) {z : ℤ} (hz : z % 2 = 1) :
    (if g < 75 then 377789318629571617095680 else 101623187413611177139779)*2^(101+g) ≤
      (Power.bent (AsIf.Exp2m1.rate*m) g neg - z*((2^(99+101+g) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp2m1.line1) (g0 := 60) (g1 := 75) (top := 149)
    (D := 377789318629571617095680) (E := 103892062623132194701312) (E' := 101623187413611177139779)
    (exc := AsIf.Exp2m1.left) (by decide +kernel) AsIf.Exp2m1.line1_clear AsIf.Exp2m1.line1_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := g) (neg := neg) (by rw [show AsIf.Exp2m1.line1.lo = 12102204 from rfl]; omega)
    (by rw [show AsIf.Exp2m1.line1.hi = 16777216 from rfl]; omega) g1 g2 soft hz
  rwa [show AsIf.Exp2m1.line1.mul = AsIf.Exp2m1.rate from rfl, show AsIf.Exp2m1.line1.h = 99 from rfl] at k

set_option exponentiation.threshold 400 in
theorem low_apart {m : ℕ} {neg : Bool} (m1 : 1 ≤ m) (m2 : m < 2^24)
    (soft : Power.key 149 m neg ∉ AsIf.Exp2m1.lowLeft) {z : ℤ} (hz : z % 2 = 1) :
    188894659314785808547839*2^(101+149) ≤
      (Power.bent (AsIf.Exp2m1.rate*m) 149 neg - z*((2^(99+101+149) : ℕ) : ℤ)).natAbs := by
  have k := Power.Line.far (r := AsIf.Exp2m1.low) (g0 := 149) (g1 := 149) (top := 150)
    (D := 188894659314785808547840) (E := 188894659314785808547840) (E' := 188894659314785808547839)
    (exc := AsIf.Exp2m1.lowLeft) (by decide +kernel) AsIf.Exp2m1.low_clear AsIf.Exp2m1.low_settled
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (m := m) (g := 149) (neg := neg) (by rw [show AsIf.Exp2m1.low.lo = 1 from rfl]; omega)
    (by rw [show AsIf.Exp2m1.low.hi = 16777216 from rfl]; omega) le_rfl (by norm_num) soft hz
  rwa [show AsIf.Exp2m1.low.mul = AsIf.Exp2m1.rate from rfl, show AsIf.Exp2m1.low.h = 99 from rfl,
    ite_eq_right (show ¬ (149 < 149) by norm_num)] at k

/-! One step for all lines. -/

/-- `ln 2` in units of `2^-100`, as a real number, and `m*ln 2` at the end of `line0`. -/
theorem rate_bounds : 6931/10000 ≤ (AsIf.Exp2m1.rate:ℝ)/2^100 ∧ (AsIf.Exp2m1.rate:ℝ)/2^100 ≤ 6932/10000 ∧
    (AsIf.Exp2m1.rate:ℝ)/2^100*12102203 ≤ 2^23 - 1/10 ∧ 2^23 + 1/10 ≤ (AsIf.Exp2m1.rate:ℝ)/2^100*12102204 := by
  unfold AsIf.Exp2m1.rate; rw [Nat.cast_ofNat]; norm_num

/-- **A step of the lines**: a value `W` close to `|2^x - 1|` for `|x| = m/2^g`, `g ≥ 60`, rounds
as `|2^x - 1|`, unless the input is in the lists `left` or `lowLeft`. The error `e2` is in units of
`2^-g`: the near branch has `3.05*m/2^48`, the tiny one `0.86*m/2^48`. -/
theorem line_step {g m : ℕ} {neg : Bool} {X W e2 : ℝ} {w : BitVec 32} (g1 : 60 ≤ g) (g2 : g ≤ 149) (m1 : 1 ≤ m)
    (m2 : m < 2^24) (big : g < 149 → 2^23 ≤ m) (hX : X = (if neg then -(m:ℝ) else m)*log 2/2^g)
    (soft : g < 149 → Power.key g m neg ∉ AsIf.Exp2m1.left)
    (soft' : g = 149 → Power.key g m neg ∉ AsIf.Exp2m1.lowLeft)
    (room : e2*2^g ≤ (if g < 75 then 305/100 else 86/100)*m/2^48)
    (hW : |W - mixAt (AsIf.Expm1.mixOf neg) X| ≤ e2) (N : Nearest W w) :
    Nearest (mixAt (AsIf.Expm1.mixOf neg) X) w := by
  have l := ln2_bounds
  have L0 : (0:ℝ) < log 2 := by linarith [l.1]
  have G : (0:ℝ) < 2^g := by positivity
  have M1 : (1:ℝ) ≤ m := by exact_mod_cast m1
  have M2 : (m:ℝ) < 2^24 := by exact_mod_cast m2
  have G60 : (2:ℝ)^60 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
  have M0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have mL : (0:ℝ) ≤ m*log 2 := mul_nonneg M0 L0.le
  have mlog := mul_le_mul_of_nonneg_left l.2.le M0
  have mlog' := mul_le_mul_of_nonneg_left l.1.le M0
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m*log 2/2^g := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg mL G.le
  have tg : t*2^g = m*log 2 := by rw [ht]; exact div_mul_cancel₀ _ G.ne'
  have tb : t ≤ 1/2^36 := by
    rw [ht, div_le_iff₀ G]
    calc (m:ℝ)*log 2 ≤ 2^24*1 := mul_le_mul M2.le (by linarith [l.2]) L0.le (by norm_num)
      _ = 1/2^36*2^60 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left G60 (by norm_num)
  have hF : mixAt (AsIf.Expm1.mixOf neg) X = if neg then 1 - exp (-t) else exp t - 1 := by
    cases neg
    · rw [mix_pos, hX, ht, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    · rw [mix_neg, hX, ht, ite_eq_left (rfl : true = true), ite_eq_left (rfl : true = true), neg_mul, neg_div]
  generalize mixAt (AsIf.Expm1.mixOf neg) X = F at hW hF ⊢
  -- `F*2^g` is `m*ln 2` up to `2^-12`.
  have q : t^2*2^g ≤ 1/2^12 := by
    have e : t^2*2^g = (m*log 2)*t := by rw [sq, mul_assoc, tg]; ring
    rw [e]
    calc (m:ℝ)*log 2*t ≤ 2^24*(1/2^36) :=
          mul_le_mul (mul_le_of_le_one_right M0 (by linarith [l.2]) |>.trans M2.le) tb t0 (by norm_num)
      _ = _ := by norm_num
  have t3 : t^3*2^g ≤ 1/2^12 := by
    have e : t^3*2^g = t^2*2^g*t := by ring
    rw [e]
    calc t^2*2^g*t ≤ 1/2^12*1 := mul_le_mul q (tb.trans (by norm_num)) t0 (by norm_num)
      _ = _ := by ring
  have q0 : 0 ≤ t^2*2^g := by positivity
  have Fb : |F*2^g - m*log 2| ≤ 1/2^12 := by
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
  have F0 : 0 < F := by
    have : 0 < F*2^g := by linarith
    have e : F = F*2^g/2^g := (mul_div_cancel_right₀ F G.ne').symm
    rw [e]; exact div_pos this G
  -- The cubic and `ln 2` terms.
  have c3b : 2/9*t^3*2^g + (m:ℝ)/2^102 + (m:ℝ)^2/2^(102+g) ≤ (m:ℝ)/2^70 := by
    have tt : t^2 ≤ 1/2^72 := by
      calc t^2 = t*t := sq t
        _ ≤ (1/2^36)*(1/2^36) := mul_le_mul tb tb t0 (by positivity)
        _ = 1/2^72 := by norm_num
    have a : t^3*2^g ≤ 1/2^72*(m*log 2) := by
      rw [show t^3*2^g = t^2*(t*2^g) by ring, tg]
      exact mul_le_mul_of_nonneg_right tt mL
    have mg : (m:ℝ)/2^g ≤ 1/2^36 := by
      rw [div_le_iff₀ G]
      calc (m:ℝ) ≤ 2^24 := M2.le
        _ = 1/2^36*2^60 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left G60 (by norm_num)
    have b : (m:ℝ)^2/2^(102+g) ≤ m/2^138 := by
      calc (m:ℝ)^2/2^(102+g) = (m:ℝ)*((m:ℝ)/2^g)/2^102 := by rw [pow_add]; ring
        _ ≤ (m:ℝ)*(1/2^36)/2^102 := by gcongr
        _ = _ := by ring
    have c : (m:ℝ)*log 2 ≤ m := mul_le_of_le_one_right M0 (by linarith [l.2])
    linarith
  rcases Nat.lt_or_ge g 149 with g149 | g149
  · -- `line0` and `line1`.
    have m23 := big g149
    have sft := soft g149
    have M23 : (2:ℝ)^23 ≤ m := by exact_mod_cast m23
    obtain ⟨rb1, rb2, rb3, rb4⟩ := rate_bounds
    obtain ⟨rr1, rr2⟩ := abs_le.mp rate_tight
    have e (L : ℕ) (hK : -126 ≤ (L:ℤ) - g) :
        (2:ℝ)^((L:ℤ) - g)*half ((L:ℤ) - g) = 2^(L+76)/2^(100+g) ∧ (2:ℝ)^((L:ℤ) - g)*2^g = 2^L ∧
          (2:ℝ)^((L:ℤ) - g + 1)*2^g = 2*2^L := by
      have z1 : (2:ℝ)^((L:ℤ) - g)*2^g = 2^L := by
        rw [← zpow_natCast (2:ℝ) g, ← zpow_add₀ (by norm_num), sub_add_cancel, zpow_natCast]
      refine ⟨?_, z1, ?_⟩
      · rw [half_normal hK, pow_add, pow_add, eq_div_iff (by positivity)]
        calc (2:ℝ)^((L:ℤ) - g)*(1/2^24)*(2^100*2^g) = 2^((L:ℤ) - g)*2^g*2^76 := by ring
          _ = _ := by rw [z1]
      · rw [zpow_add_one₀ (by norm_num), mul_right_comm, z1]; ring
    obtain ⟨S, K, hS, hroom, hK, hK1, hK2, hK3⟩ : ∃ (S : ℕ) (K : ℤ), (∀ z : ℤ, z % 2 = 1 → S*2^(101+g) ≤
        (Power.bent (AsIf.Exp2m1.rate*m) g neg -
          z*((2^((if m < 12102204 then 98 else 99)+101+g) : ℕ) : ℤ)).natAbs) ∧
        (if g < 75 then 305/100 else 86/100)*m/2^48 + m/2^70 < (S:ℝ)/2^100 ∧
        (2:ℝ)^K*half K = 2^(if m < 12102204 then 98 else 99)/2^(100+g) ∧
        (2:ℝ)^K*2^g ≤ F*2^g ∧ F*2^g ≤ 2^(K+1)*2^g ∧ (2:ℝ)^22 ≤ 2^K*2^g := by
      by_cases c : m < 12102204
      · obtain ⟨a, b, b'⟩ := e 22 (by omega)
        have M3 : (m:ℝ) ≤ 12102203 := by exact_mod_cast (by omega : m ≤ 12102203)
        have up : (m:ℝ)*log 2 ≤ 12102203*((AsIf.Exp2m1.rate:ℝ)/2^100 + 1/2^102) := by
          have : log 2 ≤ (AsIf.Exp2m1.rate:ℝ)/2^100 + 1/2^102 := by linarith
          calc (m:ℝ)*log 2 ≤ m*((AsIf.Exp2m1.rate:ℝ)/2^100 + 1/2^102) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_right M3 (by positivity)
        refine ⟨if g < 75 then 188894659314785808547840 else 50765439527266319147627, ((22:ℕ):ℤ) - g,
          fun z hz => ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ite_eq_left c]; exact line0_apart g1 g149 m23 c sft hz
        · split_ifs <;> rw [Nat.cast_ofNat] <;> linarith
        · rw [a, ite_eq_left c]
        · rw [b]; linarith
        · rw [b']; linarith
        · exact b.symm.le
      · obtain ⟨a, b, b'⟩ := e 23 (by omega)
        have M3 : (12102204:ℝ) ≤ m := by exact_mod_cast (by omega : 12102204 ≤ m)
        have dn : 12102204*((AsIf.Exp2m1.rate:ℝ)/2^100 - 1/2^102) ≤ (m:ℝ)*log 2 := by
          have : (AsIf.Exp2m1.rate:ℝ)/2^100 - 1/2^102 ≤ log 2 := by linarith
          calc _ ≤ (m:ℝ)*((AsIf.Exp2m1.rate:ℝ)/2^100 - 1/2^102) :=
                mul_le_mul_of_nonneg_right M3 (by linarith)
            _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
        refine ⟨if g < 75 then 377789318629571617095680 else 101623187413611177139779, ((23:ℕ):ℤ) - g,
          fun z hz => ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ite_eq_right c]; exact line1_apart g1 g149 (by omega) m2 sft hz
        · split_ifs <;> rw [Nat.cast_ofNat] <;> linarith
        · rw [a, ite_eq_right c]
        · rw [b]; linarith
        · rw [b']; linarith
        · rw [b]; norm_num
    have sep := fun (z : ℤ) (hz : z % 2 = 1) =>
      line_sep (h := if m < 12102204 then 98 else 99) hS ht (tb.trans (by norm_num)) hF (z := z) hz
    refine line_nearest (g := g) (h := if m < 12102204 then 98 else 99) (K := K) N
      (le_of_mul_le_mul_right hK1 G) (le_of_mul_le_mul_right hK2 G) hK hW ?_ ?_ sep
    · have a : e2*2^g ≤ 4*m/2^48 := by
        refine room.trans ?_
        split_ifs <;> linarith
      have : e2*2^g ≤ 2^K/2^27*2^g := by
        have e' : (2:ℝ)^K/2^27*2^g = 2^K*2^g/2^27 := by ring
        rw [e']; linarith
      exact le_of_mul_le_mul_right this G
    · linarith
  · -- `low`.
    have g149' : g = 149 := by omega
    subst g149'
    have sft := soft' rfl
    have hS := fun (z : ℤ) (hz : z % 2 = 1) => low_apart m1 m2 sft hz
    have sep := fun (z : ℤ) (hz : z % 2 = 1) =>
      line_sep (h := 99) (S := 188894659314785808547839) hS ht (tb.trans (by norm_num)) hF (z := z) hz
    rw [ite_eq_right (show ¬ (149 < 75) by norm_num)] at room
    refine low_nearest N F0 ?_ hW ?_ ?_ sep
    · have : F*2^149 < 2^24 := by linarith
      have e : (2:ℝ)^(-125:ℤ) = 2^24/2^149 := by norm_num
      rw [e, lt_div_iff₀ (by positivity)]; exact this
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [Nat.cast_ofNat]
      linarith

end AsIfReal.Exp2m1
