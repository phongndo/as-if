import AsIfReal.Acos
import AsIfReal.Acosh
import AsIfReal.Acospi
import AsIfReal.Asin
import AsIfReal.Asinh
import AsIfReal.Asinpi
import AsIfReal.AtOver
import AsIfReal.Atan
import AsIfReal.Atanh
import AsIfReal.Atanpi
import AsIfReal.Cauchy
import AsIfReal.CauchyCdf
import AsIfReal.Cloglog
import AsIfReal.Cosh
import AsIfReal.Coshm1
import AsIfReal.Cospi
import AsIfReal.Dawsn
import AsIfReal.Digamma
import AsIfReal.DigammaEnds
import AsIfReal.E1
import AsIfReal.E1e
import AsIfReal.Elu
import AsIfReal.ErfInv
import AsIfReal.ErfcInv
import AsIfReal.Erfcf
import AsIfReal.Erfcx
import AsIfReal.Erff
import AsIfReal.Exp
import AsIfReal.Exp10
import AsIfReal.Exp10m1
import AsIfReal.Exp2
import AsIfReal.Exp2m1
import AsIfReal.ExpNegSq
import AsIfReal.Expm1
import AsIfReal.Exprel
import AsIfReal.Gelu1
import AsIfReal.GeluTanh
import AsIfReal.Gumbel
import AsIfReal.Hypot1
import AsIfReal.I0
import AsIfReal.I0e
import AsIfReal.I1
import AsIfReal.I1e
import AsIfReal.Invcloglog
import AsIfReal.Invsoftplus
import AsIfReal.J0
import AsIfReal.J1
import AsIfReal.K0
import AsIfReal.K0e
import AsIfReal.K1
import AsIfReal.K1e
import AsIfReal.LambertW
import AsIfReal.LambertWDomain
import AsIfReal.Laplace
import AsIfReal.Lgamma
import AsIfReal.Log10
import AsIfReal.Log10p1
import AsIfReal.Log1mexp
import AsIfReal.Log1p
import AsIfReal.Log1pDiv
import AsIfReal.Log2
import AsIfReal.Log2p1
import AsIfReal.LogCauchy
import AsIfReal.LogNormPdf
import AsIfReal.Logcosh
import AsIfReal.Logerfc
import AsIfReal.Logf
import AsIfReal.Logit
import AsIfReal.Logndtr
import AsIfReal.Logsigmoid
import AsIfReal.Lorentz
import AsIfReal.Mish
import AsIfReal.NormPdf
import AsIfReal.Normcdf
import AsIfReal.NormcdfInv
import AsIfReal.Rcbrt
import AsIfReal.Rsqrt
import AsIfReal.Rsqrt1p
import AsIfReal.Sech
import AsIfReal.Selu
import AsIfReal.Sigmoid1
import AsIfReal.SigmoidDeriv
import AsIfReal.Silu
import AsIfReal.Sinf
import AsIfReal.Sinh
import AsIfReal.SinhOver
import AsIfReal.Sinpi
import AsIfReal.Softplus
import AsIfReal.Softsign
import AsIfReal.Sqrt1pm1
import AsIfReal.Tanf
import AsIfReal.TanhDeriv
import AsIfReal.TanhOver
import AsIfReal.Tanhf
import AsIfReal.Tanpi
import AsIfReal.Tgamma
import AsIfReal.TrigSinc
import AsIfReal.Trigamma
import AsIfReal.TrigammaSpecial
import AsIfReal.Y0
import AsIfReal.Y1
import AsIfReal.Machine.Words32
import AsIf.MathCore.Cbrt

/-!
What each of the 100 functions of one binary32 word has to return, once for all machines: a
theorem about the code of one machine can refer to these. `X_holds` proves `X` for the Lean
definition, for all words.

`Nearest v y` and `Rounds v y`: the word `y` is the real number `v` rounded to nearest, ties to
even. No word has `Rounds 0 y` (`Spec32.rounds_zero`), so where a function is 0 a clause of its own
gives the zero and its sign. The special functions (`erf`, `besselJ`, `digamma` ...) are defined in
AsIfReal, over Mathlib.
-/

namespace AsIfReal.Machine
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid

set_option maxRecDepth 10000
set_option exponentiation.threshold 500

namespace Spec32
open Classical

theorem isnan {y : W} (h : y = nan) : NaN y := by rw [h]; decide

theorem rounds_zero {y : W} : ¬ Rounds 0 y := by
  rintro (h | h)
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.1

/-! ## Forms that several functions share -/

/-- A zero gives itself, with its sign. -/
def Odd0 (g : ℝ → ℝ) (x y : W) : Prop := if real x = 0 then y = x else Rounds (g (real x)) y

/-- `v` at both zeros, a NaN below 0, and `P` above 0. -/
def Pos (v : W) (P : W → W → Prop) (x y : W) : Prop :=
  if real x = 0 then y = v else if real x < 0 then y = nan else P x y

/-- The domain is above -1: a zero gives itself, -1 gives `-inf`, and a number below -1 a NaN. -/
def Above1 (P : W → W → Prop) (x y : W) : Prop :=
  if real x = 0 then y = x else if real x = -1 then y = minf else if real x < -1 then y = nan
  else P x y

/-- The domain is between -1 and 1: a zero gives itself, 1 and -1 give the infinities, and a number
outside a NaN. -/
def Open1 (g : ℝ → ℝ) (x y : W) : Prop :=
  if real x = 0 then y = x else if real x = 1 then y = inf else if real x = -1 then y = minf
  else if 1 < |real x| then y = nan else Rounds (g (real x)) y

/-- The domain is between 0 and 1: 0 gives `-inf`, 1 gives `+inf`, and a number outside a NaN. -/
def Unit (P : W → W → Prop) (x y : W) : Prop :=
  if real x = 0 then y = minf else if real x = 1 then y = inf
  else if real x < 0 ∨ 1 < real x then y = nan else P x y

section
variable {f : W → W} {x : W} {v : ℝ} {Q : Prop}

theorem self (z : f 0#32 = 0#32 ∧ f 0x80000000#32 = 0x80000000#32) (h : real x = 0) : f x = x := by
  rcases zero_iff.mp h with rfl | rfl
  exacts [z.1, z.2]

theorem both {c : W} (z : f 0#32 = c ∧ f 0x80000000#32 = c) (h : real x = 0) : f x = c := by
  rcases zero_iff.mp h with rfl | rfl
  exacts [z.1, z.2]

theorem bysign {a b : W} (z : f 0#32 = a ∧ f 0x80000000#32 = b) (h : real x = 0) :
    f x = if x = 0#32 then a else b := by
  rcases zero_iff.mp h with rfl | rfl
  · rw [ite_eq_left rfl]; exact z.1
  · rw [ite_eq_right (by decide)]; exact z.2

theorem odd0 {g : ℝ → ℝ} (z : f 0#32 = 0#32 ∧ f 0x80000000#32 = 0x80000000#32)
    (h : (real x = 0 ∧ f x = x) ∨ Rounds (g (real x)) (f x)) : Odd0 g x (f x) := by
  unfold Odd0
  split_ifs with a
  · exact self z a
  · exact h.resolve_left fun h => a h.1

theorem zero0 {c : W} (z : f 0#32 = c ∧ f 0x80000000#32 = c)
    (h : (real x = 0 ∧ f x = c) ∨ Q) : if real x = 0 then f x = c else Q := by
  split_ifs with a
  · exact both z a
  · exact h.resolve_left fun h => a h.1

theorem pos {c : W} {P : W → W → Prop} (z : f 0#32 = c ∧ f 0x80000000#32 = c)
    (n : ∀ x, finite x → real x < 0 → f x = nan) (fx : finite x) (p : 0 < real x → P x (f x)) :
    Pos c P x (f x) := by
  unfold Pos
  split_ifs with a b
  · exact both z a
  · exact n x fx b
  · exact p (lt_of_le_of_ne (not_lt.mp b) (Ne.symm a))

theorem at_one {c : W} (o : f one = c) (h : real x ≠ 1 → Q) :
    if real x = 1 then f x = c else Q := by
  split_ifs with a
  · rw [one_word a]; exact o
  · exact h a

theorem at_half {c : W} (o : f 0x3f000000#32 = c) (h : real x ≠ 1/2 → Q) :
    if real x = 1/2 then f x = c else Q := by
  split_ifs with a
  · rw [half_word a]; exact o
  · exact h a

theorem at_half' {c : W} (o : f 0x3f000000#32 = c) (h : (real x = 1/2 ∧ f x = c) ∨ Q) :
    if real x = 1/2 then f x = c else Q :=
  at_half o fun n => h.resolve_left fun h => n h.1

theorem above1 {P : W → W → Prop}
    (z : f 0#32 = 0#32 ∧ f 0x80000000#32 = 0x80000000#32 ∧ f mone = minf)
    (n : ∀ x, finite x → real x < -1 → f x = nan) (fx : finite x)
    (p : -1 < real x → (real x = 0 ∧ f x = x) ∨ P x (f x)) : Above1 P x (f x) := by
  unfold Above1
  split_ifs with a b c
  · exact self ⟨z.1, z.2.1⟩ a
  · rw [mone_word b]; exact z.2.2
  · exact n x fx c
  · exact (p (lt_of_le_of_ne (not_lt.mp c) (Ne.symm b))).resolve_left fun h => a h.1

theorem open1 {g : ℝ → ℝ} (z : f 0#32 = 0#32 ∧ f 0x80000000#32 = 0x80000000#32)
    (o : f one = inf ∧ f mone = minf) (n : 1 < |real x| → f x = nan)
    (p : |real x| < 1 → (real x = 0 ∧ f x = x) ∨ Rounds (g (real x)) (f x)) : Open1 g x (f x) := by
  unfold Open1
  split_ifs with a b c d
  · exact self z a
  · rw [one_word b]; exact o.1
  · rw [mone_word c]; exact o.2
  · exact n d
  · refine (p (lt_of_le_of_ne (not_lt.mp d) fun e => ?_)).resolve_left fun h => a h.1
    rcases (abs_eq zero_le_one).mp e with e | e
    exacts [b e, c e]

theorem unit {P : W → W → Prop} (z : f 0#32 = minf ∧ f 0x80000000#32 = minf) (o : f one = inf)
    (n : ∀ x, finite x → real x < 0 → f x = nan) (m : ∀ x, finite x → 1 < real x → f x = nan)
    (fx : finite x) (p : 0 < real x → real x < 1 → P x (f x)) : Unit P x (f x) := by
  unfold Unit
  split_ifs with a b c
  · exact both z a
  · rw [one_word b]; exact o
  · exact c.elim (n x fx) (m x fx)
  · rw [not_or, not_lt, not_lt] at c
    exact p (lt_of_le_of_ne c.1 (Ne.symm a)) (lt_of_le_of_ne c.2 b)

theorem inside0 (z : f 0#32 = 0#32 ∧ f 0x80000000#32 = 0x80000000#32) (n : 1 < |real x| → f x = nan)
    (p : |real x| ≤ 1 → (real x = 0 ∧ f x = x) ∨ Q) :
    if real x = 0 then f x = x else if 1 < |real x| then f x = nan else Q := by
  split_ifs with a b
  · exact self z a
  · exact n b
  · exact (p (not_lt.mp b)).resolve_left fun h => a h.1

theorem inside1 {c : W} (o : f one = c) (n : 1 < |real x| → f x = nan)
    (p : |real x| ≤ 1 → (real x = 1 ∧ f x = c) ∨ Q) :
    if real x = 1 then f x = c else if 1 < |real x| then f x = nan else Q := by
  split_ifs with a b
  · rw [one_word a]; exact o
  · exact n b
  · exact (p (not_lt.mp b)).resolve_left fun h => a h.1

theorem from1 {c : W} (o : f one = c) (n : real x < 1 → f x = nan)
    (p : 1 ≤ real x → (real x = 1 ∧ f x = c) ∨ Q) :
    if real x = 1 then f x = c else if real x < 1 then f x = nan else Q := by
  split_ifs with a b
  · rw [one_word a]; exact o
  · exact n b
  · exact (p (not_lt.mp b)).resolve_left fun h => a h.1

theorem from_mone (z : f 0#32 = 0#32 ∧ f 0x80000000#32 = 0x80000000#32)
    (n : real x < -1 → f x = nan)
    (p : -1 ≤ real x → (real x = 0 ∧ f x = x) ∨ Q) :
    if real x = 0 then f x = x else if real x < -1 then f x = nan else Q := by
  split_ifs with a b
  · exact self z a
  · exact n b
  · exact (p (not_lt.mp b)).resolve_left fun h => a h.1

theorem pole {c : W} (o : f mone = c) (n : real x < -1 → f x = nan) (p : -1 < real x → Q) :
    if real x = -1 then f x = c else if real x < -1 then f x = nan else Q := by
  split_ifs with a b
  · rw [mone_word a]; exact o
  · exact n b
  · exact p (lt_of_le_of_ne (not_lt.mp b) (Ne.symm a))

theorem signed {a b : W} (z : f 0#32 = a ∧ f 0x80000000#32 = b) (n : real x < 0 → f x = nan)
    (p : 0 < real x → Q) :
    if real x = 0 then f x = if x = 0#32 then a else b
    else if real x < 0 then f x = nan else Q := by
  split_ifs with h k
  · exact (bysign z h).trans (by simp only [*, ite_true])
  · exact (bysign z h).trans (by simp only [*, ite_false])
  · exact n ‹_›
  · exact p (lt_of_le_of_ne (not_lt.mp ‹_›) (Ne.symm ‹_›))

theorem signed' {a b : W} (z : f 0#32 = a ∧ f 0x80000000#32 = b) (p : real x ≠ 0 → Q) :
    if real x = 0 then f x = if x = 0#32 then a else b else Q := by
  by_cases h : real x = 0
  · rw [ite_eq_left h]; exact bysign z h
  · rw [ite_eq_right h]; exact p h
end

/-! ## The cube root -/

theorem cut_lt_root {m n : ℕ} {c : ℝ} {i : ℕ} (hc : c^3 = (value F.n n : ℝ)/2^149)
    (hm : Cbrt.midpoint8 F.n i < 8*Cbrt.cubeRadicand F n ↔ i < m) : cut i < c ↔ i < m := by
  have mono : cut i < c ↔ cut i ^ 3 < c ^ 3 :=
    ((Odd.strictMono_pow (R := ℝ) ⟨1, by norm_num⟩).lt_iff_lt (a := cut i) (b := c)).symm
  rw [mono, hc, ← hm]
  have e : cut i ^ 3 = (Cbrt.midpoint8 F.n i : ℝ)/2^450 := by
    unfold cut mid Cbrt.midpoint8
    push_cast
    rw [div_pow, ← pow_mul]
  have r : (value F.n n : ℝ)/2^149 = ((8*Cbrt.cubeRadicand F n : ℕ) : ℝ)/2^450 := by
    unfold Cbrt.cubeRadicand
    rw [show F.q = 149 from rfl]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e, r, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]

theorem root_nearest {n : ℕ} {c : ℝ} (hc : c^3 = (value F.n n : ℝ)/2^149) (h : n < 0x7f800000) :
    Nearest c (BitVec.ofNat 32 (Cbrt.mag F n)) := by
  have l : Cbrt.mag F n < 0x7f800000 := Cbrt.mag_lt_inf F h
  have t : (BitVec.ofNat 32 (Cbrt.mag F n)).toNat = Cbrt.mag F n := by
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨by rw [t]; exact l.le, fun i hi => ?_⟩
  rw [t]
  have k := cut_lt_root hc (Cbrt.mag_lt_iff F (x := n) (i := i) hi).symm
  refine ⟨fun a => Or.inl (k.mpr a), fun a => ?_⟩
  rcases a with a | a
  · exact k.mp a
  · exfalso
    have q := a.1
    have e : (cut i)^3 = (value F.n n : ℝ)/2^149 := by rw [q, hc]
    refine Cbrt.no_tie F n i ?_
    have w : (Cbrt.midpoint8 F.n i : ℝ)/2^450 = ((8*Cbrt.cubeRadicand F n : ℕ) : ℝ)/2^450 := by
      have e1 : cut i ^ 3 = (Cbrt.midpoint8 F.n i : ℝ)/2^450 := by
        unfold cut mid Cbrt.midpoint8
        push_cast
        rw [div_pow, ← pow_mul]
      rw [← e1, e]
      unfold Cbrt.cubeRadicand
      rw [show F.q = 149 from rfl]
      push_cast
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [div_left_inj₀ (by positivity)] at w
    exact_mod_cast w

theorem cbrtf_isnan {x : W} (h : NaN x) : NaN (as_if_cbrtf_cr x) := by
  refine isnan (BitVec.eq_of_toNat_eq ?_)
  rw [cbrt_correct]
  unfold Cbrt.cbrt
  exact ite_eq_left h

theorem cbrtf_real {x : W} (fx : finite x) :
    if real x = 0 then as_if_cbrtf_cr x = x
    else ∃ c : ℝ, c^3 = real x ∧ Rounds c (as_if_cbrtf_cr x) := by
  split_ifs with a
  · exact self (by decide +kernel) a
  · have f : x.toNat % 2^31 < 0x7f800000 := fx
    have l := x.isLt
    have nz : x.toNat % 2^31 ≠ 0 := by
      intro e
      refine a (zero_iff.mpr ?_)
      rw [← BitVec.toNat_inj, ← BitVec.toNat_inj]
      show x.toNat = 0 ∨ x.toNat = 0x80000000
      omega
    have m := Cbrt.mag_lt_inf F (x := x.toNat % 2^31) f
    have mi : Cbrt.mag F (x.toNat % 2^31) < 0x7f800000 := m
    have w : (as_if_cbrtf_cr x).toNat = x.toNat/2^31*2^31 + Cbrt.mag F (x.toNat % 2^31) := by
      rw [cbrt_correct]
      unfold Cbrt.cbrt Format.pack
      simp only [show F.sign = 2^31 from rfl, show F.inf = 0x7f800000 from rfl]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases s : 2^31 ≤ x.toNat
      · simp only [s, decide_true, ite_true]; omega
      · simp only [s, decide_false]; simp; omega
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r^3 = |real x| ∧ 0 < r :=
      ⟨|real x|^(1/3:ℝ), by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num,
        Real.rpow_pos_of_pos (abs_pos.mpr a) _⟩
    have n := root_nearest (n := x.toNat % 2^31) (c := r) (by rw [hr.1, real_abs]) f
    have e : as_if_cbrtf_cr x &&& 0x7fffffff#32 =
        BitVec.ofNat 32 (Cbrt.mag F (x.toNat % 2^31)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x7fffffff#32 : W).toNat = 2^31 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, w, BitVec.toNat_ofNat]
      omega
    have s : (as_if_cbrtf_cr x).toNat/2^31 = x.toNat/2^31 := by rw [w]; omega
    rcases lt_or_gt_of_ne a with h | h
    · refine ⟨-r, by rw [Odd.neg_pow ⟨1, by norm_num⟩, hr.1, abs_of_neg h, neg_neg], ?_⟩
      exact Softsign.rounds_of_abs (Or.inr ⟨h, by linarith [hr.2]⟩) s
        (by rw [abs_neg, abs_of_pos hr.2, e]; exact n)
    · refine ⟨r, by rw [hr.1, abs_of_pos h], ?_⟩
      exact Softsign.rounds_of_abs (Or.inl ⟨h, hr.2⟩) s (by rw [abs_of_pos hr.2, e]; exact n)

/-! ## Functions with a form of their own -/

theorem erfcinvf_finite {x : W} (fx : finite x) :
    if real x = 0 then as_if_erfcinvf_cr x = inf else if real x = 2 then as_if_erfcinvf_cr x = minf
    else if real x < 0 ∨ 2 < real x then as_if_erfcinvf_cr x = nan
    else if real x = 1 then as_if_erfcinvf_cr x = 0#32
    else Rounds (erfcInv (real x)) (as_if_erfcinvf_cr x) := by
  split_ifs with a b c d
  · exact both (by decide +kernel) a
  · rw [two_word b]; decide +kernel
  · refine c.elim (fun h => ?_) fun h => ?_
    · have w := neg_word fx h
      exact erfcinvf_special.2.2.2 x (by omega) (by rintro rfl; revert w; decide)
    · have w := above_two fx h
      exact erfcinvf_special.2.2.2 x w.1 (by rintro rfl; revert w; decide)
  · rw [one_word d]; decide +kernel
  · rw [not_or, not_lt, not_lt] at c
    exact (erfcinvf_correct fx (lt_of_le_of_ne c.1 (Ne.symm a)) (lt_of_le_of_ne c.2 b)).resolve_left
      fun h => d h.1

/-- A number that is 0 minus a natural number, and not 0, is a negative integer. -/
theorem neg_int {v : ℝ} (h : ∃ n : ℕ, v = -n) (z : v ≠ 0) : ∃ n : ℕ, 0 < n ∧ v = -n := by
  obtain ⟨n, e⟩ := h
  refine ⟨n, Nat.pos_of_ne_zero fun q => z ?_, e⟩
  rw [e, q]; simp

theorem tgammaf_finite {x : W} (fx : finite x) :
    if real x = 0 then as_if_tgammaf_cr x = if x = 0#32 then inf else minf
    else if ∃ n : ℕ, real x = -n then as_if_tgammaf_cr x = nan
    else Rounds (Real.Gamma (real x)) (as_if_tgammaf_cr x) := by
  refine signed' (by decide +kernel) fun a => ?_
  split_ifs with b
  · obtain ⟨n, p, e⟩ := neg_int b a
    exact tgammaf_special.2.2.1 x fx n p e
  · exact tgammaf_correct fx fun n e => b ⟨n, e⟩

theorem lgammaf_finite {x : W} (fx : finite x) :
    if ∃ n : ℕ, real x = -n then as_if_lgammaf_cr x = inf
    else if real x = 1 ∨ real x = 2 then as_if_lgammaf_cr x = 0#32
    else Rounds (Real.log |Real.Gamma (real x)|) (as_if_lgammaf_cr x) := by
  split_ifs with a b
  · obtain ⟨n, e⟩ := a
    exact lgammaf_special.2.2.2.2.1 x fx n e
  · rcases b with b | b
    · rw [one_word b]; decide +kernel
    · rw [two_word b]; decide +kernel
  · exact (lgammaf_correct fx fun n e => a ⟨n, e⟩).resolve_left fun h => b h.1

theorem digammaf_finite {x : W} (fx : finite x) :
    if real x = 0 then as_if_digammaf_cr x = if x = 0#32 then minf else inf
    else if ∃ n : ℕ, real x = -n then as_if_digammaf_cr x = nan
    else Rounds (digamma (real x)) (as_if_digammaf_cr x) := by
  refine signed' ⟨digammaf_special.2.1 rfl, digammaf_special.2.2.1 rfl⟩ fun a => ?_
  split_ifs with b
  · obtain ⟨n, p, e⟩ := neg_int b a
    exact digammaf_special.2.2.2.2.2 fx n p e
  · exact digammaf_correct fx fun n e => b ⟨n, e⟩

theorem trigammaf_finite {x : W} (fx : finite x) :
    if ∃ n : ℕ, real x = -n then as_if_trigammaf_cr x = inf
    else Nearest (trigamma (real x)) (as_if_trigammaf_cr x) := by
  split_ifs with a
  · exact trigammaf_special.2.2.1 x fx a
  · exact trigammaf_correct fx fun n e => a ⟨n, e⟩

theorem lambert_w0f_finite {x : W} (fx : finite x) :
    if real x = 0 then as_if_lambert_w0f_cr x = x
    else if real x < -Real.exp (-1) then as_if_lambert_w0f_cr x = nan
    else Rounds (lambertW (real x)) (as_if_lambert_w0f_cr x) := by
  split_ifs with a b
  · exact self (by decide +kernel) a
  · exact lambert_w0f_below fx b
  · exact (lambert_w0f_correct fx (not_lt.mp b)).resolve_left fun h => a h.1

theorem sincf_finite {x : W} (fx : finite x) :
    if real x ≠ 0 ∧ Real.sin (Real.pi*real x) = 0 then as_if_sincf_cr x = 0#32
    else Rounds (if real x = 0 then 1 else Real.sin (Real.pi*real x)/(Real.pi*real x))
      (as_if_sincf_cr x) := by
  have h := sincf_correct fx
  by_cases a : real x ≠ 0 ∧ Real.sin (Real.pi*real x) = 0
  · rw [ite_eq_left a]
    rcases h with h | h
    · exact h.2.2
    · rw [ite_eq_right a.1, a.2, zero_div] at h
      exact absurd h rounds_zero
  · rw [ite_eq_right a]
    exact h.resolve_left fun h => a ⟨h.1, h.2.1⟩

theorem lorentz_gammaf_finite {x : W} (fx : finite x) :
    if |real x| = 1 then as_if_lorentz_gammaf_cr x = inf
    else if 1 < |real x| then as_if_lorentz_gammaf_cr x = nan
    else Nearest (1/√(1-(real x)^2)) (as_if_lorentz_gammaf_cr x) := by
  split_ifs with a b
  · exact lorentz_gammaf_special.1 x a
  · exact lorentz_gammaf_special.2.1 x fx b
  · exact lorentz_gammaf_correct (lt_of_le_of_ne (not_lt.mp b) a)

theorem normcdfinvf_neg {x : W} (h : 0x80000000 < x.toNat) : as_if_normcdfinvf_cr x = nan :=
  normcdfinvf_special.2.2.2 x (lt_trans (by decide) h) (by rintro rfl; revert h; decide)

theorem normcdfinvf_big {x : W} (fx : finite x) (h : 1 < real x) :
    as_if_normcdfinvf_cr x = nan := by
  have w := above_one fx h
  exact normcdfinvf_special.2.2.2 x w.1 (by rintro rfl; revert w; decide)

/-! ## The functions -/

/-- `expf`: e^x. -/
noncomputable def expf : Spec32 where
  A := inf
  B := 0#32
  R := fun x y => Nearest (Real.exp (real x)) y
theorem expf_holds : expf.Holds as_if_expf_cr := by
  refine holds (expf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold expf
  dsimp only
  exact expf_correct fx

/-- `exp2f`: 2^x. -/
noncomputable def exp2f : Spec32 where
  A := inf
  B := 0#32
  R := fun x y => Nearest ((2:ℝ)^(real x)) y
theorem exp2f_holds : exp2f.Holds as_if_exp2f_cr := by
  refine holds (exp2f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold exp2f
  dsimp only
  exact exp2f_correct fx

/-- `exp10f`: 10^x. -/
noncomputable def exp10f : Spec32 where
  A := inf
  B := 0#32
  R := fun x y => Nearest ((10:ℝ)^(real x)) y
theorem exp10f_holds : exp10f.Holds as_if_exp10f_cr := by
  refine holds (exp10f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold exp10f
  dsimp only
  exact exp10f_correct fx

/-- `expm1f`: e^x - 1. -/
noncomputable def expm1f : Spec32 where
  A := inf
  B := mone
  R := Odd0 fun v => Real.exp v - 1
theorem expm1f_holds : expm1f.Holds as_if_expm1f_cr := by
  refine holds (expm1f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold expm1f
  dsimp only
  exact odd0 (f := as_if_expm1f_cr) (by decide +kernel) (by exact expm1f_correct fx)

/-- `exp2m1f`: 2^x - 1. -/
noncomputable def exp2m1f : Spec32 where
  A := inf
  B := mone
  R := Odd0 fun v => (2:ℝ)^v - 1
theorem exp2m1f_holds : exp2m1f.Holds as_if_exp2m1f_cr := by
  refine holds (exp2m1f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold exp2m1f
  dsimp only
  exact odd0 (f := as_if_exp2m1f_cr) (by decide +kernel) (by exact exp2m1f_correct fx)

/-- `exp10m1f`: 10^x - 1. -/
noncomputable def exp10m1f : Spec32 where
  A := inf
  B := mone
  R := Odd0 fun v => (10:ℝ)^v - 1
theorem exp10m1f_holds : exp10m1f.Holds as_if_exp10m1f_cr := by
  refine holds (exp10m1f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold exp10m1f
  dsimp only
  exact odd0 (f := as_if_exp10m1f_cr) (by decide +kernel) (by exact exp10m1f_correct fx)

/-- `logf`: ln x. -/
noncomputable def logf : Spec32 where
  A := inf
  B := nan
  R := Pos minf fun x y => if real x = 1 then y = 0#32 else Rounds (Real.log (real x)) y
theorem logf_holds : logf.Holds as_if_logf_cr := by
  refine holds (logf_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold logf
  dsimp only
  exact pos (f := as_if_logf_cr) (by decide +kernel)
    (fun x fx h => logf_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact at_one (f := as_if_logf_cr) (by decide +kernel) fun o => logf_correct fx p o

/-- `log2f`: log₂ x. -/
noncomputable def log2f : Spec32 where
  A := inf
  B := nan
  R := Pos minf fun x y => if real x = 1 then y = 0#32 else Rounds (Real.logb 2 (real x)) y
theorem log2f_holds : log2f.Holds as_if_log2f_cr := by
  refine holds (log2f_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log2f
  dsimp only
  exact pos (f := as_if_log2f_cr) (by decide +kernel)
    (fun x fx h => log2f_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact at_one (f := as_if_log2f_cr) (by decide +kernel) fun o => log2f_correct fx p o

/-- `log10f`: log₁₀ x. -/
noncomputable def log10f : Spec32 where
  A := inf
  B := nan
  R := Pos minf fun x y => if real x = 1 then y = 0#32 else Rounds (Real.logb 10 (real x)) y
theorem log10f_holds : log10f.Holds as_if_log10f_cr := by
  refine holds (log10f_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log10f
  dsimp only
  exact pos (f := as_if_log10f_cr) (by decide +kernel)
    (fun x fx h => log10f_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact at_one (f := as_if_log10f_cr) (by decide +kernel) fun o => log10f_correct fx p o

/-- `log1pf`: ln (1+x). -/
noncomputable def log1pf : Spec32 where
  A := inf
  B := nan
  R := Above1 fun x y => Rounds (Real.log (1 + real x)) y
theorem log1pf_holds : log1pf.Holds as_if_log1pf_cr := by
  refine holds (fun x h => by rw [log1pf_special.2.2.2.2.2 x h]; exact Hypot1.nan_add h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log1pf
  dsimp only
  exact above1 (f := as_if_log1pf_cr) (by decide +kernel)
    (fun x fx h => log1pf_special.2.1 x (below_mone fx h).1 (below_mone fx h).2) fx fun d =>
    by exact log1pf_correct fx d

/-- `log2p1f`: log₂ (1+x). -/
noncomputable def log2p1f : Spec32 where
  A := inf
  B := nan
  R := Above1 fun x y => Rounds (Real.log (1 + real x)/Real.log 2) y
theorem log2p1f_holds : log2p1f.Holds as_if_log2p1f_cr := by
  refine holds (log2p1f_special.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log2p1f
  dsimp only
  exact above1 (f := as_if_log2p1f_cr) (by decide +kernel)
    (fun x fx h => log2p1f_special.2.2.1 x (below_mone fx h).1 (below_mone fx h).2) fx fun d =>
    by exact log2p1f_correct fx d

/-- `log10p1f`: log₁₀ (1+x). -/
noncomputable def log10p1f : Spec32 where
  A := inf
  B := nan
  R := Above1 fun x y => Rounds (Real.log (1 + real x)/Real.log 10) y
theorem log10p1f_holds : log10p1f.Holds as_if_log10p1f_cr := by
  refine holds (fun x h => by rw [log10p1f_special.2.2.2.2.2 x h]; exact Hypot1.nan_add h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log10p1f
  dsimp only
  exact above1 (f := as_if_log10p1f_cr) (by decide +kernel)
    (fun x fx h => log10p1f_special.2.1 x (below_mone fx h).1 (below_mone fx h).2) fx fun d =>
    by exact log10p1f_correct fx d

/-- `sinf`: sin x. -/
noncomputable def sinf : Spec32 where
  A := nan
  B := nan
  R := Odd0 fun v => Real.sin v
theorem sinf_holds : sinf.Holds as_if_sinf_cr := by
  refine holds (fun _ h => isnan (sinf_special (le_of_lt h)))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sinf
  dsimp only
  exact odd0 (f := as_if_sinf_cr) (by decide +kernel) (by exact sinf_correct fx)

/-- `cosf`: cos x. -/
noncomputable def cosf : Spec32 where
  A := nan
  B := nan
  R := fun x y => Rounds (Real.cos (real x)) y
theorem cosf_holds : cosf.Holds as_if_cosf_cr := by
  refine holds (fun _ h => isnan (cosf_special (le_of_lt h)))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold cosf
  dsimp only
  exact cosf_correct fx

/-- `tanf`: tan x. -/
noncomputable def tanf : Spec32 where
  A := nan
  B := nan
  R := Odd0 fun v => Real.tan v
theorem tanf_holds : tanf.Holds as_if_tanf_cr := by
  refine holds (fun _ h => isnan (tanf_special (le_of_lt h)))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold tanf
  dsimp only
  exact odd0 (f := as_if_tanf_cr) (by decide +kernel) (by exact tanf_correct fx)

/-- `sinpif`: sin πx, and at an integer a zero with the sign of `x`. -/
noncomputable def sinpif : Spec32 where
  A := nan
  B := nan
  R := SinpiCorrect
theorem sinpif_holds : sinpif.Holds as_if_sinpif_cr := by
  refine holds (fun _ h => isnan (sinpif_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sinpif
  dsimp only
  exact sinpif_correct fx

/-- `cospif`: cos πx, and `+0` where it is 0. -/
noncomputable def cospif : Spec32 where
  A := nan
  B := nan
  R := CospiCorrect
theorem cospif_holds : cospif.Holds as_if_cospif_cr := by
  refine holds (fun _ h => isnan (cospif_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold cospif
  dsimp only
  exact cospif_correct fx

/-- `tanpif`: tan πx, with the zeros and poles of IEEE 754-2019. -/
noncomputable def tanpif : Spec32 where
  A := nan
  B := nan
  R := TanpiCorrect
theorem tanpif_holds : tanpif.Holds as_if_tanpif_cr := by
  refine holds (fun _ h => isnan (tanpif_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold tanpif
  dsimp only
  exact tanpif_correct fx

/-- `asinf`: arcsin x. -/
noncomputable def asinf : Spec32 where
  A := nan
  B := nan
  R := fun x y =>
    if real x = 0 then y = x else if 1 < |real x| then y = nan
    else Rounds (Real.arcsin (real x)) y
theorem asinf_holds : asinf.Holds as_if_asinf_cr := by
  refine holds (fun x h => (asinf_special x).2 h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold asinf
  dsimp only
  exact inside0 (f := as_if_asinf_cr) (by decide +kernel)
    (fun h => (asinf_special x).1 (abs_above fx h).1 (abs_above fx h).2) (asinf_correct fx)

/-- `acosf`: arccos x. -/
noncomputable def acosf : Spec32 where
  A := nan
  B := nan
  R := fun x y =>
    if real x = 1 then y = 0#32 else if 1 < |real x| then y = nan
    else Nearest (Real.arccos (real x)) y
theorem acosf_holds : acosf.Holds as_if_acosf_cr := by
  refine holds (fun x h => (acosf_special x).2 h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold acosf
  dsimp only
  exact inside1 (f := as_if_acosf_cr) (by decide +kernel)
    (fun h => (acosf_special x).1 (abs_above fx h).1 (abs_above fx h).2) (by exact acosf_correct fx)

/-- `atanf`: arctan x. -/
noncomputable def atanf : Spec32 where
  A := 0x3fc90fdb#32
  B := 0xbfc90fdb#32
  R := Odd0 fun v => Real.arctan v
theorem atanf_holds : atanf.Holds as_if_atanf_cr := by
  refine holds (fun _ h => isnan (atanf_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold atanf
  dsimp only
  exact odd0 (f := as_if_atanf_cr) (by decide +kernel) (by exact atanf_correct fx)

/-- `asinpif`: (arcsin x)/π. -/
noncomputable def asinpif : Spec32 where
  A := nan
  B := nan
  R := fun x y =>
    if real x = 0 then y = x else if 1 < |real x| then y = nan
    else Rounds (Real.arcsin (real x)/Real.pi) y
theorem asinpif_holds : asinpif.Holds as_if_asinpif_cr := by
  refine holds (fun x h => (asinpif_special x).2 h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold asinpif
  dsimp only
  exact inside0 (f := as_if_asinpif_cr) (by decide +kernel)
    (fun h => (asinpif_special x).1 (abs_above fx h).1 (abs_above fx h).2) (asinpif_correct fx)

/-- `acospif`: (arccos x)/π. -/
noncomputable def acospif : Spec32 where
  A := nan
  B := nan
  R := fun x y =>
    if real x = 1 then y = 0#32 else if 1 < |real x| then y = nan
    else Nearest (Real.arccos (real x)/Real.pi) y
theorem acospif_holds : acospif.Holds as_if_acospif_cr := by
  refine holds (fun x h => (acospif_special x).2 h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold acospif
  dsimp only
  exact inside1 (f := as_if_acospif_cr) (by decide +kernel)
    (fun h => (acospif_special x).1 (abs_above fx h).1 (abs_above fx h).2)
    (by exact acospif_correct fx)

/-- `atanpif`: (arctan x)/π. -/
noncomputable def atanpif : Spec32 where
  A := 0x3f000000#32
  B := 0xbf000000#32
  R := Odd0 fun v => Real.arctan v/Real.pi
theorem atanpif_holds : atanpif.Holds as_if_atanpif_cr := by
  refine holds (fun _ h => isnan (atanpif_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold atanpif
  dsimp only
  exact odd0 (f := as_if_atanpif_cr) (by decide +kernel) (by exact atanpif_correct fx)

/-- `sinhf`: sinh x. -/
noncomputable def sinhf : Spec32 where
  A := inf
  B := minf
  R := Odd0 fun v => Real.sinh v
theorem sinhf_holds : sinhf.Holds as_if_sinhf_cr := by
  refine holds (sinhf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sinhf
  dsimp only
  exact odd0 (f := as_if_sinhf_cr) (by decide +kernel) (by exact sinhf_correct fx)

/-- `coshf`: cosh x. -/
noncomputable def coshf : Spec32 where
  A := inf
  B := inf
  R := fun x y => Nearest (Real.cosh (real x)) y
theorem coshf_holds : coshf.Holds as_if_coshf_cr := by
  refine holds (coshf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold coshf
  dsimp only
  exact coshf_correct fx

/-- `tanhf`: tanh x. -/
noncomputable def tanhf : Spec32 where
  A := one
  B := mone
  R := Odd0 fun v => Real.tanh v
theorem tanhf_holds : tanhf.Holds as_if_tanhf_cr := by
  refine holds (tanhf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold tanhf
  dsimp only
  exact odd0 (f := as_if_tanhf_cr) (by decide +kernel) (by exact tanhf_correct fx)

/-- `asinhf`: arsinh x. -/
noncomputable def asinhf : Spec32 where
  A := inf
  B := minf
  R := Odd0 fun v => Real.arsinh v
theorem asinhf_holds : asinhf.Holds as_if_asinhf_cr := by
  refine holds (asinhf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold asinhf
  dsimp only
  exact odd0 (f := as_if_asinhf_cr) (by decide +kernel) (by exact asinhf_correct fx)

/-- `acoshf`: arcosh x. -/
noncomputable def acoshf : Spec32 where
  A := inf
  B := nan
  R := fun x y =>
    if real x = 1 then y = 0#32 else if real x < 1 then y = nan else Nearest
      (Real.arcosh (real x)) y
theorem acoshf_holds : acoshf.Holds as_if_acoshf_cr := by
  refine holds (acoshf_special.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold acoshf
  dsimp only
  exact from1 (f := as_if_acoshf_cr) (by decide +kernel) (acoshf_special.1 x fx) (acoshf_correct fx)

/-- `atanhf`: artanh x. -/
noncomputable def atanhf : Spec32 where
  A := nan
  B := nan
  R := Open1 fun v => Real.artanh v
theorem atanhf_holds : atanhf.Holds as_if_atanhf_cr := by
  refine holds (atanhf_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold atanhf
  dsimp only
  exact open1 (f := as_if_atanhf_cr) (by decide +kernel) (by decide +kernel)
    (fun h => atanhf_special.2.2.1 x fx h) (atanhf_correct fx)

/-- `erfinvf`: the inverse of erf. -/
noncomputable def erfinvf : Spec32 where
  A := nan
  B := nan
  R := Open1 fun v => erfInv v
theorem erfinvf_holds : erfinvf.Holds as_if_erfinvf_cr := by
  refine holds (fun x h => isnan (erfinvf_special.2.2.2.2 x (by omega)))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold erfinvf
  dsimp only
  exact open1 (f := as_if_erfinvf_cr) (by decide +kernel) (by decide +kernel)
    (fun h => erfinvf_special.2.2.2.2 x (abs_above fx h).1) (erfinvf_correct fx)

/-- `cbrtf`: the cube root of x. -/
noncomputable def cbrtf : Spec32 where
  A := inf
  B := minf
  R := fun x y => if real x = 0 then y = x else ∃ c : ℝ, c^3 = real x ∧ Rounds c y
theorem cbrtf_holds : cbrtf.Holds as_if_cbrtf_cr := by
  refine holds (fun _ h => cbrtf_isnan h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold cbrtf
  dsimp only
  exact cbrtf_real fx

/-- `rsqrtf`: 1/√x, with the sign of a zero. -/
noncomputable def rsqrtf : Spec32 where
  A := 0#32
  B := nan
  R := fun x y =>
    if real x = 0 then y = if x = 0#32 then inf else minf else if real x < 0 then y = nan
    else Nearest (1/√(real x)) y
theorem rsqrtf_holds : rsqrtf.Holds as_if_rsqrtf_cr := by
  refine holds (rsqrtf_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold rsqrtf
  dsimp only
  exact signed (f := as_if_rsqrtf_cr) (by decide +kernel)
    (fun h => rsqrtf_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2)
    (rsqrtf_correct fx)

/-- `rcbrtf`: 1/∛x, with the sign of a zero. -/
noncomputable def rcbrtf : Spec32 where
  A := 0#32
  B := 0x80000000#32
  R := fun x y =>
    if real x = 0 then y = if x = 0#32 then inf else minf else Rounds (rcbrt (real x)) y
theorem rcbrtf_holds : rcbrtf.Holds as_if_rcbrtf_cr := by
  refine holds (fun x h => isnan (rcbrtf_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold rcbrtf
  dsimp only
  exact signed' (f := as_if_rcbrtf_cr) (by decide +kernel) (rcbrtf_correct fx)

/-- `sigmoidf`: 1/(1+e^-x). -/
noncomputable def sigmoidf : Spec32 where
  A := one
  B := 0#32
  R := fun x y => Nearest (1/(1 + Real.exp (-real x))) y
theorem sigmoidf_holds : sigmoidf.Holds as_if_sigmoidf_cr := by
  refine holds (sigmoidf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sigmoidf
  dsimp only
  exact sigmoidf_correct fx

/-- `siluf`: x/(1+e^-x). -/
noncomputable def siluf : Spec32 where
  A := inf
  B := 0x80000000#32
  R := Odd0 fun v => v/(1 + Real.exp (-v))
theorem siluf_holds : siluf.Holds as_if_siluf_cr := by
  refine holds (siluf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold siluf
  dsimp only
  exact odd0 (f := as_if_siluf_cr) (by decide +kernel) (by exact siluf_correct fx)

/-- `geluf`: x Φ(x). -/
noncomputable def geluf : Spec32 where
  A := inf
  B := 0x80000000#32
  R := Odd0 fun v => gelu v
theorem geluf_holds : geluf.Holds as_if_geluf_cr := by
  refine holds (fun _ h => isnan (geluf_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold geluf
  dsimp only
  exact odd0 (f := as_if_geluf_cr) (by decide +kernel) (by exact geluf_correct fx)

/-- `gelu_tanhf`: the tanh form of gelu. -/
noncomputable def gelu_tanhf : Spec32 where
  A := inf
  B := 0x80000000#32
  R := Odd0 fun v => v/2*(1 + Real.tanh (√(2/Real.pi)*(v + 0.044715*v^3)))
theorem gelu_tanhf_holds : gelu_tanhf.Holds as_if_gelu_tanhf_cr := by
  refine holds (gelu_tanhf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold gelu_tanhf
  dsimp only
  exact odd0 (f := as_if_gelu_tanhf_cr) (by decide +kernel) (by exact gelu_tanhf_correct fx)

/-- `softplusf`: ln (1+e^x). -/
noncomputable def softplusf : Spec32 where
  A := inf
  B := 0#32
  R := fun x y => Nearest (Real.log (1 + Real.exp (real x))) y
theorem softplusf_holds : softplusf.Holds as_if_softplusf_cr := by
  refine holds (softplusf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold softplusf
  dsimp only
  exact softplusf_correct fx

/-- `logsigmoidf`: ln (1/(1+e^-x)). -/
noncomputable def logsigmoidf : Spec32 where
  A := 0x80000000#32
  B := minf
  R := fun x y => Rounds (Real.log (1/(1 + Real.exp (-real x)))) y
theorem logsigmoidf_holds : logsigmoidf.Holds as_if_logsigmoidf_cr := by
  refine holds (logsigmoidf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold logsigmoidf
  dsimp only
  exact logsigmoidf_correct fx

/-- `mishf`: x tanh (ln (1+e^x)). -/
noncomputable def mishf : Spec32 where
  A := inf
  B := 0x80000000#32
  R := Odd0 fun v => v*Real.tanh (Real.log (1 + Real.exp v))
theorem mishf_holds : mishf.Holds as_if_mishf_cr := by
  refine holds (mishf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold mishf
  dsimp only
  exact odd0 (f := as_if_mishf_cr) (by decide +kernel) (by exact mishf_correct fx)

/-- `softsignf`: x/(1+|x|). -/
noncomputable def softsignf : Spec32 where
  A := one
  B := mone
  R := Odd0 fun v => v/(1+|v|)
theorem softsignf_holds : softsignf.Holds as_if_softsignf_cr := by
  refine holds (softsignf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold softsignf
  dsimp only
  exact odd0 (f := as_if_softsignf_cr) (by decide +kernel) (by exact softsignf_correct fx)

/-- `eluf`: x for x > 0, else e^x - 1. -/
noncomputable def eluf : Spec32 where
  A := inf
  B := mone
  R := Odd0 fun v => if 0 < v then v else Real.exp v - 1
theorem eluf_holds : eluf.Holds as_if_eluf_cr := by
  refine holds (eluf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold eluf
  dsimp only
  exact odd0 (f := as_if_eluf_cr) (by decide +kernel) (by exact eluf_correct fx)

/-- `seluf`: λx for x > 0, else λα(e^x - 1). -/
noncomputable def seluf : Spec32 where
  A := inf
  B := 0xbfe10966#32
  R := Odd0 fun v => if 0 < v then Selu.lam*v else Selu.lam*Selu.alpha*(Real.exp v - 1)
theorem seluf_holds : seluf.Holds as_if_seluf_cr := by
  refine holds (seluf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold seluf
  dsimp only
  exact odd0 (f := as_if_seluf_cr) (by decide +kernel) (by exact seluf_correct fx)

/-- `erff`: erf x. -/
noncomputable def erff : Spec32 where
  A := one
  B := mone
  R := Odd0 fun v => erf v
theorem erff_holds : erff.Holds as_if_erff_cr := by
  refine holds (fun _ h => isnan (erff_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold erff
  dsimp only
  exact odd0 (f := as_if_erff_cr) (by decide +kernel) (by exact erff_correct fx)

/-- `erfcf`: erfc x. -/
noncomputable def erfcf : Spec32 where
  A := 0#32
  B := 0x40000000#32
  R := fun x y => Nearest (erfc (real x)) y
theorem erfcf_holds : erfcf.Holds as_if_erfcf_cr := by
  refine holds (fun _ h => isnan (erfcf_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold erfcf
  dsimp only
  exact erfcf_correct fx

/-- `erfcxf`: e^(x²) erfc x. -/
noncomputable def erfcxf : Spec32 where
  A := 0#32
  B := inf
  R := fun x y => Nearest (erfcx (real x)) y
theorem erfcxf_holds : erfcxf.Holds as_if_erfcxf_cr := by
  refine holds (fun _ h => isnan (erfcxf_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold erfcxf
  dsimp only
  exact erfcxf_correct fx

/-- `normcdff`: Φ(x). -/
noncomputable def normcdff : Spec32 where
  A := one
  B := 0#32
  R := fun x y => Nearest (normcdf (real x)) y
theorem normcdff_holds : normcdff.Holds as_if_normcdff_cr := by
  refine holds (fun _ h => isnan (normcdff_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold normcdff
  dsimp only
  exact normcdff_correct fx

/-- `logndtrf`: ln Φ(x). -/
noncomputable def logndtrf : Spec32 where
  A := 0x80000000#32
  B := minf
  R := fun x y => Rounds (Real.log (normcdf (real x))) y
theorem logndtrf_holds : logndtrf.Holds as_if_logndtrf_cr := by
  refine holds (fun _ h => isnan (logndtrf_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold logndtrf
  dsimp only
  exact logndtrf_correct fx

/-- `logerfcf`: ln (erfc x). -/
noncomputable def logerfcf : Spec32 where
  A := minf
  B := 0x3f317218#32
  R := fun x y => if real x = 0 then y = 0#32 else Rounds (Real.log (erfc (real x))) y
theorem logerfcf_holds : logerfcf.Holds as_if_logerfcf_cr := by
  refine holds (fun _ h => isnan (logerfcf_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold logerfcf
  dsimp only
  exact zero0 (f := as_if_logerfcf_cr) (by decide +kernel) (logerfcf_correct fx)

/-- `logitf`: ln (x/(1-x)). -/
noncomputable def logitf : Spec32 where
  A := nan
  B := nan
  R := Unit fun x y => if real x = 1/2 then y = 0#32 else Rounds (Real.log (real x/(1 - real x))) y
theorem logitf_holds : logitf.Holds as_if_logitf_cr := by
  refine holds (logitf_special.2.2.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold logitf
  dsimp only
  exact unit (f := as_if_logitf_cr) (by decide +kernel) (by decide +kernel)
    (fun x fx h => logitf_special.2.2.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2)
    (fun x fx h => logitf_special.2.2.2.2.1 x (above_one fx h).1 (above_one fx h).2) fx
    fun a b =>
    by exact at_half (f := as_if_logitf_cr) (by decide +kernel) fun h => logitf_correct fx a b h

/-- `normcdfinvf`: the inverse of Φ. -/
noncomputable def normcdfinvf : Spec32 where
  A := nan
  B := nan
  R := Unit fun x y => if real x = 1/2 then y = 0#32 else Rounds (normcdfInv (real x)) y
theorem normcdfinvf_holds : normcdfinvf.Holds as_if_normcdfinvf_cr := by
  refine holds (fun x h => isnan
    (normcdfinvf_special.2.2.2 x (by omega) (by rintro rfl; revert h; decide)))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold normcdfinvf
  dsimp only
  exact unit (f := as_if_normcdfinvf_cr) (by decide +kernel) (by decide +kernel)
    (fun x fx h => normcdfinvf_neg (neg_word fx h).1)
    (fun x fx h => normcdfinvf_big fx h) fx
    fun a b =>
    by exact at_half' (f := as_if_normcdfinvf_cr) (by decide +kernel)
          (normcdfinvf_correct fx a b)

/-- `cloglogf`: ln (-ln (1-x)). -/
noncomputable def cloglogf : Spec32 where
  A := nan
  B := nan
  R := Unit fun x y => Rounds (Real.log (-Real.log (1 - real x))) y
theorem cloglogf_holds : cloglogf.Holds as_if_cloglogf_cr := by
  refine holds (cloglogf_special.2.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold cloglogf
  dsimp only
  exact unit (f := as_if_cloglogf_cr) (by decide +kernel) (by decide +kernel)
    (fun x fx h => cloglogf_special.2.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2)
    (fun x fx h => cloglogf_special.2.2.2.1 x (above_one fx h).1 (above_one fx h).2) fx
    fun a b =>
    by exact cloglogf_correct fx a b

/-- `invcloglogf`: 1 - e^(-e^x). -/
noncomputable def invcloglogf : Spec32 where
  A := one
  B := 0#32
  R := fun x y => Nearest (1 - Real.exp (-Real.exp (real x))) y
theorem invcloglogf_holds : invcloglogf.Holds as_if_invcloglogf_cr := by
  refine holds (invcloglogf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold invcloglogf
  dsimp only
  exact invcloglogf_correct fx

/-- `erfcinvf`: the inverse of erfc. -/
noncomputable def erfcinvf : Spec32 where
  A := nan
  B := nan
  R := fun x y =>
    if real x = 0 then y = inf else if real x = 2 then y = minf
    else if real x < 0 ∨ 2 < real x then y = nan
    else if real x = 1 then y = 0#32 else Rounds (erfcInv (real x)) y
theorem erfcinvf_holds : erfcinvf.Holds as_if_erfcinvf_cr := by
  refine holds (fun x h => isnan
    (erfcinvf_special.2.2.2 x (by omega) (by rintro rfl; revert h; decide)))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold erfcinvf
  dsimp only
  exact erfcinvf_finite fx

/-- `tgammaf`: Γ(x), with the sign of a zero. -/
noncomputable def tgammaf : Spec32 where
  A := inf
  B := nan
  R := fun x y =>
    if real x = 0 then y = if x = 0#32 then inf else minf else if ∃ n : ℕ, real x = -n then y = nan
    else Rounds (Real.Gamma (real x)) y
theorem tgammaf_holds : tgammaf.Holds as_if_tgammaf_cr := by
  refine holds (fun x h => isnan (tgammaf_special.2.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold tgammaf
  dsimp only
  exact tgammaf_finite fx

/-- `lgammaf`: ln |Γ(x)|. -/
noncomputable def lgammaf : Spec32 where
  A := inf
  B := inf
  R := fun x y =>
    if ∃ n : ℕ, real x = -n then y = inf else if real x = 1 ∨ real x = 2 then y = 0#32
    else Rounds (Real.log |Real.Gamma (real x)|) y
theorem lgammaf_holds : lgammaf.Holds as_if_lgammaf_cr := by
  refine holds (fun x h => isnan (lgammaf_special.2.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold lgammaf
  dsimp only
  exact lgammaf_finite fx

/-- `digammaf`: ψ(x), with the pole of the opposite sign at a zero. -/
noncomputable def digammaf : Spec32 where
  A := inf
  B := nan
  R := fun x y =>
    if real x = 0 then y = if x = 0#32 then minf else inf else if ∃ n : ℕ, real x = -n then y = nan
    else Rounds (digamma (real x)) y
theorem digammaf_holds : digammaf.Holds as_if_digammaf_cr := by
  refine holds (fun _ h => isnan (digammaf_special.1 h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold digammaf
  dsimp only
  exact digammaf_finite fx

/-- `trigammaf`: ψ'(x). -/
noncomputable def trigammaf : Spec32 where
  A := 0#32
  B := nan
  R := fun x y => if ∃ n : ℕ, real x = -n then y = inf else Nearest (trigamma (real x)) y
theorem trigammaf_holds : trigammaf.Holds as_if_trigammaf_cr := by
  refine holds (trigammaf_special.2.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold trigammaf
  dsimp only
  exact trigammaf_finite fx

/-- `j0f`: J₀(x). -/
noncomputable def j0f : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Rounds (besselJ 0 (real x)) y
theorem j0f_holds : j0f.Holds as_if_j0f_cr := by
  refine holds (fun x h => isnan (j0f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold j0f
  dsimp only
  exact j0f_correct fx

/-- `j1f`: J₁(x). -/
noncomputable def j1f : Spec32 where
  A := 0#32
  B := 0x80000000#32
  R := Odd0 fun v => besselJ 1 v
theorem j1f_holds : j1f.Holds as_if_j1f_cr := by
  refine holds (fun x h => isnan (j1f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold j1f
  dsimp only
  exact odd0 (f := as_if_j1f_cr) (by decide +kernel) (by exact j1f_correct fx)

/-- `y0f`: Y₀(x). -/
noncomputable def y0f : Spec32 where
  A := 0#32
  B := nan
  R := Pos minf fun x y => Rounds (besselY 0 (real x)) y
theorem y0f_holds : y0f.Holds as_if_y0f_cr := by
  refine holds (fun x h => isnan (y0f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold y0f
  dsimp only
  exact pos (f := as_if_y0f_cr) (by decide +kernel)
    (fun x fx h => y0f_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact y0f_correct fx p

/-- `y1f`: Y₁(x). -/
noncomputable def y1f : Spec32 where
  A := 0#32
  B := nan
  R := Pos minf fun x y => Rounds (besselY 1 (real x)) y
theorem y1f_holds : y1f.Holds as_if_y1f_cr := by
  refine holds (fun x h => isnan (y1f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold y1f
  dsimp only
  exact pos (f := as_if_y1f_cr) (by decide +kernel)
    (fun x fx h => y1f_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact y1f_correct fx p

/-- `i0f`: I₀(x). -/
noncomputable def i0f : Spec32 where
  A := inf
  B := inf
  R := fun x y => Nearest (besselI 0 (real x)) y
theorem i0f_holds : i0f.Holds as_if_i0f_cr := by
  refine holds (fun x h => isnan (i0f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold i0f
  dsimp only
  exact i0f_correct fx

/-- `i1f`: I₁(x). -/
noncomputable def i1f : Spec32 where
  A := inf
  B := minf
  R := Odd0 fun v => besselI 1 v
theorem i1f_holds : i1f.Holds as_if_i1f_cr := by
  refine holds (fun x h => isnan (i1f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold i1f
  dsimp only
  exact odd0 (f := as_if_i1f_cr) (by decide +kernel) (by exact i1f_correct fx)

/-- `i0ef`: e^-|x| I₀(x). -/
noncomputable def i0ef : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (Real.exp (-|real x|)*besselI 0 (real x)) y
theorem i0ef_holds : i0ef.Holds as_if_i0ef_cr := by
  refine holds (fun x h => isnan (i0ef_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold i0ef
  dsimp only
  exact i0ef_correct fx

/-- `i1ef`: e^-|x| I₁(x). -/
noncomputable def i1ef : Spec32 where
  A := 0#32
  B := 0x80000000#32
  R := Odd0 fun v => Real.exp (-|v|)*besselI 1 v
theorem i1ef_holds : i1ef.Holds as_if_i1ef_cr := by
  refine holds (fun x h => isnan (i1ef_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold i1ef
  dsimp only
  exact odd0 (f := as_if_i1ef_cr) (by decide +kernel) (by exact i1ef_correct fx)

/-- `k0f`: K₀(x). -/
noncomputable def k0f : Spec32 where
  A := 0#32
  B := nan
  R := Pos inf fun x y => Nearest (besselK 0 (real x)) y
theorem k0f_holds : k0f.Holds as_if_k0f_cr := by
  refine holds (fun x h => isnan (k0f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold k0f
  dsimp only
  exact pos (f := as_if_k0f_cr) (by decide +kernel)
    (fun x fx h => k0f_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact k0f_correct fx p

/-- `k1f`: K₁(x). -/
noncomputable def k1f : Spec32 where
  A := 0#32
  B := nan
  R := Pos inf fun x y => Nearest (besselK 1 (real x)) y
theorem k1f_holds : k1f.Holds as_if_k1f_cr := by
  refine holds (fun x h => isnan (k1f_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold k1f
  dsimp only
  exact pos (f := as_if_k1f_cr) (by decide +kernel)
    (fun x fx h => k1f_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact k1f_correct fx p

/-- `k0ef`: e^x K₀(x). -/
noncomputable def k0ef : Spec32 where
  A := 0#32
  B := nan
  R := Pos inf fun x y => Nearest (Real.exp (real x)*besselK 0 (real x)) y
theorem k0ef_holds : k0ef.Holds as_if_k0ef_cr := by
  refine holds (fun x h => isnan (k0ef_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold k0ef
  dsimp only
  exact pos (f := as_if_k0ef_cr) (by decide +kernel)
    (fun x fx h => k0ef_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact k0ef_correct fx p

/-- `k1ef`: e^x K₁(x). -/
noncomputable def k1ef : Spec32 where
  A := 0#32
  B := nan
  R := Pos inf fun x y => Nearest (Real.exp (real x)*besselK 1 (real x)) y
theorem k1ef_holds : k1ef.Holds as_if_k1ef_cr := by
  refine holds (fun x h => isnan (k1ef_special.2.2.2.2 x h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold k1ef
  dsimp only
  exact pos (f := as_if_k1ef_cr) (by decide +kernel)
    (fun x fx h => k1ef_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact k1ef_correct fx p

/-- `e1f`: E₁(x). -/
noncomputable def e1f : Spec32 where
  A := 0#32
  B := nan
  R := Pos inf fun x y => Rounds (E1 (real x)) y
theorem e1f_holds : e1f.Holds as_if_e1f_cr := by
  refine holds (e1f_special.2.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold e1f
  dsimp only
  exact pos (f := as_if_e1f_cr) (by decide +kernel) (e1f_special.2.2.2.2.1) fx fun p =>
    by exact e1f_correct fx p

/-- `e1ef`: e^x E₁(x). -/
noncomputable def e1ef : Spec32 where
  A := 0#32
  B := nan
  R := Pos inf fun x y => Rounds (Real.exp (real x)*E1 (real x)) y
theorem e1ef_holds : e1ef.Holds as_if_e1ef_cr := by
  refine holds (e1ef_special.2.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold e1ef
  dsimp only
  exact pos (f := as_if_e1ef_cr) (by decide +kernel) (e1ef_special.2.2.2.2.1) fx fun p =>
    by exact e1ef_correct fx p

/-- `log1mexpf`: ln (1-e^-x). -/
noncomputable def log1mexpf : Spec32 where
  A := 0x80000000#32
  B := nan
  R := Pos minf fun x y => Rounds (Real.log (1 - Real.exp (-real x))) y
theorem log1mexpf_holds : log1mexpf.Holds as_if_log1mexpf_cr := by
  refine holds (log1mexpf_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log1mexpf
  dsimp only
  exact pos (f := as_if_log1mexpf_cr) (by decide +kernel)
    (fun x fx h => log1mexpf_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact log1mexpf_correct fx p

/-- `invsoftplusf`: ln (e^x-1). -/
noncomputable def invsoftplusf : Spec32 where
  A := inf
  B := nan
  R := Pos minf fun x y => Rounds (Real.log (Real.exp (real x) - 1)) y
theorem invsoftplusf_holds : invsoftplusf.Holds as_if_invsoftplusf_cr := by
  refine holds (invsoftplusf_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold invsoftplusf
  dsimp only
  exact pos (f := as_if_invsoftplusf_cr) (by decide +kernel)
    (fun x fx h => invsoftplusf_special.2.2.2.1 x (neg_word fx h).1 (neg_word fx h).2) fx fun p =>
    by exact invsoftplusf_correct fx p

/-- `lambert_w0f`: the principal branch of Lambert's W. -/
noncomputable def lambert_w0f : Spec32 where
  A := inf
  B := nan
  R := fun x y =>
    if real x = 0 then y = x else if real x < -Real.exp (-1) then y = nan
    else Rounds (lambertW (real x)) y
theorem lambert_w0f_holds : lambert_w0f.Holds as_if_lambert_w0f_cr := by
  refine holds (lambert_w0f_special.2.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold lambert_w0f
  dsimp only
  exact lambert_w0f_finite fx

/-- `dawsnf`: Dawson's integral. -/
noncomputable def dawsnf : Spec32 where
  A := 0#32
  B := 0x80000000#32
  R := Odd0 fun v => dawson v
theorem dawsnf_holds : dawsnf.Holds as_if_dawsnf_cr := by
  refine holds (fun _ h => isnan (dawsnf_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold dawsnf
  dsimp only
  exact odd0 (f := as_if_dawsnf_cr) (by decide +kernel) (by exact dawsnf_correct fx)

/-- `sincf`: (sin πx)/(πx), and 1 at 0. -/
noncomputable def sincf : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y =>
    if real x ≠ 0 ∧ Real.sin (Real.pi*real x) = 0 then y = 0#32
    else Rounds (if real x = 0 then 1 else Real.sin (Real.pi*real x)/(Real.pi*real x)) y
theorem sincf_holds : sincf.Holds as_if_sincf_cr := by
  refine holds (sincf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sincf
  dsimp only
  exact sincf_finite fx

/-- `exprelf`: (e^x-1)/x, and 1 at 0. -/
noncomputable def exprelf : Spec32 where
  A := inf
  B := 0#32
  R := fun x y => Nearest (if real x = 0 then 1 else (Real.exp (real x) - 1)/real x) y
theorem exprelf_holds : exprelf.Holds as_if_exprelf_cr := by
  refine holds (exprelf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold exprelf
  dsimp only
  exact exprelf_correct fx

/-- `log1p_div_xf`: ln (1+x)/x, and 1 at 0. -/
noncomputable def log1p_div_xf : Spec32 where
  A := 0#32
  B := nan
  R := fun x y =>
    if real x = -1 then y = inf else if real x < -1 then y = nan
    else Nearest (if real x = 0 then 1 else Real.log (1 + real x)/real x) y
theorem log1p_div_xf_holds : log1p_div_xf.Holds as_if_log1p_div_xf_cr := by
  refine holds (fun x h => by rw [log1p_div_xf_special.2.2.2 x h]; exact Hypot1.nan_add h)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log1p_div_xf
  dsimp only
  exact pole (f := as_if_log1p_div_xf_cr) (by decide +kernel)
    (fun h => log1p_div_xf_special.2.1 x (below_mone fx h).1 (below_mone fx h).2)
    (log1p_div_xf_correct fx)

/-- `tanh_over_xf`: (tanh x)/x, and 1 at 0. -/
noncomputable def tanh_over_xf : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (tanhc (real x)) y
theorem tanh_over_xf_holds : tanh_over_xf.Holds as_if_tanh_over_xf_cr := by
  refine holds (tanh_over_xf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold tanh_over_xf
  dsimp only
  exact tanh_over_xf_correct fx

/-- `atan_over_xf`: (arctan x)/x, and 1 at 0. -/
noncomputable def atan_over_xf : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (if real x = 0 then 1 else Real.arctan (real x)/real x) y
theorem atan_over_xf_holds : atan_over_xf.Holds as_if_atan_over_xf_cr := by
  refine holds (fun x h => isnan
    (by rw [atan_over_xf_special (le_of_lt h)]; split_ifs <;> first | rfl | omega))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold atan_over_xf
  dsimp only
  exact atan_over_xf_correct fx

/-- `sinh_over_xf`: (sinh x)/x, and 1 at 0. -/
noncomputable def sinh_over_xf : Spec32 where
  A := inf
  B := inf
  R := fun x y => Nearest (sinhc (real x)) y
theorem sinh_over_xf_holds : sinh_over_xf.Holds as_if_sinh_over_xf_cr := by
  refine holds (sinh_over_xf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sinh_over_xf
  dsimp only
  exact sinh_over_xf_correct fx

/-- `sigmoid_derivf`: the derivative of 1/(1+e^-x). -/
noncomputable def sigmoid_derivf : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (deriv Real.sigmoid (real x)) y
theorem sigmoid_derivf_holds : sigmoid_derivf.Holds as_if_sigmoid_derivf_cr := by
  refine holds (sigmoid_derivf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sigmoid_derivf
  dsimp only
  exact sigmoid_derivf_correct fx

/-- `tanh_derivf`: the derivative of tanh x. -/
noncomputable def tanh_derivf : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (deriv Real.tanh (real x)) y
theorem tanh_derivf_holds : tanh_derivf.Holds as_if_tanh_derivf_cr := by
  refine holds (tanh_derivf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold tanh_derivf
  dsimp only
  exact tanh_derivf_correct fx

/-- `coshm1f`: cosh x - 1. -/
noncomputable def coshm1f : Spec32 where
  A := inf
  B := inf
  R := fun x y => Nearest (Real.cosh (real x) - 1) y
theorem coshm1f_holds : coshm1f.Holds as_if_coshm1f_cr := by
  refine holds (coshm1f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold coshm1f
  dsimp only
  exact coshm1f_correct fx

/-- `logcoshf`: ln (cosh x). -/
noncomputable def logcoshf : Spec32 where
  A := inf
  B := inf
  R := fun x y => Nearest (Real.log (Real.cosh (real x))) y
theorem logcoshf_holds : logcoshf.Holds as_if_logcoshf_cr := by
  refine holds (logcoshf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold logcoshf
  dsimp only
  exact logcoshf_correct fx

/-- `sechf`: 1/cosh x. -/
noncomputable def sechf : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (1/Real.cosh (real x)) y
theorem sechf_holds : sechf.Holds as_if_sechf_cr := by
  refine holds (sechf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sechf
  dsimp only
  exact sechf_correct fx

/-- `exp_neg_sqf`: e^(-x²). -/
noncomputable def exp_neg_sqf : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (Real.exp (-(real x)^2)) y
theorem exp_neg_sqf_holds : exp_neg_sqf.Holds as_if_exp_neg_sqf_cr := by
  refine holds (exp_neg_sqf_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold exp_neg_sqf
  dsimp only
  exact exp_neg_sqf_correct fx

/-- `rsqrt1pf`: 1/√(1+x). -/
noncomputable def rsqrt1pf : Spec32 where
  A := 0#32
  B := nan
  R := fun x y =>
    if real x = -1 then y = inf else if real x < -1 then y = nan else Nearest (1/√(1+real x)) y
theorem rsqrt1pf_holds : rsqrt1pf.Holds as_if_rsqrt1pf_cr := by
  refine holds (rsqrt1pf_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold rsqrt1pf
  dsimp only
  exact pole (f := as_if_rsqrt1pf_cr) (by decide +kernel) (rsqrt1pf_special.2.2.2.1 x fx)
    (rsqrt1pf_correct fx)

/-- `sqrt1pm1f`: √(1+x) - 1. -/
noncomputable def sqrt1pm1f : Spec32 where
  A := inf
  B := nan
  R := fun x y =>
    if real x = 0 then y = x else if real x < -1 then y = nan else Rounds (√(1+real x) - 1) y
theorem sqrt1pm1f_holds : sqrt1pm1f.Holds as_if_sqrt1pm1f_cr := by
  refine holds (sqrt1pm1f_special.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold sqrt1pm1f
  dsimp only
  exact from_mone (f := as_if_sqrt1pm1f_cr) (by decide +kernel) (sqrt1pm1f_special.2.2.1 x fx)
    (sqrt1pm1f_correct fx)

/-- `hypot1f`: √(1+x²). -/
noncomputable def hypot1f : Spec32 where
  A := inf
  B := inf
  R := fun x y => Nearest (√(1 + (real x)^2)) y
theorem hypot1f_holds : hypot1f.Holds as_if_hypot1f_cr := by
  refine holds (hypot1f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold hypot1f
  dsimp only
  exact hypot1f_correct fx

/-- `lorentz_gammaf`: 1/√(1-x²). -/
noncomputable def lorentz_gammaf : Spec32 where
  A := nan
  B := nan
  R := fun x y =>
    if |real x| = 1 then y = inf else if 1 < |real x| then y = nan
    else Nearest (1/√(1-(real x)^2)) y
theorem lorentz_gammaf_holds : lorentz_gammaf.Holds as_if_lorentz_gammaf_cr := by
  refine holds (lorentz_gammaf_special.2.2.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold lorentz_gammaf
  dsimp only
  exact lorentz_gammaf_finite fx

/-- `norm_pdf_f`: the density of the normal distribution. -/
noncomputable def norm_pdf_f : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (Real.exp (-(real x)^2/2)/√(2*Real.pi)) y
theorem norm_pdf_f_holds : norm_pdf_f.Holds as_if_norm_pdf_f_cr := by
  refine holds (norm_pdf_f_special.2.2)
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold norm_pdf_f
  dsimp only
  exact norm_pdf_f_correct fx

/-- `log_norm_pdf_f`: its logarithm. -/
noncomputable def log_norm_pdf_f : Spec32 where
  A := minf
  B := minf
  R := fun x y => Rounds (Real.log (Real.exp (-(real x^2/2))/√(2*Real.pi))) y
theorem log_norm_pdf_f_holds : log_norm_pdf_f.Holds as_if_log_norm_pdf_f_cr := by
  refine holds (fun x h => isnan
    (by rw [log_norm_pdf_f_special (le_of_lt h)]; split_ifs <;> first | rfl | omega))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log_norm_pdf_f
  dsimp only
  exact log_norm_pdf_f_correct fx

/-- `cauchy_pdff`: 1/(π(1+x²)). -/
noncomputable def cauchy_pdff : Spec32 where
  A := 0#32
  B := 0#32
  R := fun x y => Nearest (1/(Real.pi*(1 + real x^2))) y
theorem cauchy_pdff_holds : cauchy_pdff.Holds as_if_cauchy_pdff_cr := by
  refine holds (fun _ h => isnan (cauchy_pdff_nan h))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold cauchy_pdff
  dsimp only
  exact cauchy_pdff_correct fx

/-- `cauchy_cdff`: 1/2 + (arctan x)/π. -/
noncomputable def cauchy_cdff : Spec32 where
  A := one
  B := 0#32
  R := fun x y => Nearest (1/2 + Real.arctan (real x)/Real.pi) y
theorem cauchy_cdff_holds : cauchy_cdff.Holds as_if_cauchy_cdff_cr := by
  refine holds (fun x h => isnan
    (by rw [cauchy_cdff_special (le_of_lt h)]; split_ifs <;> first | rfl | omega))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold cauchy_cdff
  dsimp only
  exact cauchy_cdff_correct fx

/-- `log_cauchy_pdff`: ln (1/(π(1+x²))). -/
noncomputable def log_cauchy_pdff : Spec32 where
  A := minf
  B := minf
  R := fun x y => Rounds (Real.log (1/(Real.pi*(1 + real x^2)))) y
theorem log_cauchy_pdff_holds : log_cauchy_pdff.Holds as_if_log_cauchy_pdff_cr := by
  refine holds (fun x h => isnan
    (by rw [log_cauchy_pdff_special (le_of_lt h)]; split_ifs <;> first | rfl | omega))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold log_cauchy_pdff
  dsimp only
  exact log_cauchy_pdff_correct fx

/-- `laplace_cdff`: e^x/2 for x < 0, else 1 - e^-x/2. -/
noncomputable def laplace_cdff : Spec32 where
  A := one
  B := 0#32
  R := fun x y => Nearest (if real x < 0 then Real.exp (real x)/2 else 1 - Real.exp (-real x)/2) y
theorem laplace_cdff_holds : laplace_cdff.Holds as_if_laplace_cdff_cr := by
  refine holds (fun x h => isnan
    (by rw [laplace_cdff_special (le_of_lt h)]; split_ifs <;> first | rfl | omega))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold laplace_cdff
  dsimp only
  exact laplace_cdff_correct fx

/-- `gumbel_cdff`: e^(-e^-x). -/
noncomputable def gumbel_cdff : Spec32 where
  A := one
  B := 0#32
  R := fun x y => Nearest (Real.exp (-Real.exp (-real x))) y
theorem gumbel_cdff_holds : gumbel_cdff.Holds as_if_gumbel_cdff_cr := by
  refine holds (fun x h => isnan
    (by rw [gumbel_cdff_special (le_of_lt h)]; split_ifs <;> first | rfl | omega))
    (by decide +kernel) (by decide +kernel) fun x fx => ?_
  unfold gumbel_cdff
  dsimp only
  exact gumbel_cdff_correct fx

end Spec32

end AsIfReal.Machine
