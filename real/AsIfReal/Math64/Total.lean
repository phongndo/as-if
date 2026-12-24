import AsIfReal.Math64.Exp
import AsIfReal.Math64.Exp2
import AsIfReal.Math64.Exp10
import AsIfReal.Math64.Log
import AsIfReal.Math64.Log2
import AsIfReal.Math64.Log10
import AsIfReal.Math64.Expm1
import AsIfReal.Math64.Sinh
import AsIfReal.Math64.Cosh
import AsIfReal.Math64.Tanh
import AsIfReal.Math64.Log1p
import AsIfReal.Math64.Asinh
import AsIfReal.Math64.Acosh
import AsIfReal.Math64.Atanh
import AsIfReal.Math64.Atan
import AsIfReal.Math64.Asin
import AsIfReal.Math64.Acos
import AsIfReal.Math64.Atanpi
import AsIfReal.Math64.Asinpi
import AsIfReal.Math64.Acospi
import AsIfReal.Math64.Sin
import AsIfReal.Math64.Cos
import AsIfReal.Math64.Sinpi
import AsIfReal.Math64.Tan
import AsIfReal.Math64.Tanpi
import AsIfReal.Math64.Cbrt
import AsIfReal.Math64.Rsqrt
import AsIfReal.Math64.Fmod

/-!
One statement for each function of one binary64 word, for all 2⁶⁴ words. The specification is a
chain of `if`s, so no word can be left out. It follows from the theorems of each function, and adds
no fact about the programs: the limits of those theorems hold here too. No bound on the number of
steps is proved.

To read a statement, `OnWords f A B R` says that `f` gives the word `A` for `+inf`, `B` for `-inf`,
`nan` for every NaN, and for each finite word `x` a word `y` with `R x y`. The other names are

* `real64 x`: the real number of a finite word, and `mag x`: the word without its sign bit;
* `Nearest64 v y`: `y` is the rounding of the real number `v ≥ 0` to nearest, ties to even;
* `Rounds64 v y`: the same for `v ≠ 0` of both signs. The word `y` has the sign of `v`, also when it
  is a zero, and no word has this property for `v = 0`.

Functions like `Real.arcsin` and `Real.log` have a value outside of their domain too. So every
statement names the numbers outside of the domain, and they give `nan`.
-/

namespace AsIfReal.Math64.Total
open AsIf AsIf.Math64 AsIfReal AsIfReal.Math64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

abbrev nan : W64 := 0x7ff8000000000000#64
abbrev inf : W64 := 0x7ff0000000000000#64
abbrev minf : W64 := 0xfff0000000000000#64
abbrev one : W64 := 0x3ff0000000000000#64
abbrev mone : W64 := 0xbff0000000000000#64
abbrev mag (x : W64) : ℕ := x.toNat % 2^63

/-- For every large enough number of steps the result is `y`. -/
def Ends (f : ℕ → Option W64) (y : W64) : Prop := ∃ n, ∀ fuel ≥ n, f fuel = some y

/-- The result is unique. -/
theorem Ends.one {f : ℕ → Option W64} {y z : W64} (a : Ends f y) (b : Ends f z) : y = z := by
  obtain ⟨n, a⟩ := a; obtain ⟨m, b⟩ := b
  exact Option.some.inj ((a (max n m) (le_max_left _ _)).symm.trans (b _ (le_max_right _ _)))

open Classical in
/-- `A` for `+inf`, `B` for `-inf`, one NaN for all NaNs, and `R` for every finite word. -/
def OnWords (f : ℕ → W64 → Option W64) (A B : W64) (R : W64 → W64 → Prop) : Prop :=
  ∀ x : W64, ∃ y, Ends (f · x) y ∧
    if 0x7ff0000000000000 < mag x then y = nan else if x = inf then y = A else if x = minf then y = B
    else mag x < 0x7ff0000000000000 ∧ R x y

theorem total {f : ℕ → W64 → Option W64} {A B : W64} {R : W64 → W64 → Prop}
    (n : ∀ x, 0x7ff0000000000000 < mag x → Ends (f · x) nan) (a : Ends (f · inf) A)
    (b : Ends (f · minf) B) (r : ∀ x, Float64.finite x → ∃ y, R x y ∧ Ends (f · x) y) :
    OnWords f A B R := by
  intro x
  by_cases h : 0x7ff0000000000000 < mag x
  · exact ⟨nan, n x h, by rw [ite_eq_left h]⟩
  by_cases i : x = inf
  · subst i; exact ⟨A, a, by rw [ite_eq_right h, ite_eq_left rfl]⟩
  by_cases j : x = minf
  · subst j; exact ⟨B, b, by rw [ite_eq_right h, ite_eq_right i, ite_eq_left rfl]⟩
  have k : mag x < 0x7ff0000000000000 := by
    have xl := x.isLt
    have i : x.toNat ≠ 0x7ff0000000000000 := fun e => i (BitVec.eq_of_toNat_eq e)
    have j : x.toNat ≠ 0xfff0000000000000 := fun e => j (BitVec.eq_of_toNat_eq e)
    unfold mag at *
    omega
  obtain ⟨y, hy, e⟩ := r x k
  exact ⟨y, e, by rw [ite_eq_right h, ite_eq_right i, ite_eq_right j]; exact ⟨k, hy⟩⟩

theorem always {f : ℕ → Option W64} {y : W64} (h : ∀ n, f n = some y) : Ends f y := ⟨0, fun n _ => h n⟩

/-! `exp`, `exp2`, `exp10` -/

theorem exps {f : ℕ → W64 → Option W64} {g : ℝ → ℝ}
    (c : ∀ {x : W64}, Float64.finite x →
      ∃ n y, Nearest64 (g (real64 x)) y ∧ ∀ fuel ≥ n, f fuel x = some y)
    (s : ∀ fuel, f fuel inf = some inf ∧ f fuel minf = some 0#64 ∧
      ∀ x, Float64.isNaN x → f fuel x = some nan) :
    OnWords f inf 0#64 fun x y => Nearest64 (g (real64 x)) y :=
  total (fun x h => always fun n => (s n).2.2 x h) (always fun n => (s n).1) (always fun n => (s n).2.1)
    fun _ h => let ⟨n, y, hy, e⟩ := c h; ⟨y, hy, n, e⟩

theorem exp_total : OnWords as_if_exp_cr inf 0#64 fun x y => Nearest64 (Real.exp (real64 x)) y :=
  exps exp_correct exp_special
theorem exp2_total : OnWords as_if_exp2_cr inf 0#64 fun x y => Nearest64 ((2:ℝ)^(real64 x)) y :=
  exps (g := fun v => (2:ℝ)^v) exp2_correct exp2_special
theorem exp10_total : OnWords as_if_exp10_cr inf 0#64 fun x y => Nearest64 ((10:ℝ)^(real64 x)) y :=
  exps (g := fun v => (10:ℝ)^v) exp10_correct exp10_special

/-! `expm1`, `sinh`, `tanh`, `cosh` -/

/-- A zero gives itself, with its sign. -/
def Odd0 (g : ℝ → ℝ) (x y : W64) : Prop := if mag x = 0 then y = x else Rounds64 (g (real64 x)) y

theorem odd0 {g : ℝ → ℝ} {x y : W64} (nz : real64 x ≠ 0) (h : Rounds64 (g (real64 x)) y) : Odd0 g x y := by
  unfold Odd0; rwa [ite_eq_right (mt (Fmod.real64_eq_zero x).mpr nz)]

theorem fives {f : ℕ → W64 → Option W64} {g : ℝ → ℝ} {A B : W64} (every : ∀ x : W64,
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, f fuel x = some x) ∨
    (Float64.finite x ∧ real64 x ≠ 0 ∧ ∃ y, Rounds64 (g (real64 x)) y ∧ ∃ n, ∀ fuel ≥ n, f fuel x = some y) ∨
    (x = inf ∧ ∀ fuel, f fuel x = some A) ∨ (x = minf ∧ ∀ fuel, f fuel x = some B) ∨
    (Float64.isNaN x ∧ ∀ fuel, f fuel x = some nan)) : OnWords f A B (Odd0 g) := by
  have fin (x : W64) (h : Float64.finite x) : mag x < 0x7ff0000000000000 := h
  have na (x : W64) (h : Float64.isNaN x) : 0x7ff0000000000000 < mag x := h
  have mi : mag inf = 0x7ff0000000000000 := by decide
  have mm : mag minf = 0x7ff0000000000000 := by decide
  refine total (fun x h => ?_) ?_ ?_ fun x h => ?_
  · rcases every x with ⟨z, -⟩ | ⟨z, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, e⟩
    · unfold mag at h; omega
    · have := fin x z; omega
    · omega
    · omega
    · exact always e
  · rcases every inf with ⟨z, -⟩ | ⟨z, -⟩ | ⟨-, e⟩ | ⟨z, -⟩ | ⟨z, -⟩
    · exact absurd z (by decide)
    · have := fin _ z; omega
    · exact always e
    · exact absurd z (by decide)
    · have := na _ z; omega
  · rcases every minf with ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨-, e⟩ | ⟨z, -⟩
    · exact absurd z (by decide)
    · have := fin _ z; omega
    · exact absurd z (by decide)
    · exact always e
    · have := na _ z; omega
  · have := fin x h
    rcases every x with ⟨z, e⟩ | ⟨-, z, y, r, e⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨z, -⟩
    · exact ⟨x, by unfold Odd0; rw [ite_eq_left z], always e⟩
    · exact ⟨y, odd0 z r, e⟩
    · omega
    · omega
    · have := na _ z; omega

theorem expm1_total : OnWords as_if_expm1_cr inf mone (Odd0 fun v => Real.exp v - 1) :=
  fives (g := fun v => Real.exp v - 1) expm1_every
theorem sinh_total : OnWords as_if_sinh_cr inf minf (Odd0 Real.sinh) := fives sinh_every
theorem tanh_total : OnWords as_if_tanh_cr one mone (Odd0 Real.tanh) := fives tanh_every

/-- Zeros are in the last case, and give `cosh 0 = 1`. -/
theorem cosh_total : OnWords as_if_cosh_cr inf inf fun x y => Rounds64 (Real.cosh (real64 x)) y := by
  have mi : mag inf = 0x7ff0000000000000 := by decide
  have mm : mag minf = 0x7ff0000000000000 := by decide
  have key (x : W64) (h : ¬ mag x < 0x7ff0000000000000) :
      ((x = inf ∨ x = minf) ∧ ∀ fuel, as_if_cosh_cr fuel x = some inf) ∨
      (0x7ff0000000000000 < mag x ∧ ∀ fuel, as_if_cosh_cr fuel x = some nan) :=
    (cosh_every x).resolve_left fun k => h k.1
  refine total (fun x h => ?_) ?_ ?_ fun x h => ?_
  · rcases key x (by omega) with ⟨rfl | rfl, -⟩ | ⟨-, e⟩
    · omega
    · omega
    · exact always e
  · rcases key inf (by omega) with ⟨-, e⟩ | ⟨z, -⟩
    · exact always e
    · omega
  · rcases key minf (by omega) with ⟨-, e⟩ | ⟨z, -⟩
    · exact always e
    · omega
  · obtain ⟨n, y, r, e⟩ := cosh_correct (x := x) h
    exact ⟨y, r, n, e⟩

/-! `sin`, `cos`, `tan`, `sinpi`, `cospi`, `tanpi`: the NaN for infinities and NaNs -/

theorem waves {f : ℕ → W64 → Option W64} {R : W64 → W64 → Prop}
    (s : ∀ fuel {x : W64}, ¬ Float64.finite x → f fuel x = some nan)
    (r : ∀ x, Float64.finite x → ∃ y, R x y ∧ Ends (f · x) y) : OnWords f nan nan R := by
  have no (x : W64) (h : 0x7ff0000000000000 ≤ mag x) : Ends (f · x) nan :=
    always fun n => s n fun (k : mag x < 0x7ff0000000000000) => by omega
  exact total (fun x h => no x h.le) (no inf (by decide)) (no minf (by decide)) r

theorem sin_total : OnWords as_if_sin_cr nan nan (Odd0 Real.sin) := by
  refine waves (fun n _ h => sin_special n h) fun x h => ?_
  by_cases z : real64 x = 0
  · exact ⟨x, by unfold Odd0; rw [ite_eq_left ((Fmod.real64_eq_zero x).mp z)], always fun n => sin_zeros n z⟩
  · obtain ⟨n, y, r, e⟩ := sin_correct h z
    exact ⟨y, odd0 z r, n, e⟩
theorem cos_total : OnWords as_if_cos_cr nan nan fun x y => Rounds64 (Real.cos (real64 x)) y :=
  waves (fun n _ h => cos_special n h) fun _ h => let ⟨n, y, r, e⟩ := cos_correct h; ⟨y, r, n, e⟩

open Classical in
theorem sinpi_total : OnWords as_if_sinpi_cr nan nan fun x y =>
    if Real.sin (Real.pi * real64 x) = 0 then y = x &&& 0x8000000000000000#64
    else Rounds64 (Real.sin (Real.pi * real64 x)) y := by
  refine waves (fun n _ h => sinpi_special n h) fun x h => ?_
  obtain ⟨n, y, a, b, e⟩ := sinpi_correct h
  exact ⟨y, by split_ifs with c; exacts [a c, b c], n, e⟩
open Classical in
theorem cospi_total : OnWords as_if_cospi_cr nan nan fun x y =>
    if Real.cos (Real.pi * real64 x) = 0 then y = 0#64
    else Rounds64 (Real.cos (Real.pi * real64 x)) y := by
  refine waves (fun n _ h => cospi_special n h) fun x h => ?_
  obtain ⟨n, y, a, b, e⟩ := cospi_correct h
  exact ⟨y, by split_ifs with c; exacts [a c, b c], n, e⟩

theorem tan_total : OnWords as_if_tan_cr nan nan (Odd0 Real.tan) := by
  refine waves (fun n _ h => tan_special n h) fun x h => ?_
  by_cases z : real64 x = 0
  · exact ⟨x, by unfold Odd0; rw [ite_eq_left ((Fmod.real64_eq_zero x).mp z)],
      always fun n => tan_zeros n z⟩
  · obtain ⟨n, y, r, e⟩ := tan_correct h z
    exact ⟨y, odd0 z r, n, e⟩

open Classical in
/-- An integer gives a zero, with the sign of `x` if it is even and the other sign if it is odd.
Halfway between two integers is a pole. It gives `+inf` after an even integer, and `-inf` after an
odd one. -/
theorem tanpi_total : OnWords as_if_tanpi_cr nan nan fun x y =>
    if real64 x = ⌊real64 x⌋ then
      y = if x.toNat < 2^63 ↔ ⌊real64 x⌋ % 2 = 0 then 0#64 else 0x8000000000000000#64
    else if real64 x = ⌊real64 x⌋ + 1/2 then y = if ⌊real64 x⌋ % 2 = 0 then inf else minf
    else Rounds64 (Real.tan (Real.pi * real64 x)) y := by
  refine waves (fun n _ h => tanpi_special n h) fun x h => ?_
  by_cases z : real64 x = ⌊real64 x⌋
  · exact ⟨_, by rw [ite_eq_left z], always fun n => tanpi_zeros n h z⟩
  by_cases p : real64 x = ⌊real64 x⌋ + 1/2
  · exact ⟨_, by rw [ite_eq_right z, ite_eq_left p], always fun n => tanpi_poles n h p⟩
  · obtain ⟨n, y, r, e⟩ := tanpi_correct h fun j e => by
      rcases Int.emod_two_eq_zero_or_one j with m | m
      · have k : (j:ℝ) = 2*((j/2 : ℤ) : ℝ) := by exact_mod_cast (show j = 2*(j/2) by omega)
        have v : real64 x = ((j/2 : ℤ) : ℝ) := by linarith
        exact z (by rw [v, Int.floor_intCast])
      · have k : (j:ℝ) = 2*((j/2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast (show j = 2*(j/2) + 1 by omega)
        have v : real64 x = ((j/2 : ℤ) : ℝ) + 1/2 := by linarith
        have f : ⌊real64 x⌋ = j/2 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        exact p (by rw [f]; exact v)
    exact ⟨y, by rw [ite_eq_right z, ite_eq_right p]; exact r, n, e⟩

/-! `log`, `log2`, `log10` -/

theorem below {x : W64} (h : 2^63 ≤ x.toNat) : real64 x ≤ 0 := by
  have m : x.msb = true := by rw [Fmod.msb_sign]; exact decide_eq_true h
  have v := Fmod.val_signed x
  rw [m] at v
  unfold real64
  rw [v]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  simp [AsIf.Math64.Widen.signed]

/-- `-inf` for both zeros, the NaN for negative numbers, `+0` for 1. -/
def Log (g : ℝ → ℝ) (x y : W64) : Prop :=
  if mag x = 0 then y = minf else if 2^63 ≤ x.toNat then y = nan else if x = one then y = 0#64
  else 0 < real64 x ∧ Rounds64 (g (real64 x)) y

theorem logs {f : ℕ → W64 → Option W64} {g : ℝ → ℝ} (every : ∀ x : W64,
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, f fuel x = some minf) ∨ (x = one ∧ ∀ fuel, f fuel x = some 0#64) ∨
    (Float64.finite x ∧ 0 < real64 x ∧ real64 x ≠ 1 ∧ ∃ y, Rounds64 (g (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, f fuel x = some y) ∨
    (x = inf ∧ ∀ fuel, f fuel x = some x) ∨
    ((0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat) ∧ ∀ fuel, f fuel x = some nan)) :
    OnWords f inf nan (Log g) := by
  have fin (x : W64) (h : Float64.finite x) : mag x < 0x7ff0000000000000 := h
  have mi : mag inf = 0x7ff0000000000000 := by decide
  have mo : mag one = 0x3ff0000000000000 := by decide
  refine total (fun x h => ?_) ?_ ?_ fun x h => ?_
  · rcases every x with ⟨z, -⟩ | ⟨rfl, -⟩ | ⟨z, -⟩ | ⟨rfl, -⟩ | ⟨-, e⟩
    · unfold mag at h; omega
    · omega
    · have := fin x z; omega
    · omega
    · exact always e
  · rcases every inf with ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨-, e⟩ | ⟨z, -⟩
    · exact absurd z (by decide)
    · exact absurd z (by decide)
    · have := fin _ z; omega
    · exact always e
    · exact absurd z (by decide)
  · rcases every minf with ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨-, e⟩
    · exact absurd z (by decide)
    · exact absurd z (by decide)
    · exact absurd (fin _ z) (by decide)
    · exact absurd z (by decide)
    · exact always e
  · have := fin x h
    rcases every x with ⟨z, e⟩ | ⟨rfl, e⟩ | ⟨-, p, ne, y, r, e⟩ | ⟨rfl, -⟩ | ⟨z, e⟩
    · exact ⟨minf, by unfold Log; rw [ite_eq_left z], always e⟩
    · exact ⟨0#64, by unfold Log; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl], always e⟩
    · refine ⟨y, ?_, e⟩
      unfold Log
      rw [ite_eq_right (mt (Fmod.real64_eq_zero x).mpr p.ne'), ite_eq_right fun c => absurd (below c) (not_le.mpr p),
        ite_eq_right fun c => ne (by rw [c]; exact LogRound.real64_one)]
      exact ⟨p, r⟩
    · omega
    · refine ⟨nan, ?_, always e⟩
      unfold Log
      unfold mag at *
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem log_total : OnWords as_if_log_cr inf nan (Log Real.log) := logs log_every
theorem log2_total : OnWords as_if_log2_cr inf nan (Log (Real.logb 2)) := logs log2_every
theorem log10_total : OnWords as_if_log10_cr inf nan (Log (Real.logb 10)) := logs log10_every

/-! `cbrt`, `rsqrt`: no loop without a bound -/

theorem cbrt_total : OnWords (fun _ x => some (as_if_cbrt_cr x)) inf minf fun x y =>
    if mag x = 0 then y = x else ∃ c : ℝ, c^3 = real64 x ∧ Rounds64 c y := by
  have fin (x : W64) (h : Float64.finite x) : mag x < 0x7ff0000000000000 := h
  have big (x : W64) (h : mag x = 0x7ff0000000000000) : as_if_cbrt_cr x = x := by
    rcases cbrt_every x with ⟨_, e⟩ | ⟨z, -⟩ | ⟨-, e⟩ | ⟨z, -⟩
    · exact e
    · have := fin x z; omega
    · exact e
    · unfold mag at h; omega
  refine total (fun x h => ?_) (always fun _ => congrArg _ (big inf (by decide)))
    (always fun _ => congrArg _ (big minf (by decide))) fun x h => ⟨as_if_cbrt_cr x, ?_, always fun _ => rfl⟩
  · rcases cbrt_every x with ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨-, e⟩
    · unfold mag at h; omega
    · have := fin x z; omega
    · unfold mag at h; omega
    · exact always fun _ => congrArg _ e
  · have := fin x h
    rcases cbrt_every x with ⟨z, e⟩ | ⟨-, z, r⟩ | ⟨z, -⟩ | ⟨z, -⟩
    · rw [ite_eq_left z]; exact e
    · rw [ite_eq_right (mt (Fmod.real64_eq_zero x).mpr z)]; exact ⟨_, cbrt_cube _, r⟩
    · unfold mag at this; omega
    · unfold mag at this; omega

theorem rsqrt_total : OnWords (fun _ x => some (as_if_rsqrt_cr x)) 0#64 nan fun x y =>
    if x = 0#64 then y = inf else if x = 0x8000000000000000#64 then y = minf
    else if 2^63 ≤ x.toNat then y = nan else 0 < real64 x ∧ Nearest64 (1/√(real64 x)) y := by
  have fin (x : W64) (h : Float64.finite x) : mag x < 0x7ff0000000000000 := h
  have hn (x : W64) (h : 0x7ff0000000000000 < mag x ∨ 2^63 < x.toNat) : as_if_rsqrt_cr x = nan := by
    rcases rsqrt_every x with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨z, p, -⟩ | ⟨rfl, -⟩ | ⟨-, e⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · have := fin x z
      rcases h with h | h
      · omega
      · exact absurd (below h.le) (not_le.mpr p)
    · exact absurd h (by decide)
    · exact e
  refine total (fun x h => always fun _ => congrArg _ (hn x (.inl h))) (always fun _ => congrArg _ ?_)
    (always fun _ => congrArg _ (hn minf (by decide))) fun x h => ⟨as_if_rsqrt_cr x, ?_, always fun _ => rfl⟩
  · rcases rsqrt_every inf with ⟨z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩ | ⟨-, e⟩ | ⟨z, -⟩
    · exact absurd z (by decide)
    · exact absurd z (by decide)
    · exact absurd (fin _ z) (by decide)
    · exact e
    · exact absurd z (by decide)
  · have := fin x h
    split_ifs with a b c
    · subst a
      rcases rsqrt_every 0#64 with ⟨-, e⟩ | ⟨z, -⟩ | ⟨-, z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩
      · exact e
      · exact absurd z (by decide)
      · rw [real64_zero] at z; exact absurd z (lt_irrefl _)
      · exact absurd z (by decide)
      · exact absurd z (by decide)
    · subst b
      rcases rsqrt_every 0x8000000000000000#64 with ⟨z, -⟩ | ⟨-, e⟩ | ⟨-, z, -⟩ | ⟨z, -⟩ | ⟨z, -⟩
      · exact absurd z (by decide)
      · exact e
      · exact absurd (below (by decide)) (not_le.mpr z)
      · exact absurd z (by decide)
      · exact absurd z (by decide)
    · refine hn x (.inr (Nat.lt_of_le_of_ne c fun e => b (BitVec.eq_of_toNat_eq e.symm)))
    · rcases rsqrt_every x with ⟨z, -⟩ | ⟨z, -⟩ | ⟨-, p, r⟩ | ⟨rfl, -⟩ | ⟨z | z, -⟩
      · exact absurd z a
      · exact absurd z b
      · exact ⟨p, r⟩
      · exact absurd this (by decide)
      · unfold mag at this; omega
      · omega

/-! `log1p`, and the inverse functions: a number outside of the domain gives the NaN -/

theorem real64_mone : real64 mone = -1 := by
  rw [show mone = dneg one by decide, real64_dneg, LogRound.real64_one]

/-- Only two words stand for 1 and -1. -/
theorem ones {x : W64} (h : |real64 x| = 1) : x = one ∨ x = mone := by
  have a := (real64_code x).1
  have o := LogRound.real64_one
  rw [real64_pos (by decide)] at o
  rw [h, ← o] at a
  have a := Nat.le_antisymm (point_le_iff.mp a.le) (point_le_iff.mp a.ge)
  have a : mag x = 0x3ff0000000000000 := a.symm
  have xl := x.isLt
  rcases Nat.lt_or_ge x.toNat (2^63) with p | n
  · exact .inl (BitVec.eq_of_toNat_eq (by
      rw [show one.toNat = 0x3ff0000000000000 from rfl]; unfold mag at a; omega))
  · exact .inr (BitVec.eq_of_toNat_eq (by
      rw [show mone.toNat = 0xbff0000000000000 from rfl]; unfold mag at a; omega))

theorem not_zero {x : W64} (h : real64 x ≠ 0) : ¬ mag x = 0 := mt (Fmod.real64_eq_zero x).mpr h

theorem outside {x : W64} (h : 0x7ff0000000000000 ≤ mag x) : ¬ Float64.finite x :=
  fun (k : mag x < 0x7ff0000000000000) => by omega

/-- `-inf` for -1, and the NaN below it. -/
theorem log1p_total : OnWords as_if_log1p_cr inf nan fun x y =>
    if mag x = 0 then y = x else if x = mone then y = minf else if real64 x < -1 then y = nan
    else Rounds64 (Real.log (1 + real64 x)) y := by
  have low (x : W64) (z : mag x ≠ 0) (i : x ≠ inf) (m : x ≠ mone)
      (h : ¬ (Float64.finite x ∧ -1 < real64 x)) : Ends (as_if_log1p_cr · x) nan := by
    rcases log1p_every x with ⟨c, -⟩ | ⟨a, -, b, -⟩ | ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, e⟩
    · exact absurd c z
    · exact absurd ⟨a, b⟩ h
    · exact absurd c i
    · exact absurd c m
    · exact always e
  refine total (fun x h => low x (by omega) ?_ ?_ fun c => outside h.le c.1) ?_
    (low minf (by decide) (by decide) (by decide) fun c => outside (by decide) c.1) fun x h => ?_
  · rintro rfl; exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)
  · rcases log1p_every inf with ⟨c, -⟩ | ⟨c, -⟩ | ⟨-, e⟩ | ⟨c, -⟩ | ⟨c | c | ⟨c, -⟩, -⟩
    · exact absurd c (by decide)
    · exact absurd c (outside (by decide))
    · exact always e
    · exact absurd c (by decide)
    · exact absurd c (by unfold Float64.isNaN; decide)
    · exact absurd c (by decide)
    · exact absurd c (outside (by decide))
  · by_cases z : real64 x = 0
    · have m := (Fmod.real64_eq_zero x).mp z
      refine ⟨x, by rw [ite_eq_left m], ?_⟩
      rcases log1p_every x with ⟨-, e⟩ | ⟨-, c, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨c | rfl | ⟨-, c⟩, -⟩
      · exact always e
      · exact absurd z c
      · exact absurd m (by decide)
      · exact absurd m (by decide)
      · have c : 0x7ff0000000000000 < x.toNat % 2^63 := c
        omega
      · exact absurd m (by decide)
      · rw [z] at c; norm_num at c
    by_cases m : x = mone
    · subst m
      refine ⟨minf, by rw [ite_eq_right (not_zero z), ite_eq_left rfl], always fun _ => rfl⟩
    by_cases l : real64 x < -1
    · exact ⟨nan, by rw [ite_eq_right (not_zero z), ite_eq_right m, ite_eq_left l],
        low x (not_zero z) (by rintro rfl; exact absurd h (outside (by decide))) m
          fun c => absurd c.2 l.not_gt⟩
    · have g : -1 < real64 x := lt_of_le_of_ne (not_lt.mp l) fun e => by
        rcases ones (x := x) (by rw [← e]; norm_num) with rfl | rfl
        · rw [LogRound.real64_one] at e; norm_num at e
        · exact m rfl
      obtain ⟨n, y, r, e⟩ := log1p_correct h z g
      exact ⟨y, by rw [ite_eq_right (not_zero z), ite_eq_right m, ite_eq_right l]; exact r, n, e⟩

theorem asinh_total : OnWords as_if_asinh_cr inf minf (Odd0 Real.arsinh) := by
  refine total (fun x h => always fun n => (asinh_special n (outside h.le)).trans ?_)
    (always fun n => asinh_special n (outside (by decide)))
    (always fun n => asinh_special n (outside (by decide))) fun x h => ?_
  · rw [ite_eq_right (show ¬ x.toNat % 2^63 = 0x7ff0000000000000 from fun e => by
      unfold mag at h; omega)]
  by_cases z : real64 x = 0
  · exact ⟨x, by unfold Odd0; rw [ite_eq_left ((Fmod.real64_eq_zero x).mp z)],
      always fun n => asinh_zeros n z⟩
  · obtain ⟨n, y, r, e⟩ := asinh_correct h z
    exact ⟨y, odd0 z r, n, e⟩

theorem acosh_total : OnWords as_if_acosh_cr inf nan fun x y =>
    if x = one then y = 0#64 else if real64 x < 1 then y = nan
    else Rounds64 (Real.arcosh (real64 x)) y := by
  have low (x : W64) (o : x ≠ one) (i : x ≠ inf) (h : ¬ (Float64.finite x ∧ 1 < real64 x)) :
      Ends (as_if_acosh_cr · x) nan :=
    always fun n => (acosh_special n h).trans (by rw [ite_eq_right o, ite_eq_right i])
  refine total (fun x h => low x ?_ ?_ fun c => outside h.le c.1)
    (always fun n => acosh_special n fun c => outside (by decide) c.1)
    (low minf (by decide) (by decide) fun c => outside (by decide) c.1) fun x h => ?_
  · rintro rfl; exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)
  by_cases o : x = one
  · subst o
    exact ⟨0#64, by rw [ite_eq_left rfl], always fun n =>
      acosh_special n fun c => absurd c.2 (by rw [LogRound.real64_one]; exact lt_irrefl _)⟩
  by_cases l : real64 x < 1
  · exact ⟨nan, by rw [ite_eq_right o, ite_eq_left l],
      low x o (by rintro rfl; exact absurd h (outside (by decide))) fun c => absurd c.2 l.not_gt⟩
  · have g : 1 < real64 x := lt_of_le_of_ne (not_lt.mp l) fun e => by
      rcases ones (x := x) (by rw [← e]; norm_num) with rfl | rfl
      · exact o rfl
      · rw [real64_mone] at e; norm_num at e
    obtain ⟨n, y, r, e⟩ := acosh_correct h g
    exact ⟨y, by rw [ite_eq_right o, ite_eq_right l]; exact r, n, e⟩

theorem atanh_total : OnWords as_if_atanh_cr nan nan fun x y =>
    if mag x = 0 then y = x else if x = one then y = inf else if x = mone then y = minf
    else if 1 < |real64 x| then y = nan else Rounds64 (Real.artanh (real64 x)) y := by
  have low (x : W64) (o : x ≠ one) (m : x ≠ mone) (h : ¬ (Float64.finite x ∧ |real64 x| < 1)) :
      Ends (as_if_atanh_cr · x) nan :=
    always fun n => (atanh_special n h).trans (by rw [ite_eq_right o, ite_eq_right m])
  refine total (fun x h => low x ?_ ?_ fun c => outside h.le c.1)
    (low inf (by decide) (by decide) fun c => outside (by decide) c.1)
    (low minf (by decide) (by decide) fun c => outside (by decide) c.1) fun x h => ?_
  · rintro rfl; exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)
  by_cases z : real64 x = 0
  · exact ⟨x, by rw [ite_eq_left ((Fmod.real64_eq_zero x).mp z)], always fun n => atanh_zeros n z⟩
  by_cases o : x = one
  · subst o
    exact ⟨inf, by rw [ite_eq_right (not_zero z), ite_eq_left rfl], always fun n =>
      atanh_special n fun c => absurd c.2 (by rw [LogRound.real64_one]; norm_num)⟩
  by_cases m : x = mone
  · subst m
    exact ⟨minf, by rw [ite_eq_right (not_zero z), ite_eq_right o, ite_eq_left rfl],
      always fun n => atanh_special n fun c => absurd c.2 (by rw [real64_mone]; norm_num)⟩
  by_cases l : 1 < |real64 x|
  · exact ⟨nan, by rw [ite_eq_right (not_zero z), ite_eq_right o, ite_eq_right m, ite_eq_left l],
      low x o m fun c => absurd c.2 l.not_gt⟩
  · have g : |real64 x| < 1 := lt_of_le_of_ne (not_lt.mp l) fun e =>
      (ones e).elim o m
    obtain ⟨n, y, r, e⟩ := atanh_correct h z g
    exact ⟨y, by
      rw [ite_eq_right (not_zero z), ite_eq_right o, ite_eq_right m, ite_eq_right l]; exact r, n, e⟩

/-- The infinities give the roundings of `π/2` and `-π/2`. -/
theorem atan_total :
    OnWords as_if_atan_cr 0x3ff921fb54442d18#64 0xbff921fb54442d18#64 (Odd0 Real.arctan) ∧
      Rounds64 (Real.pi/2) 0x3ff921fb54442d18#64 ∧
      Rounds64 (-(Real.pi/2)) 0xbff921fb54442d18#64 := by
  refine ⟨total (fun x h => always fun n => (atan_special n (outside h.le)).trans ?_)
    (always fun n => (atan_infinite n).1) (always fun n => (atan_infinite n).2.1) fun x h => ?_,
    (atan_infinite 0).2.2⟩
  · rw [ite_eq_right (by rintro rfl; exact absurd h (by decide)),
      ite_eq_right (by rintro rfl; exact absurd h (by decide))]
  by_cases z : real64 x = 0
  · exact ⟨x, by unfold Odd0; rw [ite_eq_left ((Fmod.real64_eq_zero x).mp z)],
      always fun n => atan_zeros n z⟩
  · obtain ⟨n, y, r, e⟩ := atan_correct h z
    exact ⟨y, odd0 z r, n, e⟩

/-- The infinities give 1/2 and -1/2. -/
theorem atanpi_total : OnWords as_if_atanpi_cr 0x3fe0000000000000#64 0xbfe0000000000000#64
    (Odd0 fun v => Real.arctan v / Real.pi) :=
  fives (g := fun v => Real.arctan v / Real.pi) atanpi_every

/-- What `asin` and `asinpi` share. -/
theorem arcsines {f : ℕ → W64 → Option W64} {g : ℝ → ℝ}
    (s : ∀ fuel x, ¬ (Float64.finite x ∧ |real64 x| ≤ 1) → f fuel x = some nan)
    (o : ∀ fuel x, real64 x = 0 → f fuel x = some x)
    (c : ∀ x, Float64.finite x → real64 x ≠ 0 → |real64 x| ≤ 1 →
      ∃ y, Rounds64 (g (real64 x)) y ∧ Ends (f · x) y) :
    OnWords f nan nan fun x y => if mag x = 0 then y = x else if 1 < |real64 x| then y = nan
      else Rounds64 (g (real64 x)) y := by
  refine waves (fun n x h => s n x fun c => h c.1) fun x h => ?_
  by_cases z : real64 x = 0
  · exact ⟨x, by rw [ite_eq_left ((Fmod.real64_eq_zero x).mp z)], always fun n => o n x z⟩
  by_cases l : 1 < |real64 x|
  · exact ⟨nan, by rw [ite_eq_right (not_zero z), ite_eq_left l],
      always fun n => s n x fun c => absurd c.2 (not_le.mpr l)⟩
  · obtain ⟨y, r, e⟩ := c x h z (not_lt.mp l)
    exact ⟨y, by rw [ite_eq_right (not_zero z), ite_eq_right l]; exact r, e⟩

theorem asin_total : OnWords as_if_asin_cr nan nan fun x y =>
    if mag x = 0 then y = x else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arcsin (real64 x)) y :=
  arcsines (fun n _ h => asin_special n h) (fun n _ z => asin_zeros n z) fun _ f z h =>
    let ⟨n, y, r, e⟩ := asin_correct f z h; ⟨y, r, n, e⟩

theorem asinpi_total : OnWords as_if_asinpi_cr nan nan fun x y =>
    if mag x = 0 then y = x else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arcsin (real64 x) / Real.pi) y := by
  refine arcsines (g := fun v => Real.arcsin v / Real.pi) (fun n x h => ?_) (fun n x z => ?_)
    fun _ _ z h => asinpi_correct h z
  · rcases asinpi_every x with ⟨z, -⟩ | ⟨f, -, l, -⟩ | ⟨-, e⟩
    · refine absurd ⟨show x.toNat % 2^63 < 0x7ff0000000000000 by omega, ?_⟩ h
      rw [(Fmod.real64_eq_zero x).mpr z, abs_zero]
      exact zero_le_one
    · exact absurd ⟨f, l⟩ h
    · exact e n
  · rcases asinpi_every x with ⟨-, e⟩ | ⟨-, c, -⟩ | ⟨c | c, -⟩
    · exact e n
    · exact absurd z c
    · have := (Fmod.real64_eq_zero x).mp z
      exact absurd (show x.toNat % 2^63 < 0x7ff0000000000000 by omega) c
    · rw [z, abs_zero] at c; exact absurd c (not_lt.mpr zero_le_one)

/-- What `acos` and `acospi` share. -/
theorem arccosines {f : ℕ → W64 → Option W64} {g : ℝ → ℝ}
    (s : ∀ fuel x, ¬ (Float64.finite x ∧ |real64 x| ≤ 1) → f fuel x = some nan)
    (o : ∀ fuel, f fuel one = some 0#64)
    (c : ∀ x, |real64 x| ≤ 1 → real64 x ≠ 1 → ∃ y, Rounds64 (g (real64 x)) y ∧ Ends (f · x) y) :
    OnWords f nan nan fun x y => if x = one then y = 0#64 else if 1 < |real64 x| then y = nan
      else Rounds64 (g (real64 x)) y := by
  refine waves (fun n x h => s n x fun c => h c.1) fun x h => ?_
  by_cases z : x = one
  · subst z; exact ⟨0#64, by rw [ite_eq_left rfl], always o⟩
  by_cases l : 1 < |real64 x|
  · exact ⟨nan, by rw [ite_eq_right z, ite_eq_left l],
      always fun n => s n x fun c => absurd c.2 (not_le.mpr l)⟩
  · obtain ⟨y, r, e⟩ := c x (not_lt.mp l) fun e => by
      rcases ones (x := x) (by rw [e, abs_one]) with rfl | rfl
      · exact z rfl
      · rw [real64_mone] at e; norm_num at e
    exact ⟨y, by rw [ite_eq_right z, ite_eq_right l]; exact r, e⟩

theorem acos_total : OnWords as_if_acos_cr nan nan fun x y =>
    if x = one then y = 0#64 else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arccos (real64 x)) y :=
  arccosines (fun n _ h => acos_special n h) (fun n => (acos_one n).1) fun _ h z =>
    let ⟨n, y, r, e⟩ := acos_correct h z; ⟨y, r, n, e⟩

theorem acospi_total : OnWords as_if_acospi_cr nan nan fun x y =>
    if x = one then y = 0#64 else if 1 < |real64 x| then y = nan
    else Rounds64 (Real.arccos (real64 x) / Real.pi) y := by
  refine arccosines (g := fun v => Real.arccos v / Real.pi) (fun n x h => ?_) (fun n => ?_)
    fun _ h z => acospi_correct h z
  · rcases acospi_every x with ⟨rfl, -⟩ | ⟨f, -, l, -⟩ | ⟨-, e⟩
    · refine absurd ⟨show mag one < 0x7ff0000000000000 by decide, ?_⟩ h
      rw [LogRound.real64_one, abs_one]
    · exact absurd ⟨f, l⟩ h
    · exact e n
  · rfl

/-- The specification is not empty: `e^(-inf) - 1` is -1 and not -inf. -/
example : ¬ OnWords as_if_expm1_cr inf minf (Odd0 fun v => Real.exp v - 1) := by
  intro h
  obtain ⟨y, a, p⟩ := h minf
  obtain ⟨z, b, q⟩ := expm1_total minf
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at p q
  exact absurd (p.symm.trans ((a.one b).trans q)) (by decide)

/-- The clause for the domain is needed: in Mathlib `arcsin 2` is `π/2`, and `asin 2` is a NaN. -/
example : ¬ OnWords as_if_asin_cr nan nan (Odd0 Real.arcsin) := by
  intro h
  obtain ⟨y, a, p⟩ := h 0x4000000000000000#64
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), Odd0,
    ite_eq_right (by decide)] at p
  have e := a.one (always fun n => asin_special n fun c => absurd c.2 ?_)
  · rw [e] at p
    rcases p.2 with ⟨-, n⟩ | ⟨-, n, -⟩
    · exact absurd n.1 (by decide)
    · exact absurd n (by decide)
  · obtain ⟨-, two⟩ := real64_power (w := 0x4000000000000000#64) (b := 1024) (by decide)
      (by norm_num) (by norm_num)
    rw [two]; norm_num

end AsIfReal.Math64.Total
