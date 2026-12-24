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
import AsIfReal.Math64.Sin
import AsIfReal.Math64.Cos
import AsIfReal.Math64.Sinpi
import AsIfReal.Math64.Cbrt
import AsIfReal.Math64.Rsqrt
import AsIfReal.Math64.Fmod

/-!
One statement for each function of one binary64 word, for all 2⁶⁴ words. The specification is a
chain of `if`s, so no word can be left out. It follows from the theorems of each function, and adds
no fact about the programs: the limits of those theorems hold here too. No bound on the number of
steps is proved.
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

/-! `sin`, `cos`, `sinpi`, `cospi`: the NaN for infinities and NaNs -/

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

/-- The specification is not empty: `e^(-inf) - 1` is -1 and not -inf. -/
example : ¬ OnWords as_if_expm1_cr inf minf (Odd0 fun v => Real.exp v - 1) := by
  intro h
  obtain ⟨y, a, p⟩ := h minf
  obtain ⟨z, b, q⟩ := expm1_total minf
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at p q
  exact absurd (p.symm.trans ((a.one b).trans q)) (by decide)

end AsIfReal.Math64.Total
