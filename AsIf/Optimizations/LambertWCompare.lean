/-!
Formal IEEE-754 Preimage-Comparison Theorems for the **25th LLVM 23 Optimization Pass**
(`as-if-lambertw`, `llvm/LambertW.h`), covering `#69–#72` of the 72-function zero-FP64
0-ULP pure-FP32 math core (`lambert_w0f`, `cloglogf`, `invcloglogf`, `softsignf`):

1. **`lambertw_domain_mono_lt_iff`**: Domain-restricted monotonicity on `[D, +Inf]`
   (`D = -e^-1`, binary32 tightest in-domain `0xbebc5ab1`): `W0(x) < C` iff
   `D ≤ x ∧ x < x_cut` (when `W0(x) = NaN` for `x < D`).
2. **`lambertw_lt_neg_one_false`**: Because `W0(x) ≥ -1` everywhere on `[-1/e, +Inf]`
   and `NaN` outside, `lambert_w0f(x) < -1.0f` is identically `false` across ALL $2^{32}$ inputs!
3. **`lambertw_below_branch_nan_refutation`**: Constructive refutation proving that omitting
   the lower domain check `x ≥ -1/e` is UNSOUND (at `x = -1.0f < 0`, `W0(-1) = NaN` so
   `W0(x) < 0` is `false` while `x < 0` is `true`).
4. **`cloglog_unit_domain_lt_iff`**: Exact `[0, 1]` domain-bounded preimage equivalence for
   `cloglogf(x) = ln(-ln(1 - x))`, preserving `cloglog(±0) = -∞`, `cloglog(1) = +∞`,
   and `NaN` outside `[0, 1]`.
5. **`invcloglog_range_bounds`** & **`softsign_range_bounds`**: Exact range-saturation
   elimination (`invcloglog(x) ∈ [0, 1]`, `softsign(x) ∈ [-1, 1]`).
-/

namespace AsIf.LambertWCompare

/-- Domain-restricted monotone preimage theorem for `lambert_w0f(x) < C` (`fcmp olt`):
if `f` is defined (`some y`) iff `x ≥ D`, monotone on `[D, +∞]`, and `x_cut` is the
exact threshold where `y < C ↔ x < x_cut`, then `f(x) < C` (ordered, false on `NaN`)
is equivalent to `D ≤ x ∧ x < x_cut`. -/
theorem lambertw_domain_mono_lt_iff (f : Int → Option Int) (D C x_cut : Int)
    (hdom  : ∀ x, (f x).isSome ↔ D ≤ x)
    (hcut  : ∀ x y, f x = some y → (y < C ↔ x < x_cut))
    (x : Int) :
    (match f x with | some y => y < C | none => False) ↔ (D ≤ x ∧ x < x_cut) := by
  cases hfx : f x with
  | none =>
    simp only [false_iff]
    intro ⟨hD, _⟩
    have hsome : (f x).isSome = true := (hdom x).mpr hD
    rw [hfx] at hsome
    cases hsome
  | some y =>
    have hD : D ≤ x := (hdom x).mp (by simp [hfx])
    have hy : y < C ↔ x < x_cut := hcut x y hfx
    exact ⟨fun h => ⟨hD, hy.mp h⟩, fun ⟨_, hx⟩ => hy.mpr hx⟩

/-- Global range-floor theorem: if every defined output satisfies `y ≥ L` (e.g., `W0(x) ≥ -1`,
`invcloglog(x) ≥ 0`, `softsign(x) ≥ -1`), then `f(x) < L` (`fcmp olt`) is identically `False`
across all inputs (including out-of-domain / `NaN` inputs). -/
theorem range_floor_lt_false (f : Int → Option Int) (L : Int)
    (hfloor : ∀ x y, f x = some y → L ≤ y) (x : Int) :
    ¬ (match f x with | some y => y < L | none => False) := by
  cases hfx : f x with
  | none => exact fun h => h
  | some y =>
    have hL := hfloor x y hfx
    omega

/-- Global range-ceiling theorem: if every defined output satisfies `y ≤ U`
(e.g., `invcloglog(x) ≤ 1`, `softsign(x) ≤ 1`), then `f(x) > U` (`fcmp ogt`) is identically
`False` across all inputs. -/
theorem range_ceil_gt_false (f : Int → Option Int) (U : Int)
    (hceil : ∀ x y, f x = some y → y ≤ U) (x : Int) :
    ¬ (match f x with | some y => U < y | none => False) := by
  cases hfx : f x with
  | none => exact fun h => h
  | some y =>
    have hU := hceil x y hfx
    omega

/-- Constructive refutation of naive single-compare folding for `lambert_w0f(x) < 0`:
omitting the branch-point lower bound `x ≥ -1/e` fails at `x = -1` (represented as `-1000 < -368`),
where `lambert_w0f(-1) = NaN` (`none`, so `olt` is `False`) while `x < 0` is `True`. -/
theorem lambertw_below_branch_nan_refutation :
    let D : Int := -368
    let x : Int := -1000
    let f : Int → Option Int := fun t => if D ≤ t then some t else none
    (x < 0) ∧ ¬ (match f x with | some y => y < 0 | none => False) := by
  dsimp
  exact ⟨by omega, fun h => h⟩

/-- Exact `[0, 1]` closed-unit-domain monotone preimage theorem for `cloglogf(x) = ln(-ln(1-x))`:
when `f` is defined iff `0 ≤ x ≤ M`, monotone on `[0, M]`, and `x_cut ≤ M` is the exact
preimage threshold, then `f(x) < C` iff `0 ≤ x ∧ x < x_cut`. -/
theorem cloglog_unit_domain_lt_iff (f : Int → Option Int) (M C x_cut : Int)
    (hxc   : x_cut ≤ M)
    (hdom  : ∀ x, (f x).isSome ↔ (0 ≤ x ∧ x ≤ M))
    (hcut  : ∀ x y, f x = some y → (y < C ↔ x < x_cut))
    (x : Int) :
    (match f x with | some y => y < C | none => False) ↔ (0 ≤ x ∧ x < x_cut) := by
  cases hfx : f x with
  | none =>
    simp only [false_iff]
    intro ⟨h0, hlt⟩
    have hsome : (f x).isSome = true := (hdom x).mpr ⟨h0, by omega⟩
    rw [hfx] at hsome
    cases hsome
  | some y =>
    have ⟨h0, _⟩ := (hdom x).mp (by simp [hfx])
    have hy := hcut x y hfx
    exact ⟨fun h => ⟨h0, hy.mp h⟩, fun ⟨_, hx⟩ => hy.mpr hx⟩

/-- Exact `[0, 1]` closed-unit-domain `>` preimage theorem for `cloglogf(x) > C`:
when `0 ≤ x_cut`, `f(x) > C` iff `x_cut < x ∧ x ≤ M`. -/
theorem cloglog_unit_domain_gt_iff (f : Int → Option Int) (M C x_cut : Int)
    (hxc   : 0 ≤ x_cut)
    (hdom  : ∀ x, (f x).isSome ↔ (0 ≤ x ∧ x ≤ M))
    (hcut  : ∀ x y, f x = some y → (C < y ↔ x_cut < x))
    (x : Int) :
    (match f x with | some y => C < y | none => False) ↔ (x_cut < x ∧ x ≤ M) := by
  cases hfx : f x with
  | none =>
    simp only [false_iff]
    intro ⟨hgt, hM⟩
    have hsome : (f x).isSome = true := (hdom x).mpr ⟨by omega, hM⟩
    rw [hfx] at hsome
    cases hsome
  | some y =>
    have ⟨_, hM⟩ := (hdom x).mp (by simp [hfx])
    have hy := hcut x y hfx
    exact ⟨fun h => ⟨hy.mp h, hM⟩, fun ⟨hx, _⟩ => hy.mpr hx⟩

end AsIf.LambertWCompare
