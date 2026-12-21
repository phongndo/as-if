import AsIf.Optimizations.Residual3
import AsIf.Float.TwoSum

/-!
Compare X + Y + Z with B using independent nearest-even roundings of
X + Y and B − Z. Different rounded values decide the order. On equality,
compare the two exact low parts. Only X and Y need a compare-exchange
for FastTwoSum. Knuth TwoSum needs no ordering at all.

For binary32 norm comparisons, the inputs to this test are three exact
binary64 squares and an exact squared midpoint. The integer grid counts
units of the least subnormal and identifies both signs of zero. The
observable results are ordered comparisons, excluding exception flags.
-/

namespace AsIf.SplitNorm

open Grid Format Hypot EFT
open Residual3 (rn square cutoff sum32)

variable {f : Format} {x : Int} {X Y Z B : Nat} {T D : Int}

/-- Distinct rounded values preserve both comparisons. -/
theorem distinct (f : Format) {a b : Int} (hne : rn f a ≠ rn f b) :
    (rn f a < rn f b ↔ a < b) ∧ (rn f a ≤ rn f b ↔ a ≤ b) := by
  have mono {u v : Int} (h : u ≤ v) : rn f u ≤ rn f v :=
    Ordered.integer_mono f (Ordered.rounded_mono f (by decide) h)
  have ne : a ≠ b := fun h => hne (congrArg (rn f) h)
  rcases Int.le_total a b with h | h
  · have := mono h
    omega
  · have := mono h
    omega

/-- Connect signed grid rounding to the finite error-free transform model. -/
private theorem rn_spec (h : x.natAbs ≤ value f.n f.last) : RN f x (rn f x) := by
  have he := f.endpoint
  have hl : round f 1 (value f.n f.last) = f.last := by
    simpa using round_exact f (by decide : 0 < 1) (show f.last ≤ f.inf by omega)
  have hle := round_mono f (by decide : 0 < 1) (by decide : 0 < 1)
    (Nat.mul_le_mul_left 1 h)
  rw [hl] at hle
  have hf : round f 1 x.natAbs < f.inf := by omega
  unfold rn Ordered.rounded
  rw [Ordered.integer_signed f _ (Nat.le_of_lt hf)]
  simp only [decide_eq_true_eq]
  split
  · exact ⟨hf, by simp, by omega, by omega⟩
  · refine ⟨hf, rfl, by omega, ?_⟩
    intro hx
    have hz : round f 1 0 = 0 := by
      simpa [value] using round_exact f (by decide : 0 < 1) (Nat.zero_le f.inf)
    simp [show x = 0 by omega, hz, value]

private theorem rn_exact (h : Fits f x) : rn f x = x :=
  (rn_spec h.bound).exact h

private theorem rn_sub {a b : Int} (ha : Fits f a) (hb : Fits f b)
    (pa : 0 ≤ a) (pb : 0 ≤ b) : RN f (a-b) (rn f (a-b)) := by
  have := ha.bound
  have := hb.bound
  apply rn_spec
  unfold last
  omega

/-- The low part of the difference when the two rounded results agree. -/
def correction (f : Format) (B Z : Nat) (D : Int) : Int :=
  rn f (rn f (↑B - D) - ↑Z)

/-- A nonnegative D implies Z ≤ B, even when D = 0. FastTwoSum on
B and −Z then makes both subtractions in the correction exact. -/
theorem correction_exact (hB : Fits f ↑B) (hZ : Fits f ↑Z)
    (hD : RN f (↑B - ↑Z) D) (hd : 0 ≤ D) :
    rn f (↑B - D) = ↑B - D ∧ D + correction f B Z D = ↑B - ↑Z := by
  rw [Int.sub_eq_add_neg] at hD
  have hz : Z ≤ B := by
    apply Nat.le_of_not_gt
    intro h
    have := hD.neg (by omega)
    have := hD.cancel hB hZ.neg (by omega) (by omega)
    omega
  have fp := (hD.difference hB hZ.neg (by omega)).neg
  rw [Int.neg_sub] at fp
  have fc := hD.residual hB hZ.neg
  rw [show (↑B : Int) + -↑Z - D = ↑B - D - ↑Z by omega] at fc
  unfold correction
  rw [rn_exact fp, rn_exact fc]
  omega

/-- The two ways to recover the low part of the first sum. -/
inductive Method where
  | knuth
  | fast

def pairError (m : Method) (f : Format) (X Y : Nat) (T : Int) : Int :=
  match m with
  | .knuth =>
    let v := rn f (T - ↑X)
    let p := rn f (T - v)
    let u := rn f (↑X - p)
    let w := rn f (↑Y - v)
    rn f (u + w)
  | .fast => rn f (↑(min X Y) - rn f (T - ↑(max X Y)))

private theorem fast_error (hX : Fits f ↑X) (hY : Fits f ↑Y)
    (hT : RN f (↑X + ↑Y) T) (h : Y ≤ X) :
    T + rn f (↑Y - rn f (T - ↑X)) = ↑X + ↑Y := by
  rw [rn_exact (hT.difference hX hY h),
    show (↑Y : Int) - (T - ↑X) = ↑X + ↑Y - T by omega,
    rn_exact (hT.residual hX hY)]
  omega

/-- No ordering assumption on X and Y. The first subtraction in Knuth
TwoSum stays finite since both T and X are nonnegative and finite. -/
theorem pairError_exact (m : Method) (prec : 4 ≤ f.n)
    (hX : Fits f ↑X) (hY : Fits f ↑Y) (hT : RN f (↑X + ↑Y) T) :
    T + pairError m f X Y T = ↑X + ↑Y := by
  cases m with
  | knuth =>
    have hv := rn_sub hT.fits hX (hT.pos (by omega)) (by omega)
    obtain ⟨fp, fu, fw⟩ := components prec hX hY hT hv
    let v := rn f (T - ↑X)
    simp only [pairError, rn_exact fp, rn_exact fu, rn_exact fw]
    rw [show (↑X : Int) - (T - v) + (↑Y - v) = ↑X + ↑Y - T by omega,
      rn_exact (hT.residual hX hY)]
    omega
  | fast =>
    simp only [pairError]
    rcases Nat.le_total Y X with h | h
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]
      exact fast_error hX hY hT h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, Int.add_comm (↑X : Int) ↑Y]
      rw [Int.add_comm] at hT
      exact fast_error hY hX hT h

/-- Strict and inclusive tests share the same result whenever T ≠ D. -/
def compareSum (m : Method) (f : Format) (X Y Z B : Nat) (strict : Bool) : Bool :=
  let T := rn f (↑X + ↑Y)
  let D := rn f (↑B - ↑Z)
  if T = D then
    let R := pairError m f X Y T
    let C := correction f B Z D
    if strict then decide (R < C) else decide (R ≤ C)
  else decide (T < D)

/-- All four inputs are nonnegative finite grid points. The full sum
can exceed the format's range. Only X + Y needs an upper bound. -/
theorem compare_exact (m : Method) (prec : 4 ≤ f.n)
    (hX : Fits f ↑X) (hY : Fits f ↑Y) (hZ : Fits f ↑Z) (hB : Fits f ↑B)
    (hs : X + Y ≤ value f.n f.last) :
    (compareSum m f X Y Z B true = true ↔ X + Y + Z < B) ∧
    (compareSum m f X Y Z B false = true ↔ X + Y + Z ≤ B) := by
  have hT : RN f (↑X + ↑Y) (rn f (↑X + ↑Y)) := rn_spec (by omega)
  have hD := rn_sub hB hZ (by omega) (by omega)
  simp only [compareSum, ↓reduceIte, Bool.false_eq_true]
  split
  · rename_i heq
    have ht := hT.pos (by omega)
    have hc := (correction_exact hB hZ hD (by omega)).2
    have hr := pairError_exact m prec hX hY hT
    simp only [decide_eq_true_eq]
    omega
  · rename_i hne
    have := distinct f hne
    simp only [decide_eq_true_eq]
    omega

/-! ### Binary32 squared midpoints and ordered comparisons -/

private theorem square_fits {a : Nat} (ha : a < binary32.inf) :
    Fits binary64 ↑(square a) := by
  have h := Residual3.square_exact ha
  exact ⟨_, h.2.1, h.2.2⟩

private theorem pair_bound {a b : Nat} (ha : a < binary32.inf) (hb : b < binary32.inf) :
    square a + square b ≤ value binary64.n binary64.last := by
  have le {i : Nat} (hi : i < binary32.inf) : square i ≤ square binary32.last := by
    have he := binary32.endpoint
    have h := monotone binary32.nt (show i ≤ binary32.last by omega)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  exact Nat.le_trans (Nat.add_le_add (le ha) (le hb)) (by decide +kernel)

/-- Any three finite binary32 magnitudes in any order and any finite
nonnegative binary64 threshold, in units of the least binary64 subnormal. -/
theorem compare_three (m : Method) {a b c : Nat} (ha : a < binary32.inf)
    (hb : b < binary32.inf) (hc : c < binary32.inf) (hB : Fits binary64 ↑B) :
    let X := square a
    let Y := square b
    let Z := square c
    (compareSum m binary64 X Y Z B true = true ↔ X + Y + Z < B) ∧
    (compareSum m binary64 X Y Z B false = true ↔ X + Y + Z ≤ B) :=
  compare_exact m (by decide) (square_fits ha) (square_fits hb) (square_fits hc)
    hB (pair_bound ha hb)

set_option exponentiation.threshold 1024 in
/-- Both comparisons against the exact squared midpoint, including the
subnormal cells and the boundary between the largest finite value and
its virtual successor. -/
theorem midpoint_compare (m : Method) {a b c i : Nat} (ha : a < binary32.inf)
    (hb : b < binary32.inf) (hc : c < binary32.inf) (hi : i < binary32.inf) :
    let cmp := compareSum m binary64 (square a) (square b) (square c) (cutoff i)
    (cmp true = true ↔ 4 * sum32 a b c < midpoint4 binary32.n i) ∧
    (cmp false = true ↔ 4 * sum32 a b c ≤ midpoint4 binary32.n i) := by
  have h := compare_three m ha hb hc (B := cutoff i) (Residual3.cutoff_exact hi)
  have hs : square a + square b + square c = 4 * sum32 a b c * 2^774 := by
    unfold square sum32
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm 4, Nat.mul_assoc]
  have hp : 0 < 2^774 := Nat.pow_pos (by decide)
  have le {u v : Nat} : u * 2^774 ≤ v * 2^774 ↔ u ≤ v :=
    ⟨fun h => Nat.le_of_mul_le_mul_right h hp, Nat.mul_le_mul_right _⟩
  dsimp only at h
  rw [hs, cutoff, Nat.mul_lt_mul_right hp, le] at h
  exact h

/-! ### Constructing the binary64 operands -/

/-- Widen a binary32 magnitude to binary64. -/
def widen (i : Nat) : Nat :=
  round binary64 1 (value binary32.n i * 2^HypotExact.f32ToF64Shift)

/-- Square a binary64 magnitude using nearest-even multiplication. -/
def sq64 (u : Nat) : Nat :=
  round binary64 (2^binary64.q) (value binary64.n u ^ 2)

/-- The binary64 word for half a binary32 spacing. The smallest spacing
is 2^(-149), so half that spacing uses binary64 exponent field 873.
Clamp the binary32 exponent field to one before adding 872. -/
def halfUlpCode (i : Nat) : Nat :=
  (max (i / binary32.n) 1 + 872) * binary64.n

def midpointCode (i : Nat) : Nat :=
  round binary64 1 (value binary64.n (widen i) + value binary64.n (halfUlpCode i))

def cutoffCode (i : Nat) : Nat := sq64 (midpointCode i)

set_option exponentiation.threshold 1024 in
private theorem halfUlpCode_exact {i : Nat} (hi : i < binary32.inf) :
    halfUlpCode i < binary64.inf ∧
    value binary64.n (halfUlpCode i) = spacing binary32.n i * 2^924 := by
  let e := i / binary32.n - 1
  have hdiv : i / binary32.n < 255 := (Nat.div_lt_iff_lt_mul binary32.nt).mpr hi
  have hs : halfUlpCode i = binary64.n * (e + 873) := by
    unfold halfUlpCode
    rw [Nat.mul_comm, show max (i / binary32.n) 1 + 872 = e + 873 by omega]
  rw [hs]
  constructor
  · change 2^52 * (e+873) < 2047 * 2^52
    omega
  · rw [value, spacing, Nat.mul_div_cancel_left _ binary64.nt,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _), ite_eq_right (by omega), Nat.add_zero]
    change 2^52 * 2^(e+873-1) = 2^e * 2^924
    rw [← Nat.pow_add, ← Nat.pow_add, show 52 + (e+873-1) = e+924 by omega]

set_option exponentiation.threshold 2048 in
/-- Widen the lower endpoint, add half a spacing and square. Every stage
is finite and exact even when the upper endpoint is virtual. -/
theorem cutoffCode_exact {i : Nat} (hi : i < binary32.inf) :
    widen i < binary64.inf ∧ halfUlpCode i < binary64.inf ∧
    midpointCode i < binary64.inf ∧ cutoffCode i < binary64.inf ∧
    value binary64.n (midpointCode i) =
      (value binary32.n i + value binary32.n (i+1)) * 2^924 ∧
    value binary64.n (cutoffCode i) = cutoff i := by
  obtain ⟨u, hu, ru, vu⟩ := HypotExact.widen_f32_exact hi
  change widen i = u at ru
  obtain ⟨hs, vs⟩ := halfUlpCode_exact hi
  obtain ⟨M, E, hM, hE, parts⟩ := HypotExact.f32_midpoint_parts hi
  obtain ⟨m, hm, vm⟩ := HypotExact.exact_binary64
    (show 2*M+1 < 2^53 by omega) (show E + 924 ≤ 2045 by omega)
  rw [Nat.pow_add, ← Nat.mul_assoc, ← parts] at vm
  have sum : value binary64.n u + value binary64.n (halfUlpCode i) =
      value binary64.n m := by
    rw [vu, vs, vm, step binary32.nt,
      show 2^HypotExact.f32ToF64Shift = 2 * 2^924 from rfl,
      ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_two, Nat.add_assoc]
  have rm : midpointCode i = m := by
    rw [midpointCode, ru, sum]
    simpa using round_exact binary64 (by decide : 0 < 1) (Nat.le_of_lt hm)
  obtain ⟨t, ht, vt⟩ := Residual3.cutoff_exact hi
  have sq : value binary64.n m ^ 2 = 2^binary64.q * value binary64.n t := by
    rw [vm, Nat.mul_pow, vt, cutoff, midpoint4, Nat.mul_left_comm (2^binary64.q),
      ← Nat.pow_mul, ← Nat.pow_add, show 924*2 = binary64.q + 774 from rfl]
  have rt : cutoffCode i = t := by
    rw [cutoffCode, sq64, rm, sq, round_exact binary64 (Nat.pow_pos (by decide)) (Nat.le_of_lt ht)]
  rw [ru, rm, rt]
  exact ⟨hu, hs, hm, ht, vm, vt⟩

/-- The lower endpoint wins an exact tie precisely when it is even. -/
def below (m : Method) (a b c i : Nat) : Bool :=
  let X := fun j => value binary64.n (sq64 (widen j))
  compareSum m binary64 (X a) (X b) (X c) (value binary64.n (cutoffCode i)) (decide (i % 2 = 1))

theorem mag_le_iff (m : Method) {a b c i : Nat} (ha : a < binary32.inf)
    (hb : b < binary32.inf) (hc : c < binary32.inf) (hi : i < binary32.inf) :
    mag binary32 (sum32 a b c) ≤ i ↔ below m a b c i = true := by
  have h := midpoint_compare m ha hb hc hi
  rw [← Nat.not_lt, (mag_correct binary32 _).2 i hi]
  have sq {j : Nat} (hj : j < binary32.inf) :
      value binary64.n (sq64 (widen j)) = square j := (Residual3.square_exact hj).2.2
  obtain ⟨_, _, _, _, _, vt⟩ := cutoffCode_exact hi
  simp only [AboveSq, below, sq ha, sq hb, sq hc, vt]
  by_cases ho : i % 2 = 1
  · rw [decide_eq_true ho, h.1]
    omega
  · rw [decide_eq_false ho, h.2]
    omega

/-- Compare with an inclusive ordered key. An infinity input takes
precedence over NaNs. A finite triple can overflow to positive infinity. -/
def atMost (m : Method) (x y z k : Nat) : Bool :=
  let a := x % binary32.sign
  let b := y % binary32.sign
  let c := z % binary32.sign
  if a = binary32.inf ∨ b = binary32.inf ∨ c = binary32.inf then
    decide (Ordered.top binary32 ≤ k)
  else if binary32.inf < a ∨ binary32.inf < b ∨ binary32.inf < c then false
  else if k < Ordered.zero binary32 then false
  else if Ordered.top binary32 ≤ k then true
  else below m a b c (k - Ordered.zero binary32)

private theorem atMost_iff (m : Method) {nan : Nat}
    (hn : binary32.inf < nan % binary32.sign) (x y z k : Nat) :
    let w := Ordered.word binary32 (hypot3 binary32 nan x y z)
    atMost m x y z k = true ↔ 0 < w ∧ w ≤ k := by
  have hp : 0 < Ordered.zero binary32 := Nat.succ_pos _
  have ht : Ordered.top binary32 = Ordered.zero binary32 + binary32.inf := by
    unfold Ordered.top Ordered.zero
    omega
  simp only [atMost, word_hypot3 hn]
  generalize x % binary32.sign = a
  generalize y % binary32.sign = b
  generalize z % binary32.sign = c
  split
  · rw [decide_eq_true_eq]
    omega
  split
  · simp
  have ha : a < binary32.inf := by omega
  have hb : b < binary32.inf := by omega
  have hc : c < binary32.inf := by omega
  have hm := (mag_correct binary32 (sum32 a b c)).1
  unfold sum32 at hm
  split
  · simp only [Bool.false_eq_true, false_iff]
    omega
  split
  · simp only [true_iff]
    omega
  rw [← mag_le_iff m ha hb hc (by omega)]
  unfold sum32
  omega

/-- All binary32 inputs and threshold words, including both zero signs,
infinities and NaNs. Subtracting one from the threshold key implements
the strict comparison. Key zero rejects every ordered result. -/
theorem hypot3_words (m : Method) {nan : Nat} (hn : binary32.inf < nan % binary32.sign)
    (x y z r : Nat) :
    let H := hypot3 binary32 nan x y z
    let k := Ordered.word binary32 r
    Ordered.ordLt binary32 H r = atMost m x y z (k-1) ∧
    Ordered.ordLe binary32 H r = atMost m x y z k := by
  dsimp only
  rw [and_congr Bool.eq_iff_iff Bool.eq_iff_iff]
  simp only [Ordered.ordLt, Ordered.ordLe, decide_eq_true_eq, atMost_iff m hn, and_true]
  omega

end AsIf.SplitNorm
