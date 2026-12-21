import AsIf.Optimizations.HypotExact

/-!
Two signed, nearest-even binary64 subtractions suffice to compare a sum
of three exact binary32 squares with a squared rounding midpoint. Work in
units of the least binary64 subnormal. The tail may be an exact integer
sum that is itself unrepresentable. A negative residual stays negative,
including when all remaining squares are zero.

The arithmetic is the integer grid model. Only the comparison is observed.
No exception flags, NaN payloads, machine instructions or ABI are modeled.
-/

namespace AsIf.Residual3

open Grid Format Hypot HypotExact

/-- Signed grid rounding with denominator one. At an overflow code
this projects the virtual grid endpoint. Both subtractions in the
binary32 comparison are finite, as proved by `residuals_finite`. -/
def rn (f : Format) (z : Int) : Int :=
  Ordered.integer f (Ordered.rounded f 1 z)

/-- The signed value has a finite magnitude code. -/
def Fits (f : Format) (z : Int) : Prop :=
  ∃ b < f.inf, value f.n b = z.natAbs

private theorem rn_eq (f : Format) (z : Int) :
    rn f z = if z < 0 then -↑(value f.n (round f 1 z.natAbs))
      else ↑(value f.n (round f 1 z.natAbs)) := by
  unfold rn Ordered.rounded
  rw [Ordered.integer_signed f _ (round_correct f (by decide : 0 < 1) z.natAbs).1]
  simp only [decide_eq_true_eq]

private theorem rn_mono (f : Format) {x y : Int} (h : x ≤ y) :
    rn f x ≤ rn f y :=
  Ordered.integer_mono f (Ordered.rounded_mono f (by decide) h)

private theorem rn_exact (f : Format) {b : Nat} (hb : b ≤ f.inf) :
    rn f ↑(value f.n b) = ↑(value f.n b) := by
  have h : round f 1 (value f.n b) = b := by
    simpa using round_exact f (by decide : 0 < 1) hb
  simp [rn_eq, h]
  omega

private theorem rn_neg (f : Format) {x : Int} (h : x < 0) : rn f x < 0 := by
  have hv : value f.n 1 = 1 := by
    have h1 : 1 < f.n := f.precision
    simp [value, spacing, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]
  have hr : round f 1 1 = 1 := by
    simpa [hv] using round_exact f (by decide : 0 < 1) f.pos
  have hneg : rn f (-1) = -1 := by simp [rn_eq, hr, hv]
  have := rn_mono f (show x ≤ -1 by omega)
  omega

private theorem round_le (f : Format) {z : Int} {b : Nat} (hb : b ≤ f.inf)
    (h : z.natAbs ≤ value f.n b) : round f 1 z.natAbs ≤ b := by
  have h₁ := round_mono f (by decide : 0 < 1) (by decide : 0 < 1)
    (Nat.mul_le_mul_left 1 h)
  simpa [show round f 1 (value f.n b) = b by
    simpa using round_exact f (by decide : 0 < 1) hb] using h₁

private theorem rn_fits (f : Format) {z : Int}
    (h : z.natAbs ≤ value f.n f.last) :
    round f 1 z.natAbs < f.inf ∧ Fits f (rn f z) := by
  have ht := f.endpoint
  have hr := round_le f (show f.last ≤ f.inf by omega) h
  refine ⟨by omega, round f 1 z.natAbs, by omega, ?_⟩
  rw [rn_eq]
  split <;> simp

/-- The nonnegative part of a finite grid point minus a multiple of
`2^E` is exact below the first binade with spacing greater than `2^E`. -/
theorem difference_exact (f : Format) {b X E : Nat} (hb : b < f.inf)
    (hX : 2^E ∣ X) (hd : value f.n b - X < 2*f.n * 2^E) :
    ∃ k < f.inf, value f.n k = value f.n b - X := by
  let e := b / f.n - 1
  let s := min e E
  have dv : 2^s ∣ value f.n b :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_left e E)) (Nat.dvd_mul_left _ _)
  have dx : 2^s ∣ X :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.min_le_right e E)) hX
  obtain ⟨m, hm⟩ := Nat.dvd_sub dv dx
  have hm' : m * 2^s = value f.n b - X := by rw [Nat.mul_comm, ← hm]
  have hsmall : value f.n b - X < 2*f.n * 2^s := by
    by_cases h : e ≤ E
    · rw [show s = e from Nat.min_eq_left h]
      apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      unfold value
      apply Nat.mul_lt_mul_of_pos_right _ (spacing_pos f.n b)
      have := Nat.mod_lt b f.nt
      split <;> omega
    · rw [show s = E from Nat.min_eq_right (by omega)]
      exact hd
  rw [← hm'] at hsmall
  have hbound : m * 2^s ≤ value f.n (f.inf - 1) := by
    rw [hm']
    exact Nat.le_trans (Nat.sub_le _ _) (monotone f.nt (by omega))
  obtain ⟨k, hk, hv⟩ := EFT.exists_code_of_mant f
    (Nat.lt_of_mul_lt_mul_right hsmall) hbound
  exact ⟨k, hk, hv.trans hm'⟩

/-- For a nonnegative tail smaller than `2*f.n * 2^E`, neither comparison
can change under signed nearest-even rounding of `B-X`. A coarse residual
is bounded below by the exactly representable cutoff. -/
theorem residual_compare (f : Format) {B : Int} {X T E : Nat}
    (hB : Fits f B) (hX : 2^E ∣ X) (hT : T < 2*f.n * 2^E) :
    (↑T < rn f (B - ↑X) ↔ ↑(X + T) < B) ∧
    (↑T ≤ rn f (B - ↑X) ↔ ↑(X + T) ≤ B) := by
  by_cases hneg : B - ↑X < 0
  · have := rn_neg f hneg
    omega
  obtain ⟨b, hb, hv⟩ := hB
  have heq : B - ↑X = ↑(value f.n b - X) := by omega
  rw [heq]
  by_cases h : value f.n b - X < 2*f.n * 2^E
  · obtain ⟨k, hk, hvk⟩ := difference_exact f hb hX h
    rw [← hvk, rn_exact f (Nat.le_of_lt hk)]
    omega
  · have hcut : f.n * 2^(E+1) = 2*f.n * 2^E := by
      rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm f.n]
    have hbound : f.n * 2^(E+1) ≤ value f.n (f.inf-1) := by
      rw [hcut]
      exact Nat.le_trans (by omega : 2*f.n * 2^E ≤ value f.n b)
        (monotone f.nt (by omega))
    obtain ⟨k, hk, hvk⟩ := EFT.exists_code_of_mant f (by have := f.nt; omega) hbound
    rw [hcut] at hvk
    have hle := rn_mono f (show (↑(value f.n k) : Int) ≤ ↑(value f.n b - X) by omega)
    rw [rn_exact f (Nat.le_of_lt hk)] at hle
    omega

/-- The strict tail bound cannot be relaxed to equality in general.
At this first coarser spacing the exact difference lies halfway between
two codes. The even lower endpoint turns a strict comparison into a tie. -/
theorem residual_boundary {E : Nat} (hE : E ≤ 2044) :
    let T := 2*binary64.n * 2^E
    ∃ b < binary64.inf, 2^E + T < value binary64.n b ∧
      rn binary64 (↑(value binary64.n b) - ↑(2^E : Nat)) = ↑T := by
  let i := binary64.n * (E + 2)
  have hi : i + 1 < binary64.inf := by
    change 2^52 * (E+2) + 1 < 2047 * 2^52
    omega
  have he : i / binary64.n = E+2 := Nat.mul_div_cancel_left _ binary64.nt
  have hm : i % binary64.n = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
  have heven : i % 2 = 0 := by change 2^52 * (E+2) % 2 = 0; omega
  have hs : spacing binary64.n i = 2^(E+1) := by rw [spacing, he, show E+2-1 = E+1 by omega]
  have hv : value binary64.n i = 2*binary64.n * 2^E := by
    rw [value, he, ite_eq_right (by omega), hm, Nat.add_zero, hs, Nat.pow_succ',
      ← Nat.mul_assoc, Nat.mul_comm binary64.n]
  have hstep := step binary64.nt i
  rw [hs, Nat.pow_succ'] at hstep
  have hp : 0 < 2^E := Nat.pow_pos (by decide)
  have hr : round binary64 1 (value binary64.n i + 2^E) = i := by
    have lo := round_mono binary64 (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left 1 (Nat.le_add_right (value binary64.n i) (2^E)))
    have heq : round binary64 1 (value binary64.n i) = i := by
      simpa using round_exact binary64 (by decide : 0 < 1)
        (show i ≤ binary64.inf by omega)
    rw [heq] at lo
    have hi' := (round_correct binary64 (by decide : 0 < 1)
      (value binary64.n i + 2^E)).2 i (by omega)
    unfold Above at hi'
    omega
  refine ⟨i+1, hi, by omega, ?_⟩
  rw [show (↑(value binary64.n (i+1)) : Int) - ↑(2^E : Nat) =
    ↑(value binary64.n i + 2^E) by omega]
  rw [rn_eq, ite_eq_right (by omega), Int.natAbs_natCast, hr, hv]

/-! ### Binary32 squares in binary64 units -/

set_option exponentiation.threshold 2048

/-- Squaring a binary32 magnitude changes the unit to `2^(-298)`.
Each such unit contains `2^(1074-298)` binary64 units. -/
def square (a : Nat) : Nat := value binary32.n a ^ 2 * 2^776

/-- The squared halfway value above magnitude code `i`, in the same
units. The extra factor of four is in `midpoint4`. -/
def cutoff (i : Nat) : Nat := midpoint4 binary32.n i * 2^774

/-- Widening and then multiplying gives exactly `square a`. -/
theorem square_exact {a : Nat} (ha : a < binary32.inf) :
    let u := round binary64 1 (value binary32.n a * 2^f32ToF64Shift)
    let p := round binary64 (2^binary64.q) (value binary64.n u ^ 2)
    u < binary64.inf ∧ p < binary64.inf ∧ value binary64.n p = square a := by
  obtain ⟨u, hu, hru, hvu⟩ := widen_f32_exact ha
  obtain ⟨p, hp, hrp, hvp⟩ := widen_f32_sq_exact ha
  dsimp only
  rw [hru, hvu, hrp]
  refine ⟨hu, hp, Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 2)
    (n := binary64.q)) ?_⟩
  rw [hvp, Nat.mul_pow, square, Nat.mul_assoc]
  rfl

/-- All cutoffs are exact, including the one between the largest finite
number and its virtual successor. -/
theorem cutoff_exact {i : Nat} (hi : i < binary32.inf) :
    ∃ t < binary64.inf, value binary64.n t = cutoff i := by
  obtain ⟨t, ht, hv⟩ := midpoint_square hi
  refine ⟨t, ht, Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 2)
    (n := binary64.q)) (Nat.mul_left_cancel (by decide : 0 < 4) ?_)⟩
  rw [hv, cutoff, Nat.mul_assoc, Nat.mul_left_comm 4]
  rfl

private theorem square_shape {a : Nat} (ha : a < binary32.inf) :
    ∃ E ≤ 1282, 2^E ∣ square a ∧ square a < 2^48 * 2^E := by
  let m := (if a / binary32.n = 0 then 0 else binary32.n) + a % binary32.n
  let e := a / binary32.n - 1
  have hm : m < 2^24 := by
    have hmod := Nat.mod_lt a binary32.nt
    have hn : binary32.n = 2^23 := rfl
    dsimp only [m]
    split <;> omega
  have he : e ≤ 253 := by
    have hdiv : a / binary32.n < 255 := (Nat.div_lt_iff_lt_mul binary32.nt).mpr ha
    dsimp only [e]
    omega
  have hv : value binary32.n a = m * 2^e := rfl
  refine ⟨e*2 + 776, by omega, ?_⟩
  rw [square, hv, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add]
  refine ⟨Nat.dvd_mul_left _ _, Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos (by decide))⟩
  rw [Nat.pow_two, show (48 : Nat) = 24+24 by decide, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hm hm

/-- For a square with a 48-bit significand the tail may be up to
32 times the square. This includes two zero terms. -/
theorem square_residual_compare {B : Int} {a T : Nat}
    (hB : Fits binary64 B) (ha : a < binary32.inf) (hT : T ≤ 32 * square a) :
    (↑T < rn binary64 (B - ↑(square a)) ↔ ↑(square a + T) < B) ∧
    (↑T ≤ rn binary64 (B - ↑(square a)) ↔ ↑(square a + T) ≤ B) := by
  obtain ⟨E, _, hd, hlt⟩ := square_shape ha
  apply residual_compare binary64 hB hd
  have h := Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 32)
  rw [← Nat.mul_assoc 32 (2^48)] at h
  exact Nat.lt_of_le_of_lt hT h

private theorem square_bound {a : Nat} (ha : a < binary32.inf) :
    square a < 2^1330 := by
  obtain ⟨E, hE, _, h⟩ := square_shape ha
  rw [← Nat.pow_add] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

private theorem pair_bound {a b : Nat} (ha : a < binary32.inf) (hb : b < binary32.inf) :
    square a + square b ≤ value binary64.n binary64.last := by
  have := square_bound ha
  have := square_bound hb
  have hmax : 2^1331 ≤ value binary64.n binary64.last := by decide
  omega

private theorem rn_signed_exact (f : Format) {z : Int} (hz : Fits f z) : rn f z = z := by
  obtain ⟨b, hb, hv⟩ := hz
  have h : round f 1 (value f.n b) = b := by
    simpa using round_exact f (by decide : 0 < 1) (Nat.le_of_lt hb)
  rw [rn_eq, ← hv, h]
  split <;> omega

private theorem two_finite (f : Format) {X Y t : Nat} (ht : t < f.inf)
    (hX : Fits f (-↑X)) (hp : X + Y ≤ value f.n f.last) :
    let d := (↑(value f.n t) : Int) - ↑X
    let e := rn f d - ↑Y
    round f 1 d.natAbs < f.inf ∧ round f 1 e.natAbs < f.inf ∧
      Fits f (rn f d) ∧ Fits f (rn f e) := by
  let d := (↑(value f.n t) : Int) - ↑X
  have he := f.endpoint
  have hlast : f.last ≤ f.inf := by omega
  have hv := monotone f.nt (show t ≤ f.last by omega)
  have hd : d.natAbs ≤ value f.n f.last := by omega
  obtain ⟨hdr, hdf⟩ := rn_fits f hd
  have hhi := rn_mono f (show d ≤ ↑(value f.n f.last) by omega)
  rw [rn_exact f hlast] at hhi
  have hlo := rn_mono f (show -↑X ≤ d by omega)
  rw [rn_signed_exact f hX] at hlo
  have hsub : (rn f d - ↑Y).natAbs ≤ value f.n f.last := by omega
  obtain ⟨her, hef⟩ := rn_fits f hsub
  exact ⟨hdr, her, hdf, hef⟩

/-- Both signed subtractions stay finite, even if the first result is
negative and the second subtraction increases its magnitude. -/
theorem residuals_finite {a b t : Nat} (ha : a < binary32.inf) (hb : b < binary32.inf)
    (ht : t < binary64.inf) :
    let d := (↑(value binary64.n t) : Int) - ↑(square a)
    let e := rn binary64 d - ↑(square b)
    round binary64 1 d.natAbs < binary64.inf ∧
      round binary64 1 e.natAbs < binary64.inf ∧
      Fits binary64 (rn binary64 d) ∧ Fits binary64 (rn binary64 e) := by
  apply two_finite binary64 ht _ (pair_bound ha hb)
  have h := square_exact ha
  refine ⟨_, h.2.1, ?_⟩
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact h.2.2

/-- The two rounded subtractions, in order from the leading square. -/
def residual (B a b : Nat) : Int :=
  rn binary64 (rn binary64 (↑B - ↑(square a)) - ↑(square b))

/-- A finite binary64 threshold and two finite binary32 magnitudes.
The last term `Z` can be any integer tail satisfying these bounds.
A tie after the second subtraction is a true tie. -/
theorem compare_three {a b Z t : Nat}
    (ha : a < binary32.inf) (hb : b < binary32.inf) (ht : t < binary64.inf)
    (hab : square b + Z ≤ 32 * square a) (hbz : Z ≤ 32 * square b) :
    let B := value binary64.n t
    let S := square a + square b + Z
    (↑Z < residual B a b ↔ S < B) ∧ (↑Z ≤ residual B a b ↔ S ≤ B) := by
  have hB : Fits binary64 ↑(value binary64.n t) := ⟨t, ht, rfl⟩
  have h1 := square_residual_compare hB ha hab
  have h2 := square_residual_compare (residuals_finite ha hb ht).2.2.1 hb hbz
  rw [← Nat.add_assoc, Int.ofNat_lt, Int.ofNat_le] at h1
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-! ### Exact three-dimensional norm comparisons -/

/-- Sum of squares in squared binary32 units, as used by `Hypot.mag`. -/
def sum32 (a b c : Nat) : Nat :=
  value binary32.n a ^ 2 + value binary32.n b ^ 2 + value binary32.n c ^ 2

private theorem square_mono {a b : Nat} (h : a ≤ b) : square a ≤ square b := by
  have h' := monotone binary32.nt h
  unfold square
  rw [Nat.pow_two, Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h' h')

/-- A descending triple of finite binary32 magnitudes and any binary32
rounding boundary. Both strict and inclusive comparisons are exact. -/
theorem midpoint_compare {a b c i : Nat} (ha : a < binary32.inf)
    (hba : b ≤ a) (hcb : c ≤ b) (hi : i < binary32.inf) :
    let D := residual (cutoff i) a b
    (↑(square c) < D ↔ 4 * sum32 a b c < midpoint4 binary32.n i) ∧
    (↑(square c) ≤ D ↔ 4 * sum32 a b c ≤ midpoint4 binary32.n i) := by
  obtain ⟨t, ht, hv⟩ := cutoff_exact hi
  have hba' := square_mono hba
  have hcb' := square_mono hcb
  have h := compare_three (Z := square c) ha (Nat.lt_of_le_of_lt hba ha) ht
    (by omega) (by omega)
  have heq : square a + square b + square c = 4 * sum32 a b c * 2^774 := by
    unfold square sum32
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_comm 4, Nat.mul_assoc]
  have hpos : 0 < 2^774 := Nat.pow_pos (by decide)
  have hle {x y : Nat} : x * 2^774 ≤ y * 2^774 ↔ x ≤ y :=
    ⟨fun h => Nat.le_of_mul_le_mul_right h hpos, Nat.mul_le_mul_right _⟩
  dsimp only at h
  rw [hv, heq, cutoff, Nat.mul_lt_mul_right hpos, hle] at h
  exact h

/-- An odd lower endpoint loses exact ties to its even successor. -/
def below (a b c i : Nat) : Bool :=
  let D := residual (cutoff i) a b
  if i % 2 = 1 then decide ((↑(square c) : Int) < D)
  else decide ((↑(square c) : Int) ≤ D)

theorem mag_le_iff {a b c i : Nat} (ha : a < binary32.inf)
    (hba : b ≤ a) (hcb : c ≤ b) (hi : i < binary32.inf) :
    mag binary32 (sum32 a b c) ≤ i ↔ below a b c i = true := by
  have h := midpoint_compare ha hba hcb hi
  rw [← Nat.not_lt, (mag_correct binary32 _).2 i hi]
  unfold AboveSq below
  dsimp only
  split
  · rw [decide_eq_true_eq, h.1]
    omega
  · rw [decide_eq_true_eq, h.2]
    omega

theorem mag_lt_iff {a b c r : Nat} (ha : a < binary32.inf)
    (hba : b ≤ a) (hcb : c ≤ b) (hr : 0 < r) (hr' : r ≤ binary32.inf) :
    mag binary32 (sum32 a b c) < r ↔ below a b c (r-1) = true := by
  rw [← mag_le_iff ha hba hcb (by omega)]
  omega

/-- Three compare-exchanges put the largest magnitudes first. -/
def sortedBelow (a b c i : Nat) : Bool :=
  let p := max a b
  let q := min a b
  let s := max q c
  below (max p s) (min p s) (min q c) i

private theorem pair_sum (x y : Nat) :
    value binary32.n (max x y) ^ 2 + value binary32.n (min x y) ^ 2 =
      value binary32.n x ^ 2 + value binary32.n y ^ 2 := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.add_comm]
  · rw [Nat.max_eq_left h, Nat.min_eq_right h]

theorem sorted_below_iff {a b c i : Nat} (ha : a < binary32.inf)
    (hb : b < binary32.inf) (hc : c < binary32.inf) (hi : i < binary32.inf) :
    mag binary32 (sum32 a b c) ≤ i ↔ sortedBelow a b c i = true := by
  let p := max a b
  let q := min a b
  let s := max q c
  have hsum : sum32 (max p s) (min p s) (min q c) = sum32 a b c := by
    unfold sum32
    rw [pair_sum, Nat.add_assoc, show s = max q c from rfl,
      pair_sum, ← Nat.add_assoc, show p = max a b from rfl,
      show q = min a b from rfl, pair_sum]
  rw [← hsum]
  exact mag_le_iff (by omega) (by omega) (by omega) hi

/-- Clear signs and reject nonfinite inputs before sorting. The test
compares the rounded norm with the boundary above code `i`. -/
def test (x y z i : Nat) : Bool :=
  let a := x % binary32.sign
  let b := y % binary32.sign
  let c := z % binary32.sign
  if a < binary32.inf ∧ b < binary32.inf ∧ c < binary32.inf then
    sortedBelow a b c i
  else false

/-- Every binary32 input word, both zero signs, all permutations, the
subnormal and overflow cells, and any NaN result word. An infinity or
NaN input makes both ordered predicates false. This also handles the
infinity-priority rule of `Hypot.hypot3`. -/
theorem hypot3_words {nan i : Nat} (hn : binary32.inf < nan % binary32.sign)
    (hi : i < binary32.inf) (x y z : Nat) :
    let H := hypot3 binary32 nan x y z
    Ordered.ordLe binary32 H i = test x y z i ∧
      Ordered.ordLt binary32 H (i+1) = test x y z i := by
  have hk {k : Nat} (h : k ≤ binary32.inf) :
      Ordered.word binary32 k = Ordered.zero binary32 + k :=
    Ordered.word_pack binary32 false h
  have hz : 0 < Ordered.zero binary32 := Nat.succ_pos _
  have ht : Ordered.top binary32 = Ordered.zero binary32 + binary32.inf := by
    unfold Ordered.top Ordered.zero
    omega
  dsimp only
  rw [and_congr Bool.eq_iff_iff Bool.eq_iff_iff]
  simp only [Ordered.ordLt, Ordered.ordLe, decide_eq_true_eq, word_hypot3 hn,
    hk (Nat.le_of_lt hi), hk hi, test]
  generalize x % binary32.sign = a
  generalize y % binary32.sign = b
  generalize z % binary32.sign = c
  split
  · rw [ite_eq_right (by omega)]
    simp only [Bool.false_eq_true, iff_false]
    omega
  split
  · rw [ite_eq_right (by omega)]
    simp only [Bool.false_eq_true, iff_false]
    omega
  have ha : a < binary32.inf := by omega
  have hb : b < binary32.inf := by omega
  have hc : c < binary32.inf := by omega
  rw [ite_eq_left ⟨ha, hb, hc⟩, ← sorted_below_iff ha hb hc hi]
  unfold sum32
  omega

private theorem absorbed (f : Format) {b x : Nat} (hb : b < f.inf)
    (hpos : 0 < b) (hx : 2*x < spacing f.n (b-1)) :
    rn f (↑(value f.n b) - ↑x) = ↑(value f.n b) := by
  have hs := step f.nt (b-1)
  rw [Nat.sub_add_cancel hpos] at hs
  have hc := (round_correct f (by decide : 0 < 1) (value f.n b - x)).2 (b-1) (by omega)
  rw [Nat.sub_add_cancel hpos] at hc
  have hlo := hc.mpr (Or.inl (by omega))
  have hhi := round_le f (z := ↑(value f.n b - x)) (Nat.le_of_lt hb) (by
    rw [Int.natAbs_natCast]
    exact Nat.sub_le _ _)
  rw [Int.natAbs_natCast] at hhi
  have hr : round f 1 (value f.n b - x) = b := by omega
  rw [show (↑(value f.n b) : Int) - ↑x = ↑(value f.n b - x) by omega,
    rn_eq, ite_eq_right (by omega), Int.natAbs_natCast, hr]

/-- An order counterexample. The two large components form a Pythagorean
tie at an even lower endpoint. Subtracting the least subnormal's square
first loses the positive perturbation and gives a false inclusive result. -/
theorem order_matters :
    let a := 0x00000001
    let b := 0x3f4cccd4
    let c := 0x3f19999f
    let i := 0x3f800004
    below a b c i = true ∧ test a b c i = false := by
  intro a b c i
  have ha : a < binary32.inf := by decide +kernel
  have hb : b < binary32.inf := by decide +kernel
  have hc : c < binary32.inf := by decide +kernel
  have hi : i < binary32.inf := by decide +kernel
  have heq : cutoff i = square b + square c := by decide +kernel
  have hgt : midpoint4 binary32.n i < 4 * sum32 a b c := by decide +kernel
  constructor
  · obtain ⟨t, ht, hv⟩ := cutoff_exact hi
    have hl : value binary64.n 0x3ff0000000000000 < cutoff i := by decide +kernel
    have hsp : 2 * square a < spacing binary64.n 0x3ff0000000000000 := by decide +kernel
    have ht' : 0x3ff0000000000000 < t := by
      apply Nat.lt_of_not_ge
      intro h
      have := monotone binary64.nt h
      omega
    have h := absorbed binary64 ht (by omega)
      (Nat.lt_of_lt_of_le hsp (EFT.spacing_mono (by omega)))
    rw [hv] at h
    have hsq := square_exact hc
    have hfit : Fits binary64 ↑(square c) := ⟨_, hsq.2.1, hsq.2.2⟩
    have heven : i % 2 ≠ 1 := by decide +kernel
    unfold below residual
    dsimp only
    rw [ite_eq_right heven, decide_eq_true_eq, h, heq, Int.natCast_add,
      Int.add_comm, Int.add_sub_cancel, rn_signed_exact binary64 hfit]
    exact Int.le_refl _
  · have hmag := ((mag_correct binary32 (sum32 a b c)).2 i hi).mpr (Or.inl hgt)
    unfold test
    rw [Nat.mod_eq_of_lt (Nat.lt_trans ha binary32.room),
      Nat.mod_eq_of_lt (Nat.lt_trans hb binary32.room),
      Nat.mod_eq_of_lt (Nat.lt_trans hc binary32.room),
      ite_eq_left ⟨ha, hb, hc⟩, ← Bool.not_eq_true, ← sorted_below_iff ha hb hc hi]
    exact Nat.not_le.mpr hmag

end AsIf.Residual3
