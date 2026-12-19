import AsIf.Float.Root
import AsIf.Float.Ordered

/-!
Exact IEEE-754 `hypot(x, y) = RN(√(x² + y²))` and 3D `hypot3(x, y, z)`
on any binary interchange `Format`, defined purely by exact integer
comparisons against squared arithmetic midpoints.

Unlike `sqrt(x)` (where `Grid.root_gap` rules out halfway inputs) and
`x / y` (where `Division.no_tie` rules out normal halfway quotients),
exact halfway ties DO exist for `hypot`: Pythagorean triples scaled to
a midpoint give `4 * (X² + Y²) = (value n i + value n (i+1))²` for both
even and odd `i` in binary32 and binary64.

Special values follow IEEE-754-2019 §9.2.1: if either operand is ±∞,
the result is +∞ even when the other operand is NaN.
-/

namespace AsIf.Hypot
open Grid Format

/-- Whether `√S` exceeds the midpoint between `value n i` and `value n (i+1)`,
breaking exact ties toward the even endpoint (`i+1` when `i` is odd). -/
def AboveSq (n S i : Nat) : Prop :=
  midpoint4 n i < 4 * S ∨ (midpoint4 n i = 4 * S ∧ i % 2 = 1)

instance (n S i : Nat) : Decidable (AboveSq n S i) := by
  unfold AboveSq; infer_instance

def exceedsSq (n S i : Nat) : Bool := decide (AboveSq n S i)

theorem exceedsSq_iff (n S i : Nat) : exceedsSq n S i = true ↔ AboveSq n S i :=
  decide_eq_true_iff

theorem midpoint4_lt {n i j : Nat} (hn : 0 < n) (h : i < j) :
    midpoint4 n i < midpoint4 n j := by
  unfold midpoint4
  have a := increasing hn h
  have b := increasing hn (show i + 1 < j + 1 by omega)
  have s : value n i + value n (i + 1) < value n j + value n (j + 1) := by omega
  simpa [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt s s

/-- Exact nearest-even magnitude code for `√S` in format `f`.
A return value of `f.inf` denotes overflow to `+∞`. -/
def mag (f : Format) (S : Nat) : Nat :=
  bisect (exceedsSq f.n S) 0 f.inf

theorem mag_correct (f : Format) (S : Nat) :
    mag f S ≤ f.inf ∧ ∀ i, i < f.inf → (i < mag f S ↔ AboveSq f.n S i) := by
  have init : Initial (exceedsSq f.n S) := by
    intro i j lt
    rw [exceedsSq_iff, exceedsSq_iff]
    unfold AboveSq
    have := midpoint4_lt f.nt lt
    omega
  have ⟨_, b, cut⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨b, fun i hi => (cut i (Nat.zero_le _) hi).trans (exceedsSq_iff ..)⟩

theorem mag_mono (f : Format) {S₁ S₂ : Nat} (h : S₁ ≤ S₂) :
    mag f S₁ ≤ mag f S₂ := by
  have ⟨b₁, c₁⟩ := mag_correct f S₁
  have ⟨_, c₂⟩ := mag_correct f S₂
  apply Nat.le_of_not_gt
  intro lt
  have hi : mag f S₂ < f.inf := Nat.lt_of_lt_of_le lt b₁
  have h1 := (c₁ (mag f S₂) hi).mp lt
  have h2 := (c₂ (mag f S₂) hi).mpr (by unfold AboveSq at *; omega)
  exact Nat.lt_irrefl _ h2

/-- Exact optimality: `mag f S` minimizes `|√S - value f.n j|` among all
`j ≤ f.inf` (including the virtual overflow point), expressed without
irrationals by comparing `4 * S` against `(value f.n k + value f.n j)²`. -/
theorem mag_optimal (f : Format) (S j : Nat) (hj : j ≤ f.inf) (diff : j ≠ mag f S) :
    let k := mag f S
    (j < k ∧ ((value f.n j + value f.n k)^2 < 4 * S ∨
              ((value f.n j + value f.n k)^2 = 4 * S ∧ k % 2 = 0 ∧ j % 2 = 1))) ∨
    (k < j ∧ (4 * S < (value f.n k + value f.n j)^2 ∨
              (4 * S = (value f.n k + value f.n j)^2 ∧ k % 2 = 0 ∧ j % 2 = 1))) := by
  have ⟨bk, ck⟩ := mag_correct f S
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · refine Or.inl ⟨lt, ?_⟩
    have h := (ck (mag f S - 1) (by omega)).mp (by omega)
    unfold AboveSq midpoint4 at h
    rw [Nat.sub_add_cancel (by omega)] at h
    by_cases adj : j + 1 = mag f S
    · rw [show mag f S - 1 = j by omega] at h
      rcases h with hlt | ⟨heq, hodd⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by omega, hodd⟩
    · have lt' : value f.n j < value f.n (mag f S - 1) :=
        increasing f.nt (by omega)
      have sq : (value f.n j + value f.n (mag f S))^2 <
          (value f.n (mag f S - 1) + value f.n (mag f S))^2 := by
        simpa [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt (by omega : value f.n j + value f.n (mag f S) < value f.n (mag f S - 1) + value f.n (mag f S)) (by omega)
      exact Or.inl (by omega)
  · refine Or.inr ⟨gt, ?_⟩
    have h := (not_congr (ck (mag f S) (by omega))).mp (Nat.lt_irrefl _)
    unfold AboveSq midpoint4 at h
    by_cases adj : mag f S + 1 = j
    · rw [adj] at h
      by_cases heq : (value f.n (mag f S) + value f.n j)^2 = 4 * S
      · exact Or.inr ⟨heq.symm, by omega, by omega⟩
      · exact Or.inl (by omega)
    · have lt' : value f.n (mag f S + 1) < value f.n j :=
        increasing f.nt (by omega)
      have sq : (value f.n (mag f S) + value f.n (mag f S + 1))^2 <
          (value f.n (mag f S) + value f.n j)^2 := by
        simpa [Nat.pow_two] using Nat.mul_lt_mul_of_lt_of_lt (by omega : value f.n (mag f S) + value f.n (mag f S + 1) < value f.n (mag f S) + value f.n j) (by omega)
      exact Or.inl (by omega)

theorem mag_exact_sq (f : Format) {a : Nat} (ha : a ≤ f.inf) :
    mag f (value f.n a ^ 2) = a := by
  have ⟨bk, ck⟩ := mag_correct f (value f.n a ^ 2)
  rcases Nat.lt_trichotomy (mag f (value f.n a ^ 2)) a with lt | eq | gt
  · exfalso
    have h := (ck (a - 1) (by omega)).mpr (by
      left
      unfold midpoint4
      rw [Nat.sub_add_cancel (by omega)]
      have inc := increasing f.nt (show a - 1 < a by omega)
      have s : value f.n (a - 1) + value f.n a < 2 * value f.n a := by omega
      have this := Nat.mul_lt_mul_of_lt_of_lt s s
      have rhs : 2 * value f.n a * (2 * value f.n a) = 4 * (value f.n a ^ 2) := by
        rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (value f.n a) 2, ← Nat.mul_assoc]
      simpa [Nat.pow_two, rhs] using this)
    omega
  · exact eq
  · exfalso
    have h := (ck a (by omega)).mp gt
    unfold AboveSq midpoint4 at h
    have inc := increasing f.nt (show a < a + 1 by omega)
    have s : 2 * value f.n a < value f.n a + value f.n (a + 1) := by omega
    have this := Nat.mul_lt_mul_of_lt_of_lt s s
    have lhs : 2 * value f.n a * (2 * value f.n a) = 4 * (value f.n a ^ 2) := by
      rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (value f.n a) 2, ← Nat.mul_assoc]
    rw [lhs, ← Nat.pow_two] at this
    omega

theorem mag_zero (f : Format) : mag f 0 = 0 := by
  simpa [value] using mag_exact_sq f (Nat.zero_le f.inf)

theorem mag_ge_of_sq_le (f : Format) {a S : Nat} (ha : a ≤ f.inf) (h : value f.n a ^ 2 ≤ S) :
    a ≤ mag f S := by
  rw [← mag_exact_sq f ha]
  exact mag_mono f h

/-- Full IEEE-754-2019 §9.2.1 `hypot(x, y)`.
`hypot(±∞, y) = +∞` and `hypot(x, ±∞) = +∞` even when the other operand is NaN. -/
def hypot (f : Format) (nan x y : Nat) : Nat :=
  let a := x % f.sign
  let b := y % f.sign
  if a = f.inf ∨ b = f.inf then f.inf
  else if f.inf < a ∨ f.inf < b then nan
  else mag f (value f.n a ^ 2 + value f.n b ^ 2)

/-- 3D Euclidean norm `hypot3(x, y, z) = RN(√(x² + y² + z²))`.
Matches C++17 `std::hypot(x, y, z)` special-value rules: any ±∞ yields +∞
even in the presence of NaN. -/
def hypot3 (f : Format) (nan x y z : Nat) : Nat :=
  let a := x % f.sign
  let b := y % f.sign
  let c := z % f.sign
  if a = f.inf ∨ b = f.inf ∨ c = f.inf then f.inf
  else if f.inf < a ∨ f.inf < b ∨ f.inf < c then nan
  else mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2)

theorem hypot_comm (f : Format) (nan x y : Nat) :
    hypot f nan x y = hypot f nan y x := by
  unfold hypot
  simp only [or_comm, Nat.add_comm]

theorem hypot_inf_left (f : Format) (nan x y : Nat) (hx : x % f.sign = f.inf) :
    hypot f nan x y = f.inf := by
  simp [hypot, hx]

theorem hypot_inf_right (f : Format) (nan x y : Nat) (hy : y % f.sign = f.inf) :
    hypot f nan x y = f.inf := by
  simp [hypot, hy]

theorem hypot_abs (f : Format) (nan x y : Nat) :
    hypot f nan (x % f.sign) (y % f.sign) = hypot f nan x y := by
  simp [hypot]

theorem hypot_nonneg_bound {f : Format} {nan : Nat} (hn : nan < 2 * f.sign) (x y : Nat) :
    hypot f nan x y < 2 * f.sign := by
  have := f.room
  unfold hypot
  dsimp only
  split
  · omega
  split
  · exact hn
  · have := (mag_correct f (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2)).1
    omega

theorem hypot_finite (f : Format) (nan : Nat) {x y : Nat}
    (hx : x < f.inf) (hy : y < f.inf) :
    hypot f nan x y = mag f (value f.n x ^ 2 + value f.n y ^ 2) := by
  have hxs : x < f.sign := Nat.lt_trans hx f.room
  have hys : y < f.sign := Nat.lt_trans hy f.room
  simp only [hypot, Nat.mod_eq_of_lt hxs, Nat.mod_eq_of_lt hys,
    Nat.ne_of_lt hx, Nat.ne_of_lt hy, or_self, ↓reduceIte,
    Nat.not_lt.mpr (Nat.le_of_lt hx), Nat.not_lt.mpr (Nat.le_of_lt hy)]

theorem hypot_ge_left (f : Format) (nan x y : Nat)
    (hx : x % f.sign < f.inf) (hy : y % f.sign < f.inf) :
    x % f.sign ≤ hypot f nan x y := by
  simp only [hypot, Nat.ne_of_lt hx, Nat.ne_of_lt hy, or_self, ↓reduceIte,
    Nat.not_lt.mpr (Nat.le_of_lt hx), Nat.not_lt.mpr (Nat.le_of_lt hy)]
  exact mag_ge_of_sq_le f (Nat.le_of_lt hx) (Nat.le_add_right _ _)

theorem hypot_ge_right (f : Format) (nan x y : Nat)
    (hx : x % f.sign < f.inf) (hy : y % f.sign < f.inf) :
    y % f.sign ≤ hypot f nan x y := by
  rw [hypot_comm]
  exact hypot_ge_left f nan y x hy hx

/-- Word-rank of `hypot` in `Ordered.word`: NaN maps to 0, finite/∞ results
are nonnegative and map to `zero f + mag`. -/
theorem word_hypot {f : Format} {nan : Nat} (hn : f.inf < nan % f.sign) (x y : Nat) :
    Ordered.word f (hypot f nan x y) =
      let a := x % f.sign
      let b := y % f.sign
      if a = f.inf ∨ b = f.inf then Ordered.top f
      else if f.inf < a ∨ f.inf < b then 0
      else Ordered.zero f + mag f (value f.n a ^ 2 + value f.n b ^ 2) := by
  unfold hypot
  dsimp only
  split
  · have := Ordered.word_pack f false (Nat.le_refl f.inf)
    simp only [Format.pack, Bool.false_eq_true, ↓reduceIte, Ordered.signed, Ordered.zero, Ordered.top] at this ⊢
    omega
  split
  · exact Ordered.word_nan hn
  · have := Ordered.word_pack f false (mag_correct f (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2)).1
    simpa [Format.pack, Ordered.signed] using this

theorem word_hypot3 {f : Format} {nan : Nat} (hn : f.inf < nan % f.sign) (x y z : Nat) :
    Ordered.word f (hypot3 f nan x y z) =
      let a := x % f.sign
      let b := y % f.sign
      let c := z % f.sign
      if a = f.inf ∨ b = f.inf ∨ c = f.inf then Ordered.top f
      else if f.inf < a ∨ f.inf < b ∨ f.inf < c then 0
      else Ordered.zero f + mag f (value f.n a ^ 2 + value f.n b ^ 2 + value f.n c ^ 2) := by
  unfold hypot3
  dsimp only
  split
  · have := Ordered.word_pack f false (Nat.le_refl f.inf)
    simp only [Format.pack, Bool.false_eq_true, ↓reduceIte, Ordered.signed, Ordered.zero, Ordered.top] at this ⊢
    omega
  split
  · exact Ordered.word_nan hn
  · have := Ordered.word_pack f false
      (mag_correct f (value f.n (x % f.sign) ^ 2 + value f.n (y % f.sign) ^ 2 + value f.n (z % f.sign) ^ 2)).1
    simpa [Format.pack, Ordered.signed] using this

/-! ### Pythagorean Exact-Tie Witnesses

Unlike `sqrt(x)` (`Grid.root_gap`) and `x / y` (`Division.no_tie`), exact
halfway ties `4 * (X² + Y²) = (value n i + value n (i+1))²` exist for both
even and odd `i` in binary32 and binary64. A 3-4-5 Pythagorean triple
`k * (3, 4, 5)` scaled so `5k = 2*M + 1` places `√(X² + Y²)` on the exact
midpoint between `M` and `M + 1`. -/

set_option exponentiation.threshold 2048

/-- Helper: an exact midpoint tie `4 * S = midpoint4 f.n i` determines `mag f S`
purely from the parity of `i`. -/
theorem mag_of_tie (f : Format) {S i : Nat} (hi : i + 1 < f.inf)
    (hS : 4 * S = midpoint4 f.n i) :
    mag f S = if i % 2 = 1 then i + 1 else i := by
  have ⟨_, ck⟩ := mag_correct f S
  split
  · rename_i hodd
    have h1 : i < mag f S := (ck i (by omega)).mpr (Or.inr ⟨hS.symm, hodd⟩)
    have h2 : ¬ (i + 1 < mag f S) := by
      rw [ck (i + 1) hi]
      unfold AboveSq
      have := midpoint4_lt f.nt (show i < i + 1 by omega)
      omega
    omega
  · rename_i heven
    have h2 : ¬ (i < mag f S) := by
      rw [ck i (by omega)]
      unfold AboveSq
      omega
    by_cases hz : i = 0
    · omega
    have h1 : i - 1 < mag f S := by
      rw [ck (i - 1) (by omega)]
      left
      have := midpoint4_lt f.nt (show i - 1 < i by omega)
      omega
    omega

/-- Binary32 exact midpoint tie with EVEN lower neighbor (`0x3f800004`):
`k = 3355445`, `5k = 2^24 + 9`. Rounds DOWN to the even endpoint `0x3f800004`. -/
theorem tie_even_binary32 :
    let f := Format.binary32
    let x := 0x3f19999f
    let y := 0x3f4cccd4
    let i := 0x3f800004
    4 * (value f.n x ^ 2 + value f.n y ^ 2) = midpoint4 f.n i ∧
    hypot f 0x7fc00000 x y = i := by
  have hS : 4 * (value Format.binary32.n 0x3f19999f ^ 2 + value Format.binary32.n 0x3f4cccd4 ^ 2) =
      midpoint4 Format.binary32.n 0x3f800004 := by decide +kernel
  refine ⟨hS, ?_⟩
  rw [hypot_finite Format.binary32 _ (by decide) (by decide)]
  exact mag_of_tie Format.binary32 (by decide) hS

/-- Binary32 exact midpoint tie with ODD lower neighbor (`0x3f800009`):
`k = 3355447`, `5k = 2^24 + 19`. Rounds UP to the even endpoint `0x3f80000a`. -/
theorem tie_odd_binary32 :
    let f := Format.binary32
    let x := 0x3f1999a5
    let y := 0x3f4cccdc
    let i := 0x3f800009
    4 * (value f.n x ^ 2 + value f.n y ^ 2) = midpoint4 f.n i ∧
    hypot f 0x7fc00000 x y = i + 1 := by
  have hS : 4 * (value Format.binary32.n 0x3f1999a5 ^ 2 + value Format.binary32.n 0x3f4cccdc ^ 2) =
      midpoint4 Format.binary32.n 0x3f800009 := by decide +kernel
  refine ⟨hS, ?_⟩
  rw [hypot_finite Format.binary32 _ (by decide) (by decide)]
  exact mag_of_tie Format.binary32 (by decide) hS

/-- Binary64 exact midpoint tie with ODD lower neighbor (`0x3ff0000000000001`):
`k = 1801439850948199`, `5k = 2^53 + 3`. Rounds UP to `0x3ff0000000000002`. -/
theorem tie_odd_binary64 :
    let f := Format.binary64
    let x := 0x3fe3333333333335
    let y := 0x3fe999999999999c
    let i := 0x3ff0000000000001
    4 * (value f.n x ^ 2 + value f.n y ^ 2) = midpoint4 f.n i ∧
    hypot f 0x7ff8000000000000 x y = i + 1 := by
  have hS : 4 * (value Format.binary64.n 0x3fe3333333333335 ^ 2 + value Format.binary64.n 0x3fe999999999999c ^ 2) =
      midpoint4 Format.binary64.n 0x3ff0000000000001 := by decide +kernel
  refine ⟨hS, ?_⟩
  rw [hypot_finite Format.binary64 _ (by decide) (by decide)]
  exact mag_of_tie Format.binary64 (by decide) hS

/-- Binary64 exact midpoint tie with EVEN lower neighbor (`0x3ff0000000000006`):
`k = 1801439850948201`, `5k = 2^53 + 13`. Rounds DOWN to `0x3ff0000000000006`. -/
theorem tie_even_binary64 :
    let f := Format.binary64
    let x := 0x3fe333333333333b
    let y := 0x3fe99999999999a4
    let i := 0x3ff0000000000006
    4 * (value f.n x ^ 2 + value f.n y ^ 2) = midpoint4 f.n i ∧
    hypot f 0x7ff8000000000000 x y = i := by
  have hS : 4 * (value Format.binary64.n 0x3fe333333333333b ^ 2 + value Format.binary64.n 0x3fe99999999999a4 ^ 2) =
      midpoint4 Format.binary64.n 0x3ff0000000000006 := by decide +kernel
  refine ⟨hS, ?_⟩
  rw [hypot_finite Format.binary64 _ (by decide) (by decide)]
  exact mag_of_tie Format.binary64 (by decide) hS

end AsIf.Hypot
