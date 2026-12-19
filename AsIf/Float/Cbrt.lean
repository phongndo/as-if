import AsIf.Float.Search
import AsIf.Float.Ordered

/-!
Exact IEEE-754 `cbrt(x) = RN(∛x)` on any binary interchange `Format`,
defined purely by exact integer comparisons against cubed arithmetic
midpoints.

In units of `2^(-f.q)`, a nonnegative finite code `x` has exact magnitude
`value f.n x`, and its cube root in the same units is `∛(value f.n x * 2^(2*f.q))`.
Comparing against the arithmetic midpoint `(value n i + value n (i+1)) / 2`
by cubing both sides yields the integer test:
  `(value n i + value n (i+1)) ^ 3` vs `8 * value n x * 2 ^ (2 * f.q)`.

Unlike `hypot(x, y)` (which admits exact halfway ties on Pythagorean triples),
`cbrt(x)` NEVER hits an exact halfway midpoint on any binary floating-point
format (`no_tie`): the odd factor `(2*m + 1)^3` of any normal midpoint exceeds
the maximum significand `2*f.n - 1`, and any subnormal midpoint is odd while
`8 * cubeRadicand f x` is divisible by 8.

Special values follow IEEE-754-2019 §9.2.1:
`cbrt(±0) = ±0`, `cbrt(±∞) = ±∞`, `cbrt(NaN) = NaN`, and `cbrt(-x) = -cbrt(x)`.
-/

namespace AsIf.Cbrt
open Grid Format

/-- Radicand scaled into cubed subnormal units `2^(-3*f.q)`. -/
def cubeRadicand (f : Format) (x : Nat) : Nat :=
  value f.n x * 2 ^ (2 * f.q)

/-- Eight times the cube of the arithmetic midpoint between `value n i`
and `value n (i + 1)`. -/
def midpoint8 (n i : Nat) : Nat :=
  (value n i + value n (i + 1)) ^ 3

/-- Whether `∛(x)` exceeds the midpoint between `value n i` and `value n (i + 1)`,
breaking ties to even (though `no_tie` shows ties never occur). -/
def AboveCube (f : Format) (x i : Nat) : Prop :=
  midpoint8 f.n i < 8 * cubeRadicand f x ∨
    (midpoint8 f.n i = 8 * cubeRadicand f x ∧ i % 2 = 1)

instance (f : Format) (x i : Nat) : Decidable (AboveCube f x i) := by
  unfold AboveCube; infer_instance

def exceedsCube (f : Format) (x i : Nat) : Bool :=
  decide (AboveCube f x i)

theorem exceedsCube_iff (f : Format) (x i : Nat) :
    exceedsCube f x i = true ↔ AboveCube f x i :=
  decide_eq_true_iff

private theorem cube_lt_cube {a b : Nat} (h : a < b) : a ^ 3 < b ^ 3 := by
  have h2 : a * a < b * b := Nat.mul_lt_mul_of_lt_of_lt h h
  have h3 : a * a * a < b * b * b := Nat.mul_lt_mul_of_lt_of_lt h2 h
  simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using h3

private theorem cube_le_cube {a b : Nat} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (cube_lt_cube lt)

private theorem odd_dvd_mul_pow2 {a b : Nat} (k : Nat) (ha : a % 2 = 1)
    (h : a ∣ b * 2 ^ k) : a ∣ b := by
  induction k generalizing b with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h
    have hstep : a ∣ b * 2 ^ k := by
      obtain ⟨q, hq⟩ := h
      have hq_even : q % 2 = 0 := by
        have hmod : (a * q) % 2 = 0 := by rw [← hq]; omega
        rw [Nat.mul_mod, ha, Nat.one_mul] at hmod
        omega
      refine ⟨q / 2, ?_⟩
      have hq2 : q = 2 * (q / 2) := by omega
      rw [hq2, Nat.mul_left_comm a 2 (q / 2), Nat.mul_comm (b * 2 ^ k) 2] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    exact ih hstep

theorem midpoint8_lt {n i j : Nat} (hn : 0 < n) (h : i < j) :
    midpoint8 n i < midpoint8 n j := by
  unfold midpoint8
  have a := increasing hn h
  have b := increasing hn (show i + 1 < j + 1 by omega)
  exact cube_lt_cube (by omega)

/-- No binary floating-point input ever lands on an exact arithmetic midpoint
of `cbrt` in any `Format`. -/
theorem no_tie (f : Format) (x i : Nat) :
    midpoint8 f.n i ≠ 8 * cubeRadicand f x := by
  intro heq
  let m := (if i / f.n = 0 then 0 else f.n) + i % f.n
  have hval : value f.n i = m * spacing f.n i := rfl
  have hsum : value f.n i + value f.n (i + 1) = (2 * m + 1) * spacing f.n i := by
    rw [step f.nt, hval]
    have h1 : (2 * m + 1) * spacing f.n i =
        m * spacing f.n i + (m * spacing f.n i + spacing f.n i) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul, Nat.add_assoc]
    exact h1.symm
  have hmid : midpoint8 f.n i = (2 * m + 1) ^ 3 * spacing f.n i ^ 3 := by
    rw [midpoint8, hsum, Nat.mul_pow]
  have hodd_base : (2 * m + 1) % 2 = 1 := by omega
  have hodd : (2 * m + 1) ^ 3 % 2 = 1 := by
    rw [show (2 * m + 1) ^ 3 = (2 * m + 1) * ((2 * m + 1) * (2 * m + 1)) by
      simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]]
    simp [Nat.mul_mod, hodd_base]
  by_cases hsub : i / f.n = 0
  · have hsp : spacing f.n i = 1 := by simp [spacing, hsub]
    rw [hmid, hsp, Nat.one_pow, Nat.mul_one] at heq
    omega
  · have hm_ge : f.n ≤ m := by simp only [m, hsub, ↓reduceIte]; omega
    have hgt : 2 * f.n < (2 * m + 1) ^ 3 := by
      have h1 : 2 * f.n < 2 * m + 1 := by omega
      have hpos : 1 ≤ (2 * m + 1) * (2 * m + 1) :=
        Nat.mul_pos (by omega) (by omega)
      have h2 : 2 * m + 1 ≤ (2 * m + 1) ^ 3 := by
        calc 2 * m + 1 = (2 * m + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (2 * m + 1) * ((2 * m + 1) * (2 * m + 1)) := Nat.mul_le_mul_left _ hpos
          _ = (2 * m + 1) ^ 3 := by simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
      omega
    let mx := (if x / f.n = 0 then 0 else f.n) + x % f.n
    have hmx_lt : mx < 2 * f.n := by
      have := Nat.mod_lt x f.nt
      simp only [mx]
      split <;> omega
    have hrhs : 8 * cubeRadicand f x = mx * 2 ^ (x / f.n - 1 + 2 * f.q + 3) := by
      unfold cubeRadicand value spacing
      change 8 * (mx * 2 ^ (x / f.n - 1) * 2 ^ (2 * f.q)) = _
      rw [Nat.pow_add, Nat.pow_add, show (2 : Nat) ^ 3 = 8 by decide]
      ac_rfl
    have hdvd_rhs : (2 * m + 1) ^ 3 ∣ mx * 2 ^ (x / f.n - 1 + 2 * f.q + 3) := by
      rw [← hrhs, ← heq, hmid]
      exact Nat.dvd_mul_right _ _
    have hdvd_mx : (2 * m + 1) ^ 3 ∣ mx :=
      odd_dvd_mul_pow2 (x / f.n - 1 + 2 * f.q + 3) hodd hdvd_rhs
    by_cases hmx0 : mx = 0
    · rw [hmx0, Nat.zero_mul] at hrhs
      rw [hrhs, hmid] at heq
      have hpos1 : 0 < (2 * m + 1) ^ 3 := Nat.pow_pos (by omega)
      have hpos2 : 0 < spacing f.n i ^ 3 := Nat.pow_pos (spacing_pos f.n i)
      have := Nat.mul_pos hpos1 hpos2
      omega
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hmx0) hdvd_mx
      omega

theorem aboveCube_iff_lt (f : Format) (x i : Nat) :
    AboveCube f x i ↔ midpoint8 f.n i < 8 * cubeRadicand f x := by
  have hnt := no_tie f x i
  unfold AboveCube
  exact ⟨fun h => h.elim id (fun ⟨heq, _⟩ => absurd heq hnt), Or.inl⟩

/-- Exact nearest-even magnitude code for `∛(x)` in format `f`. -/
def mag (f : Format) (x : Nat) : Nat :=
  bisect (exceedsCube f x) 0 f.inf

theorem mag_correct (f : Format) (x : Nat) :
    mag f x ≤ f.inf ∧ ∀ i, i < f.inf → (i < mag f x ↔ AboveCube f x i) := by
  have init : Initial (exceedsCube f x) := by
    intro i j lt
    rw [exceedsCube_iff, exceedsCube_iff, aboveCube_iff_lt, aboveCube_iff_lt]
    have := midpoint8_lt f.nt lt
    omega
  have ⟨_, b, cut⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨b, fun i hi => (cut i (Nat.zero_le _) hi).trans (exceedsCube_iff ..)⟩

theorem mag_lt_iff (f : Format) {x i : Nat} (hi : i < f.inf) :
    i < mag f x ↔ midpoint8 f.n i < 8 * cubeRadicand f x :=
  ((mag_correct f x).2 i hi).trans (aboveCube_iff_lt f x i)

theorem mag_mono (f : Format) {x y : Nat} (h : x ≤ y) :
    mag f x ≤ mag f y := by
  have ⟨bx, cx⟩ := mag_correct f x
  have ⟨_, cy⟩ := mag_correct f y
  apply Nat.le_of_not_gt
  intro lt
  have hi : mag f y < f.inf := Nat.lt_of_lt_of_le lt bx
  have h1 := (aboveCube_iff_lt f x _).mp ((cx (mag f y) hi).mp lt)
  have hval : value f.n x ≤ value f.n y := monotone f.nt h
  have hrad : cubeRadicand f x ≤ cubeRadicand f y := Nat.mul_le_mul_right _ hval
  have h2 := (cy (mag f y) hi).mpr ((aboveCube_iff_lt f y _).mpr (by omega))
  exact Nat.lt_irrefl _ h2

theorem mag_zero (f : Format) : mag f 0 = 0 := by
  have h0 : ¬ (0 < mag f 0) := by
    rw [mag_lt_iff f f.pos]
    unfold cubeRadicand midpoint8
    simp [value]
  omega

theorem mag_pos (f : Format) {x : Nat} (hx : 0 < x) : 0 < mag f x := by
  rw [mag_lt_iff f f.pos]
  have hv0 : value f.n 0 = 0 := by simp [value]
  have hv1 : value f.n 1 = 1 := by
    rw [show (1 : Nat) = 0 + 1 by rfl, step f.nt, hv0]; simp [spacing]
  have hmid : midpoint8 f.n 0 = 1 := by simp [midpoint8, hv0, hv1]
  have hvx : 1 ≤ value f.n x := by
    have := increasing f.nt hx
    omega
  have hpow : 1 ≤ 2 ^ (2 * f.q) := Nat.pow_pos (by decide)
  have hrad : 1 ≤ cubeRadicand f x := by
    unfold cubeRadicand
    exact Nat.mul_le_mul hvx hpow
  omega

/-- `cbrt` never overflows on any finite input `x < f.inf`. -/
theorem mag_lt_inf (f : Format) {x : Nat} (hx : x < f.inf) :
    mag f x < f.inf := by
  have hlast_lt : f.last < f.inf := by unfold Format.last; have := f.pos; omega
  have hle : mag f x ≤ f.last := by
    apply Nat.le_of_not_gt
    intro hgt
    have hlt := (mag_lt_iff f hlast_lt).mp hgt
    have hvx : value f.n x ≤ value f.n f.last := monotone f.nt (by unfold Format.last; omega)
    have hone : 2 ^ f.q ≤ value f.n f.last := f.oneFinite
    have hrad : cubeRadicand f x ≤ value f.n f.last ^ 3 := by
      unfold cubeRadicand
      rw [Nat.mul_comm 2 f.q, Nat.pow_mul, Nat.pow_two,
        show value f.n f.last ^ 3 = value f.n f.last * (value f.n f.last * value f.n f.last) by
          simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]]
      exact Nat.mul_le_mul hvx (Nat.mul_le_mul hone hone)
    have hinc : value f.n f.last < value f.n (f.last + 1) :=
      increasing f.nt (Nat.lt_succ_self _)
    have hmid : 8 * value f.n f.last ^ 3 < midpoint8 f.n f.last := by
      unfold midpoint8
      have h1 : 2 * value f.n f.last < value f.n f.last + value f.n (f.last + 1) := by omega
      have h2 := cube_lt_cube h1
      have h3 : (2 * value f.n f.last) ^ 3 = 8 * value f.n f.last ^ 3 := by
        rw [Nat.mul_pow, show (2 : Nat) ^ 3 = 8 by decide]
      omega
    omega
  omega

/-- Strict optimality: because `cbrt` has no midpoint ties (`no_tie`),
`mag f x` is strictly closer to `∛x` than every other grid point `j ≤ f.inf`. -/
theorem mag_optimal (f : Format) (x j : Nat) (hj : j ≤ f.inf) (diff : j ≠ mag f x) :
    let k := mag f x
    (j < k ∧ (value f.n j + value f.n k) ^ 3 < 8 * cubeRadicand f x) ∨
    (k < j ∧ 8 * cubeRadicand f x < (value f.n k + value f.n j) ^ 3) := by
  have ⟨bk, _⟩ := mag_correct f x
  rcases Nat.lt_or_gt_of_ne diff with lt | gt
  · refine Or.inl ⟨lt, ?_⟩
    have h := (mag_lt_iff f (x := x) (i := mag f x - 1) (by omega)).mp (by omega)
    unfold midpoint8 at h
    rw [Nat.sub_add_cancel (by omega)] at h
    have hle : value f.n j ≤ value f.n (mag f x - 1) := monotone f.nt (by omega)
    have hcube := cube_le_cube (show value f.n j + value f.n (mag f x) ≤
      value f.n (mag f x - 1) + value f.n (mag f x) by omega)
    omega
  · refine Or.inr ⟨gt, ?_⟩
    have h := (not_congr (mag_lt_iff f (x := x) (i := mag f x) (by omega))).mp (Nat.lt_irrefl _)
    have hnt := no_tie f x (mag f x)
    unfold midpoint8 at h hnt
    have hle : value f.n (mag f x + 1) ≤ value f.n j := monotone f.nt (by omega)
    have hcube := cube_le_cube (show value f.n (mag f x) + value f.n (mag f x + 1) ≤
      value f.n (mag f x) + value f.n j by omega)
    omega

/-- Full IEEE-754-2019 §9.2.1 `cbrt(x)`.
Preserves sign (including `cbrt(-0) = -0` and `cbrt(±∞) = ±∞`) and maps NaN to `nan`. -/
def cbrt (f : Format) (nan x : Nat) : Nat :=
  let a := x % f.sign
  let neg := decide (f.sign ≤ x)
  if f.inf < a then nan
  else if a = f.inf then f.pack neg f.inf
  else f.pack neg (mag f a)

theorem word_cbrt {f : Format} {nan : Nat} (hn : f.inf < nan % f.sign) (x : Nat) :
    Ordered.word f (cbrt f nan x) =
      let a := x % f.sign
      let neg := decide (f.sign ≤ x)
      if f.inf < a then 0
      else if a = f.inf then Ordered.signed f neg f.inf
      else Ordered.signed f neg (mag f a) := by
  unfold cbrt
  dsimp only
  split
  · exact Ordered.word_nan hn
  split
  · exact Ordered.word_pack f _ (Nat.le_refl f.inf)
  · exact Ordered.word_pack f _ (mag_correct f _).1

end AsIf.Cbrt
