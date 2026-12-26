import AsIfReal.Nearest
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic

/-!
Exact ties for `sqrt(1+x²)` with a dyadic input magnitude. Fixing one leg to 1
constrains the two factors of the difference of squares. The general result
uses an unbounded exponent range. The final theorem uses binary32 cuts directly.
-/

namespace AsIfReal.HypotTie

/-- A nonnegative dyadic, with no restriction on the number of input bits. -/
def Dyadic (x : ℝ) : Prop := ∃ k a : ℕ, x * 2^k = a

/-- Precision `p` includes the leading bit. At scale `2^(a-b)` the two normal
neighbors have coefficients `m-1` and `m+1`, including a possible binade carry.
This ideal grid has no subnormal region or overflow boundary. -/
def NormalMidpoint (p : ℕ) (y : ℝ) : Prop :=
  ∃ m a b : ℕ, 2^p < m ∧ m < 2^(p+1) ∧ Odd m ∧ y * 2^b = (m:ℝ) * 2^a

/-- After clearing a common denominator, the two factors of
`(y+x)(y-x) = 1` are natural divisors of a power of two. The larger
factor gives `y+x = 2^n`, which determines the input. -/
private theorem shape {x y : ℝ} (hx : Dyadic x) (hy : Dyadic y)
    (hy0 : 0 ≤ y) (sq : y^2 = 1 + x^2) :
    ∃ n : ℕ, x * 2^(n+1) = 2^(2*n) - 1 := by
  obtain ⟨k, a, ha⟩ := hx
  obtain ⟨l, b, hb⟩ := hy
  let K := k + l
  let A := a * 2^l
  let B := b * 2^k
  have X : x * 2^K = (A : ℝ) := by
    dsimp [K, A]
    rw [pow_add, ← mul_assoc, ha, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have Y : y * 2^K = (B : ℝ) := by
    dsimp [K, B]
    rw [Nat.add_comm k l, pow_add, ← mul_assoc, hb, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have le : A ≤ B := by
    have xy : x ≤ y := le_of_sq_le_sq (by linarith) hy0
    have h := mul_le_mul_of_nonneg_right xy (show (0:ℝ) ≤ 2^K by positivity)
    rw [X, Y] at h
    exact_mod_cast h
  have plus : (y+x) * 2^K = ((B+A : ℕ) : ℝ) := by rw [add_mul, X, Y, Nat.cast_add]
  have minus : (y-x) * 2^K = ((B-A : ℕ) : ℝ) := by rw [sub_mul, X, Y, Nat.cast_sub le]
  have inv : (y+x) * (y-x) = 1 := by nlinarith only [sq]
  have prod : (B+A) * (B-A) = 2^(K+K) := by
    have h : ((B+A : ℕ) : ℝ) * ((B-A : ℕ) : ℝ) = 2^(K+K) := by
      rw [← plus, ← minus, mul_mul_mul_comm, inv, one_mul, pow_add (2:ℝ) K K]
    exact_mod_cast h
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show B+A ∣ 2^(K+K) from ⟨B-A, prod.symm⟩)
  rw [he, Nat.cast_pow, Nat.cast_ofNat] at plus
  have ke : K ≤ e := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [← plus, add_mul, X]
    have one : 1 ≤ y := le_of_sq_le_sq (by linarith [sq_nonneg x]) hy0
    have h := mul_le_mul_of_nonneg_right one (show (0:ℝ) ≤ 2^K by positivity)
    linarith only [h, show (0:ℝ) ≤ A by positivity]
  let n := e - K
  have sum : y + x = 2^n := by
    apply mul_right_cancel₀ (show (2:ℝ)^K ≠ 0 by positivity)
    rw [plus, ← pow_add, show n + K = e from Nat.sub_add_cancel ke]
  rw [sum] at inv
  refine ⟨n, ?_⟩
  rw [pow_succ, two_mul n, pow_add]
  nlinarith only [inv, congrArg (fun z : ℝ => z * 2^n) sum]

/-- The odd part of a dyadic fixes its midpoint precision independently of scale. -/
private theorem midpoint_odd {p m d : ℕ} {y : ℝ} (odd : Odd m) (scale : y * 2^d = m) :
    NormalMidpoint p y ↔ 2^p < m ∧ m < 2^(p+1) := by
  constructor
  · rintro ⟨u, a, b, lo, hi, hu, h⟩
    have e : m * 2^b = u * 2^(a+d) := by
      have val : (m:ℝ) * 2^b = (u:ℝ) * 2^(a+d) := by
        rw [← scale, mul_right_comm y, h, pow_add, mul_assoc]
      exact_mod_cast val
    have eq : m = u := by
      apply Nat.dvd_antisymm
      · have co := (Nat.coprime_two_right.mpr odd).pow_right (a+d)
        exact co.dvd_of_dvd_mul_right ⟨2^b, e.symm⟩
      · have co := (Nat.coprime_two_right.mpr hu).pow_right b
        exact co.dvd_of_dvd_mul_right ⟨2^(a+d), e⟩
    rw [eq]
    exact ⟨lo, hi⟩
  · rintro ⟨lo, hi⟩
    exact ⟨m, 0, d, lo, hi, odd, by simpa using scale⟩

private theorem precision {n p : ℕ} {y : ℝ} (h : y * 2^(n+1) = 2^(2*n) + 1) :
    NormalMidpoint p y ↔ 0 < n ∧ p = 2*n := by
  by_cases z : n = 0
  · subst n
    have u : y * 2^0 = ((1:ℕ) : ℝ) := by norm_num at h ⊢; linarith
    rw [midpoint_odd (m := 1) (Nat.odd_iff.mpr (by decide)) u]
    have := Nat.two_pow_pos p
    omega
  have odd : Odd (2^(2*n) + 1 : ℕ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*n ≠ 0 by omega)
    rw [hk, pow_succ, Nat.odd_iff]
    omega
  have ys : y * 2^(n+1) = ((2^(2*n) + 1 : ℕ) : ℝ) := by push_cast; exact h
  rw [midpoint_odd odd ys]
  constructor
  · rintro ⟨lo, hi⟩
    have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^p ≤ 2^(2*n) by omega)
    have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^(2*n) < 2^(p+1) by omega)
    omega
  · rintro ⟨_, rfl⟩
    have gt : 2^0 < 2^(2*n) := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
    rw [pow_zero] at gt
    refine ⟨by omega, ?_⟩
    rw [pow_succ]
    omega

/-- On the parametrized inputs the root has the opposite unit correction. -/
theorem root_value {n : ℕ} {x : ℝ} (hx : x * 2^(n+1) = 2^(2*n) - 1) :
    √(1 + x^2) * 2^(n+1) = 2^(2*n) + 1 := by
  refine (pow_left_inj₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul, ← mul_pow, hx,
    pow_succ (2:ℝ) n, two_mul n, pow_add]
  ring

/-- Each positive even precision has one dyadic input magnitude producing
a midpoint. Odd precisions have none. The zero input gives an exact 1. -/
theorem normal_iff (p : ℕ) (x : ℝ) :
    Dyadic x ∧ NormalMidpoint p (√(1 + x^2)) ↔
      ∃ n : ℕ, 0 < n ∧ p = 2*n ∧ x = (2^(2*n) - 1) / 2^(n+1) := by
  constructor
  · rintro ⟨hx, tie⟩
    have hy : Dyadic (√(1 + x^2)) := by
      obtain ⟨m, a, b, _, _, _, h⟩ := tie
      exact ⟨b, m * 2^a, by push_cast; exact h⟩
    obtain ⟨n, hn⟩ := shape hx hy (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))
    obtain ⟨pos, eq⟩ := (precision (root_value hn)).mp tie
    exact ⟨n, pos, eq, (eq_div_iff (by positivity)).mpr hn⟩
  · rintro ⟨n, pos, eq, hx⟩
    have h := (eq_div_iff (by positivity)).mp hx
    refine ⟨⟨n+1, 2^(2*n) - 1, ?_⟩, (precision (root_value h)).mpr ⟨pos, eq⟩⟩
    rw [Nat.cast_sub (show 1 ≤ 2^(2*n) from Nat.two_pow_pos _), Nat.cast_one,
      Nat.cast_pow, Nat.cast_ofNat]
    exact h

theorem binary64 {x : ℝ} (hx : Dyadic x) : ¬ NormalMidpoint 53 (√(1 + x^2)) := by
  intro tie
  obtain ⟨n, _, eq, _⟩ := (normal_iff 53 x).mp ⟨hx, tie⟩
  omega

theorem binary32 (x : ℝ) :
    Dyadic x ∧ NormalMidpoint 24 (√(1 + x^2)) ↔ x = 2048 - 1/2^13 := by
  rw [normal_iff]
  constructor
  · rintro ⟨n, _, eq, h⟩
    rw [show n = 12 by omega] at h
    norm_num at h ⊢
    exact h
  · intro h
    refine ⟨12, by decide, rfl, ?_⟩
    rw [h]
    norm_num

open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid

/-- Every binary32 cut at or above 1 has the full normal significand width. -/
private theorem cut_normal {i : ℕ} (large : 1 ≤ cut i) : NormalMidpoint 24 (cut i) := by
  obtain ⟨M, E, e, hi, _, h⟩ := mid_spec i
  have lo : 2^23 ≤ M := by
    rcases h with rfl | lo
    · have big : 2^150 ≤ mid i := by
        have t := (le_div_iff₀ (by positivity)).mp (show 1 ≤ (mid i : ℝ)/2^150 from large)
        rw [one_mul] at t
        exact_mod_cast t
      rw [pow_zero, mul_one] at e
      omega
    · exact lo
  refine ⟨2*M+1, E, 150, by omega, by omega, ⟨M, rfl⟩, ?_⟩
  rw [cut, div_mul_cancel₀ _ (by positivity), e, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- For a finite input of either sign, the only attainable binary32 cut is
the one above the even word `0x45000000`. This includes subnormal inputs and
checks every midpoint in the definition of `Nearest`. -/
theorem binary32_word {x : BitVec 32} (_fx : finite x) {i : ℕ} (_hi : i < 0x7f800000) :
    cut i = √(1 + (real x)^2) ↔ x.toNat % 2^31 = 0x44ffffff ∧ i = 0x45000000 := by
  have mag : |real x| = (value F.n (x.toNat % 2^31) : ℝ) / 2^149 := by
    unfold real
    rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, abs_of_pos (by positivity),
      (val_code x).1, Int.cast_natCast]
  have code : |real x| = 2048 - 1/2^13 ↔ x.toNat % 2^31 = 0x44ffffff := by
    have v : (value F.n 0x44ffffff : ℝ) / 2^149 = 2048 - 1/2^13 := by
      rw [show value F.n 0x44ffffff = (2^24-1)*2^136 by decide +kernel]
      norm_num
    have mono : StrictMono (value F.n) := fun _ _ h => value_strict h
    rw [mag, ← v, div_left_inj₀ (by positivity), Nat.cast_inj, mono.injective.eq_iff]
  have exactCut : cut 0x45000000 = √(1 + (2048 - 1/2^13)^2) := by
    rw [cut, show mid 0x45000000 = (2^24+1)*2^137 by decide +kernel,
      eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    norm_num
  rw [← sq_abs (real x), ← code]
  constructor
  · intro h
    have big : 1 ≤ cut i := by
      rw [h]
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg |real x|]
    have dx : Dyadic |real x| :=
      ⟨149, value F.n (x.toNat % 2^31), by rw [mag, div_mul_cancel₀ _ (by positivity)]⟩
    have tie := cut_normal big
    rw [h] at tie
    have eq := (binary32 _).mp ⟨dx, tie⟩
    refine ⟨eq, ?_⟩
    rw [eq, ← exactCut] at h
    unfold cut at h
    rw [div_left_inj₀ (by positivity), Nat.cast_inj] at h
    have mono : StrictMono mid := fun _ _ lt =>
      Nat.add_lt_add (value_strict lt) (value_strict (Nat.succ_lt_succ lt))
    exact mono.injective h
  · rintro ⟨eq, rfl⟩
    rw [eq, exactCut]

end AsIfReal.HypotTie
