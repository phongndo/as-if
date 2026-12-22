import AsIfReal.Nearest
import AsIf.MathCore.RsqrtMain

/-!
**The C function `as_if_rsqrtf_cr` rounds `1/sqrt x` correctly for every binary32 input.**

`AsIf.Rsqrt.positive` gives, for `x = M*2^E/2^173`, the result word `n*2^(200-E/2)/2^149` and two
integer inequalities between `2^(E%2)*M*(2n∓1)^2` and `2^73`. Here they become comparisons of
`1/sqrt x` with the real midpoints around the result.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

namespace RsqrtReal

/-- A word is nearest to `v` when `v` lies strictly between the midpoints around it. -/
theorem nearest_strict {v : ℝ} {w : BitVec 32} (w0 : 0 < w.toNat) (w1 : w.toNat < 0x7f800000)
    (lo : cut (w.toNat-1) < v) (hi : v < cut w.toNat) : Nearest v w := by
  have strict {i j : ℕ} (h : i < j) : cut i < cut j := by
    unfold cut
    have : mid i < mid j := Nat.add_lt_add (value_strict h) (value_strict (by omega))
    have : (mid i : ℝ) < mid j := by exact_mod_cast this
    gcongr
  refine ⟨by omega, fun i _ => ⟨fun lt => .inl ?_, fun o => ?_⟩⟩
  · rcases Nat.lt_or_eq_of_le (show i ≤ w.toNat-1 by omega) with l | l
    · exact (strict l).trans lo
    · rw [l]; exact lo
  · by_contra n
    rcases Nat.lt_or_eq_of_le (show w.toNat ≤ i by omega) with l | l
    · have := strict l
      rcases o with o | ⟨o, -⟩ <;> linarith
    · rw [← l] at o
      rcases o with o | ⟨o, -⟩ <;> linarith

theorem word_pos {x : BitVec 32} (fx : finite x) (pos : 0 < real x) :
    0 < x.toNat ∧ x.toNat < 0x7f800000 := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have v : 0 < val x := by
    unfold real at pos
    have : (0:ℝ) < val x := by
      by_contra c
      exact absurd pos (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp c) (by positivity)))
    exact_mod_cast this
  have c := val_code x
  have l : x.toNat < 2^31 := by
    by_contra n
    have := c.2.2 (by omega)
    omega
  refine ⟨Nat.pos_of_ne_zero fun z => ?_, by omega⟩
  rw [z, show value F.n (0 % 2^31) = 0 by decide +kernel] at c
  omega

/-- `1/sqrt X` is above `A` when `A^2*X < 1`. -/
theorem below_inv {X A : ℝ} (X0 : 0 < X) (h : A^2 * X < 1) : A < 1 / √X := by
  have s0 : 0 < √X := Real.sqrt_pos.mpr X0
  have ss : √X ^ 2 = X := Real.sq_sqrt X0.le
  rw [lt_div_iff₀ s0]
  rw [← ss] at h
  nlinarith

/-- `1/sqrt X` is below `B` when `B^2*X > 1`. -/
theorem above_inv {X B : ℝ} (X0 : 0 < X) (B0 : 0 < B) (h : 1 < B^2 * X) : 1 / √X < B := by
  have s0 : 0 < √X := Real.sqrt_pos.mpr X0
  have ss : √X ^ 2 = X := Real.sq_sqrt X0.le
  rw [div_lt_iff₀ s0]
  rw [← ss] at h
  nlinarith [mul_pos B0 s0]

/-- The square of `K*2^q/2^150` times `x`. -/
theorem square_scale {M E q : ℕ} {X : ℝ} (hX : X = (M:ℝ) * 2^E / 2^173) (hq : q + E/2 = 200)
    (K : ℝ) : (K*2^q/2^150)^2 * X = K^2 * M * 2^(E%2) / 2^73 := by
  have e : (2:ℝ)^E = 2^(2*(E/2)) * 2^(E%2) := by rw [← pow_add]; congr 1; omega
  have g : ((2:ℝ)^q)^2 * 2^(2*(E/2)) = 2^400 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hX, e]
  calc (K*2^q/2^150)^2 * ((M:ℝ) * (2^(2*(E/2)) * 2^(E%2)) / 2^173)
      = K^2 * M * 2^(E%2) * ((((2:ℝ)^q)^2 * 2^(2*(E/2))) / (2^300 * 2^173)) := by ring
    _ = K^2 * M * 2^(E%2) / 2^73 := by rw [g]; ring

theorem cut_of {i K q : ℕ} (h : mid i = K * 2^q) : cut i = (K:ℝ) * 2^q / 2^150 := by
  unfold cut
  rw [h]
  push_cast
  ring

/-- `value_at`, elaborated here so that its powers use the same instances as this file. -/
theorem value_at' {k m : ℕ} (lo : 2^23 ≤ m) (hi : m ≤ 2^24) : value F.n (k*2^23+m) = m*2^k :=
  value_at lo hi

/-- The midpoint below `n*2^q`, for `n` above `2^23`. -/
theorem mid_down {q n : ℕ} (n1 : 2^23 < n) (n2 : n ≤ 2^24) :
    mid (q*2^23 + n - 1) = (2*n-1) * 2^q := by
  unfold mid
  rw [show q*2^23 + n - 1 + 1 = q*2^23 + n by omega, show q*2^23 + n - 1 = q*2^23 + (n-1) by omega,
    value_at' (k := q) (m := n-1) (by omega) (by omega), value_at' (k := q) (m := n) (by omega) n2,
    ← Nat.add_mul]
  congr 1
  omega

/-- The midpoint below `2^23*2^q`, whose lower neighbor has a smaller exponent. -/
theorem mid_low {q n : ℕ} (e : n = 2^23) : mid (q*2^23 + n - 1) < 2*n*2^q := by
  subst e
  have v : value F.n (q*2^23 + 2^23) = 2^23*2^q := value_at' (by norm_num) (by norm_num)
  have s := value_strict (show q*2^23 + 2^23 - 1 < q*2^23 + 2^23 by omega)
  unfold mid
  rw [show q*2^23 + 2^23 - 1 + 1 = q*2^23 + 2^23 by omega]
  rw [v] at s ⊢
  linarith

/-- The midpoint above `n*2^q`. -/
theorem mid_up {q n : ℕ} (n1 : 2^23 ≤ n) (n2 : n ≤ 2^24) : (2*n+1) * 2^q ≤ mid (q*2^23 + n) := by
  unfold mid
  rw [value_at' (k := q) n1 n2]
  rcases Nat.lt_or_eq_of_le n2 with lt | rfl
  · rw [Nat.add_assoc, value_at' (k := q) (m := n+1) (by omega) lt, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [show q*2^23 + 2^24 + 1 = (q+1)*2^23 + (2^23+1) by omega,
      value_at' (k := q+1) (m := 2^23+1) (by norm_num) (by norm_num), pow_succ 2 q]
    nlinarith [Nat.zero_le (2^q)]

end RsqrtReal

open RsqrtReal in
/-- **`as_if_rsqrtf_cr` is correctly rounded.** For every positive finite input, normal or
subnormal, the result is the binary32 number nearest to the real number `1/sqrt x`, ties to even. -/
theorem rsqrtf_correct {x : BitVec 32} (fx : finite x) (pos : 0 < real x) :
    Nearest (1 / √(real x)) (as_if_rsqrtf_cr x) := by
  obtain ⟨p, t⟩ := word_pos fx pos
  obtain ⟨M, E, n, hv, M1, M2, E1, E2, hw, n1, n2, below, above⟩ := Rsqrt.positive p t
  have rx : real x = (M:ℝ) * 2^E / 2^173 := by
    have c := val_code x
    have v : val x = (value F.n x.toNat : ℤ) := by
      rw [← Int.natAbs_of_nonneg (c.2.1 (by omega)), c.1, Nat.mod_eq_of_lt (by omega)]
    have hv' : (value F.n x.toNat : ℝ) * 2^24 = M * 2^E := by exact_mod_cast hv
    unfold real
    rw [v, Int.cast_natCast, div_eq_div_iff (by positivity) (by positivity),
      show (2:ℝ)^173 = 2^24*2^149 by norm_num, ← mul_assoc, hv']
  have q0 : (200 - E/2) + E/2 = 200 := by omega
  generalize 200 - E/2 = q at hw q0
  have hc : (as_if_rsqrtf_cr x).toNat = q*2^23 + n := by rw [hw, BitVec.toNat_ofNat]; omega
  have vc : value F.n (q*2^23 + n) = n * 2^q := value_at n1 n2
  have sq := square_scale rx q0
  have r2 : (2:ℝ)^(E%2) ≤ 2 := by
    rcases Nat.mod_two_eq_zero_or_one E with e | e <;> rw [e] <;> norm_num
  have Mr : (M:ℝ) < 2^24 := by exact_mod_cast M2
  have M0 : (0:ℝ) ≤ M := Nat.cast_nonneg _
  apply nearest_strict (by omega) (by omega)
  · -- The midpoint below the result is below `1/sqrt x`.
    rw [hc]
    rcases Nat.lt_or_eq_of_le n1 with lt | eq
    · rw [cut_of (mid_down (q := q) lt n2)]
      apply below_inv pos
      rw [sq]
      have b : ((2^(E%2)*M*((2*n-1)*(2*n-1)) : ℕ) : ℝ) < 2^73 := by exact_mod_cast below
      push_cast at b
      have : ((2*n-1 : ℕ) : ℝ)^2 * M * 2^(E%2) < 2^73 := by nlinarith
      rw [div_lt_one (by positivity)]
      exact this
    · -- The result is `1/2` times a power of two: its lower neighbor is closer.
      have m1 := mid_low (q := q) eq.symm
      have c1 : cut (q*2^23 + n - 1) < ((2*n : ℕ) : ℝ) * 2^q / 2^150 := by
        unfold cut
        have : (mid (q*2^23 + n - 1) : ℝ) < ((2*n*2^q : ℕ) : ℝ) := by exact_mod_cast m1
        push_cast at this ⊢
        gcongr
      refine lt_trans c1 (below_inv pos ?_)
      rw [sq]
      have e : (n:ℝ) = 2^23 := by exact_mod_cast eq.symm
      push_cast
      rw [e, div_lt_one (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left r2 M0]
  · -- The midpoint above the result is above `1/sqrt x`.
    rw [hc]
    have m2 := mid_up (q := q) n1 n2
    have c2 : ((2*n+1 : ℕ) : ℝ) * 2^q / 2^150 ≤ cut (q*2^23 + n) := by
      unfold cut
      have : ((((2*n+1) * 2^q : ℕ)) : ℝ) ≤ (mid (q*2^23 + n) : ℝ) := by exact_mod_cast m2
      push_cast at this ⊢
      gcongr
    refine lt_of_lt_of_le (above_inv pos (by positivity) ?_) c2
    rw [sq]
    have b : (2:ℝ)^73 < ((2^(E%2)*M*((2*n+1)*(2*n+1)) : ℕ) : ℝ) := by exact_mod_cast above
    push_cast at b ⊢
    rw [one_lt_div (by positivity)]
    nlinarith

/-- The remaining inputs. `+0` gives `+inf`, `-0` gives `-inf`, `+inf` gives `+0`, negative
numbers and `-inf` give the NaN `0x7fc00000`, and a NaN gives a NaN. -/
theorem rsqrtf_special :
    as_if_rsqrtf_cr 0#32 = 0x7f800000#32 ∧ as_if_rsqrtf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_rsqrtf_cr 0x7f800000#32 = 0#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 →
      as_if_rsqrtf_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 →
      0x7f800000 < (as_if_rsqrtf_cr x).toNat % 2^31 := by
  obtain ⟨z, nz, inf, neg, nan⟩ := Rsqrt.special
  refine ⟨z, nz, inf, neg, fun x h => ?_⟩
  rw [nan x h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
