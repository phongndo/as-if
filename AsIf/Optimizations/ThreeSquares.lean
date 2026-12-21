import AsIf.Optimizations.HypotMidpoint
import AsIf.Optimizations.Residual3

/-!
An exact binary32 midpoint for a three-dimensional norm forces a
common power of two in all three input magnitudes. In units of its
square every subtotal has at most 50 bits. This makes even the first
binary64 addition exact in any order.

The premise concerns the exact sum of squares. A rounded binary64 root
can hit a binary32 midpoint without satisfying it. All statements use
nonnegative integer grid units and observe values only.
-/

namespace AsIf.ThreeSquares
open Grid Format Hypot HypotExact Residual3

private theorem square_mod_four (a : Nat) : a^2 % 4 = a % 2 := by
  rw [Nat.pow_two, Nat.mul_mod]
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> omega

private theorem even_of_four {a b c : Nat} (h : 4 ∣ a^2 + b^2 + c^2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have h' := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.add_mod (a^2) (b^2), square_mod_four, square_mod_four, square_mod_four] at h'
  omega

/-- A multiple of four cannot be the sum of one, two or three odd
squares and any number of even squares. Divide all three inputs by two
and repeat. -/
theorem common_factor {a b c e : Nat} (h : (2^e)^2 ∣ a^2 + b^2 + c^2) :
    2^e ∣ a ∧ 2^e ∣ b ∧ 2^e ∣ c := by
  induction e generalizing a b c with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ' (n := e), Nat.mul_pow] at h
    have h4 : 4 ∣ a^2 + b^2 + c^2 := Nat.dvd_trans (Nat.dvd_mul_right _ _) h
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := even_of_four h4
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.mul_add, ← Nat.mul_add] at h
    obtain ⟨hu, hv, hw⟩ := ih (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2^2) h)
    rw [Nat.pow_succ']
    exact ⟨Nat.mul_dvd_mul_left _ hu, Nat.mul_dvd_mul_left _ hv, Nat.mul_dvd_mul_left _ hw⟩

/-- The power of two in an integral norm divides each magnitude. -/
theorem scaled_common_factor {a b c m e : Nat} (h : a^2 + b^2 + c^2 = (m * 2^e)^2) :
    2^e ∣ a ∧ 2^e ∣ b ∧ 2^e ∣ c := by
  apply common_factor
  rw [h, Nat.mul_pow]
  exact Nat.dvd_mul_left _ _

/-- Select each summand independently, including the empty and full sums. -/
def subtotal (x y z : Bool) (A B C : Nat) :=
  (if x then A else 0) + (if y then B else 0) + (if z then C else 0)

private theorem subtotal_mul (x y z : Bool) (A B C d : Nat) :
    subtotal x y z (A*d) (B*d) (C*d) = subtotal x y z A B C * d := by
  simp [subtotal, Nat.add_mul, apply_ite (fun n => n * d)]

/-- Every subset of the three squares fits the same scale with a
coefficient strictly below 2^50. No assumption on the order is needed. -/
theorem subtotal_bits {a b c m e : Nat} (hm : m < 2^25)
    (h : a^2 + b^2 + c^2 = (m * 2^e)^2) (x y z : Bool) :
    ∃ n < 2^50, subtotal x y z (a^2) (b^2) (c^2) = n * 2^(e*2) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := scaled_common_factor h
  rw [Nat.mul_pow] at h
  rw [Nat.mul_comm] at hu hv hw
  rw [hu, hv, hw, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at h ⊢
  rw [← Nat.add_mul, ← Nat.add_mul] at h
  have hs := Nat.mul_right_cancel (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))) h
  refine ⟨subtotal x y z (u^2) (v^2) (w^2), ?_, by rw [subtotal_mul, Nat.pow_mul]⟩
  have hsq : m^2 < 2^50 := Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0)
  apply Nat.lt_of_le_of_lt _ hsq
  rw [← hs]
  unfold subtotal
  apply Nat.add_le_add (Nat.add_le_add _ _) _ <;> split <;> omega

/-- In the subnormals and the first normal binade, successive values
are one unit apart. No integral sum of squares meets these cuts. -/
theorem no_unit_tie {i : Nat} (hi : i < 2 * binary32.n) (S : Nat) :
    4 * S ≠ midpoint4 binary32.n i := by
  have hdiv := (Nat.div_lt_iff_lt_mul binary32.nt).mpr hi
  have hs : spacing binary32.n i = 1 := by
    rw [spacing, show i / binary32.n - 1 = 0 by omega, Nat.pow_zero]
  rw [midpoint4, step binary32.nt, hs]
  have h := square_mod_four (value binary32.n i + (value binary32.n i + 1))
  omega

/-- An integral sum of squares cannot hit a half-integer midpoint.
All remaining binary32 ties have an odd coefficient below 2^25 and
a shift of at most 252, including the overflow boundary. -/
theorem midpoint_shape {i S : Nat} (hi : i < binary32.inf)
    (tie : 4 * S = midpoint4 binary32.n i) :
    ∃ m e, m < 2^25 ∧ m % 2 = 1 ∧ e ≤ 252 ∧ S = (m * 2^e)^2 := by
  obtain ⟨M, E, hM, hE, hsum⟩ := f32_midpoint_parts hi
  rw [midpoint4, hsum] at tie
  cases E with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one] at tie
    have h := square_mod_four (2*M+1)
    omega
  | succ e =>
    refine ⟨2*M+1, e, by omega, by omega, by omega, ?_⟩
    rw [Nat.pow_succ 2 e, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_pow] at tie
    exact Nat.mul_left_cancel (by decide : 0 < 4) tie

/-- At any true binary32 midpoint the eight subtotals, measured in
least binary64 subnormals, are exact finite binary64 values. The
input codes may appear in any order after removing their sign bits. -/
theorem midpoint_subtotal_exact {a b c i : Nat} (hi : i < binary32.inf)
    (tie : 4 * sum32 a b c = midpoint4 binary32.n i) (x y z : Bool) :
    ∃ r < binary64.inf,
      value binary64.n r = subtotal x y z (square a) (square b) (square c) := by
  obtain ⟨m, e, hm, _, he, hs⟩ := midpoint_shape hi tie
  obtain ⟨n, hn, hv⟩ := subtotal_bits hm (a := value binary32.n a)
    (b := value binary32.n b) (c := value binary32.n c) hs x y z
  unfold square
  rw [subtotal_mul, hv, Nat.mul_assoc, ← Nat.pow_add 2 (e*2) 776]
  exact exact_binary64 (Nat.lt_trans hn (by decide)) (by omega)

private theorem square_value {a : Nat} (ha : a < binary32.inf) :
    value binary64.n (HypotMidpoint.square a) = square a := by
  obtain ⟨u, _, hr, hv⟩ := widen_f32_exact ha
  have h := (square_exact ha).2.2
  rw [hr, hv] at h
  exact h

private theorem add_exact {x y A B : Nat} (hx : value binary64.n x = A)
    (hy : value binary64.n y = B) (h : ∃ p < binary64.inf, value binary64.n p = A+B) :
    HypotMidpoint.add x y < binary64.inf ∧
      value binary64.n (HypotMidpoint.add x y) = A+B := by
  obtain ⟨p, hp, hv⟩ := h
  have hr := round_exact binary64 (by decide : 0 < 1) (Nat.le_of_lt hp)
  rw [Nat.one_mul] at hr
  rw [HypotMidpoint.add, hx, hy, ← hv, hr]
  exact ⟨hp, rfl⟩

private theorem subtotal_pair (A B C : Nat) : subtotal true true false A B C = A + B := rfl
private theorem subtotal_full (A B C : Nat) : subtotal true true true A B C = A + B + C := rfl

/-- The first two squares may be any pair. Both nearest-even binary64
additions land exactly on finite grid points at a true tie. -/
theorem additions_exact {a b c i : Nat}
    (ha : a < binary32.inf) (hb : b < binary32.inf) (hc : c < binary32.inf)
    (hi : i < binary32.inf) (tie : 4 * sum32 a b c = midpoint4 binary32.n i) :
    let p := HypotMidpoint.add (HypotMidpoint.square a) (HypotMidpoint.square b)
    let s := HypotMidpoint.add p (HypotMidpoint.square c)
    p < binary64.inf ∧ value binary64.n p = square a + square b ∧
      s < binary64.inf ∧ value binary64.n s = square a + square b + square c := by
  have pair := midpoint_subtotal_exact hi tie true true false
  have full := midpoint_subtotal_exact hi tie true true true
  rw [subtotal_pair] at pair
  rw [subtotal_full] at full
  have hpair := add_exact (square_value ha) (square_value hb) pair
  exact ⟨hpair.1, hpair.2, add_exact hpair.2 (square_value hc) full⟩

/-- Nearest-even binary64 squares, two additions and a square root.
Inputs are binary32 magnitude codes. -/
def widenedRoot (a b c : Nat) :=
  let p := HypotMidpoint.add (HypotMidpoint.square a) (HypotMidpoint.square b)
  let s := HypotMidpoint.add p (HypotMidpoint.square c)
  root binary64.n binary64.q s binary64.last

/-- At a true tie the computed binary64 root is the exact midpoint.
Narrowing it once with ties to even gives the specified binary32 result
without any residual adjustment. -/
theorem root_exact {a b c i : Nat}
    (ha : a < binary32.inf) (hb : b < binary32.inf) (hc : c < binary32.inf)
    (hi : i < binary32.inf) (tie : 4 * sum32 a b c = midpoint4 binary32.n i) :
    let r := widenedRoot a b c
    r < binary64.inf ∧ 2 * value binary64.n r =
        (value binary32.n i + value binary32.n (i+1)) * 2^f32ToF64Shift ∧
      round binary32 (2^f32ToF64Shift) (value binary64.n r) = mag binary32 (sum32 a b c) := by
  let p := HypotMidpoint.add (HypotMidpoint.square a) (HypotMidpoint.square b)
  let s := HypotMidpoint.add p (HypotMidpoint.square c)
  obtain ⟨_, _, hs, hv⟩ := additions_exact ha hb hc hi tie
  obtain ⟨m, hm, _, hmid⟩ := HypotMidpoint.midpoint hi
  have hsq : value binary64.n m ^ 2 = sum32 a b c * (2^f32ToF64Shift)^2 := by
    have h := congrArg (fun n : Nat => n^2) hmid
    rw [Nat.mul_pow, Nat.mul_pow, ← midpoint4, ← tie, Nat.mul_assoc] at h
    exact Nat.mul_left_cancel (by decide : 0 < 4) h
  have hrad : value binary64.n s * 2^binary64.q = value binary64.n m ^ 2 := by
    rw [hsq, hv]
    unfold square sum32
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add 2 776 binary64.q,
      ← Nat.pow_mul 2 f32ToF64Shift 2, show 776 + binary64.q = f32ToF64Shift * 2 from rfl]
  have hr : widenedRoot a b c = m := by
    rw [widenedRoot, HypotMidpoint.root_mag binary64 hs, radicand, hrad]
    exact mag_exact_sq binary64 (Nat.le_of_lt hm)
  dsimp only
  rw [hr]
  refine ⟨hm, hmid, ?_⟩
  have hw : m = HypotMidpoint.wide binary64 (sum32 a b c * (2^f32ToF64Shift)^2) := by
    rw [← hsq]
    exact (HypotMidpoint.wide_exact binary64 (Nat.le_of_lt hm) (Nat.le_of_lt hs) hrad.symm).symm
  have narrow := HypotMidpoint.narrow_adjusted (dir := .eq) hw (by
    intros
    simp [hsq, HypotMidpoint.side])
  have same : HypotMidpoint.adjust m .eq = m := by
    unfold HypotMidpoint.adjust
    split <;> rfl
  rwa [same] at narrow

/-- For finite signed binary32 words, stripping the signs and running
the widened path agrees with the nearest-even three-dimensional norm on
every exact tie. Either sign of zero is allowed. -/
theorem hypot3_tie {x y z i : Nat} (nan : Nat)
    (hx : x % binary32.sign < binary32.inf)
    (hy : y % binary32.sign < binary32.inf)
    (hz : z % binary32.sign < binary32.inf) (hi : i < binary32.inf)
    (tie : 4 * sum32 (x % binary32.sign) (y % binary32.sign) (z % binary32.sign) =
      midpoint4 binary32.n i) :
    round binary32 (2^f32ToF64Shift) (value binary64.n
      (widenedRoot (x % binary32.sign) (y % binary32.sign) (z % binary32.sign))) =
      hypot3 binary32 nan x y z := by
  simp only [hypot3]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact (root_exact hx hy hz hi tie).2.2

/-- The 50-bit bound is sharp even for a proper subtotal. In least
binary32 subnormals the three inputs are k, 2k, 2k for k = 11184809.
Their norm is 3k, while the odd first subtotal 5k² exceeds 2^49. -/
theorem sharp :
    let a := 0x00aaaaa9
    let b := 0x012aaaa9
    let i := 0x017ffffd
    let t := value binary32.n a ^ 2 + value binary32.n b ^ 2
    a < binary32.inf ∧ b < binary32.inf ∧ i < binary32.inf ∧
      4 * sum32 a b b = midpoint4 binary32.n i ∧
      ¬ ∃ n < 2^49, ∃ e : Nat, t = n * 2^e := by
  intro a b i t
  have hl : 2^49 < t := by decide +kernel
  have ho : t % 2 = 1 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨n, hn, e, he⟩
  cases e with
  | zero => rw [Nat.pow_zero, Nat.mul_one] at he; omega
  | succ e => rw [Nat.pow_succ, ← Nat.mul_assoc] at he; omega

/-- The upper extreme is attainable with three nonzero finite inputs.
In units of 2^252 least binary32 subnormals they are 18631 times
(649, 1008, 1344), whose norm is 1801. The tie rounds to infinity. -/
theorem overflow_tie :
    let a := 0x7eb8807f
    let b := 0x7f0f47c8
    let c := 0x7f3f0a60
    a < binary32.inf ∧ b < binary32.inf ∧ c < binary32.inf ∧
      4 * sum32 a b c = midpoint4 binary32.n binary32.last ∧
      round binary32 (2^f32ToF64Shift) (value binary64.n (widenedRoot a b c)) =
        binary32.inf := by
  intro a b c
  have ha : a < binary32.inf := by decide +kernel
  have hb : b < binary32.inf := by decide +kernel
  have hc : c < binary32.inf := by decide +kernel
  have hi : binary32.last < binary32.inf := by decide
  have tie : 4 * sum32 a b c = midpoint4 binary32.n binary32.last := by decide +kernel
  refine ⟨ha, hb, hc, tie, ?_⟩
  rw [(root_exact ha hb hc hi tie).2.2]
  obtain ⟨bound, cmp⟩ := mag_correct binary32 (sum32 a b c)
  have := (cmp binary32.last hi).mpr (Or.inr ⟨tie.symm, by decide⟩)
  have := binary32.endpoint
  omega

private theorem absorbed {p X : Nat} (hp : p < binary64.inf)
    (hx : 2 * X < spacing binary64.n p) :
    round binary64 1 (value binary64.n p + X) = p := by
  have he := round_exact binary64 (by decide : 0 < 1) (Nat.le_of_lt hp)
  rw [Nat.one_mul] at he
  have lo := round_mono binary64 (by decide : 0 < 1) (by decide : 0 < 1)
    (Nat.mul_le_mul_left 1 (Nat.le_add_right (value binary64.n p) X))
  rw [he] at lo
  have hi := (round_correct binary64 (by decide : 0 < 1)
    (value binary64.n p + X)).2 p hp
  have step' := step binary64.nt p
  unfold Above at hi
  omega

/-- The converse fails. Two components form a true tie above an even
endpoint. The squared least subnormal moves the exact norm above it,
but the second binary64 addition loses it. The computed root is still
the exact midpoint, and narrowing it gives too small a word. -/
theorem false_tie :
    let a := 0x3f4cccd4
    let b := 0x3f19999f
    let c := 0x00000001
    let i := 0x3f800004
    let r := widenedRoot a b c
    midpoint4 binary32.n i < 4 * sum32 a b c ∧
      2 * value binary64.n r =
        (value binary32.n i + value binary32.n (i+1)) * 2^f32ToF64Shift ∧
      round binary32 (2^f32ToF64Shift) (value binary64.n r) = i ∧
      mag binary32 (sum32 a b c) = i+1 := by
  intro a b c i
  have ha : a < binary32.inf := by decide +kernel
  have hb : b < binary32.inf := by decide +kernel
  have hc : c < binary32.inf := by decide +kernel
  have hi : i < binary32.inf := by decide +kernel
  have h0 : 0 < binary32.inf := by decide
  have tie : 4 * sum32 a b 0 = midpoint4 binary32.n i := by decide +kernel
  have gt : midpoint4 binary32.n i < 4 * sum32 a b c := by decide +kernel
  let p := HypotMidpoint.add (HypotMidpoint.square a) (HypotMidpoint.square b)
  have pair := additions_exact ha hb h0 hi tie
  have hsp : 2 * square c < spacing binary64.n p := by
    have h1 : value binary64.n 0x3ff0000000000000 < square a + square b := by decide +kernel
    have h2 : 2 * square c < spacing binary64.n 0x3ff0000000000000 := by decide +kernel
    have hle : 0x3ff0000000000000 ≤ p := by
      apply Nat.le_of_not_gt
      intro h
      have h' := increasing binary64.nt h
      rw [pair.2.1] at h'
      omega
    exact Nat.lt_of_lt_of_le h2 (EFT.spacing_mono hle)
  have drop {x : Nat} (hx : x < binary32.inf) (h : 2 * square x < spacing binary64.n p) :
      HypotMidpoint.add p (HypotMidpoint.square x) = p := by
    rw [HypotMidpoint.add, square_value hx]
    exact absorbed pair.1 h
  have same : widenedRoot a b c = widenedRoot a b 0 := by
    dsimp only [widenedRoot]
    rw [drop hc hsp, drop h0 (by
      rw [show square 0 = 0 by decide +kernel, Nat.mul_zero]
      exact spacing_pos _ _)]
  have orig := root_exact ha hb h0 hi tie
  dsimp only
  rw [same, orig.2.2]
  refine ⟨gt, orig.2.1, ?_⟩
  have hlt := ((mag_correct binary32 (sum32 a b c)).2 i hi).mpr (Or.inl gt)
  have hle := (mag_correct binary32 (sum32 a b 0)).2 i hi
  have heven : i % 2 = 0 := by decide +kernel
  have hi' : i + 1 < binary32.inf := by decide +kernel
  have lo : midpoint4 binary32.n (i-1) < 4 * sum32 a b 0 := by decide +kernel
  have up : 4 * sum32 a b c < midpoint4 binary32.n (i+1) := by decide +kernel
  have lo' := ((mag_correct binary32 (sum32 a b 0)).2 (i-1) (by omega)).mpr (Or.inl lo)
  have up' := (mag_correct binary32 (sum32 a b c)).2 (i+1) hi'
  unfold AboveSq at hle up'
  omega

end AsIf.ThreeSquares
