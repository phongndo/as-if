import AsIf.Float.Unary32

/-!
From a 24-step restoring square root to the binary32 IEEE reference.
The proof uses its existing midpoint characterization. No call to a
native square root is used to decide an answer.
-/

namespace AsIf.Grid

/-- Once the exact radical is in a closed-open cell, a single product
comparison suffices. This includes both sides of a power of two. -/
theorem root_cell {n q x k r : Nat} (hn : 2 ≤ n) (hr : RootRNE n q x r)
    (lo : value n k ^ 2 ≤ radicand n q x) (hi : radicand n q x < value n (k+1) ^ 2) :
    r = k + if product n k < radicand n q x then 1 else 0 := by
  have cut := (root_iff hn).mp hr
  have a : k ≤ r := by
    by_cases z : k = 0
    · omega
    have smaller := increasing (by omega : 0 < n) (show k-1 < k by omega)
    have lt := Nat.mul_lt_mul_of_pos_right smaller (show 0 < value n k by omega)
    have b := (cut (k-1)).mpr (by
      rw [product, Nat.sub_add_cancel (by omega)]
      rw [Nat.pow_two] at lo
      exact Nat.lt_of_lt_of_le lt lo)
    omega
  have b : r ≤ k+1 := by
    have next := increasing (by omega : 0 < n) (Nat.lt_succ_self (k+1))
    have lt : radicand n q x < product n (k+1) := by
      rw [Nat.pow_two] at hi
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (Nat.le_of_lt next))
    have := cut (k+1)
    omega
  have := cut k
  split <;> omega

end AsIf.Grid

namespace AsIf.Unary32
open Grid Format Radix
local notation "H" => (0x800000 : Nat)

/-- Initial word, radix exponent and output exponent in the shader. -/
def rootWord (p : Parts) : Nat := p.m * 2^(7 + (p.e+95)%2)
def rootBase (p : Parts) : Nat := (p.e+95)/2 - 1

def sqrtCore (p : Parts) : Nat :=
  let t := (run (rootWord p) 24).partialRoot
  rootBase p * H + t.q + if t.q < t.r then 1 else 0

theorem root_scale {x : Nat} (p : Parts) (eq : value H x * 2^33 = p.m * 2^p.e) :
    radicand H 149 x = rootWord p * 2^16 * (2^rootBase p)^2 := by
  rw [radicand, show 149 = 33 + 116 by decide, Nat.pow_add, ← Nat.mul_assoc, eq,
    rootWord, rootBase, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, Nat.mul_assoc,
    ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  congr 2
  omega

private theorem qnext (q : Nat) : (q+1)^2 = q^2 + 2*q + 1 := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.pow_two]
  omega

private theorem root_mant (p : Parts) (lo : H ≤ p.m) (hi : p.m < 2*H) :
    let w := rootWord p
    let t := (run w 24).partialRoot
    w < 2^32 ∧ H ≤ t.q ∧ t.q < 2*H ∧
    t.q^2 + t.r = w * 2^16 ∧ t.r ≤ 2*t.q := by
  have lower : 2^30 ≤ rootWord p := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ 7 + (p.e+95)%2 by omega)
    exact (show H * 2^7 ≤ p.m * 2^(7 + (p.e+95)%2) from Nat.mul_le_mul lo h)
  have upper : rootWord p < 2^32 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 + (p.e+95)%2 ≤ 8 by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p.m h)
      (Nat.mul_lt_mul_of_pos_right hi (by decide : 0 < 2^8))
  obtain ⟨eq, rem, bound⟩ := root24 _ upper
  refine ⟨upper, ?_, bound, eq, rem⟩
  apply Nat.le_of_not_gt
  intro small
  have sq := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 2
  rw [qnext] at sq
  omega

private theorem remainder_test {x j : Nat} (t : QR) (lo : H ≤ t.q) (hi : t.q < 2*H)
    (eq : radicand H 149 x = (t.q^2 + t.r) * (2^j)^2) (rem : t.r ≤ 2*t.q) :
    let k := j*H+t.q
    value H k ^ 2 ≤ radicand H 149 x ∧
    radicand H 149 x < value H (k+1) ^ 2 ∧
    (product H k < radicand H 149 x ↔ t.q < t.r) := by
  have ⟨v, next⟩ := endpoints (j := j) (Or.inr lo) hi
  have pos := Nat.pow_pos (n := 2) (Nat.pow_pos (n := j) (by decide : 0 < 2))
  dsimp only
  rw [product, v, next, Nat.mul_pow, Nat.mul_pow, eq, qnext]
  refine ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_lt_mul_of_pos_right (by omega) pos, ?_⟩
  rw [Nat.mul_mul_mul_comm t.q, ← Nat.pow_two, Nat.mul_succ, ← Nat.pow_two]
  exact ⟨fun h => by have := Nat.lt_of_mul_lt_mul_right h; omega,
    fun h => Nat.mul_lt_mul_of_pos_right (by omega) pos⟩

theorem sqrtCore_correct {x : Nat} (pos : 0 < x) (fin : x < inf) :
    sqrtCore (normalize x) = root H 149 x 0x7f7fffff := by
  obtain ⟨lo, hi, _, _, eq⟩ := normalize_spec pos fin
  obtain ⟨_, a, b, t, rem⟩ := root_mant _ lo hi
  have scale := root_scale _ eq
  rw [← t] at scale
  obtain ⟨low, high, cut⟩ := remainder_test _ a b scale rem
  have spec := (root_correct (by decide : 2 ≤ H)
    (show x ≤ 0x7f7fffff by unfold inf at fin; omega) (by decide : 2^149 ≤ _)).2
  rw [root_cell (by decide) spec low high]
  simp only [sqrtCore, cut]

/-- Word policy of `rn_sqrt`, including signed zero and a fixed quiet NaN.
The core is only observed on positive finite inputs. -/
def sqrtBits (u : Nat) : Nat :=
  if u%sign = 0 then u
  else if inf < u then nan
  else if u = inf then inf
  else sqrtCore (normalize u)

/-- The reference operation for all input words, RN-even, canonical NaN.
No claim about floating-point exception flags or driver compilation. -/
theorem sqrt_correct (u : BitVec 32) :
    sqrtBits u.toNat = IEEE754.fsqrt binary32 .rn nan u.toNat := by
  generalize u.toNat = a
  unfold sqrtBits IEEE754.fsqrt
  change _ = if inf < a%sign then nan
    else if a%sign = 0 then a
    else if decide (sign ≤ a) then nan
    else if a%sign = inf then inf
    else root H 149 (a%sign) 0x7f7fffff
  by_cases neg : sign ≤ a
  · have past : inf < a := Nat.lt_of_lt_of_le (by decide) neg
    by_cases z : a%sign = 0
    · simp [z, inf]
    · simp [z, neg, past]
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge neg)]
    by_cases z : a = 0
    · simp [z, inf]
    by_cases large : inf < a
    · simp [large, z]
    by_cases top : a = inf
    · simp [top, sign, inf]
    simp only [z, large, neg, decide_false, Bool.false_eq_true, top, ite_false]
    exact sqrtCore_correct (by omega) (by omega)

end AsIf.Unary32
