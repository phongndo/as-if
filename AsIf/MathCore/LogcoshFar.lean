import AsIf.MathCore.LogcoshMain

/-! `a - ln 2` for the words next to `ln 2`, and the bits of `ln 2`. -/

namespace AsIf.Logcosh
open MathCore EFT EFT.Lane Grid

/-- The pair `r` is the exact sum of `a` and the two words of `-ln 2`. -/
def exactPair (a : W) (r : DF) : Bool :=
  decide (r.hi.toNat % F.sign < F.inf) && decide (r.lo.toNat % F.sign < F.inf) &&
    decide (2^24*(val r.lo).natAbs ≤ (val r.hi).natAbs) &&
    decide (val r.hi + val r.lo = val a + val 0xbf317218#32 + val 0x3102e308#32)

/-- The 281 words around `ln 2`, where the sum cancels most bits. -/
theorem less_fast : ((List.range 281).all fun i => forceWord (BitVec.ofNat 32 (0x3f317218 - 140 + i)) fun a =>
    lessF a (exactPair a)) = true := by decide +kernel

theorem less_exact {i : Nat} (h : i < 281) :
    exactPair (BitVec.ofNat 32 (0x3f317218 - 140 + i)) (less (BitVec.ofNat 32 (0x3f317218 - 140 + i))) = true := by
  have ok := List.all_eq_true.mp less_fast i (List.mem_range.mpr h)
  rwa [forceWord_eq, lessF_eq] at ok

/-- `ln 2` is far from every multiple of `2^-k`: the bits after bit `k` are neither all 0 nor all 1. -/
theorem ln2_bits : ((List.range 22).all fun k => decide (2^(91-k) ≤ Sigmoid1.ln2N % 2^(100-k)) &&
    decide (Sigmoid1.ln2N % 2^(100-k) + 2^(91-k) ≤ 2^(100-k))) = true := by decide +kernel

/-- A midpoint is a multiple of `2^-k`, or it is small. -/
theorem lattice (i k : Nat) : (∃ n, mid i = n*2^(150-k)) ∨ mid i < 2^24*2^(150-k) := by
  obtain ⟨M, E, em, m24, -, -⟩ := mid_spec i
  rw [em]
  by_cases h : 150 - k ≤ E
  · left
    refine ⟨(2*M+1)*2^(E-(150-k)), ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  · right
    have a : 2^(E+1) ≤ 2^(150-k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at a
    have b : (2*M+1)*2^E < 2^25*2^E := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
    omega

/-- The same in units of `2^(2e-301)`, for the squares of the small words. -/
theorem small_lattice (i e : Nat) : (∃ n, mid i*2^151 = n*2^(2*e+1)) ∨ mid i*2^151 < 2^25*2^(2*e) := by
  obtain ⟨M, E, em, m24, -, -⟩ := mid_spec i
  rw [em]
  by_cases h : 2*e+1 ≤ E + 151
  · left
    refine ⟨(2*M+1)*2^(E+151-(2*e+1)), ?_⟩
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  · right
    rw [Nat.mul_assoc, ← Nat.pow_add]
    have a : 2^(E+151) ≤ 2^(2*e) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a) (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide)))

end AsIf.Logcosh
