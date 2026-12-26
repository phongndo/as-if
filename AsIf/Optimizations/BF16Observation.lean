import AsIf.Semantics.Observation
import AsIf.X86.BF16Lanes

/-!
Recover the gradual BF16 word after a conversion that flushes binary32
subnormals. The only initial information is the hardware output. We count
distinct answers for one word and characterize the necessary rereads for
independent lanes. The latter model gives a probe the whole original word.
It makes no assumptions about the cost or granularity of a memory access.
-/

namespace AsIf.BF16.Observed

open Observation X86

/-- The unsigned encoding already includes the sign. The largest lost
increment reaches the smallest normal BF16 word of that sign. -/
theorem bounds (x : DWord) :
    (neBF16 x).toNat ≤ spec x ∧ spec x ≤ (neBF16 x).toNat + 128 := by
  rw [hardware]
  split
  · have bound : x.toNat < 0x100000000 := x.isLt
    simp only [spec]
    split
    · omega
    · split <;> omega
  · omega

/-- For r = z + k, use the binary32 encoding z * 65536 + k * 65535.
This stays below the first normal binade even at k = 128. Its distance
from the exact expansion of r is only k binary32 steps. -/
private def witness (z : Word) (r : Nat) : DWord :=
  BitVec.ofNat 32 (65535 * r + z.toNat)

private theorem witness_eq {z : Word} (zero : z.toNat % 0x8000 = 0) {r : Nat}
    (lo : z.toNat ≤ r) (hi : r ≤ z.toNat + 128) :
    neBF16 (witness z r) = z ∧ spec (witness z r) = r := by
  have bound : z.toNat < 65536 := z.isLt
  have signs : z.toNat = 0 ∨ z.toNat = 0x8000 := by omega
  have bits : (witness z r).toNat = 65535 * r + z.toNat := by
    rw [witness, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have tiny : (witness z r).toNat % 0x80000000 < 0x800000 := by
    rcases signs with plus | minus
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  constructor
  · rw [← BitVec.toNat_inj, hardware, ite_eq_left tiny]
    omega
  · rw [← biasShift_eq_spec]
    have nowrap : (witness z r).toNat + 0x7fff + (witness z r).toNat / 65536 % 2 <
        0x100000000 := by omega
    simp only [biasShift]
    rw [ite_eq_right (by omega), Nat.mod_eq_of_lt nowrap]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- Exactly 129 gradual words at each signed zero, including both endpoints. -/
theorem zero_range {z : Word} (zero : z.toNat % 0x8000 = 0) (r : Nat) :
    (∃ x, neBF16 x = z ∧ spec x = r) ↔ z.toNat ≤ r ∧ r ≤ z.toNat + 128 := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    exact bounds x
  · rintro ⟨lo, hi⟩
    exact ⟨_, witness_eq zero lo hi⟩

def guard (w : Word) : Option Nat :=
  if w.toNat % 0x8000 = 0 then none else some w.toNat

/-- Maximal among guards with only the converted word. The input x
witnesses reachability, so a forced answer cannot be vacuous. -/
theorem guard_exact (x : DWord) :
    Exact (fun y => neBF16 y = neBF16 x) spec (guard (neBF16 x)) := by
  intro r
  unfold guard
  split
  · rename_i zero
    obtain ⟨a, ha, ea⟩ := (zero_range zero (neBF16 x).toNat).mpr (by omega)
    obtain ⟨b, hb, eb⟩ := (zero_range zero ((neBF16 x).toNat + 128)).mpr (by omega)
    have no : ¬ ∃ t, Forces (fun y => neBF16 y = neBF16 x) spec t := by
      apply collision (x := a) (y := b) ha hb
      omega
    exact ⟨(fun h => nomatch h), fun h => False.elim (no ⟨r, h⟩)⟩
  · rename_i nonzero
    have ok : Forces (fun y => neBF16 y = neBF16 x) spec (neBF16 x).toNat := by
      intro y hy
      have e : (neBF16 y).toNat = (neBF16 x).toNat := congrArg BitVec.toNat hy
      rw [hardware y] at e
      split at e <;> omega
    rw [Option.some.injEq]
    exact ⟨fun h => h ▸ ok, fun h => (ok x rfl).symm.trans (h x rfl)⟩

/-! A sharp information bound. An encoder can see the entire input.
Computing the message here already involves the specification. -/

def correction (x : DWord) : Fin 129 :=
  ⟨spec x - (neBF16 x).toNat, by have := bounds x; omega⟩

theorem sufficient : Sufficient (fun x => (neBF16 x, correction x)) spec := by
  apply sufficient_of_decoder (fun p : Word × Fin 129 => p.1.toNat + p.2.val)
  intro x
  exact Nat.add_sub_of_le (bounds x).1

theorem necessary {k : Nat} {send : DWord → Fin k}
    (ok : Sufficient (fun x => (neBF16 x, send x)) spec) : 129 ≤ k := by
  have pairs : ((List.range 129).map (witness 0)).Pairwise
      (Confusable neBF16 id spec) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_range] at hi hj
    simp only [List.getElem_range]
    have zero : (0 : Word).toNat % 0x8000 = 0 := rfl
    have a := witness_eq zero (r := i) (Nat.zero_le _) (by omega)
    have b := witness_eq zero (r := j) (Nat.zero_le _) (by omega)
    refine ⟨witness 0 i, witness 0 j, rfl, rfl, a.1.trans b.1.symm, ?_⟩
    rw [a.2, b.2]
    omega
  simpa using alphabet (main := neBF16) (side := id) (send := send) ok pairs

variable {n : Nat}

/-- A transcript contains all hardware results and the original words
at the probed indices. Inputs have no cross-lane constraints. -/
def compatible (x : Fin n → DWord) (read : Fin n → Prop) (y : Fin n → DWord) : Prop :=
  (∀ i, neBF16 (y i) = neBF16 (x i)) ∧ (∀ i, read i → y i = x i)

/-- On each actual input, a set of reads determines the complete gradual
row exactly when it covers every signed zero. Even an original zero can
be replaced at a single unread lane without changing the transcript. -/
theorem reread_iff (x : Fin n → DWord) (read : Fin n → Prop) :
    Forces (compatible x read) (fun y => spec ∘ y) (spec ∘ x) ↔
      ∀ i, (neBF16 (x i)).toNat % 0x8000 = 0 → read i := by
  constructor
  · intro forced i zero
    apply Classical.byContradiction
    intro missed
    obtain ⟨w, same, diff⟩ := ((guard_exact (x i)).reject_iff (x := x i) rfl).mp
      (by simp [guard, zero])
    let y := fun j => if j = i then w else x j
    have at_i : y i = w := ite_eq_left rfl
    have consistent : compatible x read y := by
      constructor
      · intro j
        by_cases e : j = i
        · subst j
          rw [at_i]
          exact same
        · simp only [y, ite_eq_right e]
      · intro j hj
        exact ite_eq_right (show j ≠ i from fun e => missed (e ▸ hj))
    have eq := congrFun (forced y consistent) i
    change spec (y i) = spec (x i) at eq
    rw [at_i] at eq
    exact diff eq.symm
  · intro cover y h
    funext i
    by_cases zero : (neBF16 (x i)).toNat % 0x8000 = 0
    · exact congrArg spec (h.2 i (cover i zero))
    · have ok := (guard_exact (x i) (neBF16 (x i)).toNat).mp (by simp [guard, zero])
      exact (ok (y i) (h.1 i)).trans (ok (x i) rfl).symm

/-- The packed VPTESTNMW mask marks exactly the necessary lanes. -/
theorem packed_reread_iff (a b : Zmm) (read : Fin 32 → Prop) :
    let x := fun i : Fin 32 => BF16Lanes.input a b i.val
    Forces (compatible x read) (fun y => spec ∘ y) (spec ∘ x) ↔
      ∀ i : Fin 32, BF16Lanes.probe (Zmm.cvt2 b a) i.val = true → read i := by
  dsimp only
  rw [reread_iff]
  apply forall_congr'
  intro i
  have lane : Zmm.cvt2 b a i.val = neBF16 (BF16Lanes.input a b i.val) := by
    simp only [Zmm.cvt2, BF16Lanes.input]
    split <;> rfl
  simp only [BF16Lanes.probe, Zmm.testNW, Zmm.bcW, decide_eq_true i.isLt,
    Bool.true_and, beq_iff_eq, lane]
  rw [← BitVec.toNat_inj, BitVec.toNat_and,
    show (0x7fff : Word).toNat = 2^15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show 2^15 = 32768 from rfl, show (0 : Word).toNat = 0 from rfl]

end AsIf.BF16.Observed
