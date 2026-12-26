import AsIf.X86.BF16MaskedCode
import AsIf.X86.BF16MaskedLanes
import AsIf.X86.BF16Row

/-!
Count information in the actual loads. Quantifying over arbitrary
permissions avoids guessing a read set from the outputs or the branch
condition. For the code between a packed probe and the first store,
accepting exactly a set of dword reads is equivalent to those answers
determining every result. This concerns architectural accesses, with no
claim about speculation or cache-line traffic.
-/

namespace AsIf.X86.BF16Masked

open Packed BF16Lanes Observation
open BF16Row (src probeOps)

variable {s : State}

private theorem halves (p : Permissions) (a : Nat) (k : Mask) :
    ((∀ i, i < 16 → k i = true → p.read (a + 4*i) 4) ∧
      (∀ i, i < 16 → Mask.shrD k 16 i = true → p.read (a + 64 + 4*i) 4)) ↔
    ∀ i, i < 32 → active k (Mask.shrD k 16) i → p.read (a + 4*i) 4 := by
  constructor
  · rintro ⟨lo, hi⟩ i bound hit
    unfold active at hit
    split at hit
    · exact lo i (by omega) hit
    · rw [show a+4*i = a+64+4*(i-16) by omega]
      exact hi _ (by omega) hit
  · intro read
    constructor
    · intro i hi on
      exact read i (by omega) (by simp [active, hi, on])
    · intro i hi on
      rw [show a+64+4*i = a+4*(16+i) by omega]
      exact read _ (by omega) (by simp [active, show ¬ 16+i < 16 by omega, on])

private theorem pairs (p : Permissions) (m : Memory) (a : Nat) :
    ((∀ i, i < 32 → reads m a i → p.read (a + 4*i) 4) ∧
      (∀ i, i < 32 → reads m (a+128) i → p.read (a + 128 + 4*i) 4)) ↔
    ∀ i : Fin 64, pairReads m a i → p.read (a + 4*i.val) 4 := by
  constructor
  · rintro ⟨lo, hi⟩ i on
    unfold pairReads at on
    split at on
    · exact lo _ (by omega) on
    · rw [show a+4*i.val = a+128+4*(i.val-32) by omega]
      exact hi _ (by omega) on
  · intro read
    constructor
    · intro i hi on
      exact read ⟨i, by omega⟩ (by simp [pairReads, hi, on])
    · intro i hi on
      rw [show a+128+4*i = a+4*(32+i) by omega]
      exact read ⟨32+i, by omega⟩ (by simp [pairReads, show ¬ 32+i < 32 by omega, on])

/-- The four actual masked load instructions, with their register values
at each load. Their permissions are necessary as well as sufficient. -/
theorem repair_allowed (p : Permissions) (r : s.z 0 = Zmm.bcW 0x7fff) :
    Safe p (eval s probeOps) repair ↔
      ∀ i : Fin 64, pairReads s.mem (src s) i → p.read (src s + 4*i.val) 4 := by
  let a := src s
  let k := Zmm.testNW (direct s.mem a) (s.z 0)
  let j := Zmm.testNW (direct s.mem (a+128)) (s.z 0)
  simp only [repair, reread, List.cons_append, List.nil_append, Safe, Allowed, true_and, and_true]
  change ((∀ i, i < 16 → k i = true → p.read (a + 4*i) 4) ∧
    (∀ i, i < 16 → Mask.shrD k 16 i = true → p.read (a + 64 + 4*i) 4) ∧
    (∀ i, i < 16 → j i = true → p.read (a + 128 + 4*i) 4) ∧
    (∀ i, i < 16 → Mask.shrD j 16 i = true → p.read (a + 128 + 64 + 4*i) 4)) ↔ _
  rw [← and_assoc, halves, halves]
  unfold k j
  rw [r]
  exact pairs p s.mem a

/-- Instructions between the branch that follows a probe and the
common stores. The offset and fall-through come from 'again'. -/
def beforeStore (t : State) := if taken t .nonzero then repair else []

theorem zero_test (r : s.z 0 = Zmm.bcW 0x7fff) :
    (eval s probeOps).zf = true ↔ ∀ i : Fin 64, ¬ pairReads s.mem (src s) i := by
  change Mask.orZeroD (Zmm.testNW (direct s.mem (src s+128)) (s.z 0))
    (Zmm.testNW (direct s.mem (src s)) (s.z 0)) = true ↔ _
  rw [r, Mask.orZero_iff]
  constructor
  · intro masks i
    unfold pairReads
    split
    · rename_i low
      rw [reads_iff _ _ _ low]
      exact Bool.eq_false_iff.mp (masks i.val low).2
    · have hi : i.val-32 < 32 := by omega
      rw [reads_iff _ _ _ hi]
      exact Bool.eq_false_iff.mp (masks _ hi).1
  · intro no i hi
    have a := no ⟨i, by omega⟩
    have b := no ⟨32+i, by omega⟩
    simp only [pairReads, ite_eq_left hi, ite_eq_right (show ¬ 32+i < 32 by omega),
      Nat.add_sub_cancel_left, reads_iff _ _ i hi] at a b
    exact ⟨Bool.eq_false_iff.mpr b, Bool.eq_false_iff.mpr a⟩

/-- For an arbitrary set of dword permissions, does this execution need
more? The answer is independent of the addresses of the destination. -/
theorem permission_iff (p : Permissions) (r : s.z 0 = Zmm.bcW 0x7fff) :
    let t := eval s probeOps
    Safe p t (beforeStore t) ↔
      ∀ i : Fin 64, pairReads s.mem (src s) i → p.read (src s + 4*i.val) 4 := by
  dsimp only [beforeStore]
  split
  · exact repair_allowed p r
  · rename_i clear
    have no := (zero_test r).mp (by simpa [taken] using clear)
    exact ⟨fun _ i hit => False.elim (no i hit), fun _ => trivial⟩

/-- Sharp post-probe access theorem. Even an alternative method with
free computation and all packed answers must learn these same inputs.
One missed word permits a counterexample within the original byte array. -/
theorem minimal (p : Permissions) (r : s.z 0 = Zmm.bcW 0x7fff) :
    let t := eval s probeOps
    let read := fun i : Fin 64 => p.read (src s + 4*i.val) 4
    Safe p t (beforeStore t) ↔
      Forces (fun m : Memory => (∀ b, b < src s ∨ src s+256 ≤ b → m b = s.mem b) ∧
          BF16.Observed.compatible (words s.mem (src s)) read (words m (src s)))
        (fun m => (output m (src s) ∘ Fin.val : Fin 64 → Nat))
        (output s.mem (src s) ∘ Fin.val) := by
  dsimp only
  exact (permission_iff p r).trans (memory_reread_iff ..).symm

end AsIf.X86.BF16Masked
