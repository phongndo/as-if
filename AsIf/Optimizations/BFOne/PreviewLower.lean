import AsIf.Optimizations.BFOne.Preview
import AsIf.Optimizations.BFOne.Clique

/-!
Fifty-four reachable binary32 words force the entire preview tradeoff.
Zero, hidden powers and the next larger power supply exactly the
collisions needed by the general threshold-message lower bound.
-/

namespace AsIf.BFOne.Message.Preview

open Observation ThresholdMessages X86

private def lower (s : Bool) (g : Nat) :=
  32768*s.toNat + 128*(9*g+18) + 24

def witness (s : Bool) (g : Nat) : DWord :=
  BitVec.ofNat 32 (65536 * lower s g + 32768)

private def check (s : Bool) (g : Nat) (offset : Bool) (c : Word) (expected : Nat) : Prop :=
  let t := factors (9*g+18) s.toNat offset c
  wideResult 0x7fc00000 t = witness s g ∧ target 0x7fc00000 t = expected

/- These facts concern actual triples. In the last case the changed
product compensates the addend and gives an exact tie. -/
set_option exponentiation.threshold 3072 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem instances :
    ∀ (s : Bool) (g : Fin 27),
      check s g.val false 0 (lower s g.val) ∧
      (∀ j : Fin (g.val+1),
        check s g.val false (power s.toNat j.val) (lower s g.val+1) ∧
        check s g.val false (power (!s).toNat j.val) (lower s g.val)) ∧
      (g.val+1 < 27 → check s g.val true (power s.toNat (g.val+1)) (lower s g.val)) := by
  unfold check
  decide +kernel

variable {k m : Nat}

/-- Even a decoder with a separate lookup table for every possible wide
word must respect the bound. -/
theorem necessary (ok : Feasible k (m+1)) : 54 ≤ k*m := by
  obtain ⟨pre, send, decode, all⟩ := ok
  let p := fun s g => pre (witness s g)
  let zero := fun q => send q 0
  let tag := fun q (s : Bool) j => send q (power s.toNat j)
  have separate (s g u v c d a b) (x : check s g u c a) (y : check s g v d b) (ne : a ≠ b) :
      send (p s g) c ≠ send (p s g) d := by
    have realizes {u c a} (h : check s g u c a) :
        decode (witness s g) (send (p s g) c) = a := by
      let t := factors (9*g+18) s.toNat u c
      have hit : decode (wideResult 0x7fc00000 t)
          (send (pre (wideResult 0x7fc00000 t)) (side t)) = target 0x7fc00000 t :=
        all _ (by unfold Odd.wideNaN; decide +kernel) _ _ _
      have keep : side t = c := by unfold t factors; dsimp only; split <;> rfl
      unfold t at hit keep
      rw [h.1, h.2, keep] at hit
      exact hit
    intro same
    exact ne ((realizes x).symm.trans ((congrArg _ same).trans (realizes y)))
  suffices h : Separates 27 p zero tag from h.necessary
  constructor
  · intro s i hi j small
    have row := instances s ⟨i, hi⟩
    exact separate s i _ _ _ _ _ _ (row.2.1 ⟨j, by dsimp; omega⟩).1 row.1 (by dsimp; omega)
  · intro s i hi j small l le
    have row := instances s ⟨i, hi⟩
    exact separate s i _ _ _ _ _ _ (row.2.1 ⟨j, by dsimp; omega⟩).1
      (row.2.1 ⟨l, by dsimp; omega⟩).2 (by dsimp; omega)
  · intro s i hi j small
    have row := instances s ⟨i, by omega⟩
    exact separate s i _ _ _ _ _ _ (row.2.1 ⟨j, by dsimp; omega⟩).1
      (row.2.2 hi) (by dsimp; omega)

/-- One preview symbol requires 55 replies. A binary reply requires
54 preview symbols. The same formula covers every intermediate choice. -/
theorem frontier : Feasible k (m+1) ↔ 54 ≤ k*m := ⟨necessary, sufficient⟩

end AsIf.BFOne.Message.Preview
