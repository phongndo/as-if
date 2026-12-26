import AsIf.X86.PackedDecode

/-!
Reuse a proved control-flow region after moving it in the text.
The certificate compares *decoded blocks*, including both outgoing
edges. The instruction set here has no PC-relative data accesses. No
hypothesis about displacements or the assembler survives the check.
-/

namespace AsIf.X86.Packed

/-- A closed region. For each source block check the target operations
and the exact control transfer, including the fall-through address. -/
def agrees (old new : Code) (move : Nat → Nat) (region : List Nat) (pc : Nat) : Prop :=
  match decodeAt old pc with
  | none => False
  | some (ops, Exit.ret) => decodeAt new (move pc) = some (ops, Exit.ret)
  | some (ops, Exit.branch cc yes no) =>
      decodeAt new (move pc) = some (ops, Exit.branch cc (move yes) (move no)) ∧
        yes ∈ region ∧ no ∈ region

instance (old new : Code) (move : Nat → Nat) (region : List Nat) (pc : Nat) :
    Decidable (agrees old new move region pc) := by
  unfold agrees
  split <;> infer_instance

/-- Run exactly the same basic blocks on the same states and permissions. -/
theorem ReachesRet.relocate {old new : Code} {move : Nat → Nat} {region : List Nat}
    {p : Permissions} {pc : Nat} {s t : State}
    (path : ReachesRet p old pc s t)
    (check : ∀ i ∈ region, agrees old new move region i) (entry : pc ∈ region) :
    ReachesRet p new (move pc) s t := by
  induction path with
  | jump dec safe _ ih =>
    have same := check _ entry
    unfold agrees at same
    rw [dec] at same
    apply ReachesRet.jump same.1 safe
    have step := ih (by split; exact same.2.1; exact same.2.2)
    rwa [apply_ite move] at step
  | done dec safe stack =>
    have same := check _ entry
    unfold agrees at same
    rw [dec] at same
    exact ReachesRet.done same safe stack

end AsIf.X86.Packed
