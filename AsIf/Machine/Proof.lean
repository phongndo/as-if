import AsIf.Machine.Link
import AsIf.Machine.InRom
import AsIf.Machine.Arith
import AsIf.Machine.Float
import AsIf.Machine.Diff

/-!
Everything that a proof about a function of the binary64 images imports, and small lemmas for it.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- The entries of a table, with the constant on the right as `machine_simp` writes the address. -/
instance {c : Sym.Chunk} {n off : Nat} {a : W64} {A : Range.Abs} [h : In a A] :
    In (c.get n (a + BitVec.ofNat 64 off)) (romRange c n off A) :=
  ⟨by rw [BitVec.add_comm]; exact romRange_has h.has⟩

/-- `simp only` with the sets for the operations, the signs and the order of the operands, and with the
rules in brackets. It writes a proof of each step. Plain `simp only` leaves steps such as
`cond false a b = b` to the kernel, which then can unfold `b`, a function with a loop, and runs out of
memory. -/
syntax "machine_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| machine_norm $[$l]?) => `(tactic|
      simp -implicitDefEqProofs only [machine_simp, machine_float, machine_ac] $[$l]?)
  | `(tactic| machine_norm [$ls,*] $[$l]?) => `(tactic|
      simp -implicitDefEqProofs only [machine_simp, machine_float, machine_ac, $ls,*] $[$l]?)

/-- A fact about a small word, from its cases. `by decide +kernel` proves the cases. -/
theorem by_index {P : W64 → Prop} {r : W64} (n : Nat) (h : r.toNat < n)
    (key : ∀ i < n, P (BitVec.ofNat 64 i)) : P r := by
  have := key r.toNat h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

end AsIf.Machine
