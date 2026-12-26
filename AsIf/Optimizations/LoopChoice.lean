import AsIf.Semantics.ThresholdChoice
import AsIf.MathCore.Source

/-!
The two-iteration example in tests/llvm/adversarial/loop-freeze.ll.
The model starts with a defined selection of 0 or 2 at a dynamic use.
LLVM supplies the semantics of those choices. Here we prove the effect
of sharing them on the two-bit trace and on the actual returned XOR.
-/

namespace AsIf.Observation.Loop

open Shared MathCore

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def input (x : Bool) : W := if x then 0x40000000 else 0

def test (x : Bool) (_ : Bool) := flt (as_if_sechf_cr (input x)) 0x3f000000

theorem evaluate (x i : Bool) : test x i = x := by
  unfold test
  cases x <;> decide +kernel

def exitBit (bits : Bool → Bool) := xor (bits false) (bits true)

def either (_ : Bool) := True

theorem constant : Forces either (exitBit ∘ test) false := by
  intro x _
  simp [Function.comp, exitBit, evaluate]

variable {G : Type}

theorem trace (g : Bool → G) :
    Refines (choices either) (split test g) either test ↔ g false = g true := by
  have order : Nested either test :=
    fun _ _ => .inl fun _ _ h => h
  have changes (i : Bool) : Varies either test i :=
    ⟨true, false, trivial, trivial, evaluate _ _, evaluate _ _⟩
  rw [nested ⟨false,trivial⟩ order]
  constructor
  · exact fun keep => keep _ _ (changes false) (changes true)
  · intro same i j _ _
    cases i <;> cases j <;> simp [same]

/-- In general a projection could conceal a broken trace. Here the
single returned bit witnesses every unsafe split of the two uses. -/
theorem returned (g : Bool → G) :
    Refines (choices either) (exitBit ∘ split test g) either (exitBit ∘ test) ↔
      g false = g true := by
  classical
  constructor
  · intro ok
    apply Classical.byContradiction
    intro splitChoice
    let f := fun i => decide (g false = i)
    have wrong := ok.transfer constant f (fun _ => trivial)
    simp [Function.comp, exitBit, split, evaluate, f, splitChoice] at wrong
  · exact fun same => ((trace g).mpr same).post exitBit

theorem counterexample :
    ¬ Refines (choices either) (exitBit ∘ split test id) either (exitBit ∘ test) :=
  fun ok => Bool.false_ne_true ((returned id).mp ok)

end AsIf.Observation.Loop
