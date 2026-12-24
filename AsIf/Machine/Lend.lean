import AsIf.Machine.Transforms

/-!
A contract in a larger program.

A theorem about a function names the chunks of the program that it needs. It holds in every program
that has these chunks (`Implements.more`, `Transforms.more`).
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

variable {A : Abi} {P P' : List Chunk} {E : Env} {Ab : State → Prop} {c : Call}

theorem Ready.fewer {frame : Nat} {s : State} (r : Ready A P' E frame s) (h : ∀ d ∈ P, d ∈ P') :
    Ready A P E frame s := { r with program := fun d m => r.program d (h d m) }

theorem Transforms.more {start : W64} {pre : List W64 → Heap → Prop}
    {post : List W64 → Heap → List W64 → Heap → Prop} (t : Transforms A P E Ab start c pre post)
    (h : ∀ d ∈ P, d ∈ P') : Transforms A P' E Ab start c pre post :=
  fun s args R K pc r => t s args R K pc (r.fewer h)

theorem Implements.more {entry : Nat} {pre : List W64 → Prop} {f : Nat → List W64 → W64}
    (t : Implements A P E Ab entry c pre f) (h : ∀ d ∈ P, d ∈ P') :
    Implements A P' E Ab entry c pre f :=
  fun s args pc r => t s args pc (r.fewer h)

end AsIf.Machine
