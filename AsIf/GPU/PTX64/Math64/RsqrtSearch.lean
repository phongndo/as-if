import AsIf.GPU.PTX64.Loop
import AsIf.GPU.PTX64.Math64.Bisect
import AsIf.GPU.PTX64.Specs

/-!
**The PTX text of `asif_m64_rsqrt_search` computes the Lean definition**, for all words. The
mathematics of the loop is in `AsIf/Machine/Math64/Bisect.lean`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.Machine.Bisect

-- The counter, the bit and the root.
ptx_lift_loops asif_m64_rsqrt_search [(0x5, {
    vars := [(176, .word, 64), (180, .word, 64), (184, .word, 64)]
    regs := [(64, .node 64), (132, .node 0), (475, .node 65)] })]

namespace RsqrtSearch

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [m], [n, b, y] => Going (fun y => asif_m64_rsqrt_above m y != 0) y b n
  | _, _ => False

def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 0 0).toNat

end RsqrtSearch

attribute [local irreducible] asif_m64_rsqrt_search in
theorem rsqrtSearch {W : World} :
    Fulfils W Lib.asif_m64_rsqrt_search Specs.asif_m64_rsqrt_search := by
  ptx_start_loops asif_m64_rsqrt_search [] RsqrtSearch.Inv RsqrtSearch.left
  · machine_goal [m]
    exact going_first _
  loop_pieces
  machine_goal [m] [n, b, y]
  replace inv : Going (fun y => asif_m64_rsqrt_above m y != 0) y b n := inv
  extract_lets x1 x2 x3
  have e : x3 = cond (asif_m64_rsqrt_above m (y + b) != 0) (y + b) y := by
    rw [Math64.Rsqrt.below_x86, ← Math64.Rsqrt.squareHigh_swap, BitVec.add_comm y b]
  refine ⟨fun h => ?_, fun h => Bisect.step inv h e⟩
  exact (Bisect.last inv h e).trans (Math64.Rsqrt.search_done m)

end AsIf.GPU.PTX64.Machine64
