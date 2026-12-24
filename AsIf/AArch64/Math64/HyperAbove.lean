import AsIf.Machine.Math64.HyperAbove
import AsIf.AArch64.Calls64
import AsIf.AArch64.Math64.More

/-!
The bytes of `asif_m64_hyper_above` in the AArch64 image. It returns the result of the Lean
definition for enough steps, or the program stops in `abort`: without memory, or from `2^54` limbs
on.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace HyperAbove

abbrev call : Call := { Calls64.asif_m64_hyper_above with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  HyperSide.callee Calls64.asif_m64_hyper_side]

/-- The registers at the call of `hyper_side`. -/
def head : Head where
  vars := [(0, .half, 64), (2, .half, 64), (4, .half, 64), (24, .word, 64), (23, .word, 32),
    (21, .word, 32), (19, .word, 32)]
  regs := [(1, .node 1), (3, .node 3), (20, .node 3), (22, .node 1), (31, .plus 31 (2^64-64))] ++
    [25, 26, 27, 28, 29, 48, 50, 52, 54, 56, 58, 60, 62].map fun r => (r, .node r)
  saved := [(2^64-64, .node 24), (2^64-56, .node 23), (2^64-48, .node 22), (2^64-40, .node 21),
    (2^64-32, .node 20), (2^64-24, .node 19), (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x38dc, head)]

machine_literal first := (A64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (A64.hcfg [] callees call heads.cut) 100 0x38dc
  (head.state (A64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [kind1, s1, ze1, n, kind2, s2, ze2] =>
    HyperAbove.Loop args [kind1, s1, ze1, n, kind2, s2, ze2] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

end HyperAbove

/-- The bytes of `asif_m64_hyper_above` keep its contract, if the functions that they call do. -/
theorem HyperAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ HyperAbove.callees, A64.HFn E Ab d) :
    A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above) := by
  refine A64.fn_of_heap ?_
  refine A64.hfn_cut (H := HyperAbove.heads) (q := fun _ => HyperAbove.body) (l := [])
    Nat.lt_wfRel.wf HyperAbove.Inv HyperAbove.left HyperAbove.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨HyperAbove.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [kind, m, s, zm, ze], _ => ?_
    unfold HyperAbove.first
    dsimp only [Callee.heap, Math64.hyper_above, Calls64.asif_m64_hyper_above, A64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold HyperAbove.head
    wp_ends
    wp_prune
    wp_inline
    have w (x : W64) : lo ((Un.zext 32).eval x) = lo x := Machine.lo_up (lo x)
    exact ⟨⟨⟨rfl, rfl, rfl⟩, ⟨w _, w _, w _⟩, HyperAbove.going p (HyperAbove.arm_start s ze)⟩, rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [kind, m, s, zm, ze], _, [kind1, s1, ze1, n, kind2, s2, ze2], _ => ?_
    obtain ⟨⟨c1, c2, g⟩, rfl⟩ := inv
    unfold HyperAbove.body
    dsimp only [Callee.heap, Math64.hyper_above, Calls64.asif_m64_hyper_above, A64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := HyperSide.on g.1 g.2.1 c1
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [Doubling.arm_again] at z
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [HyperAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (HyperAbove.stop g z)
    · heap_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold HyperAbove.head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨⟨c2, c2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_hyper_above` is right**, for all arguments for which the search
ends. It rests on the code of `asif_m64_hyper_side`. -/
theorem hyper_above {E : Env} {Ab : State → Prop}
    (side : A64.HFn E Ab (HyperSide.callee Calls64.asif_m64_hyper_side)) :
    A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above) :=
  HyperAbove.right (List.forall_mem_cons.mpr ⟨more, List.forall_mem_singleton.mpr side⟩)

end AsIf.AArch64.Machine64
