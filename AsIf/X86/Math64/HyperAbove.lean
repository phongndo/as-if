import AsIf.Machine.Math64.HyperAbove
import AsIf.X86.Calls64
import AsIf.X86.Math64.More

/-!
The bytes of `asif_m64_hyper_above` in the x86-64 image. It returns the result of the Lean
definition for enough steps, or the program stops in `abort`: without memory, or from `2^54` limbs
on.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace HyperAbove

abbrev call : Call := { Calls64.asif_m64_hyper_above with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  HyperSide.callee Calls64.asif_m64_hyper_side]

/-- The registers at the call of `hyper_side`. -/
def head : Head where
  vars := [(7, .half, 64), (2, .half, 64), (8, .half, 64), (9, .word, 64), (13, .word, 64),
    (12, .word, 32), (5, .word, 32), (3, .word, 32)]
  regs := [(1, .node 1), (4, .plus 4 (2^64-56)), (6, .node 6), (14, .node 1), (15, .node 6)]
  saved := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15), (2^64-24, .node 14),
    (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

def heads : Heads := [(0x29e8, head)]

machine_literal first := (X64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (X64.hcfg [] callees call heads.cut) 100 0x29e8
  (head.state (X64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [kind1, s1, ze1, n, n1, kind2, s2, ze2] => n1 = n ∧
    HyperAbove.Loop args [kind1, s1, ze1, n, kind2, s2, ze2] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

end HyperAbove

/-- The bytes of `asif_m64_hyper_above` keep its contract, if the functions that they call do. -/
theorem HyperAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ HyperAbove.callees, X64.HFn E Ab d) :
    X64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above) := by
  refine X64.fn_of_heap ?_
  refine X64.hfn_cut (H := HyperAbove.heads) (q := fun _ => HyperAbove.body) (l := [])
    Nat.lt_wfRel.wf HyperAbove.Inv HyperAbove.left HyperAbove.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨HyperAbove.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [kind, m, s, zm, ze], _ => ?_
    unfold HyperAbove.first
    dsimp only [Callee.heap, Math64.hyper_above, Calls64.asif_m64_hyper_above, X64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold HyperAbove.head
    wp_ends
    wp_prune
    wp_inline
    have w (x : W64) : lo ((Un.zext 32).eval x) = lo x := Machine.lo_up (lo x)
    exact ⟨rfl, ⟨⟨rfl, rfl, rfl⟩, ⟨w _, w _, w _⟩,
      HyperAbove.going p (HyperAbove.x86_start s ze)⟩, rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [kind, m, s, zm, ze], _, [kind1, s1, ze1, n, n1, kind2, s2, ze2], _ => ?_
    obtain ⟨rfl, ⟨c1, c2, g⟩, rfl⟩ := inv
    unfold HyperAbove.body
    dsimp only [Callee.heap, Math64.hyper_above, Calls64.asif_m64_hyper_above, X64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := HyperSide.on g.1 g.2.1 c1
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [Doubling.x86_again] at z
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
      exact ⟨⟨rfl, ⟨c2, c2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_hyper_above` is right**, for all arguments for which the search
ends. It rests on the code of `asif_m64_hyper_side`. -/
theorem hyper_above {E : Env} {Ab : State → Prop}
    (side : X64.HFn E Ab (HyperSide.callee Calls64.asif_m64_hyper_side)) :
    X64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above) :=
  HyperAbove.right (List.forall_mem_cons.mpr ⟨more, List.forall_mem_singleton.mpr side⟩)

end AsIf.X86.Machine64
