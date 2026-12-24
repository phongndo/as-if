import AsIf.X86.Math64.More
import AsIf.X86.Math64.TanSide

/-!
The bytes of `asif_m64_tan_above` and `asif_m64_tanpi_above` in the x86-64 image. They return the
result of the Lean definition for enough steps, or the program stops in `abort`: without memory, or
from `2^54` limbs on.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace TanAbove

noncomputable abbrev self : Callee := Math64.tan_above Calls64.asif_m64_tan_above
abbrev call : Call := { Calls64.asif_m64_tan_above with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  TanSide.callee Calls64.asif_m64_tan_side]

/-- The registers at the call of `tan_side`. -/
def head : Head where
  vars := [(6, .half, 64), (2, .half, 64), (8, .half, 64), (9, .word, 64), (13, .word, 64),
    (15, .word, 32), (5, .word, 32), (3, .word, 32)]
  regs := [(1, .node 1), (4, .plus 4 (2^64-56)), (7, .node 7), (12, .node 7), (14, .node 1)]
  saved := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15), (2^64-24, .node 14),
    (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

def heads : Heads := [(0x7bc7, head)]

machine_literal first := (X64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (X64.hcfg [] callees call heads.cut) 100 0x7bc7
  (head.state (X64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [u1, d1, k1, n, n1, u2, d2, k2] => n1 = n ∧
    TanAbove.Loop args [u1, d1, k1, n, u2, d2, k2] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

end TanAbove

/-- The bytes of `asif_m64_tan_above` keep its contract, if the functions that they call do. -/
theorem TanAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ TanAbove.callees, X64.HFn E Ab d) : X64.Fn E Ab TanAbove.self := by
  refine X64.fn_of_heap ?_
  refine X64.hfn_cut (H := TanAbove.heads) (q := fun _ => TanAbove.body) (l := [])
    Nat.lt_wfRel.wf TanAbove.Inv TanAbove.left TanAbove.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨TanAbove.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [m, u, d, ym, k], _ => ?_
    unfold TanAbove.first
    dsimp only [TanAbove.self, Callee.heap, Math64.tan_above, Calls64.asif_m64_tan_above, X64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold TanAbove.head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, TanAbove.start p, rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [m, u, d, ym, k], _, [u1, d1, k1, n, n1, u2, d2, k2], _ => ?_
    obtain ⟨rfl, ⟨c1, c2, g⟩, rfl⟩ := inv
    unfold TanAbove.body
    dsimp only [TanAbove.self, Callee.heap, Math64.tan_above, Calls64.asif_m64_tan_above, X64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := TanSide.on g.1 g.2.1 c1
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
        rw [TanAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (TanAbove.stop g z)
    · heap_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold TanAbove.head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨rfl, ⟨c2, c2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_tan_above` is right**, for all arguments for which the search
ends. This assumes what `Library` says about the C library. -/
theorem tan_above {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.tan_above Calls64.asif_m64_tan_above) :=
  TanAbove.right fun d hd => by
    simp only [TanAbove.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact more
    · exact tan_side

namespace TanpiAbove

noncomputable abbrev self : Callee := Math64.tanpi_above Calls64.asif_m64_tanpi_above
abbrev call : Call := { Calls64.asif_m64_tanpi_above with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  TanpiSide.callee Calls64.asif_m64_tanpi_side]

/-- The registers at the call of `tanpi_side`. -/
def head : Head where
  vars := [(6, .half, 64), (1, .half, 64), (8, .word, 64), (12, .word, 64), (5, .word, 32),
    (3, .word, 32)]
  regs := [(2, .node 2), (4, .plus 4 (2^64-40)), (7, .node 7), (13, .node 13), (14, .node 2),
    (15, .node 7)]
  saved := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15), (2^64-24, .node 14),
    (2^64-32, .node 12), (2^64-40, .node 3)]

def heads : Heads := [(0x7c20, head)]

machine_literal first := (X64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (X64.hcfg [] callees call heads.cut) 100 0x7c20
  (head.state (X64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [s1, k1, n, n1, s2, k2] => n1 = n ∧ TanpiAbove.Loop args [s1, k1, n, s2, k2] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 2 0).toNat

end TanpiAbove

/-- The bytes of `asif_m64_tanpi_above` keep its contract, if the functions that they call do. -/
theorem TanpiAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ TanpiAbove.callees, X64.HFn E Ab d) : X64.Fn E Ab TanpiAbove.self := by
  refine X64.fn_of_heap ?_
  refine X64.hfn_cut (H := TanpiAbove.heads) (q := fun _ => TanpiAbove.body) (l := [])
    Nat.lt_wfRel.wf TanpiAbove.Inv TanpiAbove.left TanpiAbove.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨TanpiAbove.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [m, s, ym, k], _ => ?_
    unfold TanpiAbove.first
    dsimp only [TanpiAbove.self, Callee.heap, Math64.tanpi_above,
      Calls64.asif_m64_tanpi_above, X64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold TanpiAbove.head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, TanpiAbove.start p, rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [m, s, ym, k], _, [s1, k1, n, n1, s2, k2], _ => ?_
    obtain ⟨rfl, ⟨c1, c2, g⟩, rfl⟩ := inv
    unfold TanpiAbove.body
    dsimp only [TanpiAbove.self, Callee.heap, Math64.tanpi_above,
      Calls64.asif_m64_tanpi_above, X64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := TanpiSide.on g.1 g.2.1 c1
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
        rw [TanpiAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (TanpiAbove.stop g z)
    · heap_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold TanpiAbove.head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨rfl, ⟨c2, c2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_tanpi_above` is right**, for all arguments for which the
search ends. This assumes what `Library` says about the C library. -/
theorem tanpi_above {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.tanpi_above Calls64.asif_m64_tanpi_above) :=
  TanpiAbove.right fun d hd => by
    simp only [TanpiAbove.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact more
    · exact tanpi_side

end AsIf.X86.Machine64
