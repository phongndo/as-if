import AsIf.Machine.Math64.LimbSteps
import AsIf.X86.Math64.More
import AsIf.X86.Math64.TrigSide

/-!
The bytes of `asif_m64_trig_above` and `asif_m64_sinpi_above` in the x86-64 image. They return the
result of the Lean definition for enough steps, or the program stops in `abort`: without memory, or
from `2^54` limbs on.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace TrigAbove

noncomputable abbrev self : Callee := Math64.trig_above Calls64.asif_m64_trig_above
abbrev call : Call := { Calls64.asif_m64_trig_above with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  TrigSide.callee Calls64.asif_m64_trig_side]

/-- The registers at the call of `trig_side`. -/
def head : Head where
  vars := [(12, .half, 32), (14, .half, 32), (15, .half, 32), (6, .half, 32), (2, .word, 64),
    (5, .word, 64)]
  slots := [(2^64-80, .half, 32), (2^64-76, .half, 32), (2^64-72, .half, 32), (2^64-68, .half, 32)]
  regs := [(4, .plus 4 (2^64-88)), (7, .node 8), (13, .node 6)]
  saved := [(0, .node 127), (2^64-64, .node 6), (2^64-56, .node 8), (2^64-48, .node 3),
    (2^64-40, .node 12), (2^64-32, .node 13), (2^64-24, .node 14), (2^64-16, .node 15),
    (2^64-8, .node 5)]

def heads : Heads := [(0x21a7, head)]

machine_literal first := (X64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (X64.hcfg [] callees call heads.cut) 100 0x21a7
  (head.state (X64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [c1, u1, d1, y1, n, n1, c2, u2, d2, y2] => n1 = n ∧
    TrigAbove.Loop args [c1, u1, d1, y1, n, c2, u2, d2, y2] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 4 0).toNat

end TrigAbove

/-- The bytes of `asif_m64_trig_above` keep its contract, if the functions that they call do. -/
theorem TrigAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ TrigAbove.callees, X64.HFn E Ab d) : X64.Fn E Ab TrigAbove.self := by
  refine X64.fn_of_heap ?_
  refine X64.hfn_cut (H := TrigAbove.heads) (q := fun _ => TrigAbove.body) (l := [])
    Nat.lt_wfRel.wf TrigAbove.Inv TrigAbove.left TrigAbove.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨TrigAbove.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [c, m, u, d, ym, yk], _ => ?_
    unfold TrigAbove.first
    dsimp only [TrigAbove.self, Callee.heap, Math64.trig_above,
      Calls64.asif_m64_trig_above, X64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold TrigAbove.head
    wp_slots
    wp_prune
    wp_inline
    exact ⟨rfl, TrigAbove.start p (TrigAbove.cleared c u d yk) (TrigAbove.cleared c u d yk), rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [c, m, u, d, ym, yk], _, [c1, u1, d1, y1, n, n1, c2, u2, d2, y2], _ => ?_
    obtain ⟨rfl, ⟨a1, a2, g⟩, rfl⟩ := inv
    unfold TrigAbove.body
    dsimp only [TrigAbove.self, Callee.heap, Math64.trig_above,
      Calls64.asif_m64_trig_above, X64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := TrigSide.on g.1 g.2.1 a1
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
        rw [TrigAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (TrigAbove.stop g z)
    · heap_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold TrigAbove.head
      wp_slots
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨rfl, ⟨a2, a2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_trig_above` is right**, for all arguments for which the
search ends. This assumes what `Library` says about the C library. -/
theorem trig_above {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above) :=
  TrigAbove.right fun d hd => by
    simp only [TrigAbove.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact more
    · exact trig_side

namespace SinpiAbove

noncomputable abbrev self : Callee := Math64.sinpi_above Calls64.asif_m64_sinpi_above
abbrev call : Call := { Calls64.asif_m64_sinpi_above with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  SinpiSide.callee Calls64.asif_m64_sinpi_side]

/-- The registers at the call of `sinpi_side`. -/
def head : Head where
  vars := [(7, .half, 64), (2, .half, 64), (8, .half, 64), (9, .word, 64), (13, .word, 64),
    (12, .word, 32), (5, .word, 32), (3, .word, 32)]
  regs := [(1, .node 1), (4, .plus 4 (2^64-56)), (6, .node 6), (14, .node 1), (15, .node 6)]
  saved := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15), (2^64-24, .node 14),
    (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

def heads : Heads := [(0x2127, head)]

machine_literal first := (X64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (X64.hcfg [] callees call heads.cut) 100 0x2127
  (head.state (X64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [c1, k1, y1, n, n1, c2, k2, y2] => n1 = n ∧
    SinpiAbove.Loop args [c1, k1, y1, n, c2, k2, y2] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

end SinpiAbove

/-- The bytes of `asif_m64_sinpi_above` keep its contract, if the functions that they call do. -/
theorem SinpiAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ SinpiAbove.callees, X64.HFn E Ab d) : X64.Fn E Ab SinpiAbove.self := by
  refine X64.fn_of_heap ?_
  refine X64.hfn_cut (H := SinpiAbove.heads) (q := fun _ => SinpiAbove.body) (l := [])
    Nat.lt_wfRel.wf SinpiAbove.Inv SinpiAbove.left SinpiAbove.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨SinpiAbove.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl p
    match args, hl with
    | [c, m, k, ym, yk], _ => ?_
    unfold SinpiAbove.first
    dsimp only [SinpiAbove.self, Callee.heap, Math64.sinpi_above,
      Calls64.asif_m64_sinpi_above, X64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold SinpiAbove.head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, SinpiAbove.start p, rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [c, m, k, ym, yk], _, [c1, k1, y1, n, n1, c2, k2, y2], _ => ?_
    obtain ⟨rfl, ⟨a1, a2, g⟩, rfl⟩ := inv
    unfold SinpiAbove.body
    dsimp only [SinpiAbove.self, Callee.heap, Math64.sinpi_above,
      Calls64.asif_m64_sinpi_above, X64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := SinpiSide.on g.1 g.2.1 a1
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
        rw [SinpiAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (SinpiAbove.stop g z)
    · heap_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold SinpiAbove.head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨rfl, ⟨a2, a2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_sinpi_above` is right**, for all arguments for which the
search ends. This assumes what `Library` says about the C library. -/
theorem sinpi_above {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above) :=
  SinpiAbove.right fun d hd => by
    simp only [SinpiAbove.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact more
    · exact sinpi_side

end AsIf.X86.Machine64
