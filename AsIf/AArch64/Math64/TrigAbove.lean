import AsIf.AArch64.Math64.More
import AsIf.AArch64.Math64.TrigSide

/-!
The bytes of `asif_m64_trig_above` and `asif_m64_sinpi_above` in the AArch64 image. They return the
result of the Lean definition for enough steps, or the program stops in `abort`: without memory, or
from `2^54` limbs on.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace TrigAbove

noncomputable abbrev self : Callee := Math64.trig_above Calls64.asif_m64_trig_above
abbrev call : Call := { Calls64.asif_m64_trig_above with heap := true }

abbrev callees : HCallees := [More.callee Calls64.asif_m64_more,
  TrigSide.callee Calls64.asif_m64_trig_side]

/-- The registers at the call of `trig_side`. -/
def head : Head where
  vars := [(0, .half, 64), (2, .half, 64), (3, .half, 64), (5, .half, 64), (25, .word, 64),
    (24, .word, 32), (22, .word, 32), (21, .word, 32), (19, .word, 32)]
  regs := [(1, .node 1), (4, .node 4), (20, .node 4), (23, .node 1), (31, .plus 31 (2^64-80))] ++
    [27, 28, 29, 48, 50, 52, 54, 56, 58, 60, 62].map fun r => (r, .node r)
  saved := [(2^64-80, .node 26), (2^64-72, .node 25), (2^64-64, .node 24), (2^64-56, .node 23),
    (2^64-48, .node 22), (2^64-40, .node 21), (2^64-32, .node 20), (2^64-24, .node 19),
    (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x306c, head)]

machine_literal first := (A64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (A64.hcfg [] callees call heads.cut) 100 0x306c
  (head.state (A64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  TrigAbove.Loop args vs ∧ K = h

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 4 0).toNat

end TrigAbove

/-- The bytes of `asif_m64_trig_above` keep its contract, if the functions that they call do. -/
theorem TrigAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ TrigAbove.callees, A64.HFn E Ab d) : A64.Fn E Ab TrigAbove.self := by
  refine A64.fn_of_heap ?_
  refine A64.hfn_cut (H := TrigAbove.heads) (q := fun _ => TrigAbove.body) (l := [])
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
      Calls64.asif_m64_trig_above, A64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold TrigAbove.head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨TrigAbove.start p ⟨rfl, rfl, rfl, rfl⟩ (TrigAbove.cleared c u d yk), rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [c, m, u, d, ym, yk], _, [c1, u1, d1, y1, n, c2, u2, d2, y2], _ => ?_
    obtain ⟨⟨a1, a2, g⟩, rfl⟩ := inv
    unfold TrigAbove.body
    dsimp only [TrigAbove.self, Callee.heap, Math64.trig_above,
      Calls64.asif_m64_trig_above, A64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := TrigSide.on g.1 g.2.1 a1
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
        rw [TrigAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (TrigAbove.stop g z)
    · heap_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold TrigAbove.head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨⟨a2, a2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_trig_above` is right**, for all arguments for which the
search ends. This assumes what `Library` says about the C library. -/
theorem trig_above {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above) :=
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
  vars := [(0, .half, 64), (2, .half, 64), (4, .half, 64), (24, .word, 64), (23, .word, 32),
    (21, .word, 32), (19, .word, 32)]
  regs := [(1, .node 1), (3, .node 3), (20, .node 3), (22, .node 1), (31, .plus 31 (2^64-64))] ++
    [25, 26, 27, 28, 29, 48, 50, 52, 54, 56, 58, 60, 62].map fun r => (r, .node r)
  saved := [(2^64-64, .node 24), (2^64-56, .node 23), (2^64-48, .node 22), (2^64-40, .node 21),
    (2^64-32, .node 20), (2^64-24, .node 19), (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x2ff0, head)]

machine_literal first := (A64.hcfg [] callees call heads.cut).prog call.args 100
machine_literal body := run (A64.hcfg [] callees call heads.cut) 100 0x2ff0
  (head.state (A64.hcfg [] callees call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  SinpiAbove.Loop args vs ∧ K = h

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

end SinpiAbove

/-- The bytes of `asif_m64_sinpi_above` keep its contract, if the functions that they call do. -/
theorem SinpiAbove.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ SinpiAbove.callees, A64.HFn E Ab d) : A64.Fn E Ab SinpiAbove.self := by
  refine A64.fn_of_heap ?_
  refine A64.hfn_cut (H := SinpiAbove.heads) (q := fun _ => SinpiAbove.body) (l := [])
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
      Calls64.asif_m64_sinpi_above, A64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold SinpiAbove.head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨SinpiAbove.start p, rfl⟩
  · intro X K₀ K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [c, m, k, ym, yk], _, [c1, k1, y1, n, c2, k2, y2], _ => ?_
    obtain ⟨⟨a1, a2, g⟩, rfl⟩ := inv
    unfold SinpiAbove.body
    dsimp only [SinpiAbove.self, Callee.heap, Math64.sinpi_above,
      Calls64.asif_m64_sinpi_above, A64.call]
    repeat wp_step
    heap_call e [⟨r, rfl⟩] := SinpiSide.on g.1 g.2.1 a1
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
      exact ⟨⟨⟨a2, a2, t.1⟩, rfl⟩, t.2⟩

/-- **The machine code of `asif_m64_sinpi_above` is right**, for all arguments for which the
search ends. This assumes what `Library` says about the C library. -/
theorem sinpi_above {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above) :=
  SinpiAbove.right fun d hd => by
    simp only [SinpiAbove.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact more
    · exact sinpi_side

end AsIf.AArch64.Machine64
