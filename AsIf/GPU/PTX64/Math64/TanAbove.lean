import AsIf.GPU.PTX64.Math64.TanSide
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Loop
import AsIf.Machine.Math64.LimbSteps

/-!
The PTX text of `asif_m64_tan_above` and `asif_m64_tanpi_above`. They return the result of the Lean
definition for enough steps, or the thread stops: without memory, or from `2^54` limbs on.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace TanAbove

abbrev callees : List HCallee := [Lib.asif_m64_tan_side.hcallee HSpecs.asif_m64_tan_side,
  Lib.asif_m64_more.hcallee HSpecs.asif_m64_more]

/-- The registers at the loop: the arguments and the number of limbs. -/
def head : Head where
  vars := [(133, .word, 64), (137, .word, 64), (141, .word, 64), (140, .word, 64)]
  regs := [(132, .node 0), (136, .node 24), (localEnd, .node localEnd), (goBack, .node back)]

def heads : Heads := [(9, head)]
def cfg : Cfg := Lib.asif_m64_tan_above.hcfg [] callees Lib.asif_m64_tan_above.keep noTable
  heads.cut 10 (Lib.asif_m64_tan_above.call (Calls64.asif_m64_tan_above Math64.regs))

machine_literal first := cfg.prog (Calls64.asif_m64_tan_above Math64.regs).args 100
machine_literal body := run cfg 100 9 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [u, d, k, n] => Machine.TanAbove.Loop args [u, d, k, n, u, d, k] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

/-- The text keeps the contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (tan_side : HFulfils W Lib.asif_m64_tan_side HSpecs.asif_m64_tan_side)
    (more : HFulfils W Lib.asif_m64_more HSpecs.asif_m64_more) :
    Fulfils W Lib.asif_m64_tan_above Specs.asif_m64_tan_above := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := callees) (H := heads) (q := fun _ => body)
    Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel) ?_ (by decide +kernel) .nil
    (.cons (h.find _ Lib.asif_m64_tan_side.mem) tan_side
      (.cons (h.find _ Lib.asif_m64_more.mem) more .nil)) rfl ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [m, u, d, ym, k], _ => ?_
    unfold first
    dsimp only [Specs.asif_m64_tan_above, Spec.heap, Calls64.asif_m64_tan_above, Spec.of]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have t := Machine.TanAbove.start p
    exact ⟨⟨t.2.1, t.2⟩, rfl⟩
  · intro X K₀ K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [m, u, d, ym, k], _, [u1, d1, k1, n], _ => ?_
    obtain ⟨⟨a, -, g⟩, rfl⟩ := inv
    unfold body
    dsimp only [Specs.asif_m64_tan_above, Spec.heap, Calls64.asif_m64_tan_above, Spec.of]
    repeat wp_step
    ptx_call e [⟨r, rfl⟩] := TanSide.on g.1 g.2.1 a
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [again32] at z
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [Machine.TanAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (Machine.TanAbove.stop g z)
    · ptx_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨⟨a, a, t.1⟩, rfl⟩, t.2⟩

end TanAbove

namespace TanpiAbove

abbrev callees : List HCallee := [Lib.asif_m64_tanpi_side.hcallee HSpecs.asif_m64_tanpi_side,
  Lib.asif_m64_more.hcallee HSpecs.asif_m64_more]

/-- The registers at the loop: the arguments and the number of limbs. -/
def head : Head where
  vars := [(133, .word, 64), (137, .word, 64), (140, .word, 64)]
  regs := [(132, .node 0), (136, .node 16), (localEnd, .node localEnd), (goBack, .node back)]

def heads : Heads := [(8, head)]
def cfg : Cfg := Lib.asif_m64_tanpi_above.hcfg [] callees Lib.asif_m64_tanpi_above.keep noTable
  heads.cut 10 (Lib.asif_m64_tanpi_above.call (Calls64.asif_m64_tanpi_above Math64.regs))

machine_literal first := cfg.prog (Calls64.asif_m64_tanpi_above Math64.regs).args 100
machine_literal body := run cfg 100 8 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [s, k, n] => Machine.TanpiAbove.Loop args [s, k, n, s, k] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 2 0).toNat

/-- The text keeps the contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (tanpi_side : HFulfils W Lib.asif_m64_tanpi_side HSpecs.asif_m64_tanpi_side)
    (more : HFulfils W Lib.asif_m64_more HSpecs.asif_m64_more) :
    Fulfils W Lib.asif_m64_tanpi_above Specs.asif_m64_tanpi_above := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := callees) (H := heads) (q := fun _ => body)
    Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel) ?_ (by decide +kernel) .nil
    (.cons (h.find _ Lib.asif_m64_tanpi_side.mem) tanpi_side
      (.cons (h.find _ Lib.asif_m64_more.mem) more .nil)) rfl ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [m, s, ym, k], _ => ?_
    unfold first
    dsimp only [Specs.asif_m64_tanpi_above, Spec.heap, Calls64.asif_m64_tanpi_above, Spec.of]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have t := Machine.TanpiAbove.start p
    exact ⟨⟨t.2.1, t.2⟩, rfl⟩
  · intro X K₀ K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [m, s, ym, k], _, [s1, k1, n], _ => ?_
    obtain ⟨⟨a, -, g⟩, rfl⟩ := inv
    unfold body
    dsimp only [Specs.asif_m64_tanpi_above, Spec.heap, Calls64.asif_m64_tanpi_above, Spec.of]
    repeat wp_step
    ptx_call e [⟨r, rfl⟩] := TanpiSide.on g.1 g.2.1 a
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [again32] at z
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [Machine.TanpiAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (Machine.TanpiAbove.stop g z)
    · ptx_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨⟨a, a, t.1⟩, rfl⟩, t.2⟩

end TanpiAbove

end AsIf.GPU.PTX64.Machine64
