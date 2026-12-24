import AsIf.GPU.PTX64.HSpecs
import AsIf.GPU.PTX64.Loop

/-!
Functions of the PTX library with a heap and with loops, for the tactics of
`AsIf/Machine/Step.lean`.

`ptx_heap_heads F [i, ...]` prints what is known at these statements of `F`, for `ptx_heap_lift`.
With `[]` it takes the targets of all jumps back.

`ptx_heap_lift F heads` runs the executor from the start of `F` and from each head. The contract is
`HSpecs.F`. The functions that `F` calls and its table are taken from its text; a callee without an
`HSpecs` has no heap. It adds `Progs.F.heads`, `.cfg`, `.first`, the program from the start,
`.body1`, `.body2` and so on, the programs from the heads, and `.goes`, which the kernel checks.

`ptx_heap_start F [t, ...] I μ` proves `HFulfils W Lib.F HSpecs.F` up to the statements about the
programs from the start and from the heads, for the invariant `I` and the measure `μ`. The terms `t`
are the theorems of the functions that `F` calls.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine Sym AsIf.Math64

/-! ### Accesses -/

/-- An access to an aligned address. -/
theorem gate {a : W64} (h : a.toNat % 8 = 0) :
    Bi.eq.eval (Bi.and.eval a 7#64) 0#64 ≠ 0#64 := aligned_of (k := 3) rfl h

theorem at_limb {a : W64} (h : a.toNat % 8 = 0) (i : W64) : (a + 8#64 * i).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (8#64 : W64).toNat = 8 from rfl]
  omega

/-- The address of limb `j` of an array. -/
theorem at8 {x r j : Nat} (h : r % 8 = 0) (e : x = r + 8*j) : x % 8 = 0 := by omega

theorem _root_.AsIf.Machine.Sym.Prog.need_holds {X : HCtx} {Q : Post} {K : Heap} {ρ : Defs}
    {p : Need} {k : Prog} (h : p.holds X.toCtx ρ) (g : k.wpH X Q K ρ) :
    (Prog.need p k).wpH X Q K ρ := ⟨h, g⟩

/-- The steps up to an access, with `h`, that its address is a multiple of 8. -/
macro "ptx_gate " h:term:max : tactic => `(tactic| (
  repeat wp_step
  refine Prog.need_holds ?_ ?_
  · unfold Need.holds
    wp_vals
    exact gate $h))

open Lean Meta Elab Command Tactic

namespace HeapLoop

/-- The callees of `F` without and with a heap, and its table. -/
def config (id : Ident) : CommandElabM (Term × Term × Term) := do
  let (calls, hs, table) ← Start.hparts id
  let plain ← calls.toArray.mapM fun g =>
    `(Func.callee $(mkIdent (Start.lib g)) $(Start.spec g))
  let hs ← hs.toArray.mapM Start.hcallee
  let rom ← match table with
    | some t => `(Table.chunk $(mkIdent (Start.lib t)))
    | none => `(noTable)
  return (← `([$plain,*]), ← `([$hs,*]), rom)

def lib (id : Ident) (s : Name := .anonymous) : Ident := mkIdent (Start.lib id.getId ++ s)

end HeapLoop

open HeapLoop
open Start (hspec)

elab "ptx_heap_heads " id:ident " [" offs:num,* "]" : command => do
  let (calls, hs, rom) ← config id
  elabCommand (← `(loop_heads (fun c cut => Func.hcfg $(lib id) $calls $hs $(lib id `keep) $rom
    cut 10 c $(lib id `loose)) (Func.hcall $(lib id) $(hspec id.getId)) [$offs,*] 2000))

elab "ptx_heap_lift " id:ident ppSpace heads:term:max : command => do
  let (calls, hs, rom) ← config id
  let name (s : Name) := mkIdent (`Progs ++ id.getId ++ s)
  let c ← `(Func.hcall $(lib id) $(hspec id.getId))
  elabCommand (← `(abbrev $(name `heads) : Heads := $heads))
  elabCommand (← `(abbrev $(name `cfg) : Cfg := Func.hcfg $(lib id) $calls $hs $(lib id `keep) $rom
    (Heads.cut $(name `heads)) 10 $c $(lib id `loose)))
  elabCommand (← `(machine_literal $(name `first) :=
    Cfg.prog $(name `cfg) (HSpec.args $(hspec id.getId)) 2000))
  let offs ← liftTermElabM do
    let nats := mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Nat)
    let e ← Term.elabTermEnsuringType (← `(List.map Prod.fst $(name `heads))) nats
    Term.synthesizeSyntheticMVarsNoPostponing
    evalAs (List Nat) nats (← instantiateMVars e)
  let off := mkIdent `off
  let mut bodies : Term ← `(Prog.quit)
  let mut goes : Term ← `(fun _ m => nomatch m)
  for (o, k) in offs.zipIdx.reverse do
    let body := name (.mkSimple s!"body{k+1}")
    elabCommand (← `(machine_literal $body := Sym.run $(name `cfg) 2000 $(quote o)
      (Head.state $(name `cfg) (List.get $(name `heads) ⟨$(quote k), by decide⟩).2)))
    bodies ← `(cond (Nat.beq $off $(quote o)) $body $bodies)
    goes ← `(List.forall_mem_cons.2 ⟨⟨$(mkIdent (body.getId ++ `eq)), by decide +kernel⟩, $goes⟩)
  elabCommand (← `(noncomputable def $(name `bodies) ($off : Nat) : Prog := $bodies))
  elabCommand (← `(theorem $(name `goes) : ∀ d ∈ $(name `heads),
      Sym.run $(name `cfg) 2000 d.1 (d.2.state $(name `cfg)) = $(name `bodies) d.1 ∧
        ($(name `bodies) d.1).all (Exit.goes $(name `cfg) $(name `heads) $c) = true := $goes))

elab "ptx_heap_start " id:ident " [" ts:term,* "]" ppSpace inv:term:max ppSpace meas:term:max :
    tactic => withMainContext do
  let (calls, hs, table) ← liftCommandElabM (Start.hparts id)
  let thms : Array (Term × Expr) ← ts.getElems.mapM fun t => do
    let e ← Tactic.elabTerm t none true
    return (⟨t⟩, ← inferType e)
  let has (g : Name) := mkIdent (Start.lib g ++ `mem)
  let mut link ← `(Linked.nil)
  for g in calls.reverse do
    link ← `(HasMath64.call ‹HasMath64 _› $(has g) $(← Start.theoremFor g thms) $link)
  let mut hlink ← `(HLinked.nil)
  for g in hs.reverse do
    hlink ← `(HasMath64.hcall ‹HasMath64 _› $(has g) $(← Start.heapTheoremFor g thms) $hlink)
  let plain ← calls.toArray.mapM fun g => `(Func.callee $(mkIdent (Start.lib g)) $(Start.spec g))
  let hs ← hs.toArray.mapM fun g => liftCommandElabM (Start.hcallee g)
  let (align, rom) ← match table with
    | some t => pure (← `(8), ← `(HasMath64.table ‹HasMath64 _› $(has t) rfl))
    | none => pure (← `(1), ← `(rfl))
  let name (s : Name) := mkIdent (`Progs ++ id.getId ++ s)
  evalTactic (← `(tactic| refine hfulfils_cut (align := $align) (calls := [$plain,*])
    (hs := [$hs,*]) (H := $(name `heads)) (q := $(name `bodies)) Nat.lt_wfRel.wf $inv $meas
    $(mkIdent (`Progs ++ id.getId ++ `first ++ `eq)) (by decide +kernel) $(name `goes)
    (by decide +kernel) $link $hlink $rom ?_ ?_))

end AsIf.GPU.PTX64
