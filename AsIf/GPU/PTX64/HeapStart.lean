import AsIf.GPU.PTX64.Start
import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Step

/-!
The beginning of a proof about a function `F` of the PTX library that uses the heap.

A contract of AsIf/Machine/Math64 with a heap serves PTX with one addition. `ld.b64` and `st.b64`
need an address that is a multiple of 8, so the addresses in the arguments have to be multiples of
8: `Eights`. `asif_ptx_calloc` and `asif_m64_limbs` give such an address.

`ptx_hspec F [i, ...] := g` defines `HSpecs.F`, the contract `g` with the registers of `Calls64.F`.
The arguments `i` are addresses. `ptx_hspec_block` is for a function that returns the address of a
new block. All of them are in HSpecs.lean, except those of the functions of memory.ptx, which are
here.

`ptx_hlift F` defines the program of a function without a loop, `Progs.F.prog`. `ptx_hstart F [t,
...]` proves `HFulfils W Lib.F HSpecs.F` up to the statement about the program. The terms `t` are
the theorems of the functions that `F` calls. It needs a hypothesis `HasMath64 W` if `F` calls a
function of the library, and `System W` if it calls `malloc` or `free`.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine AsIf.Math64

/-- The values with these numbers are multiples of 8. -/
def Eights (vs : List W64) : List Nat → Prop
  | [] => True
  | i :: l => (vs.getD i 0#64).toNat % 8 = 0 ∧ Eights vs l

/-- The contract `g` with the registers of `c`. The arguments `ptrs` are addresses. -/
def HSpec.on (c : Spec) (g : Sym.Call → Machine.HCallee) (ptrs : List Nat) : HSpec where
  args := c.args
  res := c.res
  pre args h := (g ⟨0, c.args, c.res, 0, [], true, false⟩).pre args h ∧ Eights args ptrs
  post := (g ⟨0, c.args, c.res, 0, [], true, false⟩).post
  quits := c.quits

/-- The result is the address of a new block. -/
def HSpec.block (c : HSpec) : HSpec :=
  { c with post := fun args h vs h' => c.post args h vs h' ∧ Eights vs [0] }

/-! ## The functions of memory.ptx -/

namespace HSpecs

/-- `asif_ptx_calloc(n, size)` keeps the contract of `calloc` for the CPUs. -/
def asif_ptx_calloc : HSpec :=
  .block ⟨[(0, .word), (8, .word)], [(retSlot 0, .word, 64)], fun _ _ => True, callocPost, false⟩

/-- `asif_ptx_free(p)` -/
def asif_ptx_free : HSpec := ⟨[(0, .word)], [], freePre, freePost, false⟩

/-- `asif_ptx_abort()` ends the thread. -/
def asif_ptx_abort : HSpec := ⟨[], [], fun _ _ => True, fun _ _ _ _ => False, true⟩

end HSpecs

/-- One more function with a heap that is called, with its theorem. -/
theorem HasMath64.hcall {W : World} (h : HasMath64 W) {f : Func} {c : HSpec} {l : List HCallee}
    (m : f ∈ Lib.library) (g : HFulfils W f c) (r : HLinked W l) : HLinked W (f.hcallee c :: l) :=
  .cons (h.find f m) g r

open Lean Meta Elab Command Tactic

namespace Start

def hspec (n : Name) : Ident := mkIdent (`AsIf.GPU.PTX64.HSpecs ++ n)

/-- `HSpecs.F := c` -/
def defineSpec (id : Ident) (c : Term) : CommandElabM Unit := liftTermElabM do
  let e ← Term.elabTermEnsuringType c (mkConst ``HSpec)
  Term.synthesizeSyntheticMVarsNoPostponing
  let name := (hspec id.getId).getId
  let value ← instantiateMVars e
  let type := mkConst ``HSpec
  addAndCompile <| .defnDecl
    { name := name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  setReducibleAttribute name

elab "ptx_hspec " id:ident " [" ps:num,* "]" " := " g:term : command => do
  defineSpec id (← `(HSpec.on ($(shape id.getId) Machine.Math64.regs) $g [$ps,*]))

elab "ptx_hspec_block " id:ident " [" ps:num,* "]" " := " g:term : command => do
  defineSpec id (← `(HSpec.block (HSpec.on ($(shape id.getId) Machine.Math64.regs) $g [$ps,*])))

/-- The functions that `F` calls, without and with a heap. -/
def hparts (id : Ident) : CommandElabM (List Name × List Name × Option Name) := do
  let (calls, table) ← liftTermElabM (parts id)
  let env ← getEnv
  let heap := fun n => n == `malloc || n == `free || env.contains (hspec n).getId
  return (calls.filter (!heap ·), calls.filter heap, table)

def hcallee (n : Name) : CommandElabM Term :=
  if n == `malloc then `(sysMalloc) else if n == `free then `(sysFree) else
    `(Func.hcallee $(mkIdent (lib n)) $(hspec n))

elab "ptx_hlift " id:ident : command => do
  let (calls, hs, table) ← hparts id
  let l ← calls.toArray.mapM fun g => `(Func.callee $(mkIdent (lib g)) $(spec g))
  let hs ← hs.toArray.mapM hcallee
  let rom ← match table with
    | some t => `(Table.chunk $(mkIdent (lib t)))
    | none => `(noTable)
  let f := mkIdent (lib id.getId)
  elabCommand (← `(machine_literal $(mkIdent (`Progs ++ id.getId ++ `prog)) :=
    (Func.hplain $f [$l,*] [$hs,*] $(mkIdent (lib id.getId ++ `keep)) $rom
      $(mkIdent (lib id.getId ++ `loose)) (Func.hcall $f $(hspec id.getId))).prog
      (HSpec.args $(hspec id.getId)) 2000))

/-- The theorem about `Lib.g` with a heap, among the terms and the hypotheses. -/
def heapTheoremFor (g : Name) (thms : Array (Term × Expr)) : TacticM Term := do
  let about (t : Expr) : MetaM Bool := do
    let t ← whnfR (← instantiateMVars t)
    return t.isAppOfArity ``HFulfils 3 && t.getAppArgs[1]!.isConstOf (lib g)
  for (s, t) in thms do
    if ← about t then return s
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← about d.type) then
      return ← Term.exprToSyntax d.toExpr
  throwError "no theorem about {g}, which the function calls"

elab "ptx_hstart " id:ident " [" ts:term,* "]" : tactic => withMainContext do
  let (calls, hs, table) ← liftCommandElabM (hparts id)
  let thms : Array (Term × Expr) ← ts.getElems.mapM fun t => do
    let e ← Tactic.elabTerm t none true
    return (⟨t⟩, ← inferType e)
  let l ← calls.toArray.mapM fun g => `(Func.callee $(mkIdent (lib g)) $(spec g))
  let hl ← liftCommandElabM (hs.toArray.mapM hcallee)
  let mut link ← `(Linked.nil)
  for g in calls.reverse do
    link ← `(HasMath64.call ‹HasMath64 _› $(mkIdent (lib g ++ `mem)) $(← theoremFor g thms) $link)
  let mut hlink ← `(HLinked.nil)
  for g in hs.reverse do
    hlink ← if g == `malloc then `(HLinked.malloc ‹System _› $hlink)
      else if g == `free then `(HLinked.free ‹System _› $hlink)
      else `(HasMath64.hcall ‹HasMath64 _› $(mkIdent (lib g ++ `mem)) $(← heapTheoremFor g thms)
        $hlink)
  let (align, rom) ← match table with
    | some t => pure (← `(8), ← `(HasMath64.table ‹HasMath64 _› $(mkIdent (lib t ++ `mem)) rfl))
    | none => pure (← `(1), ← `(rfl))
  evalTactic (← `(tactic| refine hfulfils_line (align := $align) (calls := [$l,*]) (hs := [$hl,*])
    $(mkIdent (`Progs ++ id.getId ++ `prog ++ `eq)) (by decide +kernel) (by decide +kernel)
    $link $hlink $rom ?_))

end Start

end AsIf.GPU.PTX64
