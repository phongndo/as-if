import AsIf.GPU.PTX64.Proof
import AsIf.Machine.Math64.Public

/-!
The beginning of a proof about a function `F` of the PTX library.

`ptx_spec F := g` defines `Specs.F`, the contract `g` of `AsIf.Machine.Math64` with the registers of
`Calls64.F`. All of them are in Specs.lean.

`ptx_lift F` defines the program of `F`, `Progs.F.prog`. The functions that `F` calls and its table
are taken from the text of `F`. If an integer instruction reads the bits of an `abs` or a `neg`, the
goal says `∀ b, b = |x| ∨ (both are NaN) → ..`, because the sign of a NaN is open there.
`ptx_lift F loose [(i, r)]` does the same for the register `r` before the statement `i`.

`ptx_start F [t, ...] [a, b]` proves `Fulfils W Lib.F Specs.F` up to the statement about the
program, with the arguments `a`, `b` and the precondition `hp`. It needs a hypothesis `HasMath64 W`
if `F` calls functions or has a table. The terms `t` are the theorems of the functions that `F`
calls, in any order. Hypotheses are found without a term.

The names `Lib`, `Specs`, `Calls64` and `HasMath64` are those of the binary64 library. A function of
another library in `libraries` has the names there, and the commands find the library by `F`.

This file only writes the terms that one would write by hand, so nothing here is trusted.
-/

namespace AsIf.GPU.PTX64

open Lean Meta Elab Command Tactic AsIf.Machine

namespace Start

/-- The word with the number `n`, as `ptx%` makes it. -/
partial def word (n : Nat) (s : List Char := []) : String :=
  if n = 0 then .ofList s else word (n / 256) (.ofNat (n % 256) :: s)

unsafe def funcUnsafe (n : Name) : MetaM Func := evalExpr Func (mkConst ``Func) (mkConst n)
/-- The value of a function of `Lib`. -/
@[implemented_by funcUnsafe] opaque func (n : Name) : MetaM Func

/-- The names of what belongs to a library: its functions, their contracts, the registers of their
arguments, and the statement that a module has the library. -/
structure Library where
  lib : Name
  specs : Name
  calls : Name
  has : Name

def math64 : Library :=
  ⟨`AsIf.GPU.PTX64.Lib, `AsIf.GPU.PTX64.Specs, `AsIf.GPU.PTX64.Calls64, `AsIf.GPU.PTX64.HasMath64⟩
def math32 : Library :=
  ⟨`AsIf.GPU.PTX64.Lib32, `AsIf.GPU.PTX64.Specs32, `AsIf.GPU.PTX64.Calls32,
    `AsIf.GPU.PTX64.HasMath32⟩

/-- The library of the function `F`. -/
def libraryOf {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] (n : Name) : m Library := do
  let env ← getEnv
  match [math64, math32].filter fun l => env.contains (l.lib ++ n) with
  | [l] => return l
  | [] => throwError "no function {n} in a library"
  | _ => throwError "the function {n} is in two libraries"

def lib (s : Name) : Name := math64.lib ++ s

/-- The function `F`, the names of the functions that it calls, and of its table. -/
def parts (id : Ident) : MetaM (List Name × Option Name) := do
  let n := (← libraryOf id.getId).lib ++ id.getId
  let f ← func n
  let calls := (f.code.filterMap fun | .call g _ _ => some g | _ => none).eraseDups
  return (calls.map (.mkSimple <| word ·), f.tables.head?.map (.mkSimple <| word ·))

def Library.func (l : Library) (n : Name) (s : Name := .anonymous) : Ident :=
  mkIdent (l.lib ++ n ++ s)
def Library.spec (l : Library) (n : Name) : Ident := mkIdent (l.specs ++ n)
def Library.shape (l : Library) (n : Name) : Ident := mkIdent (l.calls ++ n)

def spec (n : Name) : Ident := math64.spec n
def shape (n : Name) : Ident := math64.shape n

elab "ptx_spec " id:ident " := " g:term : command => liftTermElabM do
  -- Not by `abbrev`: `g` often has the name of the function in it, and would mean this one.
  let l ← libraryOf id.getId
  let e ← Term.elabTermEnsuringType (← `($(l.shape id.getId) $g)) (mkConst ``Spec)
  Term.synthesizeSyntheticMVarsNoPostponing
  let name := (l.spec id.getId).getId
  let value ← instantiateMVars e
  let type := mkConst ``Spec
  addDecl <| .defnDecl
    { name := name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  setReducibleAttribute name

/-- `ptx_lift F`, with more places for `Func.loose` if there are any. -/
def liftFunc (id : Ident) (more : Option Term) : CommandElabM Unit := do
  let (calls, table) ← liftTermElabM (parts id)
  let l ← libraryOf id.getId
  let f := l.func id.getId
  let callees ← calls.toArray.mapM fun g =>
    `(Func.callee $(l.func g) ($(l.shape g) Machine.Math64.regs))
  let rom ← match table with
    | some t => `(Table.chunk $(l.func t))
    | none => `(noTable)
  let loose := l.func id.getId `loose
  let loose ← match more with
    | some l => `($loose ++ $l)
    | none => `($loose)
  elabCommand (← `(lift_program $(mkIdent (`Progs ++ id.getId))
    (Func.plain $f [$callees,*] $(l.func id.getId `keep) $rom $loose)
    (Func.call $f ($(l.shape id.getId) Machine.Math64.regs)) 2000))

elab "ptx_lift " id:ident : command => liftFunc id none
elab "ptx_lift " id:ident &" loose " l:term : command => liftFunc id (some l)

/-- The theorem about `Lib.g` among the terms and the hypotheses. -/
def theoremFor (g : Name) (thms : Array (Term × Expr)) : TacticM Term := do
  let f := (← libraryOf g).lib ++ g
  let about (t : Expr) : MetaM Bool := do
    let t ← whnfR (← instantiateMVars t)
    return t.isAppOfArity ``Fulfils 3 && t.getAppArgs[1]!.isConstOf f
  for (s, t) in thms do
    if ← about t then return s
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← about d.type) then
      return ← Term.exprToSyntax d.toExpr
  throwError "no theorem about {g}, which the function calls"

elab "ptx_start " id:ident " [" ts:term,* "]" " [" as:ident,* "]" : tactic => withMainContext do
  let (calls, table) ← parts id
  let thms : Array (Term × Expr) ← ts.getElems.mapM fun t => do
    let e ← Tactic.elabTerm t none true
    return (⟨t⟩, ← inferType e)
  let l ← libraryOf id.getId
  let has := mkIdent l.has
  let callees ← calls.toArray.mapM fun g => `(Func.callee $(l.func g) $(l.spec g))
  let mut link ← `(Linked.nil)
  for g in calls.reverse do
    link ← `($(mkIdent (l.has ++ `call)) ‹$has _› $(l.func g `mem) $(← theoremFor g thms) $link)
  let (align, rom) ← match table with
    | some t => pure (← `(8), ← `($(mkIdent (l.has ++ `table)) ‹$has _› $(l.func t `mem) rfl))
    | none => pure (← `(1), ← `(rfl))
  let p := `Progs ++ id.getId
  evalTactic (← `(tactic| refine fulfils_of (align := $align) (calls := [$callees,*])
    $(mkIdent (p ++ `prog_eq)) $(mkIdent (p ++ `checks)) (by decide +kernel) $link $rom ?_))
  evalTactic (← `(tactic| ptx_goal [$as,*]))
  evalTactic (← `(tactic| ptx_contract))

end Start

end AsIf.GPU.PTX64
