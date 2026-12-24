import AsIf.GPU.PTX64.Fn
import AsIf.GPU.PTX64.HSpecs
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Divisions

/-!
`ptx_open [F, ...]` stands at the end of Math64/Public.lean and compares its theorems with the
library. The functions `F` are those without a final theorem. It fails if

* a public function of the library has neither the theorem `Public.F` nor a place in the list,
* `Public.F` says something else than `Fn₀ W Lib.F Specs.F` or `Fn W Lib.F Specs.F` for each `W`,
* `Public.F` has another hypothesis than `Places`, for example one about a called function,
* `Public.F` has `Places` or assumes `System W`, and the theorems below it do not need that,
* a function in the list has its theorem, or could have it, because all that its proof needs is
  proved. So the list cannot get old.

`Places` in AsIf/Machine/Divisions.lean is not about the PTX text. It says that some results of the
Lean definitions are finite, and `AsIfReal.Machine.places` proves it from the error bounds.

For the last two points the command reads the statements of all theorems about the PTX text that are
imported. A theorem counts if its hypotheses are only `HasMath64 W`, `System W`, `Places` and
contracts of functions, and if there are such theorems for these contracts too.
`tests/machine/ptx_public.py` shows that the command sees each of these errors, and that
Math64/Public.lean imports all modules.
-/

namespace AsIf.GPU.PTX64.Closed

open Lean Meta Elab Command

/-- The function `f` keeps the contract `c`. -/
structure Claim where
  f : Name
  c : Name
  deriving BEq, Hashable

/-- Reads one of the forms of a contract about the module `W`. -/
def claim? (W t : Expr) : Option Claim :=
  match t.getAppFn, t.getAppArgs with
  | .const n _, #[w, .const f _, .const c _] =>
    if [``Fulfils, ``HFulfils, ``Fn₀, ``Fn, ``HFn₀, ``HFn].contains n && w == W then some ⟨f, c⟩
    else none
  | _, _ => none

/-- A theorem as a rule: the contracts that it needs, and if it needs `System` and `Places`. -/
structure Rule where
  claim : Claim
  needs : List Claim
  system : Bool
  places : Bool

def rule? (type : Expr) : MetaM (Option Rule) := forallTelescope type fun xs t => do
  let mut W : Option Expr := none
  let mut needs := []
  let mut system := t.isAppOf ``Fn || t.isAppOf ``HFn
  let mut places := false
  for x in xs do
    let h ← inferType x
    if h.isConstOf ``World && W.isNone then W := some x
    else if h.isConstOf ``AsIf.Machine.Places then places := true
    else
      let some w := W | return none
      if h == mkApp (mkConst ``System) w then system := true
      else if h != mkApp (mkConst ``HasMath64) w then
        let some c := claim? w h | return none
        needs := c :: needs
  let some w := W | return none
  return (claim? w t).map fun c => ⟨c, needs, system, places⟩

/-- All contracts that follow from theorems alone, with `System` and `Places` only if the argument
is `true`. -/
def proved (rules : Array Rule) (system places : Bool) : Std.HashSet Claim := Id.run do
  let mut done : Std.HashSet Claim := {}
  let mut more := true
  while more do
    more := false
    for r in rules do
      if !done.contains r.claim && (system || !r.system) && (places || !r.places) &&
          r.needs.all done.contains then
        done := done.insert r.claim
        more := true
  return done

/-- A final theorem about `c`: is it `Fn`, and does it have `Places`? It is `none` if the statement
has another form. -/
def final? (c : Claim) (type : Expr) : MetaM (Option (Bool × Bool)) :=
  forallTelescope type fun xs t => do
    let mut worlds := #[]
    let mut places := false
    for x in xs do
      let h ← inferType x
      if h.isConstOf ``World then worlds := worlds.push x
      else if h.isConstOf ``AsIf.Machine.Places then places := true
      else return none
    let #[W] := worlds | return none
    let is (g : Name) := t == mkApp3 (mkConst g) W (mkConst c.f) (mkConst c.c)
    return if is ``Fn then some (true, places) else if is ``Fn₀ then some (false, places) else none

/-- What is wrong with the final theorems, if the functions `listed` are open. -/
def problems (listed : List Name) : MetaM (Array MessageData) := do
  let env ← getEnv
  let mut rules := #[]
  let all := env.constants.fold (init := #[]) fun l n c => match c with
    | .thmInfo t => if (`AsIf.GPU.PTX64).isPrefixOf n && !(`AsIf.GPU.PTX64.Public).isPrefixOf n then
        l.push t.type else l
    | _ => l
  for t in all do
    if let some r ← rule? t then rules := rules.push r
  let closed := proved rules true true
  let names := (Lib.library.map (Start.word ·.name)).filter (·.startsWith "as_if_")
  let mut found := #[]
  for n in listed do
    unless names.contains n.toString do found := found.push m!"{n} is no public function"
  for s in names do
    let n := s.toName
    let c : Claim := ⟨`AsIf.GPU.PTX64.Lib ++ n, `AsIf.GPU.PTX64.Specs ++ n⟩
    match env.find? (`AsIf.GPU.PTX64.Public ++ n) with
    | none =>
      if !listed.contains n then found := found.push m!"{n} has no final theorem and is not listed"
      else if closed.contains c then
        found := found.push m!"{n} is listed as open, but all that it needs is proved"
    | some t =>
      if listed.contains n then found := found.push m!"{n} has its final theorem and is listed"
      let form ← if t matches .thmInfo _ then final? c t.type else pure none
      match form with
      | none => found := found.push m!"Public.{n} has another statement"
      | some (system, places) =>
        if system && (proved rules false places).contains c then
          found := found.push m!"{n} does not need `System`: say `Fn₀`"
        if places && (proved rules system false).contains c then
          found := found.push m!"{n} does not need `Places`"
  return found

elab "ptx_open " "[" ids:ident,* "]" : command => do
  let found ← liftTermElabM (problems (ids.getElems.toList.map (·.getId)))
  unless found.isEmpty do throwError MessageData.joinSep found.toList "\n"

end AsIf.GPU.PTX64.Closed
