import AsIf.GPU.PTX64.Start
import AsIf.Machine.Loop

/-!
Functions of the PTX library with loops, with the goals of `machine_goal`. This is the PTX form of
`AsIf/Machine/Loop.lean`.

`ptx_loop_heads F [i, ...]` prints what is known at these statements of `F`, for `ptx_lift_loops`.
With `[]` it takes the targets of all jumps back.

`ptx_lift_loops F heads` runs the executor from the start of `F` and from each head. The functions
that `F` calls and its table are taken from its text, as `ptx_lift` does. It adds `Progs.F.lifted`,
which the kernel checks.

`ptx_start_loops F [t, ...] I μ` proves `Fulfils W Lib.F Specs.F` up to the statements about the
programs, for the invariant `I` and the measure `μ`. The first goal is about the program from the
start: open it with `machine_goal [a, b]`, and then `ptx_contract`. The second goal has the programs
from the heads: split it with `loop_pieces`, and open each with `machine_goal [a, b] [x, y]`. If `F`
has more than one table, `ptx_loop_goal` opens the goals instead of `machine_goal`, with the
hypothesis `tables`.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine Sym AsIf.Math64

/-- `fulfils_of` for a function with loops. `I args off vs` is the invariant for the values `vs` at
the head `off`, and `μ` gets less from head to head. -/
theorem fulfils_of_loops {W : World} {f : Func} {c : Spec} {calls : List Callee} {keep : List Nat}
    {rom : Chunk} {align depth fuel : Nat} {H : Heads} {p : Prog} {S : List Piece}
    (L : Lifted (f.cfg calls keep rom H.cut depth (f.call c)) fuel (f.call c) H p S)
    (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls) (hr : Rom W f rom align)
    (I : List W64 → Nat → List W64 → Prop) (μ : List W64 → Nat → List W64 → Nat)
    (start : ∀ X args regs ret, X.rom = rom → X.fn = (callees keep 0 calls).fn →
      X.pre = (callees keep 0 calls).need → args.length = c.args.length → c.pre args →
      p.wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c)) H X.base (f.call c) c.f args
        (I args)) (Defs.start regs ret (f.call c).args args))
    (step : EachPiece (fun s => ∀ X args regs ret, X.rom = rom →
      X.fn = (callees keep 0 calls).fn → X.pre = (callees keep 0 calls).need →
      args.length = c.args.length → c.pre args → ∀ vs, vs.length = s.head.size → I args s.off vs →
      s.prog.wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c)) H X.base (f.call c) c.f args
        fun off us => I args off us ∧ μ args off us < μ args s.off vs)
        ((Defs.start regs ret (f.call c).args args).loop 128 vs)) S) : Fulfils W f c :=
  fulfils fit lk hr fun _ => implements_loops L I μ List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) (Callees.calls (linked (f.fits_iff fit).many))
    start step

open Lean Meta Elab Command Tactic

namespace Start

/-- The callees of `F` with the given contracts, and its table, as terms. -/
def config (id : Ident) (contract : Name → CommandElabM Term) : CommandElabM (Term × Term) := do
  let (calls, table) ← liftTermElabM (parts id)
  let l ← libraryOf id.getId
  let callees ← calls.toArray.mapM fun g => do
    `(Func.callee $(l.func g) $(← contract g))
  let rom ← match table with
    | some t => `(Table.chunk $(l.func t))
    | none => `(noTable)
  return (← `([$callees,*]), rom)

/-- The function as an argument for `lift_loops`, with the cut and the call open. -/
def cutConfig (id : Ident) : CommandElabM Term := do
  let l ← libraryOf id.getId
  let (calls, rom) ← config id fun g => `($(l.shape g) Machine.Math64.regs)
  `(fun c cut => Func.cfg $(l.func id.getId) $calls $(l.func id.getId `keep) $rom cut 10 c)

end Start

elab "ptx_loop_heads " id:ident " [" offs:num,* "]" : command => do
  let c ← Start.cutConfig id
  let l ← Start.libraryOf id.getId
  let f := l.func id.getId
  elabCommand (← `(loop_heads $(← `(($c)))
    (Func.call $f ($(l.shape id.getId) Machine.Math64.regs)) [$offs,*] 2000))

elab "ptx_lift_loops " id:ident ppSpace heads:term:max : command => do
  let c ← Start.cutConfig id
  let l ← Start.libraryOf id.getId
  let f := l.func id.getId
  elabCommand (← `(lift_loops $(mkIdent (`Progs ++ id.getId)) $(← `(($c)))
    (Func.call $f ($(l.shape id.getId) Machine.Math64.regs)) $heads 2000))

elab "ptx_start_loops " id:ident " [" ts:term,* "]" ppSpace inv:term:max ppSpace meas:term:max :
    tactic => withMainContext do
  let (calls, table) ← Start.parts id
  let l ← Start.libraryOf id.getId
  let has := mkIdent l.has
  let thms : Array (Term × Expr) ← ts.getElems.mapM fun t => do
    let e ← Tactic.elabTerm t none true
    return (⟨t⟩, ← inferType e)
  let callees ← calls.toArray.mapM fun g =>
    `(Func.callee $(l.func g) $(l.spec g))
  let mut link ← `(Linked.nil)
  for g in calls.reverse do
    link ← `($(mkIdent (l.has ++ `call)) ‹$has _› $(l.func g `mem) $(← Start.theoremFor g thms)
      $link)
  let (align, rom) ← l.rom table
  let p := `Progs ++ id.getId
  let rule := mkIdent (if ← Start.many id then ``fulfils_of_loops_tables else ``fulfils_of_loops)
  evalTactic (← `(tactic| refine $rule (align := $align) (calls := [$callees,*])
    $(mkIdent (p ++ `lifted)) (by decide +kernel) $link $rom $inv $meas ?_ ?_))

end AsIf.GPU.PTX64
