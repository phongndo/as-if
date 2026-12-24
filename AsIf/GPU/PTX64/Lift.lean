import AsIf.GPU.PTX64.Bridge
import AsIf.Machine.Goal

/-!
Commands for the PTX functions.

`ptx_function f tables size text` reads the text of a function, which is the number `text` with
`size` bytes, lowest byte first. It adds
* `f : Func` as a literal,
* `f.parsed : func tables size text = some f`, which the kernel evaluates,
* `f.keep`, the registers that `f` reads somewhere, and `f.loose`, both for `Func.cfg`.

`ptx_goal [a, b]` opens the last hypothesis of `fulfils_of` as `machine_goal` does, with `align` for
the alignment of the first table at `base`.

This file only builds terms. The kernel checks every proof that it makes, so nothing here is
trusted.
-/

namespace AsIf.GPU.PTX64

open Lean Meta Elab Command Tactic AsIf.Machine Sym

deriving instance ToExpr for Kind
deriving instance ToExpr for Exp
deriving instance ToExpr for Micro
deriving instance ToExpr for Stmt
deriving instance ToExpr for Func

/-- `f` for `lift_program`, without a loop. -/
abbrev Func.plain (f : Func) (calls : List Callee) (keep : List Nat) (rom : Chunk)
    (loose : List (Nat × Nat) := []) : Call → Cfg :=
  fun c => f.cfg calls keep rom (fun _ => none) 10 c loose

/-- `f` with a heap for `lift_program`, without a loop. -/
abbrev Func.hplain (f : Func) (calls : List Callee) (hs : List HCallee) (keep : List Nat)
    (rom : Chunk) (loose : List (Nat × Nat) := []) : Call → Cfg :=
  fun c => f.hcfg calls hs keep rom (fun _ => none) 10 c loose

/-- The registers of the two words of a result, and of a parameter. -/
abbrev ret0 : Nat := retSlot 0
abbrev ret1 : Nat := retSlot 8

/-- A contract that `AsIf.Machine.Math64` states for any registers. -/
def Spec.of (args : List (Nat × Tag)) (res : List (Nat × Tag × Nat)) (g : Call → Sym.Callee)
    (quits : Bool := false) : Spec where
  args := args
  res := res
  pre := (g ⟨0, args, res, 0, [], true, false⟩).pre
  f := (g ⟨0, args, res, 0, [], true, false⟩).f
  quits := quits

/-- `f` as a function that is called. -/
abbrev Func.callee (f : Func) (c : Spec) : Callee := ⟨f.name, f.params, f.res, c⟩
abbrev Func.hcallee (f : Func) (c : HSpec) : HCallee := ⟨f.name, f.params, f.res, c⟩

theorem HLinked.nil {W : World} : HLinked W [] := nofun
theorem Linked.nil {W : World} : Linked W [] := nofun

theorem HLinked.cons {W : World} {f : Func} {c : HSpec} {l : List HCallee}
    (h : W.find f.name = some f) (g : HFulfils W f c) (m : HLinked W l) :
    HLinked W (f.hcallee c :: l) := fun d hd => by
  rcases List.mem_cons.1 hd with rfl | hd
  · exact .inl ⟨f, h, rfl, rfl, g⟩
  · exact m d hd

theorem Linked.cons {W : World} {f : Func} {c : Spec} {l : List Callee}
    (h : W.find f.name = some f) (g : Fulfils W f c) (m : Linked W l) :
    Linked W (f.callee c :: l) := HLinked.cons h g.heap m

/-- The functions of the system, as `f` calls them. -/
def sysMalloc : HCallee := ⟨ptx% "malloc", [8], 8, mallocSpec⟩
def sysFree : HCallee := ⟨ptx% "free", [8], 0, freeSpec⟩

theorem HLinked.malloc {W : World} {l : List HCallee} (h : System W) (m : HLinked W l) :
    HLinked W (sysMalloc :: l) := fun d hd => by
  rcases List.mem_cons.1 hd with rfl | hd
  · exact .inr h.malloc
  · exact m d hd

theorem HLinked.free {W : World} {l : List HCallee} (h : System W) (m : HLinked W l) :
    HLinked W (sysFree :: l) := fun d hd => by
  rcases List.mem_cons.1 hd with rfl | hd
  · exact .inr h.free
  · exact m d hd

/-- The registers that `f` reads. -/
def Func.reads (f : Func) : List Nat :=
  let l := f.code.flatMap fun
    | .op ms => ms.flatMap Diag.microRegs
    | .branch _ p _ => [p]
    | _ => []
  goBack :: (l.eraseDups.filter fun r => kept r && !Nat.beq r localEnd)

/-- `e` needs the bits of a register of `l`, if `word` says that the bits of its value count. The
operands of an operation on numbers do not have to be words. -/
def needsBits (l : List Nat) : Bool → Exp → Bool
  | word, .reg r => word && l.contains r
  | _, .const _ | _, .image _ => false
  | _, .un o a => needsBits l (o.arg == .word) a
  | _, .bi o a b => needsBits l (o.arg == .word) a || needsBits l (o.arg == .word) b
  | word, .tr .sel c a b => needsBits l true c || needsBits l word a || needsBits l word b
  | _, .tr o a b c => needsBits l (o.arg == .word) a || needsBits l (o.arg == .word) b ||
      needsBits l (o.arg == .word) c

/-- `e` can be the number in a register of `l`. -/
def moves (l : List Nat) : Exp → Bool
  | .reg r => l.contains r
  | .tr .sel _ a b => moves l a || moves l b
  | _ => false

/-- The places where the sign of a NaN is open and a later instruction reads the bits: `abs` and
`neg`, if the result goes to an operation on words. There the executor takes one word for the
register, as `Cfg.loose` says. This only decides what is to prove. -/
def Func.loose (f : Func) : List (Nat × Nat) :=
  let ops := f.code.zipIdx.filterMap fun
    | (.op ms, i) => some (i, ms)
    | _ => none
  let all := ops.flatMap (·.2)
  let grow (l : List Nat) : List Nat := all.foldl (init := l) fun l m => match m with
    | .set d e => if moves l e && !l.contains d then d :: l else l
    | _ => l
  ops.filterMap fun (i, ms) => match ms.getLast? with
    | some (.blur _ d) =>
      let l := grow (grow (grow [d]))
      if all.any fun
          | .set _ e => needsBits l false e
          | .store _ a v => needsBits l true a || needsBits l false v
          | .low _ e | .load _ _ e | .guard e => needsBits l true e
          | _ => false
      then some (i+1, d) else none
    | _ => none

/-- The texts of the statements that the parser does not know. -/
def Func.unknown (f : Func) : List (List Nat) :=
  f.code.filterMap fun | .bad l => some l | _ => none

elab "ptx_function " id:ident ppSpace tables:term:max ppSpace size:num ppSpace text:num : command =>
    liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  let nats := mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Nat)
  let t ← Term.elabTermEnsuringType tables nats
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  let e := mkApp3 (Lean.mkConst ``func) t (mkRawNatLit size.getNat) (mkRawNatLit text.getNat)
  let some f ← evalAs (Option Func) (mkApp (Lean.mkConst ``Option [0]) (Lean.mkConst ``Func)) e
    | throwError "this is not the text of a function"
  unless f.known do throwError "unknown statements: {repr f.unknown}"
  let define (n : Name) (type value : Expr) : MetaM Unit := do
    addAndCompile <| .defnDecl
      { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
    setReducibleAttribute n
  define name (Lean.mkConst ``Func) (literal f)
  define (name ++ `keep) nats (literal f.reads)
  define (name ++ `loose) (← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]])
    (toExpr f.loose)
  addRfl (name ++ `parsed) e (← mkAppM ``Option.some #[Lean.mkConst name])

syntax (name := ptxGoal) "ptx_goal" " [" ident,* "]" : tactic

elab_rules : tactic
  | `(tactic| ptx_goal [$ids,*]) => do
    evalTactic (← `(tactic| intro base mem rd wr ctl regs ret args align; revert args))
    for i in ids.getElems do
      evalTactic (← `(tactic| refine args_cons ?_; intro $i:ident))
    evalTactic (← `(tactic| refine args_nil ?_))
    let (h, g) ← (← getMainGoal).intro `hp
    let (_, g) ← Goal.openPre g h
    replaceMainGoal [← Goal.goalOf g]

end AsIf.GPU.PTX64
