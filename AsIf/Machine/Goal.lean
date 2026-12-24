import AsIf.Machine.Lift
import AsIf.Machine.Glue

/-!
The tactics `machine_goal` and `machine_split`.

`machine_goal` reads the literal program, drops the definitions that nothing uses, and writes the
rest as a proposition with `let`, `∧` and `if*`. Each value is first the operation of `Word.lean` on
its operands, which the kernel checks by computing, and then `simp` with `machine_simp` gives it its
normal form. A definition that is used once or is short is put in its place. Others get a name: `x`
for a word of 64 bits, `w` for one of 32 bits and `b` for a Boolean.
-/

namespace AsIf.Machine.Sym.Goal

open Lean Meta Elab Tactic AsIf.Math64

/-! ## Reading a literal -/

def natOf (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | _ => match (← whnf e).rawNatLit? with
    | some n => return n
    | none => throwError "not a numeral: {e}"

/-- A constructor application, after unfolding definitions if needed. -/
partial def con (e : Expr) : MetaM (Name × Array Expr) := do
  match e.getAppFn with
  | .const n _ =>
    if (← getEnv).isConstructor n then return (n, e.getAppArgs)
    let e' ← whnf e
    if e' == e then throwError "not a constructor: {e}"
    con e'
  | _ => throwError "not a constructor: {e}"

def unOf (e : Expr) : MetaM Un := do
  let (n, a) ← con e
  let w : MetaM Nat := match a[0]? with
    | some k => natOf k
    | none => throwError "not an operation: {e}"
  match n with
  | ``Un.zext => return .zext (← w) | ``Un.sext => return .sext (← w)
  | ``Un.clz => return .clz (← w) | ``Un.ctz => return .ctz (← w) | ``Un.rbit => return .rbit (← w)
  | ``Un.i2d => return .i2d (← w) | ``Un.u2d => return .u2d (← w)
  | ``Un.i2s => return .i2s (← w) | ``Un.u2s => return .u2s (← w)
  | ``Un.d2iX => return .d2iX (← w) | ``Un.s2iX => return .s2iX (← w)
  | ``Un.d2iA => return .d2iA (← w) | ``Un.s2iA => return .s2iA (← w)
  | ``Un.dneg => return .dneg | ``Un.dabs => return .dabs | ``Un.dsqrt => return .dsqrt
  | ``Un.drint => return .drint | ``Un.dfloor => return .dfloor | ``Un.dceil => return .dceil
  | ``Un.dtrunc => return .dtrunc | ``Un.sneg => return .sneg | ``Un.sabs => return .sabs
  | ``Un.ssqrt => return .ssqrt | ``Un.srint => return .srint | ``Un.sfloor => return .sfloor
  | ``Un.sceil => return .sceil | ``Un.strunc => return .strunc
  | ``Un.s2d => return .s2d | ``Un.d2s => return .d2s
  | _ => throwError "not an operation: {e}"

def biOf (e : Expr) : MetaM Bi := do
  match (← con e).1 with
  | ``Bi.add => return .add | ``Bi.sub => return .sub | ``Bi.mul => return .mul
  | ``Bi.mulhu => return .mulhu | ``Bi.mulhs => return .mulhs | ``Bi.and => return .and
  | ``Bi.or => return .or | ``Bi.xor => return .xor | ``Bi.shl => return .shl
  | ``Bi.shr => return .shr | ``Bi.sar => return .sar | ``Bi.eq => return .eq
  | ``Bi.ult => return .ult | ``Bi.slt => return .slt | ``Bi.dadd => return .dadd
  | ``Bi.dsub => return .dsub | ``Bi.dmul => return .dmul | ``Bi.ddiv => return .ddiv
  | ``Bi.dlt => return .dlt | ``Bi.dle => return .dle | ``Bi.deq => return .deq
  | ``Bi.duno => return .duno | ``Bi.sadd => return .sadd | ``Bi.ssub => return .ssub
  | ``Bi.smul => return .smul | ``Bi.sdiv => return .sdiv | ``Bi.slts => return .slts
  | ``Bi.sles => return .sles | ``Bi.seqs => return .seqs | ``Bi.suno => return .suno
  | _ => throwError "not an operation: {e}"

def trOf (e : Expr) : MetaM Tr := do
  match (← con e).1 with
  | ``Tr.sel => return .sel | ``Tr.carry => return .carry | ``Tr.borrow => return .borrow
  | ``Tr.quot => return .quot | ``Tr.rem => return .rem | ``Tr.dfma => return .dfma
  | ``Tr.sfma => return .sfma
  | _ => throwError "not an operation: {e}"

def tagOf (e : Expr) : MetaM Tag := do
  match (← con e).1 with
  | ``Tag.word => return .word | ``Tag.d => return .d | ``Tag.half => return .half
  | ``Tag.s => return .s
  | _ => throwError "not a relation: {e}"

def valOf (e : Expr) : MetaM Val := do
  let (n, a) ← con e
  match n with
  | ``Val.const => return .const (← natOf a[0]!)
  | ``Val.image => return .image (← natOf a[0]!)
  | ``Val.node => return .node (← natOf a[0]!)
  | ``Val.plus => return .plus (← natOf a[0]!) (← natOf a[1]!)
  | ``Val.mix => return .mix (← natOf a[0]!) (← natOf a[1]!)
  | _ => throwError "not a value: {e}"

partial def listOf {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  let (n, a) ← con e
  match n with
  | ``List.nil => return []
  | ``List.cons => return (← f a[1]!) :: (← listOf f a[2]!)
  | _ => throwError "not a list: {e}"

def pairOf {α β : Type} (f : Expr → MetaM α) (g : Expr → MetaM β) (e : Expr) : MetaM (α × β) := do
  let (_, a) ← con e
  return (← f a[2]!, ← g a[3]!)

def optOf {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (Option α) := do
  let (n, a) ← con e
  if n == ``Option.none then return none else return some (← f a[1]!)

def nodeOf (e : Expr) : MetaM Node := do
  let (n, a) ← con e
  match n with
  | ``Node.un => return .un (← unOf a[0]!) (← valOf a[1]!)
  | ``Node.bi => return .bi (← biOf a[0]!) (← valOf a[1]!) (← valOf a[2]!)
  | ``Node.tr => return .tr (← trOf a[0]!) (← valOf a[1]!) (← valOf a[2]!) (← valOf a[3]!)
  | ``Node.load => return .load (← natOf a[0]!) (← valOf a[1]!)
  | ``Node.rom => return .rom (← natOf a[0]!) (← natOf a[1]!) (← natOf a[2]!)
  | ``Node.app => return .app (← natOf a[0]!) (← natOf a[1]!) (← listOf valOf a[2]!)
  | _ => throwError "not a definition: {e}"

def boolOf (e : Expr) : MetaM Bool := return (← con e).1 == ``Bool.true

def needOf (e : Expr) : MetaM Need := do
  let (n, a) ← con e
  match n with
  | ``Need.num64 => return .num64 (← valOf a[0]!)
  | ``Need.num32 => return .num32 (← valOf a[0]!)
  | ``Need.nonzero => return .nonzero (← valOf a[0]!)
  | ``Need.can => return .can (← boolOf a[0]!) (← valOf a[1]!) (← natOf a[2]!)
  | ``Need.apart => return .apart (← valOf a[0]!) (← natOf a[1]!) (← valOf a[2]!) (← natOf a[3]!)
  | ``Need.table => return .table (← natOf a[0]!) (← natOf a[1]!) (← natOf a[2]!)
  | ``Need.pre => return .pre (← natOf a[0]!) (← listOf valOf a[1]!)
  | _ => throwError "not a condition: {e}"

/-- A program with the terms of its parts. The memory at an end is left out. `n` counts the uses of
a definition on the ways that follow. -/
inductive Tree where
  | bind (i n : Nat) (nd : Node) (ie nde ke : Expr) (k : Tree)
  | need (p : Need) (pe ke : Expr) (k : Tree)
  | test (c : Val) (ce ye ne : Expr) (yes no : Tree)
  | any (i n : Nat) (r : Option (Tag × Val)) (ie re ke : Expr) (k : Tree)
  | stop (e : Expr) (pc : Val)
  | quit
  | fail
  deriving Inhabited

partial def treeOf (e : Expr) : MetaM Tree := do
  let (n, a) ← con e
  match n with
  | ``Prog.bind => return .bind (← natOf a[0]!) 0 (← nodeOf a[1]!) a[0]! a[1]! a[2]! (← treeOf a[2]!)
  | ``Prog.need => return .need (← needOf a[0]!) a[0]! a[1]! (← treeOf a[1]!)
  | ``Prog.test => return .test (← valOf a[0]!) a[0]! a[1]! a[2]! (← treeOf a[1]!) (← treeOf a[2]!)
  | ``Prog.any =>
    return .any (← natOf a[0]!) 0 (← optOf (pairOf tagOf valOf) a[1]!) a[0]! a[1]! a[2]!
      (← treeOf a[2]!)
  | ``Prog.stop => return .stop a[0]! (← valOf (← con a[0]!).2[0]!)
  | ``Prog.quit => return .quit
  | _ => return .fail

/-! ## Which definitions count -/

def refs : Val → List Nat
  | .const _ | .image _ => []
  | .node i | .plus i _ | .mix i _ => [i]

def nodeRefs : Node → List Nat
  | .un _ a | .load _ a => refs a
  | .bi _ a b => refs a ++ refs b
  | .tr _ a b c => refs a ++ refs b ++ refs c
  | .rom _ _ i => [i]
  | .app _ _ l => l.flatMap refs

def needRefs : Need → List Nat
  | .num64 a | .num32 a | .nonzero a | .can _ a _ => refs a
  | .apart a _ b _ => refs a ++ refs b
  | .table _ _ i => [i]
  | .pre _ l => l.flatMap refs

abbrev Uses := Std.HashMap Nat Nat

def Uses.add (u : Uses) (l : List Nat) : Uses :=
  l.foldl (fun u i => u.insert i (u.getD i 0 + 1)) u

def Uses.join (u v : Uses) : Uses :=
  let (u, v) := if u.size < v.size then (v, u) else (u, v)
  v.fold (fun u i n => u.insert i (u.getD i 0 + n)) u

/-- Count the uses. `ends` gives the values that count at an end. -/
partial def count (ends : Expr → Val → MetaM (List Val)) : Tree → MetaM (Tree × Uses)
  | .bind i _ nd ie nde ke k => do
    let (k, u) ← count ends k
    let n := u.getD i 0
    return (.bind i n nd ie nde ke k, if n = 0 then u else Uses.add (u.erase i) (nodeRefs nd))
  | .need p pe ke k => do
    let (k, u) ← count ends k
    return (.need p pe ke k, u.add (needRefs p))
  | .test c ce ye ne y n => do
    let (y, u) ← count ends y
    let (n, v) ← count ends n
    return (.test c ce ye ne y n, (u.join v).add (refs c))
  | .any i _ r ie re ke k => do
    let (k, u) ← count ends k
    let n := u.getD i 0
    let l := (r.map (refs ·.2)).getD []
    return (.any i n r ie re ke k, if n = 0 then u else Uses.add (u.erase i) l)
  | .stop e pc => return (.stop e pc, ({} : Uses).add ((← ends e pc).flatMap refs))
  | .quit => return (.quit, {})
  | .fail => return (.fail, {})

/-! ## Terms -/

/-- `n#w` as the elaborator writes it. -/
def bv (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)

def w64 : Expr := mkConst ``W64

def upArg? (e : Expr) : Option Expr := if e.isAppOfArity ``up 1 then some e.appArg! else none
def bitArg? (e : Expr) : Option Expr := if e.isAppOfArity ``bit64 1 then some e.appArg! else none

/-- The value of a word literal. -/
def lit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``BitVec.ofNat 2 then
    match e.appArg! with
    | .lit (.natVal n) => some n
    | a => if a.isAppOfArity ``OfNat.ofNat 3 then a.appFn!.appArg!.rawNatLit? else none
  else none

structure Env where
  /-- The words that the definitions stand for. -/
  vals : Std.HashMap Nat Expr
  /-- The definitions 0 to 127 that are not there are `regs i`. -/
  regs : Expr
  ρ : Expr
  X : Expr
  base : Expr
  Q : Expr
  names : Nat := 0
  /-- The conditions that hold at this place, with their proofs. -/
  known : List (Expr × Expr) := []

def Env.get (v : Env) (i : Nat) : Expr :=
  (v.vals.get? i).getD (mkApp v.regs (mkNatLit i))

def Env.val (v : Env) (a : Val) : MetaM Expr := do
  match a with
  | .const n => return bv 64 n
  | .node i => return v.get i
  | .image o => mkAppM ``HAdd.hAdd #[v.base, bv 64 o]
  | .plus i o => mkAppM ``HAdd.hAdd #[v.get i, bv 64 o]
  | .mix i o => mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[v.base, bv 64 o], v.get i]

/-- A field of `X`. -/
def Env.field (v : Env) (n : Name) : MetaM Expr := do
  let e ← mkAppM n #[v.X]
  whnfCore ((← unfoldDefinition? e).getD e)

def lo' (a : Expr) : Expr := mkApp (mkConst ``lo) a
def up' (a : Expr) : Expr := mkApp (mkConst ``up) a
def flag (b : Expr) : Expr := mkApp (mkConst ``bit64) b
def c1 (n : Name) (a : Expr) : Expr := mkApp (mkConst n) a
def c2 (n : Name) (a b : Expr) : Expr := mkApp2 (mkConst n) a b
def bvOp (n : Name) (w : Nat) (a : Expr) : Expr := mkApp3 (mkConst n) (mkNatLit 64) (mkNatLit w) a

/-- The definition of an operation, with its operands. It is the same by definition. -/
def unTerm (o : Un) (a : Expr) : MetaM Expr := do
  match o with
  | .zext w => if w = 32 then return up' (lo' a) else
      return mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit w) (mkNatLit 64) (bvOp ``BitVec.setWidth w a)
  | .sext w =>
      let x := if w = 32 then lo' a else bvOp ``BitVec.setWidth w a
      return mkApp3 (mkConst ``BitVec.signExtend) (mkNatLit w) (mkNatLit 64) x
  | .dneg => return c1 ``Math64.dneg a
  | .dabs => return c1 ``Math64.dabs a
  | .dsqrt => return c1 ``Math64.dsqrt a
  | .drint => return c1 ``Math64.drint a
  | .dfloor => return c1 ``Math64.dfloor a
  | .dceil => return c1 ``Machine.dceil a
  | .dtrunc => return c1 ``Math64.dtrunc a
  | .sneg => return up' (c1 ``MathCore.fneg (lo' a))
  | .sabs => return up' (c1 ``MathCore.fabsf (lo' a))
  | .ssqrt => return up' (c1 ``MathCore.sqrtf (lo' a))
  | .srint => return up' (c1 ``MathCore.rintf (lo' a))
  | .sfloor => return up' (c1 ``MathCore.floorf (lo' a))
  | .sceil => return up' (c1 ``Machine.sceil (lo' a))
  | .strunc => return up' (c1 ``Machine.struncf (lo' a))
  | .s2d => return c1 ``f2d (lo' a)
  | .d2s => return up' (c1 ``d2f a)
  | .i2d 32 => return c1 ``i32d (lo' a)
  | .u2d 32 => return c1 ``u32d (lo' a)
  | .clz 64 => return c1 ``clz64 a
  | .clz 32 => return c1 ``clz32 a
  | .ctz 64 => return c1 ``ctz64 a
  | .ctz 32 => return c1 ``ctz32 a
  | _ => return c2 ``Un.eval (toExpr o) a

def shift (n : Name) (a b : Expr) : MetaM Expr := do
  let k ← match lit? b with
    | some k => pure (mkNatLit (k % 64))
    | none => mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[b], mkNatLit 64]
  match n with
  | ``BitVec.sshiftRight => return mkApp3 (mkConst n) (mkNatLit 64) a k
  | _ => mkAppM n #[a, k]

def biTerm (o : Bi) (a b : Expr) : MetaM Expr := do
  match o with
  | .add => mkAppM ``HAdd.hAdd #[a, b]
  | .sub => mkAppM ``HSub.hSub #[a, b]
  | .mul => mkAppM ``HMul.hMul #[a, b]
  | .and => mkAppM ``HAnd.hAnd #[a, b]
  | .or => mkAppM ``HOr.hOr #[a, b]
  | .xor => mkAppM ``HXor.hXor #[a, b]
  | .shl => shift ``HShiftLeft.hShiftLeft a b
  | .shr => shift ``HShiftRight.hShiftRight a b
  | .sar => shift ``BitVec.sshiftRight a b
  | .eq => return flag (← mkAppM ``BEq.beq #[a, b])
  | .ult => return flag (← mkAppM ``BitVec.ult #[a, b])
  | .slt => return flag (← mkAppM ``BitVec.slt #[a, b])
  | .dadd => return c2 ``Math64.dadd a b
  | .dsub => return c2 ``Math64.dsub a b
  | .dmul => return c2 ``Math64.dmul a b
  | .ddiv => return c2 ``Math64.ddiv a b
  | .dlt => return flag (c2 ``Math64.dlt a b)
  | .dle => return flag (c2 ``Math64.dle a b)
  | .deq => return flag (c2 ``Math64.deq a b)
  | .duno => return flag (c2 ``or (c1 ``isNaN64 a) (c1 ``isNaN64 b))
  | .sadd => return up' (c2 ``MathCore.fadd (lo' a) (lo' b))
  | .ssub => return up' (c2 ``MathCore.fsub (lo' a) (lo' b))
  | .smul => return up' (c2 ``MathCore.fmul (lo' a) (lo' b))
  | .sdiv => return up' (c2 ``MathCore.fdiv (lo' a) (lo' b))
  | .slts => return flag (c2 ``MathCore.flt (lo' a) (lo' b))
  | .sles => return flag (c2 ``MathCore.fle (lo' a) (lo' b))
  | .seqs => return flag (c2 ``MathCore.feq (lo' a) (lo' b))
  | .suno => return flag (c2 ``or (c1 ``isNaN32 (lo' a)) (c1 ``isNaN32 (lo' b)))
  | .mulhu => return c2 ``Machine.mulhu a b
  | .mulhs => return mkApp3 (mkConst ``Bi.eval) (toExpr o) a b

def trTerm (o : Tr) (a b c : Expr) : MetaM Expr := do
  match o with
  | .sel => mkAppM ``cond #[← mkAppM ``BEq.beq #[a, bv 64 0], c, b]
  | .dfma => return mkApp3 (mkConst ``Math64.dfma) a b c
  | .sfma => return up' (mkApp3 (mkConst ``MathCore.fmaf) (lo' a) (lo' b) (lo' c))
  | .carry | .borrow | .quot | .rem => return mkApp4 (mkConst ``Tr.eval) (toExpr o) a b c

/-- Unfold what the user gave for a function until its own name is gone. -/
partial def reduceUser (e : Expr) (fuel : Nat := 20) : MetaM Expr := do
  let e ← whnfCore e
  if fuel = 0 then return e
  match e.getAppFn with
  | .const n _ =>
    if [``cond, ``ite, ``dite, ``Nat.beq, ``List.map].contains n || (← isMatcher n) then
      let e' ← whnf e
      if e' == e then return e else reduceUser e' (fuel - 1)
    else return e
  | _ => return e

/-- One step of unfolding at the head, then `reduceUser`. -/
def applyUser (f : Expr) (args : Array Expr) : MetaM Expr := do
  let e := (mkAppN f args).headBeta
  match f.getAppFn with
  | .const .. => reduceUser ((← unfoldDefinition? e).getD e)
  | _ => reduceUser e

/-- The function with the number `id` in `Callees.fn l` or `Callees.need l`, and the proof that it is
`Callees.fn l id`. Another term is applied to `id`. -/
partial def entry (f : Expr) (id : Nat) : MetaM (Expr × Expr) := do
  let idE := mkRawNatLit id
  let table := f.isAppOfArity ``Callees.fn 1
  unless table || f.isAppOfArity ``Callees.need 1 do
    let e := mkApp f idE
    return (e, ← mkEqRefl e)
  let rec go (l : Expr) : MetaM (Expr × Expr) := do
    let (n, a) ← con l
    if n == ``List.nil then throwError "no function with the number {id}"
    let i ← whnf (← mkAppM ``Call.id #[← mkAppM ``Callee.call #[a[1]!]])
    let hit := (← natOf i) == id
    let h ← mkEqRefl (toExpr hit)
    if hit then
      let c ← con a[1]!
      let g := c.2[if table then 2 else 1]!
      let hitName := if table then ``Callees.fn_hit else ``Callees.need_hit
      return (g, mkAppN (mkConst hitName) #[a[1]!, a[2]!, idE, h])
    let (g, e) ← go a[2]!
    let missName := if table then ``Callees.fn_miss else ``Callees.need_miss
    return (g, mkAppN (mkConst missName) #[a[1]!, a[2]!, idE, h, g, e])
  go f.appArg!

def valList (l : List Expr) : MetaM Expr := mkListLit w64 l

/-- `g` of the values `args` of the operands `le`, with its definition unfolded once, and the proof.
The unfolding is checked for variables: with `x + 2^61` in their place the kernel can unfold the
source function too, and count to `2^61`. -/
def applied (v : Env) (le g : Expr) (args : List Expr) : MetaM (Expr × Expr) := do
  let args := args.toArray
  let (raw, eq) ← withLocalDeclsD (args.map fun _ => (`a, fun _ => pure w64)) fun xs => do
    let l ← valList xs.toList
    let raw ← applyUser g.getAppFn (g.getAppArgs.push l)
    let eq ← mkExpectedTypeHint (← mkEqRefl raw) (← mkEq (mkApp g l) raw)
    return (← mkLambdaFVars xs raw, ← mkLambdaFVars xs eq)
  let raw := raw.beta args
  let l ← valList args.toList
  let f ← withLocalDeclD `a (mkConst ``Val) fun a => do
    mkLambdaFVars #[a] (mkApp3 (mkConst ``Val.now) (← mkAppM ``Ctx.base #[v.X]) v.ρ a)
  let same ← mkExpectedTypeHint (← mkEqRefl l) (← mkEq (← mkAppM ``List.map #[f, le]) l)
  let eq ← mkExpectedTypeHint (mkAppN eq args) (← mkEq (mkApp g l) raw)
  return (raw, ← mkEqTrans (← mkCongrArg g same) eq)

/-- The operation of a definition, and the proof that `lhs`, its value, is that. -/
def nodeTerm (v : Env) (nd : Node) (nde lhs : Expr) : MetaM (Expr × Expr) := do
  let same (raw : MetaM Expr) := do
    let raw ← raw
    return (raw, ← mkExpectedTypeHint (← mkEqRefl raw) (← mkEq lhs raw))
  match nd with
  | .un o a => same do unTerm o (← v.val a)
  | .bi o a b => same do biTerm o (← v.val a) (← v.val b)
  | .tr o a b c => same do trTerm o (← v.val a) (← v.val b) (← v.val c)
  | .load n a => same do
    let m ← v.field ``Ctx.mem
    mkAppM ``Mem.word #[m, mkNatLit n, ← v.val a]
  | .rom n off i => same do
    let r ← v.field ``Ctx.rom
    mkAppM ``Chunk.get #[r, mkNatLit n, ← mkAppM ``HAdd.hAdd #[bv 64 off, v.get i]]
  | .app g k l =>
    let f ← v.field ``Ctx.fn
    let (F, h) ← entry f g
    let le := (← con nde).2[2]!
    let (raw, e) ← applied v le (mkApp F (mkRawNatLit k)) (← l.mapM v.val)
    let h ← mkExpectedTypeHint h (← mkEq (mkApp (← mkAppM ``Ctx.fn #[v.X]) (mkRawNatLit g)) F)
    return (raw, mkAppN (mkConst ``Node.app_of)
      #[v.X, v.ρ, mkRawNatLit g, mkRawNatLit k, le, F, raw, h, e])

def needTerm (v : Env) (p : Need) (pe lhs : Expr) : MetaM (Expr × Expr) := do
  let nat (e : Expr) := mkAppM ``BitVec.toNat #[e]
  let same (raw : MetaM Expr) := do
    let raw ← raw
    return (raw, ← mkExpectedTypeHint (← mkEqRefl raw) (← mkEq lhs raw))
  match p with
  | .num64 a => same do mkEq (c1 ``isNaN64 (← v.val a)) (mkConst ``false)
  | .num32 a => same do mkEq (c1 ``isNaN32 (lo' (← v.val a))) (mkConst ``false)
  | .nonzero a => same do mkAppM ``Ne #[← v.val a, bv 64 0]
  | .can w a n => same do
    let m ← v.field (if w then ``Ctx.wr else ``Ctx.rd)
    mkEq (← mkAppM ``allowed #[m, ← nat (← v.val a), mkNatLit n]) (mkConst ``true)
  | .apart a n b m => same do
    let x ← nat (← v.val a)
    let y ← nat (← v.val b)
    return mkOr (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[x, mkNatLit n], y])
      (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[y, mkNatLit m], x])
  | .table n off i => same do
    let r ← v.field ``Ctx.rom
    mkAppM ``Chunk.Has #[r, mkNatLit n, ← mkAppM ``HAdd.hAdd #[bv 64 off, v.get i]]
  | .pre g l =>
    let f ← v.field ``Ctx.pre
    let (F, h) ← entry f g
    let le := (← con pe).2[1]!
    let (raw, e) ← applied v le F (← l.mapM v.val)
    let h ← mkExpectedTypeHint h (← mkEq (mkApp (← mkAppM ``Ctx.pre #[v.X]) (mkRawNatLit g)) F)
    return (raw, mkAppN (mkConst ``Need.pre_of) #[v.X, v.ρ, mkRawNatLit g, le, F, raw, h, e])

/-! ## Normal forms -/

structure Simps where
  ctx : Simp.Context
  procs : Simp.SimprocsArray

def getSimps : MetaM Simps := do
  let builtin ← Simp.getSimprocs
  let some ext ← getSimpExtension? `machine_simp | throwError "no simp set `machine_simp`"
  let some pext ← Simp.getSimprocExtension? `machine_simp | throwError "no simprocs"
  let ctx ← Simp.mkContext { zeta := false, zetaDelta := false, implicitDefEqProofs := false }
    (simpTheorems := #[← ext.getTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  return ⟨ctx, #[← pext.getSimprocs, builtin]⟩

def Simps.run (s : Simps) (e : Expr) : MetaM Simp.Result := return (← simp e s.ctx s.procs).1

/-- The proof of `lhs = r.expr` from that of `lhs = raw`. -/
def andThen (a : Expr) (r : Simp.Result) : MetaM Expr := do
  match r.proof? with
  | none => return a
  | some p => mkEqTrans a p

/-- The proof of `lhs = r.expr` when `lhs` is `raw` by definition. -/
def proof (lhs raw : Expr) (r : Simp.Result) : MetaM Expr := do
  andThen (← mkExpectedTypeHint (← mkEqRefl raw) (← mkEq lhs raw)) r

/-- The name of an instance that Lean made. -/
def isInst : Name → Bool
  | .str _ s => s.startsWith "inst"
  | _ => false

/-- The word `a` of an amount of a shift: `a.toNat % 64`, `63 - a.toNat % 64`,
`decide (a.toNat % 128 < 64)`. -/
partial def amount? (e : Expr) : Option Expr :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Decidable.decide, #[p, _] =>
    if p.isAppOfArity ``LT.lt 4 then amount? p.appFn!.appArg! else none
  | some ``HSub.hSub, #[t, _, _, _, _, x] => if t.isConstOf ``Nat then amount? x else none
  | some ``HMod.hMod, #[_, _, _, _, x, _] =>
    if x.isAppOfArity ``BitVec.toNat 2 then some x.appArg! else none
  | _, _ => none

/-- The word `x` of `x - 1`. -/
def base (e : Expr) : Expr :=
  if (e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HAdd.hAdd 6) && (lit? e.appArg!).isSome then
    e.appFn!.appArg!
  else e

/-- The word of an amount that is cut to the size of the register: `x &&& 63`. -/
def cut (e : Expr) : Bool :=
  let e := if e.isAppOfArity ``up 1 then e.appArg! else e
  e.isAppOfArity ``HAnd.hAnd 6 && ((lit? e.appArg!).any fun v => v == 63 || v == 31)

/-- A shift by a variable amount. -/
def isShift (e : Expr) : Bool :=
  (e.isAppOfArity ``HShiftLeft.hShiftLeft 6 || e.isAppOfArity ``HShiftRight.hShiftRight 6) &&
    (amount? e.appArg!).isSome

/-- A constant in some bits of a register: `(x &&& m) + c`. -/
def field (e : Expr) : Bool :=
  (e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HOr.hOr 6) && (lit? e.appArg!).isSome &&
    let x := e.appFn!.appArg!
    x.isAppOfArity ``HAnd.hAnd 6 && (lit? x.appArg!).isSome

/-- `machine_goal` names no word that is made by a write to the lowest byte of a register, so that
the rules for flags see which byte is read. -/
register_option machine.bytes : Bool := {
  defValue := false
  descr := "keep writes to the lowest byte of a register together in machine_goal"
}

/-- A word with a new lowest byte: `(x &&& 0xffffffffffffff00) ||| y`. -/
def byte (e : Expr) : Bool :=
  e.isAppOfArity ``HOr.hOr 6 && [e.appArg!, e.appFn!.appArg!].any fun x =>
    x.isAppOfArity ``HAnd.hAnd 6 && lit? x.appArg! == some (2^64 - 2^8)

/-- The number of operations and operands in a term, at most `n`. The changes of type `up`, `lo` and
`bit64` do not count, and the amount of a shift counts as its word. `pairs` is the option
`machine.pairs`. -/
partial def size (pairs : Bool) (e : Expr) (n : Nat) : Nat :=
  if n = 0 then 1 else
  if (lit? e).isSome then 1 else
  if let some a := amount? e then size pairs (if pairs then base a else a) n else
  match e with
  | .app .. =>
    let one := if e.isAppOf ``up || e.isAppOf ``lo || e.isAppOf ``bit64 then 0 else 1
    e.getAppArgs.foldl (fun k a => if k ≥ n then k else
      if isValue a then k + size pairs a (n - k) else k) one
  | _ => 1
where isValue (a : Expr) : Bool :=
  match a with
  | .app .. => match a.getAppFn with
    | .const c _ => !(c.isInternal || c matches ``OfNat.ofNat | ``BitVec || isInst c)
    | _ => true
  | .fvar _ => true
  | _ => false

/-- Terms up to this size are not named. The flags are Booleans, and their rules need them whole. -/
def small (pairs : Bool) (e : Expr) : Nat :=
  if (bitArg? e).isSome || pairs && isShift e then 8 else 3

/-- With `machine.steps`, check a proof in the kernel now. -/
def probe (what : Unit → String) (e : Expr) : MetaM Expr := do
  unless machine.steps.get (← getOptions) do return e
  try
    withOptions (fun o => Elab.async.set o false) do mkAuxTheorem (← inferType e) e
  catch ex => throwError "the step {what ()} fails{indentD ex.toMessageData}"

/-! ## The goal -/

/-- What a program needs, and how its proof follows from that. -/
structure Out where
  goal : Expr
  pf : Expr → MetaM Expr

def trivially (goal : Expr) : Bool := goal.isConstOf ``True

def mkAndT (a b : Expr) : Expr := if trivially b then a else if trivially a then b else mkAnd a b

/-- From the simplified proposition to the first one. -/
def back (r : Simp.Result) (h : Expr) : MetaM Expr :=
  match r.proof? with
  | none => return h
  | some p => mkEqMPR p h

/-- `lhs` and `rhs` of the results of a function. -/
partial def results (s : Simps) (v : Env) (f args e : Expr) (j : Nat) :
    List (Nat × Tag × Nat) → MetaM Out
  | [] =>
    let pf := mkAppN (mkConst ``GoodFrom.nil) #[v.ρ, v.base, f, args, e, mkRawNatLit j]
    return ⟨mkConst ``True, fun _ => return pf⟩
  | (r, k, b)::l => do
    let at' ← mkAppM ``Exit.at #[e, mkRawNatLit r]
    let x ← v.val (← valOf (← whnf at'))
    let ex ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq (mkApp3 (mkConst ``Val.now) v.base v.ρ at') x)
    let ex ← probe (fun _ => s!"value {j} at the end") ex
    let y ← applyUser f #[mkNatLit j, args]
    let ey ← mkExpectedTypeHint (← mkEqRefl y) (← mkEq (mkApp2 f (mkRawNatLit j) args) y)
    let ey ← probe (fun _ => s!"result {j}") ey
    let low := k matches .half | .s
    let r1 ← s.run (← if low then mkEq (lo' x) (lo' y) else mkEq x y)
    let bound ← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[y],
      ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit b]]
    let r2 ← if b = 64 then pure { expr := mkConst ``True } else s.run bound
    let rest ← results s v f args e (j+1) l
    let ke := toExpr k
    let g1 := r1.expr
    let g2 := r2.expr
    return ⟨mkAndT g1 (mkAndT g2 rest.goal), fun h => do
      let (h1, h23) := split g1 (mkAndT g2 rest.goal) h
      let (h2, h3) := split g2 rest.goal h23
      let e1 ← back r1 h1
      let same ← if low then pure (mkApp5 (mkConst ``Tag.same_low) ke x y e1 (← lowTag k))
        else pure (mkApp4 (mkConst ``Tag.same_of) ke x y e1)
      let lt ← if b = 64 then mkAppM ``BitVec.isLt #[y] else back r2 h2
      return mkAppN (mkConst ``GoodFrom.cons) #[v.ρ, v.base, x, y, f, args, e, mkRawNatLit j,
        mkRawNatLit r, mkRawNatLit b, ke, toExpr l, ex, ey, same, lt, ← rest.pf h3]⟩
where
  split (a b h : Expr) : Expr × Expr :=
    if trivially b then (h, mkConst ``True.intro)
    else if trivially a then (mkConst ``True.intro, h)
    else (mkApp3 (mkConst ``And.left) a b h, mkApp3 (mkConst ``And.right) a b h)
  lowTag (k : Tag) : MetaM Expr := do
    let p (t : Tag) := mkEq (toExpr k) (toExpr t)
    if k = .half then mkAppOptM ``Or.inl #[none, ← p .s, ← mkEqRefl (toExpr k)]
    else mkAppOptM ``Or.inr #[← p .half, none, ← mkEqRefl (toExpr k)]

/-- The kind of a value, and how its name is used. -/
def wrap (e : Expr) : String × Expr × Expr × (Expr → Expr) :=
  match upArg? e, bitArg? e with
  | some y, _ => ("w", mkConst ``W, y, up')
  | _, some b => ("b", mkConst ``Bool, b, flag)
  | _, _ => ("x", w64, e, id)

def Env.set (v : Env) (i : Nat) (ie e : Expr) : Env :=
  { v with vals := v.vals.insert i e, ρ := mkApp3 (mkConst ``Defs.put) v.ρ ie e }

/-- The goal at an end. -/
abbrev Ender := Env → Expr → Val → MetaM Out

partial def build (s : Simps) (atEnd : Ender) (v : Env) : Tree → MetaM Out
  | .bind i uses nd ie nde ke k => do
    let lhs := mkApp3 (mkConst ``Node.now) v.X v.ρ nde
    if uses = 0 then
      let o ← build s atEnd (v.set i ie lhs) k
      let args := #[v.X, v.Q, v.ρ, ie, nde, ke, lhs, ← mkEqRefl lhs]
      return ⟨o.goal, fun h => return mkAppN (mkConst ``Prog.bind_of) (args.push (← o.pf h))⟩
    let (raw, eq) ← nodeTerm v nd nde lhs
    let eq ← probe (fun _ => s!"{i} := {repr nd}") eq
    let r ← s.run raw
    let e := r.expr
    let eq ← andThen eq r
    let bindOf (e h : Expr) : Expr :=
      mkAppN (mkConst ``Prog.bind_of) #[v.X, v.Q, v.ρ, ie, nde, ke, e, eq, h]
    let pairs := machine.pairs.get (← getOptions)
    let most := small pairs e
    let bytes := machine.bytes.get (← getOptions) && byte e
    if uses ≤ 1 || field e || bytes || pairs && cut e || size pairs e (most + 1) ≤ most then
      let o ← build s atEnd (v.set i ie e) k
      return ⟨o.goal, fun h => return bindOf e (← o.pf h)⟩
    let (letter, ty, body, w) := wrap e
    let n := v.names + 1
    withLocalDeclD (Name.mkSimple s!"{letter}{n}") ty fun x => do
      let o ← build s atEnd ({ v with names := n }.set i ie (w x)) k
      let f ← withLocalDeclD `h o.goal fun h => do
        mkLambdaFVars #[x, h] (← o.pf h)
      let goal := .letE (Name.mkSimple s!"{letter}{n}") ty body (o.goal.abstract #[x]) false
      return ⟨goal, fun h => return bindOf (w body) (mkApp2 f body h)⟩
  | .need p pe ke k => do
    let (raw, eq) ← needTerm v p pe (mkApp3 (mkConst ``Need.now) v.X v.ρ pe)
    let eq ← probe (fun _ => s!"{repr p}") eq
    let r ← s.run raw
    let eq ← andThen eq r
    let g := r.expr
    let needOf (h1 h2 : Expr) :=
      mkAppN (mkConst ``Prog.need_of) #[v.X, v.Q, v.ρ, pe, ke, g, eq, h1, h2]
    let old := if trivially g then some (mkConst ``True.intro) else
      (v.known.find? (·.1 == g)).map (·.2)
    if let some h1 := old then
      let o ← build s atEnd v k
      return ⟨o.goal, fun h => return needOf h1 (← o.pf h)⟩
    withLocalDeclD `h g fun h1 => do
      let o ← build s atEnd { v with known := (g, h1) :: v.known } k
      if trivially o.goal then
        let f ← mkLambdaFVars #[h1] (needOf h1 (← o.pf (mkConst ``True.intro)))
        return ⟨g, fun h => return mkApp f h⟩
      let f ← withLocalDeclD `h' o.goal fun h2 => do
        mkLambdaFVars #[h1, h2] (needOf h1 (← o.pf h2))
      let part (n : Name) (h : Expr) := mkApp3 (mkConst n) g o.goal h
      return ⟨mkAnd g o.goal, fun h => return mkApp2 f (part ``And.left h) (part ``And.right h)⟩
  | .test c ce ye ne y n => do
    let raw ← mkAppM ``not #[← mkAppM ``BEq.beq #[← v.val c, bv 64 0]]
    let r ← s.run raw
    let lhs := c1 ``not (← mkAppM ``BEq.beq #[mkApp3 (mkConst ``Val.now) v.base v.ρ ce, bv 64 0])
    let eq ← probe (fun _ => s!"test {repr c}") (← proof lhs raw r)
    let b := r.expr
    let args := #[v.X, v.Q, v.ρ, ce, ye, ne]
    if b.isConstOf ``true then
      let o ← build s atEnd v y
      return ⟨o.goal, fun h => return mkAppN (mkConst ``Prog.test_yes) (args ++ #[eq, ← o.pf h])⟩
    if b.isConstOf ``false then
      let o ← build s atEnd v n
      return ⟨o.goal, fun h => return mkAppN (mkConst ``Prog.test_no) (args ++ #[eq, ← o.pf h])⟩
    let oy ← build s atEnd v y
    let on ← build s atEnd v n
    let fy ← withLocalDeclD `h oy.goal fun h => do mkLambdaFVars #[h] (← oy.pf h)
    let fn ← withLocalDeclD `h on.goal fun h => do mkLambdaFVars #[h] (← on.pf h)
    let goal := mkApp3 (mkConst ``Branch) b oy.goal on.goal
    let last := #[b, oy.goal, on.goal, eq, fy, fn]
    if b.isAppOfArity ``not 1 then
      let b := b.appArg!
      let goal := mkApp3 (mkConst ``Branch) b on.goal oy.goal
      let last := #[b, oy.goal, on.goal, eq, fy, fn]
      return ⟨goal, fun h => return mkAppN (mkConst ``Prog.test_swap) (args ++ last ++ #[h])⟩
    return ⟨goal, fun h => return mkAppN (mkConst ``Prog.test_of) (args ++ last ++ #[h])⟩
  | .any i uses r ie re ke k => do
    let n := v.names + 1
    withLocalDeclD (Name.mkSimple s!"u{n}") w64 fun x => do
      let args := #[v.X, v.Q, v.ρ, ie, re, ke]
      let k (x : Expr) := build s atEnd ({ v with names := n }.set i ie x) k
      match (if uses = 0 then none else r) with
      | none =>
        let o ← k x
        let goal ← if uses = 0 then pure o.goal else mkForallFVars #[x] o.goal
        let f ← withLocalDeclD `h goal fun h => do
          let body ← mkLambdaFVars #[x] (← o.pf (if uses = 0 then h else mkApp h x))
          mkLambdaFVars #[h] (mkAppN (mkConst ``Prog.any_of) (args.push body))
        return ⟨goal, fun h => return mkApp f h⟩
      | some (t, a) =>
        let c ← con (← con re).2[1]!
        let te := c.2[2]!
        let ae := c.2[3]!
        let y ← v.val a
        let ey ← mkExpectedTypeHint (← mkEqRefl y)
          (← mkEq (mkApp3 (mkConst ``Val.now) v.base v.ρ ae) y)
        let same := mkApp3 (mkConst ``Tag.Same) te x y
        let P ← match t with
          | .word => mkEq x y
          | .half => mkEq (lo' x) (lo' y)
          | _ => pure same
        let sr ← s.run P
        let o ← k x
        let goal ← mkForallFVars #[x] (← mkArrow sr.expr o.goal)
        let f ← withLocalDeclD `h goal fun h => withLocalDeclD `hs same fun hs => do
          let hp ← mkExpectedTypeHint hs P
          let hp ← match sr.proof? with
            | none => pure hp
            | some p => mkEqMP p hp
          let body ← mkLambdaFVars #[x, hs] (← o.pf (mkApp2 h x hp))
          mkLambdaFVars #[h] (mkAppN (mkConst ``Prog.any_some)
            #[v.X, v.Q, v.ρ, ie, te, ae, ke, y, ey, body])
        return ⟨goal, fun h => return mkApp f h⟩
  | .stop e pc => do
    let o ← atEnd v e pc
    return ⟨o.goal, fun h => return mkAppN (mkConst ``Prog.stop_of) #[v.X, v.Q, v.ρ, e, ← o.pf h]⟩
  | .quit => return ⟨mkConst ``True, fun _ => return mkAppN (mkConst ``Prog.quit_of) #[v.X, v.Q, v.ρ]⟩
  | .fail => throwError "the program contains a failure, or an access of the heap"

/-! ## The tactics -/

/-- `Defs.start regs ret tags args` as a chain of `Defs.put`, and the proof. -/
def startChain (regs ret : Expr) : List (Nat × Tag) → List Expr → MetaM (Expr × Expr)
  | (r, t)::rs, a::as => do
    let (ρ, e) ← startChain regs ret rs as
    let ρ' := mkApp3 (mkConst ``Defs.put) ρ (mkRawNatLit r) a
    return (ρ', mkAppN (mkConst ``Defs.start_cons)
      #[ρ, regs, ret, a, mkRawNatLit r, toExpr t, toExpr rs, ← mkListLit w64 as, e])
  | _, _ => return (mkApp3 (mkConst ``Defs.put) regs (mkRawNatLit 127) ret,
      mkApp2 (mkConst ``Defs.start_nil) regs ret)

/-- The definitions of `Defs.start regs ret tags args`. -/
def startVals (ret : Expr) (tags : List (Nat × Tag)) (args : List Expr) : Std.HashMap Nat Expr :=
  ((tags.zip args).map fun ((r, _), a) => (r, a)).foldl (fun m (r, a) => m.insert r a)
    (Std.HashMap.ofList [(127, ret)])

/-- Replace a goal `p.wp X (Good ..) (Defs.start ..)`. -/
def goalOf (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOfArity ``Prog.wp 4 do throwError "the goal is not `Prog.wp ..`{indentExpr t}"
  let #[X, Q, p, ρ] := t.getAppArgs | unreachable!
  unless Q.isAppOfArity ``Good 4 do throwError "the postcondition is not `Good ..`{indentExpr Q}"
  let #[B, c, f, args] := Q.getAppArgs | unreachable!
  unless ρ.isAppOfArity ``Defs.start 4 do
    throwError "the definitions are not `Defs.start ..`{indentExpr ρ}"
  let #[regs, ret, tagsE, argsE] := ρ.getAppArgs | unreachable!
  let tags ← listOf (pairOf natOf tagOf) tagsE
  let argList ← listOf pure argsE
  let res ← listOf (pairOf natOf (pairOf tagOf natOf)) (← mkAppM ``Call.res #[c])
  let ends (e : Expr) (_ : Val) : MetaM (List Val) := res.mapM fun (r, _, _) => do
    valOf (← whnf (← mkAppM ``Exit.at #[e, mkRawNatLit r]))
  let (tree, _) ← count ends (← treeOf p)
  let (chain, eChain) ← startChain regs ret tags argList
  let v : Env := {
    vals := startVals ret tags argList
    regs
    ρ := chain
    X
    base := B
    Q }
  let s ← getSimps
  let o ← build s (fun v e _ => results s v f args e 0 res) v tree
  -- a theorem of its own, so that the kernel sees this step once
  let step ← withLocalDeclD `h o.goal fun h => do
    mkLambdaFVars #[h] (mkAppN (mkConst ``Prog.wp_at) #[X, Q, ρ, p, chain, eChain, ← o.pf h])
  let step ← mkAuxTheorem (← mkArrow o.goal t) step
  let new ← mkFreshExprSyntheticOpaqueMVar o.goal (← g.getTag)
  g.assign (mkApp step new)
  return new.mvarId!

/-- Unfold the precondition `h : pre [a, b]` once, and clear it if it says nothing. -/
def openPre (g : MVarId) (h : FVarId) : MetaM (FVarId × MVarId) := g.withContext do
  let t := (← instantiateMVars (← h.getType)).headBeta
  let e := t.getAppFn
  let new ← applyUser e t.getAppArgs
  if new.isConstOf ``True then
    return (h, ← g.tryClear h)
  let g ← g.changeLocalDecl h new (checkDefEq := false)
  return (h, g)

/-- Whether the postcondition of `∀ .., p.wp X Q ρ` is an application of `n`. -/
partial def postIs (n : Name) (e : Expr) : Bool :=
  match e with
  | .forallE _ _ b _ => postIs n b
  | .mdata _ e => postIs n e
  | _ => e.isAppOfArity ``Prog.wp 4 && e.appFn!.appFn!.appArg!.isAppOf n

/-- Clear what the goal does not mention. -/
def tidy (g : MVarId) (l : Array FVarId) : MetaM MVarId :=
  l.reverse.foldlM (fun g h => g.tryClear h) g

end AsIf.Machine.Sym.Goal

namespace AsIf.Machine.Sym

open Lean Meta Elab Tactic

/-- `n#64` in hexadecimal digits, if it is not small. -/
@[scoped app_delab BitVec.ofNat]
def delabWord : PrettyPrinter.Delaborator.Delab := do
  let e ← PrettyPrinter.Delaborator.SubExpr.getExpr
  let some n := Goal.lit? e | failure
  let some w := (match e.appFn!.appArg! with
    | .lit (.natVal n) => some n
    | a => if a.isAppOfArity ``OfNat.ofNat 3 then a.appFn!.appArg!.rawNatLit? else none) | failure
  if n < 1024 then failure
  let num := Syntax.mkNumLit ("0x" ++ String.ofList (Nat.toDigits 16 n))
  `($num:num#$(Syntax.mkNumLit (toString w)):num)

/-- `machine_goal [a, b]` works on
`∀ X args regs ret, X.rom = _ → X.fn = _ → X.pre = _ → args.length = _ → pre args → p.wp ..`.
It names the arguments `a` and `b` and leaves the readable goal with `hp : pre [a, b]`. Without a
list it works on a goal `p.wp ..`. -/
syntax (name := machineGoal) "machine_goal" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| machine_goal) => liftMetaTactic fun g => return [← Goal.goalOf g]
  | `(tactic| machine_goal [$ids,*]) => do
    -- `Loop.lean` has the rule for `Meets`
    if Goal.postIs `AsIf.Machine.Sym.Meets (← getMainTarget) then throwUnsupportedSyntax
    evalTactic (← `(tactic| refine goal_of ?_))
    let (hs, g) ← (← getMainGoal).introN 7
    replaceMainGoal [g]
    for i in ids.getElems do
      evalTactic (← `(tactic| refine args_cons ?_; intro $i:ident))
    evalTactic (← `(tactic| refine args_nil ?_))
    let (h, g) ← (← getMainGoal).intro `hp
    let (_, g) ← Goal.openPre g h
    let g ← Goal.goalOf g
    replaceMainGoal [← Goal.tidy g hs]

/-- Open the `let`s and make one goal for each condition and each end. The conditions on the way are
hypotheses. -/
syntax (name := machineSplit) "machine_split" : tactic

macro_rules
  | `(tactic| machine_split) =>
    `(tactic| repeat' (first | (intro _) | (refine Branch.mk ?_ ?_) | (refine And.intro ?_ ?_)))

end AsIf.Machine.Sym
