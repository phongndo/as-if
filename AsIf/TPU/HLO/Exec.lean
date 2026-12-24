import AsIf.TPU.HLO.Lift
import AsIf.TPU.HLO.Wide

/-!
The commands that make the theorems of a function of the text. Lift.lean says what they are.
-/

namespace AsIf.TPU.HLO

theorem shl_words32 (h l : BitVec 64) (s : BitVec 32) :
    pair h l <<< s.toNat = pair h l <<< (BitVec.setWidth 64 s).toNat := by rw [toNat_wide]

theorem shr_words32 (h l : BitVec 64) (s : BitVec 32) :
    pair h l >>> s.toNat = pair h l >>> (BitVec.setWidth 64 s).toNat := by rw [toNat_wide]

namespace Lift
open Lean Meta Elab Command

deriving instance ToExpr for Ty
deriving instance ToExpr for Ref
deriving instance ToExpr for Bin
deriving instance ToExpr for Cmp
deriving instance ToExpr for Op
deriving instance ToExpr for Block
deriving instance ToExpr for Func

/-! ## Running a block on variables -/

/-- A value of the semantics whose parts are terms. -/
inductive Raw where
  | b (x : Expr) | w (x : Expr) | d (x : Expr) | s (x : Expr) | l (x : Expr)
  | count (x : Expr) | test (x : Expr)
  | table (t : Ty) (l : Expr)
  /-- `true` for 64 bits -/
  | column (wide : Bool) (x : Expr)
  deriving Inhabited

def valT : Expr := mkConst ``Val

def Raw.expr : Raw → Expr
  | .b x => mkApp (mkConst ``Val.b) x
  | .w x => mkApp (mkConst ``Val.w) x
  | .d x => mkApp (mkConst ``Val.d) x
  | .s x => mkApp (mkConst ``Val.s) x
  | .l x => mkApp (mkConst ``Val.l) x
  | .count x => mkApp (mkConst ``Val.count) x
  | .test x => mkApp (mkConst ``Val.test) x
  | .table t n => mkApp2 (mkConst ``Val.table) (toExpr t) n
  | .column wide x => mkApp (mkConst ``Val.column) (mkApp (mkConst (if wide then ``Val.d else ``Val.w)) x)

/-- A word of the type `t`. -/
def Raw.of (t : Ty) (x : Expr) : Raw :=
  match t with
  | .b => .b x | .w => .w x | .d => .d x | .s => .s x | .l => .l x | .count => .count x | .test => .test x

/-- The words that the results are made of, with their types. -/
def Raw.word : Raw → Option (Expr × Expr)
  | .b x => some (boolT, x)
  | .w x | .s x => some (bits 32, x)
  | .d x | .l x => some (bits 64, x)
  | _ => none

def tyWidth : Ty → Nat
  | .b | .test => 1
  | .w | .s | .count => 32
  | .d | .l => 64

def listV (l : Array Raw) : Expr := listE valT (l.map Raw.expr)
def resT : Expr := mkApp (.const ``List [.zero]) valT
def someE (t x : Expr) : Expr := mkApp2 (.const ``Option.some [.zero]) t x
def entryT : Expr := mkApp2 (.const ``Prod [.zero, .zero]) natT resT
def entryE (n : Nat) (l : Array Raw) : Expr :=
  mkApp4 (.const ``Prod.mk [.zero, .zero]) natT resT (natE n) (listV l)
def consE (t x l : Expr) : Expr := mkApp3 (.const ``List.cons [.zero]) t x l

/-- What is fixed in a function. -/
structure Fixed where
  E : Expr
  I : Expr
  args : Array Raw
  /-- A function that is called, by its number: its name, and a proof of its `Spec`. -/
  specs : Std.HashMap Nat (Name × Expr)
  /-- The loops whose state has a counter for each lane. -/
  lanes : Bool

structure Scope where
  vs : Expr
  st : Expr
  vals : Std.HashMap Nat (Array Raw) := {}
  states : Std.HashMap Nat (Array Raw) := {}

def Scope.get (g : Fixed) (ρ : Scope) : Ref → M Raw
  | .arg i => return g.args[i]!
  | .val n k => return (ρ.vals.getD n #[])[k]!
  | .st n k => return (ρ.states.getD n #[])[k]!

def Scope.set (ρ : Scope) (n : Nat) (l : Array Raw) : Scope :=
  { ρ with vs := consE entryT (entryE n l) ρ.vs, vals := ρ.vals.insert n l }
def Scope.enter (ρ : Scope) (n : Nat) (l : Array Raw) : Scope :=
  { ρ with st := consE entryT (entryE n l) ρ.st, states := ρ.states.insert n l }

def binName : Bin → Name
  | .add => ``HAdd.hAdd | .sub => ``HSub.hSub | .mul => ``HMul.hMul | .div => ``HDiv.hDiv
  | .rem => ``HMod.hMod | .and => ``HAnd.hAnd | .or => ``HOr.hOr | .xor => ``HXor.hXor
  | .shl => ``HShiftLeft.hShiftLeft | .shr => ``HShiftRight.hShiftRight | .sar => ``BitVec.sshiftRight

def natW (w : Nat) (x : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) (natE w) x

/-- What an operation gives. `x` is the term that the semantics has. -/
def evalOp (g : Fixed) (ρ : Scope) (code : Expr) : Op → M Raw
  | .const t v => return .of t <| match t with
    | .b | .test => boolE (v == 1)
    | t => wordE (tyWidth t) v
  | .table t _ _ => return .table t (code.getAppArgs[2]!)
  | .bin o t x y => do
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    let some (_, y) := inner (← ρ.get g y) | throwError "an operand"
    let w := tyWidth t
    if t matches .b then
      let f := match o with | .and => ``and | .or => ``or | _ => ``xor
      return .b (mkApp2 (mkConst f) x y)
    match o with
    | .shl | .shr => return .of t (← app2 (binName o) w x (natW w y))
    | .sar => return .of t (mkApp3 (mkConst ``BitVec.sshiftRight) (natE w) x (natW w y))
    | .div | .rem => do
      let c ← app2 ``BEq.beq w y (wordE w 0)
      let f := mkApp (mkConst (if o matches .div then ``Free.quotient else ``Free.remainder)) g.E
      return .of t (condE (bits w) c (mkApp2 f (natE w) x) (← app2 (binName o) w x y))
    | _ => return .of t (← app2 (binName o) w x y)
  | .not t x => do
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    if t matches .b then return .b (mkApp (mkConst ``not) x)
    return .of t (mkApp (← head ``Complement.complement (tyWidth t)) x)
  | .clz t x => do
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    return .of t (mkApp2 (mkConst ``zeros) (natE (tyWidth t)) x)
  | .cmp o signed t x y => do
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    let some (_, y) := inner (← ρ.get g y) | throwError "an operand"
    let w := tyWidth t
    let e ← match o with
      | .eq => app2 ``BEq.beq w x y
      | .ne => app2 ``bne w x y
      | .lt => pure <| mkApp3 (mkConst (if signed then ``BitVec.slt else ``BitVec.ult)) (natE w) x y
      | .le => pure <| mkApp3 (mkConst (if signed then ``BitVec.sle else ``BitVec.ule)) (natE w) x y
    return if t matches .count then .test e else .b e
  | .select t c x y => do
    let some (_, c) := inner (← ρ.get g c) | throwError "an operand"
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    let some (_, y) := inner (← ρ.get g y) | throwError "an operand"
    return .of t (condE (typeOf (tyWidth t)) c x y)
  | .convert t u x => do
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    match t, u with
    | .b, u => return .of u (condE (bits (tyWidth u)) x (wordE (tyWidth u) 1) (wordE (tyWidth u) 0))
    | .s, u => return .of u (mkApp3 (mkConst ``BitVec.signExtend) (natE 32) (natE 64) x)
    | t, u => return .of u (mkApp3 (mkConst ``BitVec.setWidth) (natE (tyWidth t)) (natE (tyWidth u)) x)
  | .bitcast _ u x => do
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    return .of u x
  | .column t x => do
    let some (_, x) := inner (← ρ.get g x) | throwError "an operand"
    return .column (t matches .d) x
  | .gather t _ _ x i => do
    let .table _ l ← ρ.get g x | throwError "a table"
    let .column wide i ← ρ.get g i | throwError "an index"
    return .of t (mkApp4 (mkConst ``element) g.E (natE (tyWidth t)) l (natW (if wide then 64 else 32) i))
where
  inner : Raw → Option (Expr × Expr)
    | .count x => some (bits 32, x)
    | .test x => some (boolT, x)
    | r => r.word

/-- The results of a block `b`, whose term is `e`, and a proof that they are the ones of `Block.run`. -/
partial def exec (g : Fixed) (ρ : Scope) (b : Block) (e : Expr) : M (Array Raw × Expr) := do
  let a := listV g.args
  let base := #[g.E, g.I, a, ρ.vs, ρ.st]
  let x := e.getAppArgs
  let optV := mkApp (.const ``Option [.zero]) resT
  let result (r : Array Raw) : Expr := someE resT (listV r)
  let yes := refl boolT (boolE true)
  match b with
  | .ret l _ => do
    let r ← l.toArray.mapM (ρ.get g)
    return (r, mkAppN (mkConst ``run_ret) (base ++ #[x[0]!, x[1]!, listV r, refl optV (result r), yes]))
  | .op n o k => do
    let v ← evalOp g ρ x[1]! o
    let (r, p) ← exec g (ρ.set n #[v]) k x[2]!
    let h := refl (mkApp (.const ``Option [.zero]) valT) (someE valT v.expr)
    return (r, mkAppN (mkConst ``run_op) (base ++ #[x[0]!, x[1]!, x[2]!, v.expr, result r, h, p]))
  | .call n _ m l _ u k => do
    let y ← l.toArray.mapM (ρ.get g)
    let some (name, spec) := g.specs[m]? | throwError "a call of an unknown function"
    let ws ← y.mapM fun r => match r.word with
      | some (_, w) => pure w
      | none => throwError "an argument"
    let some i := (← getEnv).find? (name ++ `outs) | throwError "no results of {name}"
    -- `outs` has the results as a function of the arguments.
    let outs := (i.value!.beta ws)
    let outs := if outs.isAppOf ``List.cons || outs.isAppOf ``List.nil then outs else outs.headBeta
    let v ← results outs u.toArray
    let (r, p) ← exec g (ρ.set n v) k x[6]!
    return (r, mkAppN (mkConst ``run_call) (base ++ #[x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!, x[6]!,
      listV y, listV v, result r, refl optV (result y), yes, mkAppN spec ws, yes, p]))
  | .loop n _ l _ c s k => do
    let y ← l.toArray.mapM (ρ.get g)
    let lane := g.lanes && y.size > 1 && (match y[1]! with
      | .w z => constOf z == some 0
      | _ => false) && counts n s
    let skip := if lane then 2 else 1
    let ws ← (y.extract skip y.size).mapM fun r => match r.word with
      | some w => pure w
      | none => throwError "a part of a state"
    let σ := tupleT (ws.map (·.1))
    let s₀ := tupleE ws
    let state (z : Expr) (cs : Array Expr) : Array Raw :=
      #[Raw.count cs[0]!] ++ (if lane then #[Raw.w cs[1]!] else #[]) ++
        ((y.extract skip y.size).zip (parts ws.size z)).map fun (r, w) => match r with
          | .b _ => .b w | .w _ => .w w | .d _ => .d w | .s _ => .s w | .l _ => .l w | r => r
    let W ← withLocalDeclD `s σ fun z => do
      mkLambdaFVars #[z] (listV ((state z #[wordE 32 0, wordE 32 0]).extract skip y.size))
    let fn (b : Expr) : MetaM Expr := withLocalDeclD `v resT fun v => do
      let st := consE entryT (mkApp4 (.const ``Prod.mk [.zero, .zero]) natT resT (natE n) v) ρ.st
      mkLambdaFVars #[v] (mkApp4 (mkConst ``Block.run) g.E g.I b
        (mkApp3 (mkConst ``Env.mk) a ρ.vs st))
    let go ← fn x[4]!
    let step ← fn x[5]!
    let (steps, hgo) ← withLocalDeclD `x (bits 32) fun i => withLocalDeclD `y (bits 32) fun j =>
      withLocalDeclD `s σ fun z => do
        let (r, p) ← exec g (ρ.enter n (state z #[i, j])) c x[4]!
        let #[.test t] := r | throwError "the test of a loop"
        let (``BitVec.slt, #[_, i', m]) := t.getAppFnArgs | throwError "the test of a loop: {t}"
        let some m := constOf m | throwError "the number of steps: {t}"
        unless i' == i do throwError "the counter of a loop: {t}"
        return (m, ← mkLambdaFVars (if lane then #[i, j, z] else #[i, z]) p)
    let (f, hstep) ← withLocalDeclD `k natT fun i => withLocalDeclD `s σ fun z => do
      let c := mkApp2 (mkConst ``BitVec.ofNat) (natE 32) i
      let (r, p) ← exec g (ρ.enter n (state z #[c, c])) s x[5]!
      let us ← (r.extract skip r.size).mapM fun r => match r.word with
        | some w => pure w
        | none => throwError "a part of a state"
      return (← mkLambdaFVars #[i, z] (tupleE us), ← mkLambdaFVars #[i, z] p)
    let L := mkApp4 (mkConst ``MathCore.loop) σ f (natE steps) s₀
    let v := state L #[wordE 32 steps, wordE 32 steps]
    let i := mkAppN (mkConst (if lane then ``lane_loop else ``count_loop))
      #[go, step, σ, W, f, natE steps, yes, hgo, hstep, s₀]
    let (r, p) ← exec g (ρ.set n v) k x[6]!
    return (r, mkAppN (mkConst ``run_loop) (base ++ #[x[0]!, x[1]!, x[2]!, x[3]!, x[4]!, x[5]!, x[6]!,
      listV y, listV v, result r, refl optV (result y), yes, i, yes, p]))
where
  results (e : Expr) (u : Array Ty) : M (Array Raw) := do
    let mut e := e
    let mut r := #[]
    for t in u do
      let (``List.cons, #[_, x, l]) := e.getAppFnArgs | throwError "a list of results: {e}"
      r := r.push (Raw.of t x.appArg!)
      e := l
    return r
  /-- The second part of the state counts, too. -/
  counts (n : Nat) (s : Block) : Bool := Id.run do
    let one : Ref → Bool
      | .val n k => match (ρ.vals.getD n #[])[k]? with
        | some (.w z) => constOf z == some 1
        | _ => false
      | _ => false
    let mut b := s
    let mut ones : List Ref := []
    let mut nexts : List Ref := []
    repeat
      match b with
      | .op m (.const .w 1) k => ones := .val m 0 :: ones; b := k
      | .op m (.bin .add .w (.st n' 1) y) k =>
        if n' = n && (ones.contains y || one y) then nexts := .val m 0 :: nexts
        b := k
      | .op _ _ k | .call _ _ _ _ _ _ k | .loop _ _ _ _ _ _ k => b := k
      | .ret l _ => return l.length > 1 && nexts.contains l[1]!
    return false

/-! ## Definitions and theorems -/

def addDef (n : Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl <| .defnDecl { name := n, levelParams := [], type, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }

def addThm (n : Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl <| .thmDecl { name := n, levelParams := [], type, value }

/-- The tables of a block. -/
partial def tablesOf : Block → List (List Nat)
  | .ret .. => []
  | .op _ (.table _ _ l) k => l :: tablesOf k
  | .op _ _ k | .call _ _ _ _ _ _ k => tablesOf k
  | .loop _ _ _ _ c s k => tablesOf c ++ tablesOf s ++ tablesOf k

partial def calleesOf : Block → List Nat
  | .ret .. => []
  | .op _ _ k => calleesOf k
  | .call _ _ g _ _ _ k => g :: calleesOf k
  | .loop _ _ _ _ c s k => calleesOf c ++ calleesOf s ++ calleesOf k

/-- The letters of a word that is written as a number. -/
partial def letters (n : Nat) (s : String := "") : String :=
  if n = 0 then s else letters (n / 256) (String.singleton (Char.ofNat (n % 256)) ++ s)

/-- A text as numbers of 64 bytes, the first byte lowest. -/
def chunks (s : String) : List Nat :=
  let b := s.toUTF8
  (List.range ((b.size + 63) / 64)).map fun i =>
    (b.extract (64*i) (64*i + 64)).toList.foldr (fun x r => x.toNat + 256*r) 0

/-- The definition `n` of a text. -/
def addText (n : Name) (s : String) : MetaM Unit :=
  addDef n (mkApp (.const ``List [.zero]) natT) (toExpr (chunks s))

/-- The names of the functions of the text by their numbers. -/
def known (space : Name) (n : Nat) : Name := space ++ Name.mkSimple ((letters n).drop 1).toString

/-- The tables of a function and the names `t0`, `t1`, ... for them. -/
def tableNames (me : Name) (c : Func) : Array (List Nat × Name) :=
  let l := (tablesOf c.body).eraseDups.toArray
  l.zip ((Array.range l.size).map fun i => me ++ Name.mkSimple s!"t{i}")

/-- `code` and `read` -/
def readText (space f : Name) (s : String) : MetaM Func := do
  let me := space ++ f
  addText (me ++ `text) s
  let some c := function (chunks s) | throwError "the text of {f} is not in the subset"
  unless letters c.name == "@" ++ f.toString (escape := false) do throwError "the name of {f}"
  let mut e := toExpr c
  for (l, n) in tableNames me c do
    let L := toExpr l
    addDef n (mkApp (.const ``List [.zero]) natT) L
    e := e.replace fun x => if x == L then some (mkConst n) else none
  addDef (me ++ `code) (mkConst ``Func) e
  let T := mkApp (.const ``Option [.zero]) (mkConst ``Func)
  addThm (me ++ `read) (mkApp3 (.const ``Eq [one]) T (mkApp (mkConst ``function) (mkConst (me ++ `text)))
    (someE (mkConst ``Func) (mkConst (me ++ `code)))) (refl T (someE (mkConst ``Func) (mkConst (me ++ `code))))
  return c

def forArgs (l : List Ty) (k : Array Expr → MetaM α) : MetaM α :=
  let rec go (i : Nat) (l : List Ty) (r : Array Expr) : MetaM α := match l with
    | [] => k r
    | t :: l => withLocalDeclD (Name.mkSimple s!"a{i}") (typeOf (tyWidth t)) fun x => go (i+1) l (r.push x)
  go 0 l #[]

/-- `o0`, `o1`, ..., `outs`, `Spec` and `run` -/
def runText (space f : Name) (c : Func) (lanes : Bool) : MetaM Unit := do
  let me := space ++ f
  let callT := mkConst ``Calls
  let names := (calleesOf c.body).eraseDups
  let code := mkConst (me ++ `code)
  let body := ((← getEnv).find? (me ++ `code)).get!.value!.getAppArgs[3]!
  forArgs c.args fun a => do
    let args := c.args.toArray.zip a |>.map fun (t, x) => Raw.of t x
    -- the results
    let run (E I : Expr) (specs : Array Expr) : MetaM (Array Expr × Array Raw × Expr) := do
      let table := (names.toArray.zip specs).foldl (init := ({} : Std.HashMap Nat (Name × Expr)))
        fun m (n, h) => m.insert n (known space n, h)
      let nil := mkApp (.const ``List.nil [.zero]) entryT
      let act : M (Array Expr × Array Raw × Expr) := do
        a.forM fun x => do let _ ← reify x
        let (r, p) ← exec ⟨E, I, args, table, lanes⟩ ⟨nil, nil, {}, {}⟩ c.body body
        let mut l := listE valT #[]
        let mut q : Option Expr := none
        let mut last := l
        let mut outs := #[]
        for v in r.reverse do
          let some (_, x) := v.word | throwError "a result"
          let s ← eval x
          let w := s.v.expr
          if (w.find? (· == E)).isSome then throwError "a result that is left open: {w}"
          outs := outs.push w
          let cons := mkApp (.const ``List.cons [.zero]) valT
          let g := v.expr.appFn!
          let pw ← congrs g #[x] #[s]
          let y := mkApp g w
          let rest := q
          -- cons (g x) l = cons (g w) last
          q := match pw, rest with
            | none, none => none
            | pw, rest => some <| mkAppN (.const ``congr [one, one]) #[resT, resT, mkApp cons v.expr, mkApp cons y, l, last,
                mkAppN (.const ``congrArg [one, one]) #[valT, .forallE `x resT resT .default, v.expr, y, cons,
                  pw.getD (refl valT y)], rest.getD (refl resT last)]
          l := mkApp2 cons v.expr l
          last := mkApp2 cons y last
        let O := mkApp (.const ``Option [.zero]) resT
        let whole := q.map fun q => mkAppN (.const ``congrArg [one, one]) #[resT, O, l, last,
          mkApp (.const ``Option.some [.zero]) resT, q]
        let lhs := mkApp4 (mkConst ``Block.run) E I body (mkApp3 (mkConst ``Env.mk) (listV args) nil nil)
        let p := (trans O lhs (someE resT l) (someE resT last) (some p) whole).get!
        return (outs.reverse, r, p)
      (act { space, tables := tableNames me c }).run' {}
    let specT (n : Nat) (I : Expr) : Expr := mkApp (mkConst (known space n ++ `Spec)) I
    withLocalDeclD `E (mkConst ``Free) fun E => withLocalDeclD `I callT fun I => do
      let rec with' (l : List Nat) (hs : Array Expr) (k : Array Expr → MetaM Unit) : MetaM Unit := match l with
        | [] => k hs
        | n :: l => withLocalDeclD (Name.mkSimple s!"h{hs.size}") (specT n I) fun h => with' l (hs.push h) k
      with' names #[] fun hs => do
        let (outs, raws, p) ← run E I hs
        let mut us : Array Raw := #[]
        for w in outs, r in raws, i in [0:outs.size] do
          let some (t, _) := r.word | throwError "a result"
          let tag := r.expr.appFn!
          let u ← if (constOf w).isSome || (flagOf w).isSome then pure w else do
            let n := me ++ Name.mkSimple s!"o{i}"
            addDef n (← mkForallFVars a t) (← mkLambdaFVars a w)
            pure (mkAppN (mkConst n) a)
          us := us.push (match tag.constName! with
            | ``Val.b => .b u | ``Val.w => .w u | ``Val.d => .d u | ``Val.s => .s u | _ => .l u)
        let outsE := listV us
        addDef (me ++ `outs) (← mkForallFVars a resT) (← mkLambdaFVars a outsE)
        let O := mkApp (.const ``Option [.zero]) resT
        let eqn (l r : Expr) : Expr := mkApp3 (.const ``Eq [one]) O l r
        let value := someE resT outsE
        addDef (me ++ `Spec) (← mkForallFVars #[I] (mkSort .zero))
          (← mkLambdaFVars #[I] (← mkForallFVars a (eqn (mkApp2 I (natE c.name) (listV args)) value)))
        let yes := refl boolT (boolE true)
        let q := mkAppN (mkConst ``func_run) #[E, I, listV args, code, outsE, yes, p, yes]
        addThm (me ++ `run) (← mkForallFVars (#[E, I] ++ hs ++ a)
          (eqn (mkApp4 (mkConst ``Func.run) E I code (listV args)) value)) (← mkLambdaFVars (#[E, I] ++ hs ++ a) q)

/-- The first terms in which two terms differ. -/
partial def differ (a b : Expr) : MetaM MessageData := do
  if a == b then return m!"nothing"
  match a, b with
  | .app .., .app .. =>
    if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
      for x in a.getAppArgs, y in b.getAppArgs do
        if x != y then return ← differ x y
  | .lam n t x _, .lam _ _ y _ =>
    return ← withLocalDeclD n t fun z => differ (x.instantiate1 z) (y.instantiate1 z)
  | .proj _ i x, .proj _ j y => if i = j then return ← differ x y
  | _, _ => pure ()
  return m!"text:{indentExpr a}\nLean:{indentExpr b}"

/-- The Lean definition that the function `f` of the text has the name of, and the arguments that are
part of the name. -/
def definition (spaces : List Name) (f : String) : MetaM (Name × List String) := do
  for s in spaces do
    if (← getEnv).contains (s ++ Name.mkSimple f) then return (s ++ Name.mkSimple f, [])
  let l := f.splitOn "_"
  for i in [1:l.length] do
    let k := l.length - i
    let n := Name.mkSimple ("_".intercalate (l.take k))
    for s in spaces do
      if (← getEnv).contains (s ++ n) then return (s ++ n, l.drop k)
  throwError "no definition for {f}"

/-- The names of tables at the front of a list of words between underscores, and the rest. -/
partial def tablesIn (spaces : List Name) (l : List String) : MetaM (List Name × List String) := do
  for i in [0:l.length] do
    let k := l.length - i
    for s in spaces do
      let n := s ++ Name.mkSimple ("_".intercalate (l.take k))
      if (← getEnv).contains n then
        let (r, rest) ← tablesIn spaces (l.drop k)
        return (n :: r, rest)
  return ([], l)

/-- An argument of the type `t` whose words are taken from a list. An argument that is a list has the
length `len`. -/
partial def shape (t : Expr) (l : Array Expr) (len : Nat) : MetaM (Expr × Array Expr) := do
  let t ← whnfR t
  if t.isAppOf ``List then
    let mut l := l
    let mut r := #[]
    for _ in [0:len] do
      let (x, rest) ← shape t.appArg! l len
      r := r.push x
      l := rest
    return (listE t.appArg! r, l)
  let some x := l[0]? | throwError "more words than the text has"
  if t.isAppOfArity ``BitVec 1 then
    if natOf (← whnfR t.appArg!) == some 128 then
      let some y := l[1]? | throwError "more words than the text has"
      return (pairE x y, l.extract 2 l.size)
    return (x, l.extract 1 l.size)
  if t.isConstOf ``Bool then return (x, l.extract 1 l.size)
  let .const n _ := t.getAppFn | throwError "an argument of the type {t}"
  let some (.inductInfo i) := (← getEnv).find? n | throwError "an argument of the type {t}"
  unless isStructure (← getEnv) n do throwError "an argument of the type {t}"
  let c := i.ctors[0]!
  let mut e := mkAppN (.const c t.getAppFn.constLevels!) t.getAppArgs
  let mut u ← inferType e
  let mut l := l
  repeat
    let .forallE _ d b _ ← whnfR u | break
    let (x, rest) ← shape d l len
    e := mkApp e x
    l := rest
    u := b
  return (e, l)

/-- Lengths for `k` lists with `n` words together, the equal ones first. -/
def lengths : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [[]] else []
  | k+1, n =>
    let m := n / (k+1)
    let all := (List.range (n+1)).mergeSort fun a b => (max a m - min a m) ≤ (max b m - min b m)
    all.flatMap fun a => (lengths k (n - a)).map (a :: ·)

/-- `eq`, for lists of the given lengths. -/
def sameWith (space f : Name) (spaces : List Name) (c : Func) (th : Option Name)
    (lens : List Nat) : MetaM Unit := do
  let me := space ++ f
  let (d, extra) ← definition spaces (f.toString (escape := false))
  let some i := (← getEnv).find? d | throwError "no definition {d}"
  let (tables, extra) ← tablesIn spaces extra
  forArgs c.args fun a => do
    let mut t := i.type
    let mut l := a
    let mut args := #[]
    let mut extra := extra
    let mut names := tables
    let mut lens := lens
    repeat
      let .forallE _ u b _ ← whnfR t | break
      let u' ← whnfR u
      if u'.isConstOf ``Nat then
        let k :: r := extra | throwError "a number in the name {f}"
        args := args.push (natE k.toNat!)
        extra := r
      else if let (true, n :: r) := (u'.isAppOf ``List, names) then
        args := args.push (mkConst n)
        names := r
      else if let (false, true, k :: r) := (tables.isEmpty, u'.isAppOf ``BitVec, extra) then
        args := args.push (wordE (natOf u'.appArg!).get! k.toNat!)
        extra := r
      else
        let n := if u'.isAppOf ``List then lens.headD 0 else 0
        if u'.isAppOf ``List then lens := lens.drop 1
        let (x, r) ← shape u l n
        args := args.push x
        l := r
      t := b.instantiate1 args.back!
    unless l.isEmpty && extra.isEmpty do throwError "the arguments of {d}"
    let lhs := mkAppN (mkConst d) args
    let some o := (← getEnv).find? (me ++ `outs) | throwError "no results of {f}"
    let mut outs := #[]
    let mut e := o.value!.beta a
    repeat
      let (``List.cons, #[_, x, r]) := e.getAppFnArgs | break
      outs := outs.push x.appArg!
      e := r
    let unfold (x : Expr) : MetaM Expr := do
      if (constOf x).isSome || (flagOf x).isSome then return x
      let some i := (← getEnv).find? x.getAppFn.constName! | throwError "no result {x}"
      return i.value!.beta x.getAppArgs
    let act : M (V × Option Expr) := do
      a.forM fun x => do let _ ← reify x
      let some th := th | do
        let r ← eval (i.value!.beta args)
        return (r.v, r.pf)
      let q := mkAppN (mkConst th) args
      let some (T, a, b) := (← inferType q).eq? | throwError "{th}"
      let some b' ← delta? b | throwError "{th}"
      let r ← eval b'.headBeta
      return (r.v, trans T a b r.v.expr (some q) r.pf)
    let (v, p) ← (act { space, tables := tableNames me c }).run' {}
    let ws ← ofExcept v.leaves
    unless ws.size = outs.size do throwError "{d} has {ws.size} words and the text has {outs.size}"
    for (_, x) in ws, o in outs do
      let y ← unfold o
      unless x == y do throwError "{f} is not {d}.\n{← differ y x}"
    let rhs := (v.fill outs).expr
    let T ← inferType lhs
    addThm (me ++ `eq) (← mkForallFVars a (mkApp3 (.const ``Eq [one]) T lhs rhs))
      (← mkLambdaFVars a (p.getD (refl T rhs)))

/-- `eq`. The lengths of lists are those that fit. -/
def sameAs (space f : Name) (spaces : List Name) (c : Func) (th : Option Name) : MetaM Unit := do
  let (d, extra) ← definition spaces (f.toString (escape := false))
  let some i := (← getEnv).find? d | throwError "no definition {d}"
  unless (← tablesIn spaces extra).1.isEmpty do return ← sameWith space f spaces c th []
  let (lists, words) ← forallTelescopeReducing i.type fun xs _ => do
    let mut lists := 0
    let mut words := 0
    for x in xs do
      let t ← whnfR (← inferType x)
      if t.isAppOf ``List then lists := lists + 1
      else if !t.isConstOf ``Nat then words := words + (← count t)
    return (lists, words)
  if lists = 0 then return ← sameWith space f spaces c th []
  let mut first : Option Exception := none
  let k := (extra.filterMap String.toNat?).headD 0
  let usual (l : List Nat) : Bool := l.all (fun n => n = k || n = 2*k) ||
    (l.take 1).all (fun n => n = k || n = 2*k) && l.tail.all (some · == l.tail.head?)
  let (usual, others) := (lengths lists (c.args.length - words)).partition usual
  for lens in (usual ++ others).take 60 do
    let s ← saveState
    try
      sameWith space f spaces c th lens
      return
    catch x =>
      s.restore
      if first.isNone then first := some x
  if let some x := first then throw x
where
  count (t : Expr) : MetaM Nat := do
    for n in [1:200] do
      try
        let (_, l) ← shape t (Array.replicate n (mkConst ``Bool.true)) 0
        if l.isEmpty then return n
      catch _ => continue
    return 1

/-- The functions of the text for 128-bit words, and what is known about them. -/
def prelude : List (String × List (Name × Name)) := [
  ("u128_add", [(`op, ``add_words)]), ("u128_sub", [(`op, ``sub_words)]),
  ("u128_lt", [(`op, ``lt_words)]), ("u128_mul", [(`op, ``mul_words)]),
  ("u64_mul_wide", [(`op, ``mul_wide)]), ("u128_shl", [(`op, ``shl_words)]),
  ("u128_shr", [(`op, ``shr_words)]), ("u128_divide", [])]

/-- `op`: the operation of Lean that the function `f` stands for. -/
def operation (space f : Name) (c : Func) : MetaM Unit := do
  let me := space ++ f
  let name := f.toString (escape := false)
  let some o := (← getEnv).find? (me ++ `outs) | throwError "no results of {f}"
  let equation (n : Name) (th : Name) (sym : Bool) (then' : Option Name) : MetaM Unit := forArgs c.args fun a => do
    let some i := (← getEnv).find? th | throwError "no theorem {th}"
    let some (t, l, r) := (← instantiateForall i.type a).eq? | throwError "no equation: {th}"
    let p := mkAppN (mkConst th) a
    let (l, r, p) := if sym then (r, l, mkAppN (.const ``Eq.symm [one]) #[t, l, r, p]) else (l, r, p)
    let some (r, p) ← (match then' with
      | some th' => do
        let some i := (← getEnv).find? th' | throwError "no theorem {th'}"
        let some (_, _, r') := (← instantiateForall i.type a).eq? | throwError "no equation: {th'}"
        return some (r', mkAppN (.const ``Eq.trans [one]) #[t, l, r, r', p, mkAppN (mkConst th') a])
      | none => do
        let mut outs := #[]
        let mut e := o.value!.beta a
        repeat
          let (``List.cons, #[_, x, rest]) := e.getAppFnArgs | break
          outs := outs.push x.appArg!
          e := rest
        let shape : V := if outs.size = 2 then .wide default default else .flag default
        return some ((shape.fill outs).expr, p)) | throwError "no equation"
    addThm (me ++ n) (← mkForallFVars a (mkApp3 (.const ``Eq [one]) t l r)) (← mkLambdaFVars a p)
  if let some l := prelude.lookup name then
    for (n, th) in l do equation n th false none
    let sh := if name == "u128_shl" then some ``shl_words32 else if name == "u128_shr" then some ``shr_words32 else none
    if let some th := sh then
      withLocalDeclD `h (bits 64) fun h => withLocalDeclD `l (bits 64) fun l => withLocalDeclD `s (bits 32) fun s => do
        let p ← mkEqTrans (mkAppN (mkConst th) #[h, l, s])
          (mkAppN (mkConst (me ++ `op)) #[h, l, mkApp3 (mkConst ``BitVec.setWidth) (natE 32) (natE 64) s])
        addThm (me ++ `op32) (← mkForallFVars #[h, l, s] (← inferType p)) (← mkLambdaFVars #[h, l, s] p)
  if name == "u128_divide" then forArgs c.args fun a => do
    let both := mkAppN (mkConst ``divide_words) a
    let some (l, r) := (← inferType both).and? | throwError "divide_words"
    let o (i : Nat) : Expr := mkAppN (mkConst (me ++ Name.mkSimple s!"o{i}")) a
    let put (n : Name) (e p : Expr) (f : Expr → Expr) : MetaM Unit := do
      let some (t, x, y) := e.eq? | throwError "divide_words"
      addThm (me ++ n) (← mkForallFVars a (mkApp3 (.const ``Eq [one]) t x (f y))) (← mkLambdaFVars a p)
    put `op_div l (mkApp3 (mkConst ``And.left) l r both) fun _ => pairE (o 0) (o 1)
    put `op_rem r (mkApp3 (mkConst ``And.right) l r both) fun y => pairE y.getAppArgs[0]! (o 2)
  if operations.any (·.2 == name) then
    for space in [`AsIf.Math64, `AsIf.Math64.Soft, `AsIf.Math64.Soft32] do
      let th := space ++ Name.mkSimple (name ++ "_eq")
      if (← getEnv).contains th then equation `op th true (some (me ++ `eq))

/-- `hlo_lift M "func.func private @f ..."`: the theorems of a function with this text. With `only` it
is not compared with a Lean definition, and with `flat` a second counter is a part of the state. After
`using` is a theorem `∀ x y, f x y = g x y`, and `g` is compared with the text. Without one a
definition in `Steps` comes before the one in `Source`. -/
syntax (name := hloLift) "hlo_lift " ident ppSpace str (&" only")? (&" flat")? (&" using " ident)? : command

elab_rules : command
  | `(hlo_lift $m $t $[only%$o]? $[flat%$g]? $[using $th]?) => liftTermElabM do
    let space := (← getCurrNamespace) ++ m.getId
    let s := t.getString
    let name := ((((s.splitOn "@").getD 1 "").splitOn "(").getD 0 "")
    let f := Name.mkSimple name
    let c ← readText space f s
    runText space f c g.isNone
    if o.isSome then return
    let th ← th.mapM fun t => realizeGlobalConstNoOverload t
    let spaces := [`AsIf.Math64, `AsIf.MathCore]
    unless (prelude.lookup name).isSome do
      sameAs space f (if th.isSome then spaces else `AsIf.TPU.HLO.Steps :: spaces) c th
    operation space f c

/-- `lib` and `spec` of the function `f`, which follows the functions `before`, the last one first. -/
def libraryStep (space f : Name) (before : List Name) : MetaM Unit := do
  let me := space ++ f
  let F := mkConst ``Func
  let code (n : Name) : Expr := mkConst (space ++ n ++ `code)
  let some i := (← getEnv).find? (me ++ `code) | throwError "no code of {f}"
  let c := i.value!.getAppArgs
  let libOf : List Name → Expr
    | [] => mkApp (.const ``List.nil [.zero]) F
    | n :: _ => mkConst (space ++ n ++ `lib)
  addDef (me ++ `lib) (mkApp (.const ``List [.zero]) F) (consE F (code f) (libOf before))
  let some r := (← getEnv).find? (me ++ `run) | throwError "no theorem about {f}"
  withLocalDeclD `E (mkConst ``Free) fun E => do
    let I := mkApp2 (mkConst ``meaning) E (libOf before)
    let mut p := mkApp2 (mkConst (me ++ `run)) E I
    let mut t ← instantiateForall r.type #[E, I]
    let yes := refl boolT (boolE true)
    let some name := natOf c[0]! | throwError "the name of {f}"
    -- the functions that it calls
    repeat
      let .forallE _ d b _ := t | break
      let .const (.str g "Spec") _ := d.getAppFn | break
      let g' := g.replacePrefix space .anonymous
      let some j := before.idxOf? g' | throwError "{f} calls {g'}, which does not come before it"
      let some s := (← getEnv).find? (g ++ `Spec) | throwError "no `Spec` of {g}"
      let h ← forallTelescope (s.value!.beta #[I]) fun xs e => do
        let some (_, l, r) := e.eq? | throwError "`Spec` of {g}"
        let #[n, a] := l.getAppArgs.extract (l.getAppNumArgs - 2) l.getAppNumArgs | throwError "`Spec` of {g}"
        mkLambdaFVars xs (mkAppN (mkConst ``meaning_later)
          #[E, n, a, r, natE j, libOf before, yes, mkAppN (mkConst (g ++ `spec)) (#[E] ++ xs)])
      p := mkApp p h
      t := b.instantiate1 h
    let q ← forallTelescope t fun xs e => do
      let some (_, l, r) := e.eq? | throwError "the theorem about {f}"
      let a := l.appArg!
      mkLambdaFVars xs (mkAppN (mkConst ``meaning_first)
        #[E, code f, libOf before, natE name, a, r, yes, mkAppN p xs])
    addThm (me ++ `spec) (← mkForallFVars #[E] (mkApp (mkConst (me ++ `Spec))
      (mkApp2 (mkConst ``meaning) E (mkConst (me ++ `lib))))) (← mkLambdaFVars #[E] q)

/-- `hlo_library M "..." [f, g, ...]`: the module `M.module` with this head and these functions, in this
order. `M.known` says what is read from it, and `M.f.computes` what each function computes. -/
syntax (name := hloLibrary) "hlo_library " ident ppSpace str " [" ident,* "]" : command

elab_rules : command
  | `(hlo_library $m $h [$fs,*]) => liftTermElabM do
    let space := (← getCurrNamespace) ++ m.getId
    let head := space ++ `head
    addText head h.getString
    let l := fs.getElems.toList.map (·.getId)
    let mut before : List Name := []
    for f in l do
      libraryStep space f before
      before := f :: before
    let texts := listE (mkApp (.const ``List [.zero]) natT) (l.toArray.map fun f => mkConst (space ++ f ++ `text))
    addDef (space ++ `module) (mkConst ``Module) (mkApp2 (mkConst ``Module.mk) (mkConst head) texts)
    -- what is read
    let F := mkConst ``Func
    let L := mkApp (.const ``List [.zero]) F
    let T := mkApp (.const ``Option [.zero]) L
    let nil := mkApp (.const ``List.nil [.zero]) F
    let lib (n : Name) : Expr := mkConst (space ++ n ++ `lib)
    let some last := before.head? | throwError "no functions"
    let r := someE L (lib last)
    let mut p := refl T r
    let mut ts := mkApp (.const ``List.nil [.zero]) (mkApp (.const ``List [.zero]) natT)
    let mut rest := before
    repeat
      let f :: more := rest | break
      let l := match more with | [] => nil | g :: _ => lib g
      p := mkAppN (mkConst ``read_first) #[mkConst (space ++ f ++ `text), mkConst (space ++ f ++ `code), ts, l, r,
        mkConst (space ++ f ++ `read), p]
      ts := consE (mkApp (.const ``List [.zero]) natT) (mkConst (space ++ f ++ `text)) ts
      rest := more
    let M := mkConst (space ++ `module)
    addThm (space ++ `known) (mkApp3 (.const ``Eq [one]) T
      (mkApp2 (mkConst ``readAll) (mkApp (mkConst ``Module.functions) M) nil) r) p
    addThm (space ++ `headKnown) (mkApp3 (.const ``Eq [one]) boolT
      (mkApp (mkConst ``AsIf.TPU.HLO.headKnown) (mkConst head)) (boolE true)) (refl boolT (boolE true))
    -- each function in the whole module
    for f in l do
      let some s := (← getEnv).find? (space ++ f ++ `Spec) | throwError "no `Spec` of {f}"
      let some j := before.idxOf? f | throwError "{f}"
      withLocalDeclD `E (mkConst ``Free) fun E => do
        let R := mkApp2 (mkConst ``run) E M
        let t := s.value!.beta #[R]
        let q ← forallTelescope t fun xs e => do
          let some (_, l, r) := e.eq? | throwError "`Spec` of {f}"
          let #[n, a] := l.getAppArgs.extract (l.getAppNumArgs - 2) l.getAppNumArgs | throwError "`Spec` of {f}"
          mkLambdaFVars xs (mkAppN (mkConst ``run_module) #[E, M, lib last, n, a, r, mkConst (space ++ `headKnown),
            mkConst (space ++ `known), mkAppN (mkConst ``meaning_later) #[E, n, a, r, natE j, lib last,
              refl boolT (boolE true), mkAppN (mkConst (space ++ f ++ `spec)) (#[E] ++ xs)]])
        addThm (space ++ f ++ `computes) (← mkForallFVars #[E] t) (← mkLambdaFVars #[E] q)

end AsIf.TPU.HLO.Lift
