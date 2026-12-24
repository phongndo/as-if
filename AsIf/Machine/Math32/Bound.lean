import AsIf.Machine.Math32.Word
import AsIf.Machine.Math32.Errors
import AsIf.Machine.Math32.Entries
import AsIf.Machine.Goal

/-!
Bounds of the words and floats that a program computes, found from the hypotheses `Span.Is x S`
about its inputs. `bound` gives an interval of a float (`Range32.Abs.Has`), `within` one of a word
(`Word32.Within`), and `known` a set. The simprocs that need them are here too: a conversion to an
integer that fits, the index of a table, masks that change nothing, and amounts of shifts.
-/

namespace AsIf.Machine

open AsIf.MathCore Sym

namespace Cases
open Lean Meta Simproc

/-- The set of an `Is x S`. -/
partial def setOf (e : Expr) : MetaM Span := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, p, l]) =>
    let (``Prod.mk, #[_, _, a, b]) := p.getAppFnArgs | throwError "no interval{indentExpr p}"
    let some a := a.nat? | throwError "no number{indentExpr a}"
    let some b := b.nat? | throwError "no number{indentExpr b}"
    return (a, b) :: (← setOf l)
  | (``Span.full, _) => return Span.full
  | (``Span.nans, _) => return Span.nans
  | _ =>
    let some e' ← withDefault (unfoldDefinition? e) | throwError "no set{indentExpr e}"
    setOf e'

def isOf (x : Expr) (S : Span) : Expr := mkApp2 (mkConst ``Span.Is) x (toExpr S)

def constant (x : Expr) (k : Nat) : MetaM Expr := do
  let h ← mkAppM ``Span.Is.const #[← mkDecideProof
    (← mkAppM ``LT.lt #[mkNatLit k, mkNatLit (2^32)])]
  mkExpectedTypeHint h (isOf x [(k, k)])

/-- The hypothesis `Is x S`, or what several of them say together. -/
def assumed? (x : Expr) : MetaM (Option (Expr × Expr × Span)) := do
  let x ← plain x
  let mut r := none
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let (``Span.Is, #[y, S]) := (← instantiateMVars d.type).getAppFnArgs | continue
    unless x == (← plain y) do continue
    let s ← setOf S
    let some (h, T, t) := r | r := some (d.toExpr, S, s); continue
    if (Span.minus t s).isEmpty then continue
    if (Span.minus s t).isEmpty then r := some (d.toExpr, S, s); continue
    let u := Span.inter t s
    let e ← mkExpectedTypeHint (← mkEqRefl (toExpr u))
      (← mkEq (mkApp2 (mkConst ``Span.inter) T S) (toExpr u))
    r := some (← mkAppM ``Span.Is.meet #[h, d.toExpr, e], toExpr u, u)
  return r

/-- The set of `a + c` for a constant `c`, from the set of `a`. -/
partial def sumSet? (e : Expr) : MetaM (Option (Expr × Expr × Span)) := do
  if let (``HSub.hSub, #[_, _, _, _, a, c]) := e.getAppFnArgs then
    let some n := lit? c | return none
    if n = 0 then return none
    let d := 2^32 - n
    let some (h, S, s) ← sumSet? (← mkAppM ``HAdd.hAdd #[a, toExpr (BitVec.ofNat 32 d)])
      | return none
    let eq ← mkDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit n, mkNatLit d])
      (toExpr (2^32 : Nat)))
    let h ← mkAppOptM ``Word32.sub_is #[some a, some (mkNatLit n), some (mkNatLit d), some S,
      some eq, some h]
    return some (← mkExpectedTypeHint h (isOf e s), S, s)
  let (``HAdd.hAdd, #[_, _, _, _, a, c]) := e.getAppFnArgs | return none
  let some c := lit? c | return none
  let some (h, _, S) ← assumed? a | return none
  let all (p : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) p
  let give (thm : Name) (args : Array (Option Expr)) (T : Span) : MetaM
    (Option (Expr × Expr × Span)) := do
    let h ← mkAppOptM thm args
    let .forallE _ p _ _ ← inferType h | return none
    return some (← mkExpectedTypeHint (mkApp h (← all p)) (isOf e T), toExpr T, T)
  if S.all fun p => p.2 + c < 2^32 then
    return ← give ``Word32.up_is #[none, some (mkNatLit c), none, some h] (Word32.up' c S)
  let d := 2^32 - c
  unless c ≠ 0 && S.all fun p => d ≤ p.1 do return none
  let s ← mkDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit c, mkNatLit d])
    (toExpr (2^32 : Nat)))
  let z ← mkDecideProof (← mkAppM ``Ne #[mkNatLit d, mkNatLit 0])
  give ``Word32.down_is #[none, some (mkNatLit c), some (mkNatLit d), some s, some z, none, some h]
    (Word32.down d S)

/-! ### The range of a computed number -/

deriving instance Lean.ToExpr for Range32.Abs

/-- A proof of `A.Has e`. -/
abbrev Found := Expr × Range32.Abs
/-- A proof of `Within l h e`. -/
abbrev Bounds := Expr × Nat × Nat

structure Memo where
  floats : Std.HashMap Expr (Option Found) := {}
  words : Std.HashMap Expr (Option Bounds) := {}
  fuel : Nat := 3000
  deriving Inhabited

abbrev BoundM := StateT Memo MetaM

def has (A : Range32.Abs) (e : Expr) : Expr := mkApp2 (mkConst ``Range32.Abs.Has) (toExpr A) e
def isWithin (l h : Nat) (e : Expr) : Expr :=
  mkApp3 (mkConst ``Word32.Within) (mkNatLit l) (mkNatLit h) e
def isSigned (l h : Int) (e : Expr) : Expr :=
  mkApp3 (mkConst ``Word32.Signed) (toExpr l) (toExpr h) e

/-- A proof of a comparison of numbers. -/
def compare (rel : Name) (a b : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM rel #[mkNatLit a, mkNatLit b])
/-- `thm` with values for some of its implicit variables, which unification may not find. -/
def withAll (thm : Name) (vals : List (Name × Nat)) (args : Array Expr) : MetaM Expr := do
  let ty := (← getConstInfo thm).type
  let mut names := #[]
  let mut t := ty
  while t.isForall do
    names := names.push (t.bindingName!, t.bindingInfo!)
    t := t.bindingBody!
  let mut out := #[]
  let mut rest := args.toList
  for (n, i) in names do
    if i.isExplicit then
      let a::l := rest | break
      out := out.push (some a)
      rest := l
    else out := out.push ((vals.lookup n).map mkNatLit)
  mkAppOptM thm out

def withM (thm : Name) (m : Nat) := withAll thm [(`m, m)]

def sameNat (a b : Expr) : MetaM Expr := do mkDecideProof (← mkEq a b)
def twoTo (k : Nat) : Expr := mkApp6 (mkConst ``HPow.hPow [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  (mkConst ``Nat) (mkApp3 (mkConst ``instHPow [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    (mkApp2 (mkConst ``instPowNat [0]) (mkConst ``Nat) (mkConst ``instNatPowNat))) (mkNatLit 2)
      (mkNatLit k)

/-- The rows `a` to `b` of a table are in `S`. -/
def rowsIn (t : List MathCore.W) (a b : Nat) (S : Span) : Bool :=
  (List.range (b + 1 - a)).all fun j => Span.mem (t.getD (a + j) 0#32).toNat S

theorem at1_is {t : List MathCore.W} {a b : Nat} {S : Span} {i : MathCore.W}
    (h : Word32.Within a b i)
    (e : rowsIn t a b S = true) : Span.Is (MathCore.at1 t i) S := by
  have h := Word32.within_iff.mp h
  have := List.all_eq_true.mp e (i.toNat - a) (List.mem_range.mpr (by omega))
  rwa [show a + (i.toNat - a) = i.toNat by omega] at this

/-- The least and the greatest of the rows `a` to `b`, for each sign. -/
def rowSpan (t : Expr) (a b : Nat) : MetaM (Option Span) := do
  unless t.isConst && b < a + 256 do return none
  let mut rows := []
  for k in [a : b+1] do
    let e ← mkAppM ``BitVec.toNat #[mkApp2 (mkConst ``MathCore.at1) t (toExpr (BitVec.ofNat 32 k))]
    let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
    let some v := v.rawNatLit? | return none
    rows := v :: rows
  let side (l : List Nat) : Span := match l with
    | [] => []
    | x::l => [(l.foldl min x, l.foldl max x)]
  return some (side (rows.filter (· < 2^31)) ++ side (rows.filter (2^31 ≤ ·)))

/-- `k` for `2^k`. -/
def log? (n : Nat) : Option Nat := if 2^n.log2 == n then some n.log2 else none

/-- `e` with `{ hi := a, lo := b }.hi` as `a`. -/
def flat (e : Expr) : MetaM Expr := do
  Core.transform (← instantiateMVars e) (post := fun e => do
    let e := e.consumeMData
    match e.getAppFnArgs with
    | (``MathCore.DF.hi, #[p]) =>
      if p.isAppOfArity ``MathCore.DF.mk 2 then return .done (p.getArg! 0)
    | (``MathCore.DF.lo, #[p]) =>
      if p.isAppOfArity ``MathCore.DF.mk 2 then return .done (p.getArg! 1)
    | _ => pure ()
    return .done e)

/-- For `t = f a b` or `t = f b a`: a proof of `f a b = t`. -/
def flipped? (f comm : Name) (a b t : Expr) : MetaM (Option Expr) := do
  let (g, #[x, y]) := t.getAppFnArgs | return none
  unless g == f do return none
  if x == a && y == b then return some (← mkEqRefl t)
  if x == b && y == a then return some (← mkAppM comm #[a, b])
  return none

/-- An operation whose result is a float. -/
def isFloatOp (e : Expr) : Bool := match e.getAppFn.constName? with
  | some f => [``MathCore.fadd, ``MathCore.fsub, ``MathCore.fmul, ``MathCore.fdiv, ``MathCore.fmaf,
      ``fnmul, ``fnmaf, ``MathCore.sqrtf].contains f
  | none => false

/-- Two intervals of one word. -/
theorem meet_has {w : W} {a b c d : Int} (x : (Range32.Abs.num a b).Has w)
    (y : (Range32.Abs.num c d).Has w) : (Range32.Abs.num (max a c) (min b d)).Has w :=
  ⟨x.1, Int.max_le.mpr ⟨x.2.1, y.2.1⟩, Int.le_min.mpr ⟨x.2.2, y.2.2⟩⟩

/-! ### Facts about the results of functions -/

/-- The names of the projections and signs around a function, and of the function. -/
partial def headOf (e : Expr) : List Name :=
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``MathCore.DF.hi, #[p]) => ``MathCore.DF.hi :: headOf p
  | (``MathCore.DF.lo, #[p]) => ``MathCore.DF.lo :: headOf p
  | (``Prod.fst, #[_, _, p]) => ``Prod.fst :: headOf p
  | (``Prod.snd, #[_, _, p]) => ``Prod.snd :: headOf p
  | (``MathCore.fneg, #[a]) => ``MathCore.fneg :: headOf a
  | (f, _) => [f]

abbrev FactTable := Std.HashMap (List Name) (List Name)
def FactTable.add (m : FactTable) (e : List Name × Name) : FactTable :=
  m.insert e.1 (e.2 :: m.getD e.1 [])

initialize rangeFacts : SimplePersistentEnvExtension (List Name × Name) FactTable ←
  registerSimplePersistentEnvExtension {
    addEntryFn := FactTable.add
    addImportedFn := fun as => as.foldl (fun m a => a.foldl FactTable.add m) {} }

/-- For a theorem `Span.Is e S` about the result `e` of a function, with premises `Span.Is a T`
about its arguments. `bound`, `within` and `known` use it when they can prove the premises. -/
initialize registerBuiltinAttribute {
  name := `machine_range
  descr := "a set with the values of a computed word"
  add := fun decl _ _ => do
    let key ← Meta.MetaM.run' do
      let (_, _, t) ← forallMetaTelescope (← getConstInfo decl).type
      let (``Span.Is, #[e, _]) := t.getAppFnArgs | throwError "not of the form Span.Is e S"
      return headOf e
    modifyEnv (rangeFacts.addEntry · (key, decl)) }

/-- What two sets of one word say together. -/
def meetSpan (e : Expr) (a b : Expr × Span) : MetaM (Expr × Span) := do
  if (Span.minus a.2 b.2).isEmpty then return a
  if (Span.minus b.2 a.2).isEmpty then return b
  let u := Span.inter a.2 b.2
  let q ← mkExpectedTypeHint (← mkEqRefl (toExpr u))
    (← mkEq (mkApp2 (mkConst ``Span.inter) (toExpr a.2) (toExpr b.2)) (toExpr u))
  let x ← mkExpectedTypeHint a.1 (isOf e a.2)
  let y ← mkExpectedTypeHint b.1 (isOf e b.2)
  return (← mkExpectedTypeHint (← mkAppM ``Span.Is.meet #[x, y, q]) (isOf e u), u)

/-- What two intervals of one word say together. -/
def meetFound (a b : Option Found) : MetaM (Option Found) := do
  let some (h, .num a0 a1) := a | return b
  let some (g, .num b0 b1) := b | return a
  if b0 ≤ a0 && a1 ≤ b1 then return a
  if a0 ≤ b0 && b1 ≤ a1 then return b
  let A := Range32.Abs.num (max a0 b0) (min a1 b1)
  let r ← mkAppM ``meet_has #[h, g]
  let e := (← inferType h).appArg!
  return some (← mkExpectedTypeHint r (has A e), A)

theorem at1_at2_is {t : List (List MathCore.W)} {l u a b : Nat} {S : Span} {r i : MathCore.W}
    (g : Word32.Within l u r) (h : Word32.Within a b i)
    (e : ((List.range (u + 1 - l)).all fun j => rowsIn (t.getD (l + j) []) a b S) = true) :
    Span.Is (MathCore.at1 (MathCore.at2 t r) i) S := by
  have g := Word32.within_iff.mp g
  have := List.all_eq_true.mp e (r.toNat - l) (List.mem_range.mpr (by omega))
  rw [show l + (r.toNat - l) = r.toNat by omega] at this
  exact at1_is h this

/-- As `rowSpan`, for the tables `l` to `u` of a table of tables. -/
def rowSpans (t : Expr) (l u a b : Nat) : MetaM (Option Span) := do
  unless t.isConst && (u + 1 - l) * (b + 1 - a) ≤ 256 do return none
  let mut rows := []
  for j in [l : u+1] do
    for k in [a : b+1] do
      let e ← mkAppM ``BitVec.toNat #[mkApp2 (mkConst ``MathCore.at1)
        (mkApp2 (mkConst ``MathCore.at2) t (toExpr (BitVec.ofNat 32 j)))
          (toExpr (BitVec.ofNat 32 k))]
      let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
      let some v := v.rawNatLit? | return none
      rows := v :: rows
  let side (l : List Nat) : Span := match l with
    | [] => []
    | x::l => [(l.foldl min x, l.foldl max x)]
  return some (side (rows.filter (· < 2^31)) ++ side (rows.filter (2^31 ≤ ·)))

mutual
/-- The set of `e`, by the facts about the function that computes it. -/
partial def fact? (e : Expr) : BoundM (Option (Expr × Span)) := do
  let some l := (rangeFacts.getState (← getEnv)).get? (headOf e) | return none
  let mut out := none
  for n in l do
    if let some r ← useFact e n then
      out ← match out with
        | none => pure (some r)
        | some o => some <$> meetSpan e o r
  return out

partial def useFact (e : Expr) (n : Name) : BoundM (Option (Expr × Span)) := do
  let (xs, _, t) ← forallMetaTelescope (← getConstInfo n).type
  let (``Span.Is, #[e', S]) := t.getAppFnArgs | return none
  unless ← withReducible (isDefEq e' e) do return none
  for x in xs do
    if ← x.mvarId!.isAssigned then continue
    let (``Span.Is, #[y, T]) := (← instantiateMVars (← inferType x)).getAppFnArgs | return none
    let some h ← inside? y (← setOf T) | return none
    x.mvarId!.assign h
  let S ← setOf S
  let h ← mkExpectedTypeHint (← instantiateMVars (mkAppN (mkConst n) xs)) (isOf e S)
  return some (h, S)

/-- The set of `e`, by a hypothesis or by facts. -/
partial def given? (e : Expr) : BoundM (Option (Expr × Span)) := do
  if let some (h, _, S) ← assumed? e then return some (h, S)
  if let some r ← spelled? e then return some r
  fact? e

/-- A hypothesis about `fmul x ((k + 127#32) <<< 23)` in one of its other forms. -/
partial def spelled? (e : Expr) : BoundM (Option (Expr × Span)) := do
  let (``MathCore.fmul, #[x, y]) := e.getAppFnArgs | return none
  let (``HShiftLeft.hShiftLeft, #[_, _, _, _, s, n]) := y.getAppFnArgs | return none
  let (``HAdd.hAdd, #[_, _, _, _, k, c]) := s.getAppFnArgs | return none
  unless n.nat? == some 23 && lit? c == some 127 do return none
  let q := mkApp (mkConst ``Range32.scale_form) k
  let some (_, z, _) := (← inferType q).eq? | return none
  let mul (a b : Expr) := mkApp2 (mkConst ``MathCore.fmul) a b
  let q ← mkAppM ``congrArg #[mkApp (mkConst ``MathCore.fmul) x, ← mkAppM ``Eq.symm #[q]]
  for (t, q) in [(mul x z, q), (mul z x, ← mkAppM ``Eq.trans #[q, ← mkAppM ``fmul_comm #[x, z]]),
      (mul y x, ← mkAppM ``fmul_comm #[x, y])] do
    if let some (h, _, S) ← assumed? t then
      return some (← mkExpectedTypeHint (← mkAppM ``Span.Is.of_eq #[q, h]) (isOf e S), S)
  return none

/-- A proof of `Is e T`. -/
partial def inside? (e : Expr) (T : Span) : BoundM (Option Expr) := do
  let give (h : Expr) (S : Span) : MetaM (Option Expr) := do
    unless (Span.minus S T).isEmpty do return none
    let no := toExpr ([] : Span)
    let c ← mkExpectedTypeHint (← mkEqRefl no)
      (← mkEq (mkApp2 (mkConst ``Span.minus) (toExpr S) (toExpr T)) no)
    return some (mkAppN (mkConst ``Span.Is.sub)
      #[e, toExpr S, toExpr T, ← mkExpectedTypeHint h (isOf e S), c])
  if let some k := lit? e then return ← give (← constant e k) [(k, k)]
  if let some (h, S) ← given? e then
    if let some r ← give h S then return some r
  if let some (h, A) ← bound e then
    if let some r ← give (← mkAppM ``Range32.Abs.Has.span #[h]) A.span then return some r
  if let (``MathCore.toInt, #[a]) := e.getAppFnArgs then
    let some (h, u, v) ← integer a | return none
    return ← give (← ints h) (Range32.ints u v)
  if let some (h, l, u) ← within e then
    if let some r ← give h [(l, u)] then return some r
  unless e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub || e.isAppOf ``BitVec.sshiftRight do
    return none
  let (h, u, v) ← signed e
  if u == -2147483648 && v == 2147483647 then return none
  give (← mkAppM ``Range32.ints_is #[← mkAppM ``And.left #[h], ← mkAppM ``And.right #[h]])
    (Range32.ints u v)

/-- The interval of `fmul a b` by a fact, if a factor is the float `2^k`. The facts have the form
`fmul x ((k + 127#32) <<< 23)`. -/
partial def scaled (a b : Expr) : BoundM (Option Found) := do
  let power? (y : Expr) : MetaM (Option (Expr × Expr)) := do
    let y := y.consumeMData
    if let (``HAdd.hAdd, #[_, _, _, _, s, c]) := y.getAppFnArgs then
      let (``HShiftLeft.hShiftLeft, #[_, _, _, _, k, n]) := s.getAppFnArgs | return none
      unless lit? c == some 0x3f800000 && n.nat? == some 23 do return none
      let h := mkApp (mkConst ``Range32.scale_form) k
      let some (_, _, r) := (← inferType h).eq? | return none
      return some (r, h)
    let (``HShiftLeft.hShiftLeft, #[_, _, _, _, _, n]) := y.getAppFnArgs | return none
    unless n.nat? == some 23 do return none
    return some (y, ← mkEqRefl y)
  let mul (a b : Expr) := mkApp2 (mkConst ``MathCore.fmul) a b
  let try' (x y : Expr) (swap : Bool) : BoundM (Option Found) := do
    let some (r, h) ← power? y | return none
    let some (f, S) ← fact? (mul x r) | return none
    let A := Range32.hull S
    let .num .. := A | return none
    let q ← mkAppM ``congrArg #[mkApp (mkConst ``MathCore.fmul) x, h]
    let q ← if swap then mkAppM ``Eq.trans #[← mkAppM ``fmul_comm #[a, b], q] else pure q
    let f ← mkExpectedTypeHint (← mkAppM ``Range32.hull_has #[f]) (has A (mul x r))
    return some (← mkExpectedTypeHint (← mkAppM ``Range32.Abs.Has.of_eq #[q, f]) (has A (mul a b)),
      A)
  if let some r ← try' a b false then return some r
  try' b a true

/-- The interval of an error term: of a product, or of a sum of two floats. -/
partial def errorTerm (e : Expr) : BoundM (Option Found) := do
  unless e.isAppOf ``MathCore.fmaf || e.isAppOf ``MathCore.fsub do return none
  let give (h : Expr) (A : Range32.Abs) : BoundM (Option Found) := do
    if A matches .any then return none
    return some (← mkExpectedTypeHint h (has A e), A)
  let e ← plain (← flat e)
  match e.getAppFnArgs with
  | (``MathCore.fmaf, #[a, b, c]) => do
    let (``MathCore.fneg, #[p]) := c.getAppFnArgs | return none
    let some q ← flipped? ``MathCore.fmul ``fmul_comm a b p | return none
    let some (ha, A) ← bound a | return none
    let some (hb, B) ← bound b | return none
    let some (hp, P) ← bound p | return none
    give (← mkAppM ``Range32.prodError_has #[ha, hb, hp, q]) (Range32.prodError A B P)
  | (``MathCore.fsub, #[b, t]) => do
    let (``MathCore.fsub, #[s, a]) := t.getAppFnArgs | return none
    let some (hs, S) ← bound s | return none
    let some (hb, B) ← bound b | return none
    if let (``MathCore.fsub, #[s', b']) := a.getAppFnArgs then
      if s' == s && b' == b then
        let some (hv, V) ← bound a | return none
        let some (hw, U) ← bound t | return none
        return ← give (← mkAppM ``Range32.backError_has #[hb, hs, hv, hw])
          (Range32.backError B S V U)
    let some q ← flipped? ``MathCore.fadd ``fadd_comm a b s | return none
    let some (ha, A) ← bound a | return none
    let some (ht, T) ← bound t | return none
    give (← mkAppM ``Range32.sumError_has #[ha, hb, hs, ht, q]) (Range32.sumError A B S T)
  | _ => return none

/-- The interval of `e`, from the hypotheses and from the form of `e`. -/
partial def bound (e : Expr) : BoundM (Option Found) := do
  if let some r := (← get).floats.get? e then return r
  if (← get).fuel = 0 then return none
  modify fun s => { s with fuel := s.fuel - 1 }
  let r ← float e
  modify fun s => { s with floats := s.floats.insert e r }
  return r

partial def float (e : Expr) : BoundM (Option Found) := do
  let give (h : Expr) (A : Range32.Abs) : BoundM (Option Found) := do
    return some (← mkExpectedTypeHint h (has A e), A)
  if let some k := lit? e then
    return ← give (← mkAppM ``Range32.hull_has #[← constant e k]) (Range32.hull [(k, k)])
  if let some (h, _, S) ← assumed? e then
    if let .num a b := Range32.hull S then
      let r ← give (← mkAppM ``Range32.hull_has #[h]) (.num a b)
      unless isFloatOp e do return r
      -- the hypothesis can be older than what is known of the operands now
      let some (h, _) := r | return r
      let some (g, .num c d) ← derived e | return r
      return ← give (← mkAppM ``meet_has #[h, g]) (.num (max a c) (min b d))
  derived e

/-- By facts, and by the form of `e`. -/
partial def derived (e : Expr) : BoundM (Option Found) := do
  let mut r := none
  if let some (h, S) ← fact? e then
    if let .num a b := Range32.hull S then
      r := some (← mkExpectedTypeHint (← mkAppM ``Range32.hull_has #[h]) (has (.num a b) e),
        .num a b)
      unless isFloatOp e do return r
  meetFound r (← form e)

partial def form (e : Expr) : BoundM (Option Found) := do
  let give (h : Expr) (A : Range32.Abs) : BoundM (Option Found) := do
    if A matches .any then return none
    return some (← mkExpectedTypeHint h (has A e), A)
  let two (thm : Name) (f : Range32.Abs → Range32.Abs → Range32.Abs) (a b : Expr) := do
    let some (ha, A) ← bound a | return none
    let some (hb, B) ← bound b | return none
    give (← mkAppM thm #[ha, hb]) (f A B)
  let three (a b c : Expr) := do
    let some (hc, C) ← bound c | return none
    if (← plain a) == (← plain b) then
      if let some (h, A) ← absolute a then
        return ← give (← mkAppM ``Range32.square_fma_has #[h, hc]) (Range32.fmaRange A A C)
    let some (ha, A) ← bound a | return none
    let some (hb, B) ← bound b | return none
    give (← mkAppM ``Range32.fmaRange_has #[ha, hb, hc]) (Range32.fmaRange A B C)
  let whole (mono : Name) (f : Int → Int) (a : Expr) := do
    let some (ha, A) ← bound a | return none
    give (← mkAppM ``Range32.wholeRange_has #[mkConst mono, ha]) (Range32.wholeRange f A)
  let neg (a : Expr) := mkApp (mkConst ``MathCore.fneg) a
  if let some r ← errorTerm e then return r
  match e.getAppFnArgs with
  | (``MathCore.fadd, #[a, b]) => two ``Range32.addRange_has Range32.addRange a b
  | (``MathCore.fsub, #[a, b]) => two ``Range32.subRange_has Range32.subRange a b
  | (``MathCore.fmul, #[a, b]) =>
    if (← plain a) == (← plain b) then
      if let some (h, A) ← absolute a then
        return ← give (← mkAppM ``Range32.square_has #[h]) (Range32.mulRange A A)
    meetFound (← scaled a b) (← two ``Range32.mulRange_has Range32.mulRange a b)
  | (``MathCore.fdiv, #[a, b]) => two ``Range32.divRange_has Range32.divRange a b
  | (``MathCore.fmaf, #[a, b, c]) => three a b c
  | (``fnmul, #[a, b]) => do
    let r ← two ``Range32.mulRange_has Range32.mulRange (neg a) b
    let some (h, A) ← scaled a b | return r
    meetFound (← give (← mkAppM ``Range32.fnmul_has #[h]) (Range32.negRange A)) r
  | (``fnmaf, #[a, b, c]) => three (neg a) b c
  | (``MathCore.sqrtf, #[a]) => do
    let some (ha, A) ← bound a | return none
    give (← mkAppM ``Range32.rootRange_has #[ha]) (Range32.rootRange A)
  | (``MathCore.rintf, #[a]) => whole ``Range32.rintf_mono (MathCore.nearestInt · (2^149)) a
  | (``MathCore.floorf, #[a]) => whole ``Range32.floorf_mono (· / 2^149) a
  | (``Machine.struncf, #[a]) => whole ``Range32.trunc_mono (·.tdiv (2^149)) a
  | (``MathCore.fneg, #[a]) => do
    let some (ha, A) ← bound a | return none
    give (← mkAppM ``Range32.negRange_has #[ha]) (Range32.negRange A)
  | (``MathCore.fabsf, #[a]) => do
    let some (h, A) ← absolute a | return none
    give h A
  | (``MathCore.ofInt, #[a]) => do
    let (h, x, y) ← signed a
    give (← mkAppM ``Word32.ofInt_has #[h]) (Range32.box (x * 2^149) (y * 2^149) 1 1)
  | (``MathCore.ofUInt, #[a]) => do
    let (h, x, y) ← withinAny a
    give (← mkAppM ``Word32.ofUInt_has #[h])
      (Range32.box ((x : Int) * 2^149) ((y : Int) * 2^149) 1 1)
  | (``cond, #[_, p, a, b]) => do
    let some (ha, A) ← bound a | return none
    let some (hb, B) ← bound b | return none
    give (← mkAppOptM ``Range32.cond_range #[none, none, none, none, p, ha, hb]) (A.join B)
  | (``MathCore.DF.hi, #[t]) | (``MathCore.DF.lo, #[t]) => do
    let some v ← pair t | return none
    let some (h, A) ← bound (v.getArg! (if e.isAppOf ``MathCore.DF.hi then 0 else 1)) | return none
    give h A
  | (``MathCore.at1, #[t, i]) => do
    let some (h, a, b) ← within i | return none
    if let (``MathCore.at2, #[t, r]) := t.getAppFnArgs then
      let some (g, l, u) ← within r | return none
      let some S ← rowSpans t l u a b | return none
      let A := Range32.hull S
      if A matches .any then return none
      let q ← mkAppOptM ``at1_at2_is #[some t, some (mkNatLit l), some (mkNatLit u), some
        (mkNatLit a),
        some (mkNatLit b), some (toExpr S), none, none, some g, some h]
      let .forallE _ p _ _ ← inferType q | return none
      let yes ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) p
      return ← give (← mkAppM ``Range32.hull_has #[mkApp q yes]) A
    let some S ← rowSpan t a b | return none
    let A := Range32.hull S
    if A matches .any then return none
    let r := mkApp4 (mkConst ``rowsIn) t (mkNatLit a) (mkNatLit b) (toExpr S)
    let yes ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq r (mkConst ``Bool.true))
    give (← mkAppM ``Range32.hull_has #[← mkAppM ``at1_is #[h, yes]]) A
  | (``HAnd.hAnd, #[_, _, _, _, a, m]) => do
    if lit? m == some 0x7fffffff then
      if let some (h, A) ← absolute a then return ← give h A
    bits
  | _ => bits
where
  bits : BoundM (Option Found) := do
    if let some (h, _, S) ← sumSet? e then
      let A := Range32.hull S
      unless A matches .any do
        return some (← mkExpectedTypeHint (← mkAppM ``Range32.hull_has #[h]) (has A e), A)
    let some (h, a, b) ← within e | return none
    let A := Range32.hull [(a, b)]
    if A matches .any then return none
    return some (← mkExpectedTypeHint (← mkAppM ``Range32.hull_has #[h]) (has A e), A)

/-- The interval of the absolute value of `a`. -/
partial def absolute (a : Expr) : BoundM (Option Found) := do
  let (h, S) ← match ← given? a with
    | some r => pure r
    | none => match ← bound a with
      | some (h, A) => pure (← mkAppM ``Range32.Abs.Has.span #[h], A.span)
      | none => return none
  let A := Range32.hullAbs S
  if A matches .any then return none
  let t ← mkAppM ``HAnd.hAnd #[a, toExpr (0x7fffffff#32)]
  return some (← mkExpectedTypeHint (← mkAppM ``Range32.hullAbs_has #[h]) (has A t), A)

/-- A pair of floats as `DF.mk a b`, with functions of the source unfolded. -/
partial def pair (t : Expr) (n : Nat := 8) : BoundM (Option Expr) := do
  let t ← whnfCore t
  if t.isAppOfArity ``MathCore.DF.mk 2 then return some t
  if n = 0 then return none
  -- `simp` runs a simproc with reducible transparency
  let some t ← withDefault (unfoldDefinition? t) | return none
  pair t (n-1)

/-- A conversion `toInt a` whose value fits: the equations of both machines, and the range. -/
partial def integer (a : Expr) : BoundM (Option (Expr × Int × Int)) := do
  let some (h, A) ← bound a | return none
  let some (x, y) := A.inner | return none
  let u := (Range32.num x).tdiv (2^149)
  let v := (Range32.num y).tdiv (2^149)
  unless Range.leb (-2^31) u && Range.leb v (2^31-1) do return none
  let inner ← mkEq (← mkAppM ``Range32.Abs.inner #[toExpr A]) (toExpr (some (x, y)))
  let yes ← mkEqRefl (mkConst ``Bool.true)
  let args := #[none, some (toExpr A), some h, some (toExpr x), some (toExpr y),
    some (← mkExpectedTypeHint (← mkEqRefl (toExpr (some (x, y)))) inner)]
  let e ← mkAppOptM ``Range32.toInt_range args
  let .forallE _ s b _ ← inferType e | return none
  let .forallE _ t _ _ := b | return none
  return some (mkApp2 e (← mkExpectedTypeHint yes s) (← mkExpectedTypeHint yes t), u, v)

/-- The interval of a word as a signed number. -/
partial def signed (e : Expr) : BoundM (Expr × Int × Int) := do
  let give (h : Expr) (x y : Int) : BoundM (Expr × Int × Int) := do
    return (← mkExpectedTypeHint h (isSigned x y e), x, y)
  let start := do give (mkApp (mkConst ``Word32.signed_any) e) (-2147483648) 2147483647
  let two (thm : Name) (a b : Expr) (sub : Bool) := do
    let (ha, x, y) ← signed a
    let (hb, u, v) ← signed b
    let (l, h) := if sub then (x - v, y - u) else (x + u, y + v)
    unless -2147483648 ≤ l && h < 2147483648 do return ← start
    let e ← mkAppM thm #[ha, hb]
    let .forallE _ s t _ ← inferType e | start
    let .forallE _ t _ _ := t | start
    give (mkApp2 e (← mkDecideProof s) (← mkDecideProof t)) l h
  if let some (h, S) ← given? e then
    if !S.isEmpty && S.all fun (a, b) => b < 2147483648 || 2147483648 ≤ a then
      let num (n : Nat) : Int := if n < 2147483648 then n else (n : Int) - 4294967296
      let x := S.foldl (fun m (a, _) => min m (num a)) 2147483647
      let y := S.foldl (fun m (_, b) => max m (num b)) (-2147483648)
      let h ← mkAppOptM ``Word32.signed_span #[none, some (toExpr x), some (toExpr y), none, some h]
      let .forallE _ p _ _ ← inferType h | return ← start
      return ← give (mkApp h (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) p)) x y
  if let some (h, a, b) ← within e then
    if b < 2147483648 then
      return ← give (← mkAppM ``Word32.signed_of #[h, ← compare ``LT.lt b 2147483648]) a b
  match e.getAppFnArgs with
  | (``MathCore.toInt, #[a]) => do
    let some (h, u, v) ← integer a | start
    give (← mkAppM ``And.right #[h]) u v
  | (``BitVec.sshiftRight, #[_, d, k]) => do
    let (``HSub.hSub, #[_, _, _, _, a, r]) := d.getAppFnArgs | start
    let (``HAnd.hAnd, #[_, _, _, _, a', m]) := r.getAppFnArgs | start
    unless k.nat? == some 6 && lit? m == some 63 do return ← start
    unless (← plain a) == (← plain a') do return ← start
    let (h, x, y) ← signed a
    give (← mkAppM ``Word32.shift_signed #[h]) (x / 64) (y / 64)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => two ``Word32.signed_add a b false
  | (``HSub.hSub, #[_, _, _, _, a, b]) => two ``Word32.signed_sub a b true
  | _ => start

/-- The interval of a word. -/
partial def within (e : Expr) : BoundM (Option Bounds) := do
  if let some r := (← get).words.get? e then return r
  if (← get).fuel = 0 then return none
  modify fun s => { s with fuel := s.fuel - 1 }
  -- `signed` asks for the interval of `e` too
  modify fun s => { s with words := s.words.insert e none }
  let r ← match ← word e with
    | some r => pure (some r)
    | none => fromSigned e
  modify fun s => { s with words := s.words.insert e r }
  return r

partial def withinAny (e : Expr) : BoundM Bounds := do
  match ← within e with
  | some r => return r
  | none =>
    return (← mkExpectedTypeHint (mkApp (mkConst ``Span.Is.start) e) (isWithin 0 0xffffffff e),
      0, 0xffffffff)

partial def word (e : Expr) : BoundM (Option Bounds) := do
  if e.hasLooseBVars then return none
  let give (h : Expr) (a b : Nat) : BoundM (Option Bounds) := do
    return some (← mkExpectedTypeHint h (isWithin a b e), a, b)
  let ends (h : Expr) (S : Span) : BoundM (Option Bounds) := do
    let (a, b) := Word32.ends S
    if a = 0 && b = 0xffffffff then return none
    give (← mkAppM ``Word32.ends_has #[h]) a b
  if let some k := lit? e then return ← give (← constant e k) k k
  if let some (h, S) ← given? e then
    if let some r ← ends h S then return some r
  match e.getAppFnArgs with
  | (``HAnd.hAnd, #[_, _, _, _, a, m]) => do
    let some m := lit? m | return none
    if m = 0x7fffffff then
      if let some (h, _, S) ← assumed? a then
        return ← ends (← mkAppM ``Word32.absSpan_is #[h]) (Word32.absSpan S)
    if let (``HShiftRight.hShiftRight, #[_, _, _, _, x, k]) := a.getAppFnArgs then
      if let some k := k.nat? then
        if k < 31 && m + 1 == 2^(31-k) then
          if let some (h, l, u) ← within (← mkAppM ``HAnd.hAnd #[x, toExpr (0x7fffffff#32)]) then
            return ← give (← mkAppM ``Word32.exponent_within
              #[h, mkNatLit k, ← compare ``LT.lt k 31])
              (l / 2^k) (u / 2^k)
    if let some (h, l, u) ← within a then
      if u ≤ m then
        if let some k := log? (m+1) then
          return ← give (← withM ``Word32.mask_within m #[h, mkNatLit k,
            ← sameNat (mkNatLit m) (← mkAppM ``HSub.hSub #[twoTo k, mkNatLit 1]),
            ← compare ``LE.le u m]) l u
        return ← give (← mkAppM ``Word32.and_left #[h, toExpr (BitVec.ofNat 32 m)]) 0 u
      if let some k := log? (m+1) then
        if l / 2^k == u / 2^k then
          return ← give (← withM ``Word32.low_within m #[h,
            ← sameNat (← mkAppM ``HSub.hSub #[twoTo k, mkNatLit 1]) (mkNatLit m), ← compare
              ``LE.le k 32,
            ← sameNat (← mkAppM ``HDiv.hDiv #[mkNatLit l, twoTo k])
              (← mkAppM ``HDiv.hDiv #[mkNatLit u, twoTo k])]) (l % 2^k) (u % 2^k)
      if let some k := log? (2^32 - m) then
        if k < 32 then
          return ← give (← withM ``Word32.high_within m #[h,
            ← sameNat (← mkAppM ``HSub.hSub #[twoTo 32, twoTo k]) (mkNatLit m), ← compare
              ``LT.lt k 32])
            (l / 2^k * 2^k) (u / 2^k * 2^k)
    give (← withM ``Word32.and_within m #[a, ← compare ``LT.lt m (2^32)]) 0 m
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do
    let some (ha, l, h) ← within a | return none
    let some (hb, m, n) ← within b | return none
    if h + n < 2^32 then
      return ← give (← mkAppM ``Word32.add_within #[ha, hb, ← mkDecideProof (← mkAppM ``LT.lt
        #[← mkAppM ``HAdd.hAdd #[mkNatLit h, mkNatLit n], twoTo 32])]) (l+m) (h+n)
    let some c := lit? b | return none
    let d := 2^32 - c
    unless d ≤ l do return none
    give (← withAll ``Word32.wrap_within [(`c, c), (`d, d)]
      #[ha, ← sameNat (← mkAppM ``HAdd.hAdd #[mkNatLit c, mkNatLit d])
      (twoTo 32), ← compare ``LE.le d l]) (l-d) (h-d)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => do
    let some (ha, l, h) ← within a | return none
    let some (hb, m, n) ← within b | return none
    unless n ≤ l do return none
    give (← mkAppM ``Word32.sub_within #[ha, hb, ← compare ``LE.le n l]) (l-n) (h-m)
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) => do
    let some k := k.nat? | return none
    let (h, l, u) ← withinAny a
    give (← mkAppM ``Word32.shr_within #[h, mkNatLit k]) (l / 2^k) (u / 2^k)
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) => do
    let some k := k.nat? | return none
    let some (h, l, u) ← within a | return none
    unless k < 32 && u * 2^k < 2^32 do return none
    let s ← mkDecideProof (← mkAppM ``LT.lt
      #[← mkAppM ``HMul.hMul #[mkNatLit u, twoTo k], twoTo 32])
    give (← mkAppM ``Word32.shl_within #[h, mkNatLit k, s]) (l * 2^k) (u * 2^k)
  | (``HMul.hMul, #[_, _, _, _, a, c]) => do
    let some c := lit? c | return none
    let some (h, l, u) ← within a | return none
    unless u * c < 2^32 do return none
    let s ← mkDecideProof (← mkAppM ``LT.lt
      #[← mkAppM ``HMul.hMul #[mkNatLit u, mkNatLit c], twoTo 32])
    give (← mkAppM ``Word32.mul_within #[h, mkNatLit c, s]) (l * c) (u * c)
  | (``cond, #[_, p, a, b]) => do
    let some (ha, l, h) ← within a | return none
    let some (hb, m, n) ← within b | return none
    give (← mkAppOptM ``Word32.cond_within #[none, none, none, none, none, none, p, ha, hb])
      (min l m) (max h n)
  | (``bit, #[p]) => give (mkApp (mkConst ``Word32.bit_within) p) 0 1
  | (``MathCore.clz, #[a]) => do
    if let some (h, l, u) ← within a then
      if l ≠ 0 then
        return ← give (← mkAppM ``Word32.clz_within #[h, ← compare ``Ne l 0]) (31 - u.log2)
          (31 - l.log2)
    give (mkApp (mkConst ``Word32.clz_31) a) 0 31
  | (``MathCore.toInt, #[a]) => do
    let some (h, u, v) ← integer a | return none
    ends (← ints h) (Range32.ints u v)
  | (f, _) => do
    unless [``MathCore.fadd, ``MathCore.fsub, ``MathCore.fmul, ``MathCore.fdiv, ``MathCore.fmaf,
      ``fnmul, ``fnmaf,
      ``MathCore.sqrtf].contains f do return none
    let some (h, A) ← bound e | return none
    ends (← mkAppM ``Range32.Abs.Has.span #[h]) A.span

/-- The interval of a sum or a difference with negative parts. -/
partial def fromSigned (e : Expr) : BoundM (Option Bounds) := do
  unless e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub do return none
  let (h, x, y) ← signed e
  unless 0 ≤ x do return none
  let r ← mkAppM ``Word32.within_of_signed
    #[h, ← mkDecideProof (← mkAppM ``LE.le #[toExpr (0 : Int), toExpr x])]
  return some (← mkExpectedTypeHint r (isWithin x.toNat y.toNat e), x.toNat, y.toNat)

/-- The set of `toInt a`, for the result of `integer`. -/
partial def ints (h : Expr) : MetaM Expr := do
  let r ← mkAppM ``And.right #[h]
  mkAppM ``Range32.ints_is #[← mkAppM ``And.left #[r], ← mkAppM ``And.right #[r]]
end

initialize registerTraceClass `machine.cases

/-- What was found with the present hypotheses. -/
initialize memo : IO.Ref (Array FVarId × Memo) ← IO.mkRef (#[], {})

/-- Run `m` with the bounds that are known already. -/
def find (m : BoundM α) : MetaM α := do
  let here := (← getLCtx).getFVarIds
  let (there, old) ← memo.get
  let (r, new) ← m.run (if here == there then { old with fuel := 3000 } else {})
  memo.set (here, new)
  return r

/-- The set of the values of `x`, and the proof of it. -/
def known (x : Expr) : MetaM (Expr × Expr × Span) := do
  if let some k := lit? x then return (← constant x k, toExpr [(k, k)], [(k, k)])
  if let some r ← assumed? x then return r
  if let some r ← sumSet? x then return r
  let start := (mkApp (mkConst ``Span.Is.start) x, mkConst ``Span.full, Span.full)
  if x.hasLooseBVars || x.isFVar then return start
  let give (h : Expr) (S : Span) : MetaM (Expr × Expr × Span) := do
    return (← mkExpectedTypeHint h (isOf x S), toExpr S, S)
  find do
  if let some (h, S) ← fact? x then
    if let some (g, A) ← bound x then
      let (h, S) ← meetSpan x (h, S) (← mkAppM ``Range32.Abs.Has.span #[g], A.span)
      return ← give h S
    return ← give h S
  if let (``MathCore.toInt, #[a]) := x.getAppFnArgs then
    let some (h, u, v) ← integer a | return start
    return ← give (← ints h) (Range32.ints u v)
  let float? : BoundM (Option (Expr × Expr × Span)) := do
    let some (h, A) ← bound x | return none
    return some (← give (← mkAppM ``Range32.Abs.Has.span #[h]) A.span)
  -- of a float with both signs, `within` knows only one interval
  if isFloatOp x then if let some r ← float? then return r
  if let some (h, l, u) ← within x then return ← give h [(l, u)]
  if let some r ← float? then return r
  unless x.isAppOf ``HAdd.hAdd || x.isAppOf ``HSub.hSub || x.isAppOf ``BitVec.sshiftRight do
    return start
  let (h, u, v) ← signed x
  if u == -2147483648 && v == 2147483647 then return start
  give (← mkAppM ``Range32.ints_is #[← mkAppM ``And.left #[h], ← mkAppM ``And.right #[h]])
    (Range32.ints u v)

/-- For `h : c = v` with a comparison `c` of two words: comparisons of each of them with a constant
that follow from the bounds of the other. -/
def compared (h c : Expr) (v : Bool) : MetaM (List (Expr × Expr)) := do
  let give (e : Expr) : MetaM (Expr × Expr) := do
    let some (_, c, _) := (← inferType e).eq? | throwError "no comparison"
    return (c, e)
  match c.getAppFnArgs with
  | (``BitVec.ult, #[w, a, b]) => do
    unless w.nat? == some 32 && (lit? a).isNone && (lit? b).isNone do return []
    let mut out := []
    if let some (hb, l, u) ← find (within b) then
      let k := if v then u else l
      out := out ++ [← give (← mkAppM (if v then ``Word32.ult_left else ``Word32.not_ult_left)
        #[hb, h, ← below k])]
    if let some (ha, l, u) ← find (within a) then
      let k := if v then l else u
      out := out ++ [← give (← mkAppM (if v then ``Word32.ult_right else ``Word32.not_ult_right)
        #[ha, h, ← below k])]
    return out
  | (``BitVec.slt, #[w, a, b]) => do
    unless w.nat? == some 32 && (lit? a).isNone && (lit? b).isNone do return []
    let (hb, x, y) ← find (signed b)
    let mut out := []
    if let some h ← moved ``Word32.slt_sub_left a b then out := out ++ [← give (← other h)]
    if let some h ← moved ``Word32.slt_sub_right b a then out := out ++ [← give (← other h)]
    let k := if v then y else x
    unless k == (if v then 2147483647 else -2147483648) do
      let (q, e) ← value k
      out := out ++ [← give (← mkAppOptM (if v then ``Word32.slt_left else ``Word32.not_slt_left)
        #[none, none, none, none, some q, some hb, some h, some e])]
    let (ha, x, y) ← find (signed a)
    let k := if v then x else y
    unless k == (if v then -2147483648 else 2147483647) do
      let (q, e) ← value k
      out := out ++ [← give (← mkAppOptM (if v then ``Word32.slt_right else ``Word32.not_slt_right)
        #[none, none, none, none, some q, some ha, some h, some e])]
    return out
  | _ => return []
where
  below (k : Nat) := do mkDecideProof (← mkAppM ``LT.lt #[mkNatLit k, twoTo 32])
  other (q : Expr) : MetaM Expr := do mkEqTrans (← mkEqSymm q) h
  /-- For `d = c - a` with a constant `c`: the comparison of `c` with `a + b`. -/
  moved (thm : Name) (d b : Expr) : MetaM (Option Expr) := do
    let (``HSub.hSub, #[_, _, _, _, c, a]) := d.getAppFnArgs | return none
    let some c' := lit? c | return none
    let c' := (BitVec.ofNat 32 c').toInt
    let (ha, x, y) ← find (signed a)
    let (hb, u, v) ← find (signed b)
    unless -2147483648 ≤ c' - y && c' - x < 2147483648 do return none
    unless -2147483648 ≤ x + u && y + v < 2147483648 do return none
    let mut h ← mkAppOptM thm #[none, none, none, none, none, none, some c, some ha, some hb]
    for _ in [0:4] do
      let .forallE _ p _ _ ← inferType h | return none
      h := mkApp h (← mkDecideProof p)
    return some h
  value (k : Int) : MetaM (Expr × Expr) := do
    let q := toExpr (BitVec.ofInt 32 k)
    return (q, ← mkDecideProof (← mkEq (← mkAppM ``BitVec.toInt #[q]) (toExpr k)))

/-! ### Simprocs that need a bound -/

/-- The conversion of a machine is the one of C if the value fits. -/
def cutStep (thm side : Name) (e : Expr) : SimpM Simp.Step := do
  let a := e.appArg!
  if a.hasLooseBVars then return .continue
  let some (h, _) ← find (integer a) | return .continue
  let h ← mkAppM side #[← mkAppM ``And.left #[h]]
  return .visit { expr := mkApp (mkConst ``MathCore.toInt) a, proof? := ← mkAppM thm #[h] }
simproc_decl cutX (toIntX _) := cutStep ``toIntX_of ``And.left
simproc_decl cutA (toIntA _) := cutStep ``toIntA_of ``And.right

simproc_decl clzUp (clz32 (up _)) := fun e => do
  let some a := Goal.upArg? e.appArg! | return .continue
  if a.hasLooseBVars then return .continue
  let some (h, l, _) ← find (within a) | return .continue
  if l = 0 then return .continue
  return .visit { expr := mkApp (mkConst ``up) (mkApp (mkConst ``MathCore.clz) a)
                  proof? := ← mkAppM ``Word32.clz32_up #[h, ← compare ``Ne l 0] }

/-! Reads of the constants -/

def isImage (c : Expr) : Bool := (c.constName?.bind Tables.space).isSome

/-- A read at a constant address. -/
simproc_decl closedRead (Sym.Chunk.get _ _ _) := fun e => do
  let (``Sym.Chunk.get, #[c, n, p]) := e.getAppFnArgs | return .continue
  unless isImage c && n.nat?.isSome && (lit? p).isSome do return .continue
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx)
    (← mkAppM ``BitVec.toNat #[e]))
  let some v := v.rawNatLit? | return .continue
  let r := toExpr (BitVec.ofNat 64 v)
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

simproc_decl closedHas (Sym.Chunk.Has _ _ _) := fun e => do
  let (``Sym.Chunk.Has, #[c, n, p]) := e.getAppFnArgs | return .continue
  unless isImage c && n.nat?.isSome && (lit? p).isSome do return .continue
  let e' ← whnfD e
  let d := mkApp2 (mkConst ``Decidable.decide) e' (← synthInstance (mkApp (mkConst ``Decidable) e'))
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) d)
  unless r.isConstOf ``Bool.true do return .continue
  let h ← mkExpectedTypeHint (← mkAppM ``of_decide_eq_true
    #[← mkExpectedTypeHint (← mkEqRefl r) (← mkEq d r)]) e
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue h }

/-- For `i = up a <<< k`: `a` and the proof. -/
def index? (i : Expr) (k : Nat) : MetaM (Option (Expr × Expr)) := do
  let K := mkNatLit k
  let give (a h : Expr) : MetaM (Option (Expr × Expr)) := do
    let shifted ← mkAppM ``HShiftLeft.hShiftLeft #[mkApp (mkConst ``up) a, K]
    return some (a, ← mkExpectedTypeHint h (← mkEq i shifted))
  let masked (a : Expr) (m : Nat) := mkAppM ``HAnd.hAnd #[a, toExpr (BitVec.ofNat 32 (m / 2^k))]
  let rest (m : Nat) := do sameNat (← mkAppM ``HMod.hMod #[mkNatLit m, twoTo k]) (mkNatLit 0)
  let scaled? (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, n]) => if n.nat? == some k then some a else none
    | _ => none
  if let some a := scaled? i then
    let some a := Goal.upArg? a | return none
    return ← give a (← mkEqRefl i)
  if let some b := Goal.upArg? i then
    if let some a := scaled? b then
      let some (h, _, u) ← find (within a) | return none
      unless u * 2^k < 2^32 do return none
      let s ← mkDecideProof (← mkAppM ``LT.lt
        #[← mkAppM ``HMul.hMul #[mkNatLit u, twoTo k], twoTo 32])
      return ← give a (← mkAppM ``Word32.place_shl #[K, h, s])
    let (``HAnd.hAnd, #[_, _, _, _, a, m]) := b.getAppFnArgs | return none
    let some m := lit? m | return none
    unless m % 2^k = 0 do return none
    if let some x := scaled? a then
      return ← give (← masked x m)
        (← withM ``Word32.place_shl_and m #[x, K, ← compare ``LT.lt m (2^32), ← rest m])
    return ← give (← masked (← mkAppM ``HShiftRight.hShiftRight #[a, K]) m)
      (← withM ``Word32.place_and m #[a, K, ← rest m])
  let (``HAnd.hAnd, #[_, _, _, _, a, m]) := i.getAppFnArgs | return none
  let some m := lit? m | return none
  let some a := scaled? a | return none
  let some a := Goal.upArg? a | return none
  unless m % 2^k = 0 && m < 2^32 * 2^k do return none
  let s ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit m, ← mkAppM ``HMul.hMul #[twoTo 32, twoTo k]])
  give (← masked a m) (← withM ``Word32.place_wide m #[a, K, s, ← rest m])

/-- The table of a read, `i = up a <<< k`, and the bound of `a`. -/
def place? (c n p : Expr) : MetaM (Option (Nat × Array Expr)) := do
  let some s := c.constName?.bind Tables.space | return none
  let some k := n.nat?.bind log? | return none
  let (``HAdd.hAdd, #[_, _, _, _, i, o]) := p.getAppFnArgs | return none
  let some off := lit? o | return none
  let some info := (← getEnv).find? (Tables.key s off) | return none
  let some size := info.type.getAppArgs[3]?.bind (·.nat?) | return none
  let some (a, e) ← index? i k | return none
  let some (h, _, u) ← find (within a) | return none
  unless u < size do return none
  let yes ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq (mkApp2 (mkConst ``Nat.blt) (mkNatLit u) (mkNatLit size)) (mkConst ``Bool.true))
  return some (k, #[mkConst (Tables.key s off), e, h, yes])

/-- A read of a table with an index that is in it on this path. -/
simproc_decl readPlace (Sym.Chunk.get _ _ _) := fun e => do
  let (``Sym.Chunk.get, #[c, n, p]) := e.getAppFnArgs | return .continue
  if p.hasLooseBVars then return .continue
  let some (k, args) ← place? c n p | return .continue
  unless k == 2 || k == 3 do return .continue
  let h ← mkAppM (if k == 2 then ``Word32.read32 else ``Word32.read64) args
  return .visit { expr := (← inferType h).appArg!, proof? := h }

simproc_decl hasPlace (Sym.Chunk.Has _ _ _) := fun e => do
  let (``Sym.Chunk.Has, #[c, n, p]) := e.getAppFnArgs | return .continue
  if p.hasLooseBVars then return .continue
  let some (k, args) ← place? c n p | return .continue
  unless k == 2 || k == 3 do return .continue
  let h ← mkAppM (if k == 2 then ``Word32.has32 else ``Word32.has64) args
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue h }

/-! Bits that do not count -/

/-- `e'` and a proof of `Low k e e'`, if there is a simpler `e'`. -/
partial def low (k : Nat) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let K := mkNatLit k
  let le ← compare ``LE.le k 32
  let zero := toExpr (0#32)
  let sure (a : Expr) : MetaM (Expr × Expr) := do
    match ← low k a with
    | some r => return r
    | none => return (a, mkApp2 (mkConst ``Word32.Low.refl) K a)
  let two (op thm left right : Name) (first : Array Expr) (a b : Expr) := do
    let (a', ha) ← sure a
    let (b', hb) ← sure b
    let h ← mkAppM thm (first ++ #[ha, hb])
    if lit? a' == some 0 && left != .anonymous then
      return some (b', ← mkAppM ``Word32.Low.congr #[h, ← mkAppOptM left #[none, some b']])
    if lit? b' == some 0 then
      return some (a', ← mkAppM ``Word32.Low.congr #[h, ← mkAppOptM right #[none, some a']])
    if a' == a && b' == b then return none
    return some (← mkAppM op #[a', b'], h)
  if let some n := lit? e then
    if n < 2^k then return none
    return some (toExpr (BitVec.ofNat 32 (n % 2^k)), ← mkExpectedTypeHint
      (← mkAppM ``Word32.Low.lit #[le, mkNatLit n])
      (mkApp3 (mkConst ``Word32.Low) K e (toExpr (BitVec.ofNat 32 (n % 2^k)))))
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    two ``HAdd.hAdd ``Word32.Low.add ``BitVec.zero_add ``BitVec.add_zero #[le] a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    two ``HSub.hSub ``Word32.Low.sub .anonymous ``BitVec.sub_zero #[le] a b
  | (``HOr.hOr, #[_, _, _, _, a, b]) =>
    two ``HOr.hOr ``Word32.Low.or ``BitVec.zero_or ``BitVec.or_zero #[] a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) =>
    two ``HXor.hXor ``Word32.Low.xor ``BitVec.zero_xor ``BitVec.xor_zero #[] a b
  | (``HAnd.hAnd, #[_, _, _, _, a, m]) => do
    let some n := lit? m | return none
    let mod ← mkAppM ``HMod.hMod #[mkNatLit n, twoTo k]
    if n % 2^k = 2^k - 1 then
      let (a', ha) ← sure a
      let h ← withM ``Word32.Low.mask_keep n #[le,
        ← sameNat mod (← mkAppM ``HSub.hSub #[twoTo k, mkNatLit 1]), a]
      return some (a', ← mkAppM ``Word32.Low.trans #[h, ha])
    if n % 2^k = 0 then
      return some (zero, ← withM ``Word32.Low.mask_zero n #[le, ← sameNat mod (mkNatLit 0), a])
    let some (a', ha) ← low k a | return none
    return some (← mkAppM ``HAnd.hAnd #[a', m],
      ← mkAppM ``Word32.Low.and #[ha, mkApp2 (mkConst ``Word32.Low.refl) K m])
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, n]) => do
    let some n := n.nat? | return none
    if k ≤ n then
      return some (zero, ← mkAppM ``Word32.Low.shl_zero #[le, ← compare ``LE.le k n, a])
    let some (a', ha) ← low k a | return none
    return some (← mkAppM ``HShiftLeft.hShiftLeft #[a', mkNatLit n],
      ← mkAppM ``Word32.Low.shl #[le, mkNatLit n, ha])
  | _ => return none

/-- A mask of the last bits. -/
simproc_decl lowMask ((_ : BitVec _) &&& (BitVec.ofNat _ _)) := fun e => do
  let (``HAnd.hAnd, #[ty, _, _, _, a, m']) := e.getAppFnArgs | return .continue
  let some m := lit? m' | return .continue
  let some k := log? (m+1) | return .continue
  if a.hasLooseBVars || k = 0 || k ≥ 32 || (lit? a).isSome then return .continue
  unless (← whnfR ty).appArg!.nat? == some 32 do return .continue
  let mask ← sameNat (mkNatLit m) (← mkAppM ``HSub.hSub #[twoTo k, mkNatLit 1])
  if k ≠ 31 then
    if let some (h, _, u) ← find (within a) then
      if u ≤ m then
        let h ← withM ``Word32.mask_drop m #[h, mkNatLit k, mask, ← compare ``LE.le u m]
        return .visit { expr := a, proof? := h }
    if let (``HAdd.hAdd, #[_, _, _, _, x, c]) := a.getAppFnArgs then
      if let some c := lit? c then
        if let some (h, l, u) ← find (within x) then
          let c' := c % 2^k
          let d := 2^k - c'
          if c = c' && c ≠ 0 && d ≤ l && u < 2^k + d then
            let h ← withAll ``Word32.mask_sub [(`m, m), (`c, c), (`d, d)]
              #[h, mkNatLit k, ← compare ``LE.le k 32, mask,
              ← sameNat (← mkAppM ``HAdd.hAdd #[mkNatLit c, mkNatLit d]) (twoTo k), ← compare
                ``LE.le d l,
              ← mkDecideProof (← mkAppM ``LT.lt
                #[mkNatLit u, ← mkAppM ``HAdd.hAdd #[twoTo k, mkNatLit d]])]
            let r ← mkAppM ``HSub.hSub #[x, toExpr (BitVec.ofNat 32 d)]
            return .visit { expr := r, proof? := h }
  let some (b, h) ← low k a | return .continue
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[b, m']
                  proof? := ← withM ``Word32.Low.masked m #[h, ← compare ``LE.le k 32, mask] }

/-- A shift to the left loses the first bits. -/
simproc_decl lowTop ((_ : BitVec _) <<< (_ : Nat)) := fun e => do
  let (``HShiftLeft.hShiftLeft, #[ty, _, _, _, a, n']) := e.getAppFnArgs | return .continue
  let some n := n'.nat? | return .continue
  unless 0 < n && n < 32 && !a.hasLooseBVars && (lit? a).isNone do return .continue
  unless (← whnfR ty).appArg!.nat? == some 32 do return .continue
  let some (b, h) ← low (32-n) a | return .continue
  let s ← sameNat (← mkAppM ``HAdd.hAdd #[mkNatLit (32-n), n']) (mkNatLit 32)
  let r ← mkAppM ``HShiftLeft.hShiftLeft #[b, n']
  return .visit { expr := r, proof? := ← mkAppM ``Word32.Low.top #[h, s] }

/-- The amount of a shift that is small. -/
simproc_decl amount (BitVec.toNat _ % _) := fun e => do
  let (``HMod.hMod, #[_, _, _, _, a, n']) := e.getAppFnArgs | return .continue
  let some n := n'.nat? | return .continue
  let (``BitVec.toNat, #[w, x]) := a.getAppFnArgs | return .continue
  unless w.nat? == some 32 && !x.hasLooseBVars do return .continue
  let some (h, _, u) ← find (within x) | return .continue
  unless u < n do return .continue
  let h ← mkAppM ``Word32.amount_small #[h, ← compare ``LT.lt u n]
  return .visit { expr := a, proof? := ← mkExpectedTypeHint h (← mkEq e a) }

/-- An arithmetic shift of a word that is not negative. -/
simproc_decl sarShift (BitVec.sshiftRight _ _) := fun e => do
  let #[w, a, k] := e.getAppArgs | return .continue
  unless w.nat? == some 32 && !e.hasLooseBVars && (lit? a).isNone do return .continue
  let some (h, _, u) ← find (within a) | return .continue
  unless u < 2^31 do return .continue
  let h ← mkAppM ``Word32.sar_small #[h, ← compare ``LT.lt u (2^31), k]
  return .visit { expr := ← mkAppM ``HShiftRight.hShiftRight #[a, k], proof? := h }

/-- The overflow of a sum, where the bounds show that there is none. -/
simproc_decl noOver (addOver _ _ _) := fun e => do
  let #[w, a, b, r] := e.getAppArgs | return .continue
  unless w.nat? == some 32 && !e.hasLooseBVars do return .continue
  let some ((ha, x, y), (hb, u, v)) ← find do
      let p ← signed a
      let q ← signed b
      return some (p, q) | return .continue
  unless -2147483648 ≤ x + u && y + v < 2147483648 do return .continue
  let s ← Simp.simp (← mkAppM ``HAdd.hAdd #[a, b])
  unless s.expr == r do return .continue
  let h ← mkAppOptM ``Word32.addOver_no
    #[some a, some b, none, none, none, none, some r, some ha, some hb]
  let .forallE _ p t _ ← inferType h | return .continue
  let .forallE _ q _ _ := t | return .continue
  return .done { expr := mkConst ``Bool.false
                 proof? := mkApp3 h (← mkDecideProof p) (← mkDecideProof q) (← s.getProof) }

/-- A test of the exponent in its place, as one of the exponent. -/
simproc_decl exponentUlt (BitVec.ult (_ &&& 0x7f800000#32) (BitVec.ofNat _ _)) := fun e => do
  let #[_, x, c] := e.getAppArgs | return .continue
  let (``HAnd.hAnd, #[_, _, _, _, a, _]) := x.getAppFnArgs | return .continue
  let some c := lit? c | return .continue
  let d := (c + 2^23 - 1) / 2^23
  let lt (a b : Expr) := do mkDecideProof (← mkAppM ``LT.lt #[a, b])
  let scaled ← mkAppM ``HMul.hMul #[mkNatLit d, twoTo 23]
  let h ← withAll ``Word32.exponent_ult [(`c, c), (`d, d)] #[a, ← lt (mkNatLit c) (twoTo 32),
    ← lt scaled (← mkAppM ``HAdd.hAdd #[mkNatLit c, twoTo 23]),
    ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit c, scaled]), ← lt (mkNatLit d) (twoTo 32)]
  let some (_, _, r) := (← inferType h).eq? | return .continue
  return .visit { expr := r, proof? := h }

/-- A field of a word that is rounded to fewer bits. -/
simproc_decl fieldShift (((_ : BitVec _) + (BitVec.ofNat _ _)) >>> (_ : Nat)) := fun e => do
  let (``HShiftRight.hShiftRight, #[_, _, _, _, s, k]) := e.getAppFnArgs | return .continue
  let (``HAdd.hAdd, #[_, _, _, _, f, c]) := s.getAppFnArgs | return .continue
  let (``HAnd.hAnd, #[_, _, _, _, x, m]) := f.getAppFnArgs | return .continue
  let (``HShiftRight.hShiftRight, #[_, _, _, _, a, n]) := x.getAppFnArgs | return .continue
  let (some c, some m, some n, some k) := (lit? c, lit? m, n.nat?, k.nat?) | return .continue
  let some j := log? (m+1) | return .continue
  unless n + j ≤ 31 && c < 2^(31-n) && n ≠ 0 do return .continue
  let h ← mkAppM ``Word32.field_shift #[a, mkNatLit n, mkNatLit j, mkNatLit c, mkNatLit k,
    ← compare ``LE.le (n+j) 31, ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit c,
      ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit (31-n)]])]
  let f ← mkAppM ``HAnd.hAnd #[a, toExpr (BitVec.ofNat 32 (2^(n+j) - 1))]
  let r ← mkAppM ``HShiftRight.hShiftRight
    #[← mkAppM ``HAdd.hAdd #[f, toExpr (BitVec.ofNat 32 (c * 2^n))], mkNatLit (n+k)]
  return .visit { expr := r, proof? := ← mkExpectedTypeHint h (← mkEq e r) }

end Cases

end AsIf.Machine
