import Lean
import AsIf.TPU.HLO.Shapes
import AsIf.TPU.HLO.Wide
import AsIf.Math64.Limbs

/-!
From the text of a function to its Lean definition.

`hlo_lift` reads a text, runs it on variables, and brings both the results and the definition from
`Source` to one normal form. The normal form is made of words of 32 and 64 bits and of Booleans, and
is reached by the steps that kernels/tpu/math64_hlo.py takes. Nothing here is trusted: each step has
a proof, and the kernel checks it.

For the function `f` of the text in the namespace `M`, with the text `M.f.text`:
- `M.f.code` is the function that was read, and `M.f.read` proves that,
- `M.f.o0`, `M.f.o1`, ... are the results as functions of the words of the arguments. A result that
  is a constant has no definition of its own,
- `M.f.Spec I` says that the calls `I` give these results for `f`,
- `M.f.run` proves that the code computes them, from the `Spec` of each function that it calls,
- `M.f.eq` proves that the Lean definition `f` has these results.
-/

namespace AsIf.TPU.HLO

/-! ## Rules for tables and counters -/

theorem getD_tab {n : Nat} {t : List (BitVec n)} {l : List Nat} (h : t = l.map (BitVec.ofNat n))
    (i : Nat) : t.getD i 0#n = tab n l i := by
  subst h
  exact map_getD l i

/-- An element of a table with rows as the text reads it, with both indices in range or 0. -/
theorem cell_inside {v w r n : Nat} {E : Free} {l : List Nat} (h : (Nat.blt r (2^w) &&
    Nat.blt n (2^w) && Nat.ble (r*n) (2^w) && Nat.ble (r*n) l.length) = true) (i j : BitVec w) :
    cond (BitVec.ult i (BitVec.ofNat w r) && BitVec.ult j (BitVec.ofNat w n))
      (element E v l (i * BitVec.ofNat w n + j).toNat) 0#v =
    cond (BitVec.ult i (BitVec.ofNat w r) && BitVec.ult j (BitVec.ofNat w n))
      (tab v l (i * BitVec.ofNat w n + j).toNat) 0#v := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, ← Bool.decide_and]
  by_cases c : i.toNat < r ∧ j.toNat < n
  · have a : i.toNat*n + j.toNat < r*n := by
      have := Nat.mul_le_mul_right n (show i.toNat + 1 ≤ r from c.1)
      rw [Nat.add_mul] at this
      omega
    have e : (i * BitVec.ofNat w n + j).toNat = i.toNat*n + j.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
        Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, e]
    exact element_inside (m := l.length) (c := true) (Nat.beq_refl _)
      (decide_eq_true (by omega)).symm
  · rw [decide_eq_false c, Bool.cond_false, Bool.cond_false]

theorem cell_tab {v w n : Nat} {T : List (List (BitVec v))} {L : List (List Nat)} {l : List Nat}
    (hT : T = L.map (List.map (BitVec.ofNat v))) (hl : l = flat n L)
    (hn : L.all (fun r => Nat.ble r.length n) = true)
    (hw : (Nat.blt L.length (2^w) && Nat.blt n (2^w) && Nat.ble (L.length * n) (2^w)) = true)
    (i j : BitVec w) : (T.getD i.toNat []).getD j.toNat 0#v =
      cond (BitVec.ult i (BitVec.ofNat w L.length) && BitVec.ult j (BitVec.ofNat w n))
        (tab v l (i * BitVec.ofNat w n + j).toNat) 0#v := by
  rw [cell_flat (E := ⟨fun _ x => x, fun _ x => x, fun n _ _ => 0#n⟩) hT hl hn hw]
  refine cell_inside ?_ i j
  rw [hw, Bool.true_and, hl, flat_length fun r m => Nat.le_of_ble_eq_true (List.all_eq_true.mp hn r m)]
  exact Nat.ble_eq.mpr (Nat.le_refl _)

theorem column_nat {v : Nat} {T : List (List (BitVec v))} {L : List (List Nat)} {l : List Nat}
    (hT : T = L.map (List.map (BitVec.ofNat v))) (j : Nat) (hl : l = L.map (·.getD j 0))
    (i : Nat) : (T.getD i []).getD j 0#v = tab v l i := by
  subst hT hl
  rw [rows_getD]
  unfold tab
  congr 1
  rw [List.getD_eq_getElem?_getD (l := L), List.getD_eq_getElem?_getD (l := L.map _),
    List.getElem?_map]
  cases L[i]? <;> rfl

theorem count_wide {v w n : Nat} (h : n < 2^w) :
    BitVec.setWidth v (BitVec.ofNat w n) = BitVec.ofNat v n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem count_toNat {w n : Nat} (h : n < 2^w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem count_add (w x y : Nat) : BitVec.ofNat w x + BitVec.ofNat w y = BitVec.ofNat w (x + y) :=
  (BitVec.ofNat_add x y).symm

theorem count_mul (w x y : Nat) : BitVec.ofNat w x * BitVec.ofNat w y = BitVec.ofNat w (x * y) :=
  (BitVec.ofNat_mul x y).symm

theorem word_lt {w a b : Nat} {x y : BitVec w} (ha : a = x.toNat) (hb : b = y.toNat) :
    Nat.blt a b = BitVec.ult x y := by
  subst ha hb
  rw [BitVec.ult_eq_decide]
  exact Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])

theorem sum_word {w a b : Nat} {x y : BitVec w} (ha : a = x.toNat) (hb : b = y.toNat)
    (h : a + b < 2^w) : a + b = (x + y).toNat := by
  subst ha hb
  exact (BitVec.toNat_add_of_lt h).symm

theorem quotient_bound (w k m : Nat) (h : Nat.ble ((2^w - 1) / (k % 2^w)) m = true) (x : BitVec w) :
    (x / BitVec.ofNat w k).toNat ≤ m := by
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.div_le_div_right (by have := x.isLt; omega)) (Nat.le_of_ble_eq_true h)

theorem opt_getD {α : Type} (b : Bool) (v d : α) : (opt b v).getD d = cond b v d := by
  cases b <;> rfl

namespace Lift
open Lean Meta Elab Command

/-! ## Values in normal form -/

inductive V where
  | word (w : Nat) (e : Expr)
  /-- 128 bits -/
  | wide (h l : Expr)
  | flag (e : Expr)
  | nat (e : Expr)
  /-- A constructor with its parameters, and the fields. -/
  | mk (f : Expr) (l : Array V)
  | opt (type f : Expr) (v : V)
  | none (type : Expr)
  | list (type : Expr) (l : Array V)
  /-- A function or a table. -/
  | other (e : Expr)
  deriving Inhabited

/-- A value, and a proof that the term equals it, if that takes more than unfolding. -/
structure R where
  v : V
  pf : Option Expr := Option.none
  deriving Inhabited

def one : Level := .one
def natE (n : Nat) : Expr := mkNatLit n
def bits (w : Nat) : Expr := mkApp (mkConst ``BitVec) (natE w)
def boolT : Expr := mkConst ``Bool
def natT : Expr := mkConst ``Nat
def wordE (w k : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (natE w) (natE (k % 2^w))
def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
def pairE (h l : Expr) : Expr := mkApp2 (mkConst ``pair) h l
def listE (type : Expr) (l : Array Expr) : Expr :=
  l.foldr (init := mkApp (.const ``List.nil [.zero]) type) fun x r =>
    mkApp3 (.const ``List.cons [.zero]) type x r

partial def V.expr : V → Expr
  | .word _ e | .flag e | .nat e | .other e => e
  | .wide h l => pairE h l
  | .mk f l => mkAppN f (l.map V.expr)
  | .opt t f v => mkApp3 (mkConst ``AsIf.TPU.HLO.opt) t f v.expr
  | .none t => mkApp (.const ``Option.none [.zero]) t
  | .list t l => listE t (l.map V.expr)

/-- The words of a value with their types, in the order of the text. -/
partial def V.leaves : V → Except String (Array (Expr × Expr))
  | .word w e => .ok #[(bits w, e)]
  | .wide h l => .ok #[(bits 64, h), (bits 64, l)]
  | .flag e => .ok #[(boolT, e)]
  | .mk _ l | .list _ l => do return (← l.mapM V.leaves).flatten
  | .opt _ f v => do return #[(boolT, f)] ++ (← v.leaves)
  | .nat e | .other e => .error s!"no words in {e}"
  | .none t => .error s!"no words in none of {t}"

/-- The same shape with other words. -/
partial def V.like (v : V) : StateM (List Expr) V := do
  let next : StateM (List Expr) Expr := modifyGet fun
    | [] => (default, [])
    | x :: l => (x, l)
  match v with
  | .word w _ => return .word w (← next)
  | .wide .. => do
    let h ← next
    return .wide h (← next)
  | .flag _ => return .flag (← next)
  | .mk f l => return .mk f (← l.mapM V.like)
  | .list t l => return .list t (← l.mapM V.like)
  | .opt t _ v => do
    let f ← next
    return .opt t f (← v.like)
  | v => return v

def V.fill (v : V) (l : Array Expr) : V := (v.like l.toList).run.1

/-- Nested pairs for the state of a loop. -/
def tupleT (l : Array Expr) : Expr :=
  if l.isEmpty then mkConst ``Unit else
  l.pop.foldr (init := l.back!) fun x r => mkApp2 (.const ``Prod [.zero, .zero]) x r

def tupleE (l : Array (Expr × Expr)) : Expr :=
  if l.isEmpty then mkConst ``Unit.unit else
  (l.pop.foldr (init := l.back!) fun (t, x) (u, y) =>
    (mkApp2 (.const ``Prod [.zero, .zero]) t u,
      mkApp4 (.const ``Prod.mk [.zero, .zero]) t u x y)).2

/-- The `n` parts of nested pairs. -/
def parts (n : Nat) (x : Expr) : Array Expr := Id.run do
  let mut r := #[]
  let mut x := x
  for i in [0:n] do
    if i + 1 = n then r := r.push x
    else
      r := r.push (.proj ``Prod 0 x)
      x := .proj ``Prod 1 x
  return r

/-! ## The state of the translation -/

structure Ctx where
  /-- The namespace of the module. -/
  space : Name
  /-- A counter of a loop, the proof that it is below a number, and this number. -/
  counters : Array (Expr × Expr × Nat) := #[]
  /-- The tables of the text of this function. -/
  tables : Array (List Nat × Name) := #[]

structure State where
  cache : Std.HashMap Expr R := {}
  heads : Std.HashMap (Name × Nat) Expr := {}
  /-- The numbers in a table of Lean, by rows. -/
  rows : Std.HashMap Expr (Array (Array Nat)) := {}

abbrev M := ReaderT Ctx (StateRefT State MetaM)

/-- A word that is in normal form. -/
def remember (v : V) : M Unit := do
  let go (e : Expr) (v : V) : M Unit := modify fun s => { s with cache := s.cache.insert e ⟨v, none⟩ }
  match v with
  | .word _ e | .flag e | .nat e => go e v
  | .wide h l => go h (.word 64 h); go l (.word 64 l)
  | _ => pure ()

partial def rememberAll (v : V) : M Unit := do
  match v with
  | .mk _ l | .list _ l => l.forM rememberAll
  | .opt _ f v => remember (.flag f); rememberAll v
  | v => remember v

/-- Words of `w` bits, or Booleans for `w = 1`, or natural numbers for `w = 0`. -/
def typeOf : Nat → Expr
  | 0 => natT
  | 1 => boolT
  | w => bits w

/-- The function `n` for two operands of type `typeOf w`, with its instances. -/
def head (n : Name) (w : Nat) : M Expr := do
  if let some e := (← get).heads[(n, w)]? then return e
  let count := n == ``HShiftLeft.hShiftLeft || n == ``HShiftRight.hShiftRight
  let e ← withLocalDeclD `x (typeOf w) fun x =>
    withLocalDeclD `y (if count then natT else typeOf w) fun y => do
      if n == ``Complement.complement then
        return (← instantiateMVars (← mkAppM n #[x])).appFn!
      return (← instantiateMVars (← mkAppM n #[x, y])).appFn!.appFn!
  modify fun s => { s with heads := s.heads.insert (n, w) e }
  return e

def app2 (n : Name) (w : Nat) (x y : Expr) : M Expr := return mkApp2 (← head n w) x y
def condE (t c a b : Expr) : Expr := mkApp4 (.const ``cond [one]) t c a b

/-! ## Proofs -/

def refl (t x : Expr) : Expr := mkApp2 (.const ``Eq.refl [one]) t x

/-- `a = c` from `a = b` and `b = c`. -/
def trans (t a b c : Expr) : Option Expr → Option Expr → Option Expr
  | none, q => q
  | p, none => p
  | some p, some q => mkAppN (.const ``Eq.trans [one]) #[t, a, b, c, p, q]

/-- `cond true a b = a` or `cond false a b = b`. The kernel would unfold `a` before `cond`. -/
def pick (t : Expr) (k : Bool) (a b : Expr) : Expr :=
  mkApp3 (.const (if k then ``Bool.cond_true else ``Bool.cond_false) [one]) t a b

/-- A step from `a` to `b`, and what `b` is. -/
def R.after (r : R) (t a b : Expr) (p : Option Expr) : R :=
  { r with pf := trans t a b r.v.expr p r.pf }

/-- `f a₁ … aₙ = f b₁ … bₙ`. -/
def congrs (f : Expr) (xs : Array Expr) (rs : Array R) : MetaM (Option Expr) := do
  if rs.all (·.pf.isNone) then return none
  let mut t ← inferType f
  let mut g := f
  let mut h := f
  let mut pf : Option Expr := none
  for x in xs, r in rs do
    let .forallE _ d b _ ← whnf t | throwError "no function: {f}"
    let y := r.v.expr
    pf := match pf, r.pf with
      | none, none => none
      | none, some p => some <| mkAppN (.const ``congrArg [one, one]) #[d, b, x, y, g, p]
      | some q, none =>
        some <| mkAppN (.const ``congrFun [one, one]) #[d, .lam `x d b .default, g, h, q, y]
      | some q, some p => some <| mkAppN (.const ``congr [one, one]) #[d, b, g, h, x, y, q, p]
    g := mkApp g x
    h := mkApp h y
    t := b
  return pf

/-! ## Constants -/

def natOf (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => e.nat?

/-- The number of a constant word. -/
def constOf (e : Expr) : Option Nat :=
  if e.isAppOfArity ``BitVec.ofNat 2 then natOf e.appArg! else none

def flagOf (e : Expr) : Option Bool :=
  if e.isConstOf ``Bool.true then some true else if e.isConstOf ``Bool.false then some false else none

/-- The operations on constants, as numbers. -/
def fold (n : Name) (w x y : Nat) : Option Nat :=
  let s (v : Nat) : Int := if v < 2^(w-1) then v else (v : Int) - 2^w
  let b (c : Bool) : Option Nat := some (if c then 1 else 0)
  match n with
  | ``HAdd.hAdd => some ((x + y) % 2^w)
  | ``HSub.hSub => some ((x + 2^w - y) % 2^w)
  | ``HMul.hMul => some (x * y % 2^w)
  | ``HDiv.hDiv => some (x / y)
  | ``HMod.hMod => some (x % y)
  | ``HAnd.hAnd => some (x &&& y)
  | ``HOr.hOr => some (x ||| y)
  | ``HXor.hXor => some (x ^^^ y)
  | ``HShiftLeft.hShiftLeft => if y ≤ 128 then some ((x <<< y) % 2^w) else none
  | ``HShiftRight.hShiftRight => some (x >>> y)
  | ``BEq.beq => b (x == y)
  | ``bne => b (x != y)
  | ``BitVec.ult => b (x < y)
  | ``BitVec.ule => b (x ≤ y)
  | ``BitVec.slt => b (s x < s y)
  | ``BitVec.sle => b (s x ≤ s y)
  | _ => none

def comparisons : List Name := [``BEq.beq, ``bne, ``BitVec.ult, ``BitVec.ule, ``BitVec.slt, ``BitVec.sle]

/-! ## `cond` on values -/

/-- `cond c (f x₁ … xₙ) (f y₁ … yₙ) = f z₁ … zₙ` -/
def mergeArgs (c f : Expr) (xs ys zs : Array Expr) (ps : Array (Option Expr)) : MetaM Expr := do
  let mut t ← inferType f
  let mut (F, G, H) := (f, f, f)
  let mut pf := mkApp3 (mkConst ``cond_same) t c f
  for i in [0:xs.size] do
    let .forallE _ d b _ ← whnf t | throwError "no function: {f}"
    let (x, y, z) := (xs[i]!, ys[i]!, zs[i]!)
    let u := .forallE `x d b .default
    let p := ps[i]!.getD (refl d z)
    let step := mkAppN (mkConst ``cond_app) #[d, b, c, F, G, x, y]
    let cg := mkAppN (.const ``congr [one, one]) #[d, b, condE u c F G, H, condE d c x y, z, pf, p]
    let next := mkApp H z
    pf := mkAppN (.const ``Eq.trans [one]) #[b, condE b c (mkApp F x) (mkApp G y),
      mkApp (condE u c F G) (condE d c x y), next, step, cg]
    F := mkApp F x
    G := mkApp G y
    H := next
    t := b
  return pf

/-- `cond c a b` for a condition that is no constant. -/
partial def merge (c : Expr) (a b : V) : M (V × Option Expr) := do
  let leaf (t x y : Expr) (f : Expr → V) : M (V × Option Expr) := do
    if x == y then return (f x, mkApp3 (mkConst ``cond_same) t c x)
    let e := condE t c x y
    remember (f e)
    return (f e, none)
  let fields (f : Expr) (l m : Array V) (g : Array V → V) : M (V × Option Expr) := do
    unless l.size = m.size do throwError "branches of different shapes"
    let r ← (l.zip m).mapM fun (x, y) => merge c x y
    let v := g (r.map (·.1))
    return (v, ← mergeArgs c f (l.map V.expr) (m.map V.expr) (r.map (·.1.expr)) (r.map (·.2)))
  match a, b with
  | .word w x, .word _ y => leaf (bits w) x y (.word w)
  | .flag x, .flag y => leaf boolT x y .flag
  | .nat x, .nat y => if x == y then leaf natT x y .nat else throwError "a count that depends on the lane"
  | .wide h l, .wide h' l' =>
    fields (mkConst ``pair) #[.word 64 h, .word 64 l] #[.word 64 h', .word 64 l']
      fun r => .wide r[0]!.expr r[1]!.expr
  | .mk f l, .mk _ m => fields f l m (.mk f)
  | .opt t f v, .opt _ g w =>
    fields (mkApp (mkConst ``AsIf.TPU.HLO.opt) t) #[.flag f, v] #[.flag g, w] fun r => .opt t r[0]!.expr r[1]!
  | .none t, .none _ => return (a, mkApp3 (mkConst ``cond_same) (mkApp (.const ``Option [.zero]) t) c a.expr)
  | .none t, .opt _ g v => flagged t (mkAppN (mkConst ``none_opt) #[t, c, g, v.expr]) (boolE false) g v
  | .opt t f v, .none _ => flagged t (mkAppN (mkConst ``opt_none) #[t, c, f, v.expr]) f (boolE false) v
  | .list t l, .list _ m =>
    unless l.size = m.size do throwError "lists of different lengths"
    if l.isEmpty then return (a, mkApp3 (mkConst ``cond_same) (mkApp (.const ``List [.zero]) t) c a.expr)
    fields (mkApp (.const ``List.cons [.zero]) t) #[l[0]!, .list t (l.extract 1 l.size)]
      #[m[0]!, .list t (m.extract 1 m.size)] fun
        | #[x, .list _ r] => .list t (#[x] ++ r)
        | _ => default
  | _, _ => throwError "branches of different shapes: {a.expr} and {b.expr}"
where
  /-- One of the options is `none`. -/
  flagged (t p f g : Expr) (v : V) : M (V × Option Expr) := do
    let (h, q) ← merge c (.flag f) (.flag g)
    let r := V.opt t h.expr v
    let T := mkApp (.const ``Option [.zero]) t
    let mid := mkApp3 (mkConst ``AsIf.TPU.HLO.opt) t (condE boolT c f g) v.expr
    let q := q.map fun q => mkAppN (.const ``congrArg [one, one]) #[boolT, T, condE boolT c f g, h.expr,
      .lam `x boolT (mkApp3 (mkConst ``AsIf.TPU.HLO.opt) t (.bvar 0) v.expr) .default, q]
    -- `trans` needs both sides only for the kernel to compare them.
    let lhs := condE T c (if f == boolE false then (V.none t).expr else mkApp3 (mkConst ``AsIf.TPU.HLO.opt) t f v.expr)
      (if f == boolE false then mkApp3 (mkConst ``AsIf.TPU.HLO.opt) t g v.expr else (V.none t).expr)
    return (r, trans T lhs mid r.expr (some p) q)

/-! ## Terms -/

/-- What the name of an operation of C is in the text. -/
def operations : List (Name × String) := [
  (``Math64.dadd, "soft_add"), (``Math64.dsub, "soft_sub"), (``Math64.dmul, "soft_mul"),
  (``Math64.ddiv, "soft_div"), (``Math64.dfma, "soft_fma"), (``Math64.dsqrt, "soft_sqrt"),
  (``Math64.dlt, "soft_lt"), (``Math64.dle, "soft_le"), (``Math64.deq, "soft_eq"),
  (``Math64.drint, "soft_rint"), (``Math64.d2i64, "soft_to_i64"), (``Math64.d2i32, "soft_to_i32"),
  (``Math64.i64d, "soft_of_i64"), (``Math64.u64d, "soft_of_u64"), (``Math64.i32d, "soft_of_i32"),
  (``Math64.u32d, "soft_of_u32"), (``Math64.f2d, "soft_widen"), (``Math64.d2f, "soft_narrow"),
  (``MathCore.fadd, "soft32_add"), (``MathCore.fsub, "soft32_sub"), (``MathCore.fmul, "soft32_mul"),
  (``MathCore.fdiv, "soft32_div"), (``MathCore.fmaf, "soft32_fma"), (``MathCore.sqrtf, "soft32_sqrt"),
  (``MathCore.flt, "soft32_lt"), (``MathCore.fle, "soft32_le"), (``MathCore.feq, "soft32_eq"),
  (``MathCore.rintf, "soft32_rint"), (``MathCore.floorf, "soft32_floor"),
  (``MathCore.toInt, "soft32_to_i32"), (``MathCore.ofInt, "soft32_of_i32"),
  (``MathCore.ofUInt, "soft32_of_u32")]

/-- A value that is in normal form. -/
partial def reify (e : Expr) : M V := do
  if let some r := (← get).cache[e]? then return r.v
  let f := e.getAppFn
  let a := e.getAppArgs
  let base : M V := do
    let t ← whnfR (← inferType e)
    if t.isAppOfArity ``BitVec 1 then
      match natOf (← whnfR t.appArg!) with
      | some w => return .word w e
      | none => throwError "a word of unknown width: {e}"
    if t.isConstOf ``Bool then return .flag e
    if t.isConstOf ``Nat then return .nat e
    return .other e
  let v ← do
    match f.constName?, a with
    | some ``pair, #[h, l] => return .wide h l
    | some ``opt, #[t, f, v] => return .opt t f (← reify v)
    | some ``Option.none, #[t] => return .none t
    | some ``List.nil, #[t] => return .list t #[]
    | some ``List.cons, #[t, x, l] => match ← reify l with
      | .list _ l => return .list t (#[← reify x] ++ l)
      | _ => throwError "a list with an open end"
    | some n, _ =>
      if let some (.ctorInfo c) := (← getEnv).find? n then
        if isStructure (← getEnv) c.induct && c.induct != ``BitVec then
          return .mk (mkAppN f (a.extract 0 c.numParams)) (← (a.extract c.numParams a.size).mapM reify)
      base
    | _, _ => base
  rememberAll v
  return v

def word (r : R) : M (Nat × Expr) := do
  match r.v with
  | .word w e => return (w, e)
  | v => throwError "no word: {v.expr}"

/-- The quotients by a constant in a term: the width, the divisor and the term. -/
partial def quotients (e : Expr) (r : Array (Nat × Nat × Expr)) : Array (Nat × Nat × Expr) :=
  match e.getAppFnArgs with
  | (``HDiv.hDiv, #[_, _, _, _, x, c]) => match c.getAppFnArgs with
    | (``BitVec.ofNat, #[w, k]) => match natOf w, natOf k with
      | some w, some k => if r.any (·.2.2 == e) then r else quotients x (r.push (w, k, e))
      | _, _ => r
    | _ => r
  | (_, a) => a.foldl (fun r x => quotients x r) r

/-- The largest value of a natural number, and a proof if it has a counter. -/
partial def bound (e : Expr) : M Nat := do
  if let some n := natOf e then return n
  for (k, _, n) in (← read).counters do if e == k then return n - 1
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => return (← bound x) + (← bound y)
  | (``HMul.hMul, #[_, _, _, _, x, y]) => return (← bound x) * (← bound y)
  | (``BitVec.toNat, #[w, _]) => return 2^(natOf w).get! - 1
  | _ => throwError "no bound of {e}"

mutual

/-- The normal form of a term. -/
partial def eval (e : Expr) : M R := do
  if let some r := (← get).cache[e]? then return r
  let r ← withIncRecDepth <| go e
  rememberAll r.v
  modify fun s => { s with cache := s.cache.insert e r }
  return r

partial def go (e : Expr) : M R := do
  match e with
  | .mdata _ e => eval e
  | .letE _ _ v b _ => eval (b.instantiate1 v)
  | .proj _ i x => field e i x (← eval x)
  | .lam .. => return ⟨.other e, none⟩
  | .const .. | .app .. =>
    if e.isHeadBetaTarget then return ← eval e.headBeta
    match e.getAppFn with
    | .const n _ => term e n e.getAppFn e.getAppArgs
    | .proj .. => eval (← whnfCore e)
    | f => throwError "a call of {f}"
  | .lit _ => return ⟨.nat e, none⟩
  | e => return ⟨← reify e, none⟩

/-- The field `i` of the structure `x`. -/
partial def field (e : Expr) (i : Nat) (x : Expr) (r : R) : M R := do
  let .mk _ l := r.v | throwError "no structure: {r.v.expr}"
  let v := l[i]!
  let pf ← match r.pf with
    | none => pure none
    | some p =>
      let t ← inferType x
      let u ← inferType v.expr
      let f := if e.isProj then Expr.lam `x t (e.updateProj! (.bvar 0)) .default else e.appFn!
      pure <| some <| mkAppN (.const ``congrArg [one, one]) #[t, u, x, r.v.expr, f, p]
  return ⟨v, pf⟩

/-- An operation on words of `w` bits. -/
partial def binary (n : Name) (w : Nat) (x y : Expr) : M R := do
  let f ← head n w
  let rx ← eval x
  let ry ← eval y
  let pf ← congrs f #[x, y] #[rx, ry]
  let test := comparisons.contains n
  let mk (e : Expr) : V := if w = 0 && !test then .nat e else if w = 1 || test then .flag e else .word w e
  let (a, b) := (rx.v.expr, ry.v.expr)
  let e := mkApp2 f a b
  let num (e : Expr) : Option Nat :=
    if w = 0 then natOf e else if w = 1 then (flagOf e).map (cond · 1 0) else constOf e
  if w = 0 then
    if let (some x, some y) := (num a, num b) then
      let c := match n with
        | ``HAdd.hAdd => some (x + y)
        | ``HSub.hSub => some (x - y)
        | ``HMul.hMul => some (x * y)
        | ``HDiv.hDiv => some (x / y)
        | ``HMod.hMod => some (x % y)
        | _ => none
      if let some c := c then return ⟨.nat (natE c), pf⟩
      if let some c := fold n 0 x y then return ⟨.flag (boolE (c = 1)), pf⟩
    unless n == ``HAdd.hAdd || n == ``HMul.hMul do throwError "a count: {e}"
    return ⟨mk e, pf⟩
  if n == ``HAdd.hAdd || n == ``HMul.hMul then
    -- Counters of loops stay natural numbers.
    if let ((``BitVec.ofNat, #[_, i]), (``BitVec.ofNat, #[_, j])) := (a.getAppFnArgs, b.getAppFnArgs) then
      if (natOf i).isNone || (natOf j).isNone then
        let s ← eval (mkApp2 (← head n 0) i j)
        let e' := mkApp2 (mkConst ``BitVec.ofNat) (natE w) s.v.expr
        let th := if n == ``HAdd.hAdd then ``count_add else ``count_mul
        let q ← match s.pf with
          | none => pure none
          | some _ => throwError "a sum of counts: {e}"
        let _ : Option Expr := q
        return ⟨.word w e', trans (bits w) (mkApp2 f x y) e e' pf (some (mkApp3 (mkConst th) (natE w) i j))⟩
  if let (some x, some y) := (num a, num b) then
    if w > 1 || test then
      if let some c := fold n w x y then
        return ⟨if test then .flag (boolE (c = 1)) else .word w (wordE w c), pf⟩
  -- The divisor that replaces 0.
  if n == ``BEq.beq && constOf b == some 0 then
    if let (``cond, #[_, c, z, y']) := a.getAppFnArgs then
      if let (``BEq.beq, #[_, _, y₀, o]) := c.getAppFnArgs then
        if y₀ == y' && constOf o == some 0 && ((constOf z).getD 0) != 0 then
          let q := mkAppN (mkConst ``guard_false) #[natE w, y', z, refl boolT (boolE false)]
          return (R.mk (.flag (boolE false)) none).after boolT (mkApp2 f x y) e (pf) |> fun r =>
            { r with pf := trans boolT (mkApp2 f x y) e (boolE false) pf (some q) }
  return ⟨mk e, pf⟩

/-- An operation on 128-bit words that is a function `g` of the text. -/
partial def wide (g : String) (e f : Expr) (x y : Expr) : M R := do
  let rx ← eval x
  let ry ← eval y
  let pf ← congrs f #[x, y] #[rx, ry]
  let (.wide h l, .wide h' l') := (rx.v, ry.v) | throwError "no 128-bit words: {e}"
  rule e (mkApp2 f rx.v.expr ry.v.expr) pf ((← read).space ++ Name.mkSimple g ++ `op)
    (if g == "u64_mul_wide" then #[l, l'] else #[h, l, h', l']) false

/-- A step with the equation `n` for the words `l`. The other side is evaluated. -/
partial def rule (e e' : Expr) (pf : Option Expr) (n : Name) (l : Array Expr) (more := true) : M R := do
  let some i := (← getEnv).find? n | throwError "no theorem {n} for {e'}"
  let s ← instantiateForall i.type l
  let some (t, _, b) := s.eq? | throwError "no equation {n}"
  let r ← if more then eval b else pure ⟨← reify b, none⟩
  return ⟨r.v, trans t e e' r.v.expr pf (trans t e' b r.v.expr (some (mkAppN (mkConst n) l)) r.pf)⟩

/-- `cond c a b` -/
partial def choose (e t c a b : Expr) : M R := do
  let rc ← eval c
  let C := rc.v.expr
  if let some k := flagOf C then
    let r ← eval (if k then a else b)
    let p := rc.pf.map fun p => mkAppN (.const ``congrArg [one, one]) #[boolT, t, c, C,
      .lam `x boolT (condE t (.bvar 0) a b) .default, p]
    let next := if k then a else b
    return (r.after t (condE t C a b) next (some (pick t k a b))).after t e (condE t C a b) p
  if a.getAppFn.isConstOf ``element then
    -- An element of a table, if the index is below its length.
    let #[_, n, l, i] := a.getAppArgs | throwError "element"
    if let (``and, #[c₁, c₂]) := c.getAppFnArgs then
      let ((``BitVec.ult, #[w, x, r]), (``BitVec.ult, #[_, y, m])) := (c₁.getAppFnArgs, c₂.getAppFnArgs)
        | throwError "the test of two indices: {c}"
      let (some r, some m) := (constOf r, constOf m) | throwError "the length of a table"
      let th := mkAppN (mkConst ``cell_inside) #[n, w, natE r, natE m, a.getAppArgs[0]!, l,
        refl boolT (boolE true), x, y]
      let e' := condE t c (mkApp3 (mkConst ``tab) n l i) b
      return (← eval e').after t e e' (some th)
    let (``BitVec.ult, #[w, j, m]) := c.getAppFnArgs | throwError "the test of an index: {c}"
    let some m := constOf m | throwError "the length of a table"
    let E := a.getAppArgs[0]!
    let q := mkAppN (mkConst ``inside_word) #[w, l, n, E, j, natE m, refl boolT (boolE true)]
    let r ← table (natOf n).get! l i
    return r.after t e (mkApp3 (mkConst ``tab) n l i) (some q)
  let ra ← eval a
  let rb ← eval b
  let p ← congrs (mkApp (.const ``cond [one]) t) #[c, a, b] #[rc, ra, rb]
  let (v, q) ← merge C ra.v rb.v
  return ⟨v, trans t e (condE t C ra.v.expr rb.v.expr) v.expr p q⟩

/-- The element `i` of a table `l` of numbers, or 0. -/
partial def table (n : Nat) (l i : Expr) : M R := do
  let r ← eval i
  let f := mkApp2 (mkConst ``tab) (natE n) l
  let pf ← congrs f #[i] #[r]
  return ⟨.word n (mkApp f r.v.expr), pf⟩

/-- The natural number of a word in normal form. -/
partial def toNat (w : Nat) (x : Expr) : M R := do
  if let some k := constOf x then return ⟨.nat (natE k), none⟩
  let e := mkApp2 (mkConst ``BitVec.toNat) (natE w) x
  if let (``BitVec.setWidth, #[v, _, y]) := x.getAppFnArgs then
    if w = 64 && natOf v == some 32 then
      return ⟨.nat (mkApp2 (mkConst ``BitVec.toNat) (natE 32) y), some (mkApp (mkConst ``toNat_wide) y)⟩
  if let (``BitVec.ofNat, #[_, n]) := x.getAppFnArgs then
    if (← bound n) < 2^w then
      return ⟨.nat n, some (← small w n)⟩
  return ⟨.nat e, none⟩

/-- `n < 2^w` for a number with a bound. -/
partial def below (w : Nat) (n : Expr) : M Expr := do
  let goal ← mkAppM ``LT.lt #[n, ← mkAppM ``HPow.hPow #[natE 2, natE w]]
  let lt ← mkFreshExprMVar goal
  let mut g := lt.mvarId!
  for (_, h, _) in (← read).counters do
    g ← g.assert `h (← inferType h) h
    g := (← g.intro1).2
  for (v, k, x) in quotients n #[] do
    let h := mkAppN (mkConst ``quotient_bound) #[natE v, natE k, natE ((2^v - 1) / k),
      refl boolT (boolE true), x.getAppArgs[4]!]
    g ← g.assert `h (← inferType h) h
    g := (← g.intro1).2
  g.withContext do
    let (r, _) ← runTactic g (← `(tactic| omega))
    unless r.isEmpty do throwError "no bound: {goal}"
  instantiateMVars lt

/-- `(BitVec.ofNat w n).toNat = n` for a number with a bound. -/
partial def small (w : Nat) (n : Expr) : M Expr :=
  return mkApp3 (mkConst ``count_toNat) (natE w) n (← below w n)

/-- A natural number in normal form as a word `i` of `w` bits, and a proof of `n = i.toNat`. -/
partial def asWord (w : Nat) (n : Expr) : M (Expr × Option Expr) := do
  let eq (i : Expr) (p : Expr) : Expr :=
    mkApp4 (.const ``Eq.symm [one]) natT (mkApp2 (mkConst ``BitVec.toNat) (natE w) i) n p
  if let some k := natOf n then return (wordE w k, none)
  if let (``BitVec.toNat, #[v, x]) := n.getAppFnArgs then
    if natOf v == some w then return (x, none)
    if natOf v == some 32 && w = 64 then
      let i := mkApp3 (mkConst ``BitVec.setWidth) (natE 32) (natE 64) x
      return (i, some (eq i (mkApp (mkConst ``toNat_wide) x)))
    throwError "an index of {v} bits"
  if (n.find? (·.isAppOfArity ``BitVec.toNat 2)).isSome then
    if let (``HAdd.hAdd, #[_, _, _, _, a, b]) := n.getAppFnArgs then
      let (x, p) ← asWord w a
      let (y, q) ← asWord w b
      let i ← app2 ``HAdd.hAdd w x y
      return (i, some (mkAppN (mkConst ``sum_word) #[natE w, a, b, x, y, p.getD (refl natT a),
        q.getD (refl natT b), ← below w n]))
  let i := mkApp2 (mkConst ``BitVec.ofNat) (natE w) n
  return (i, some (eq i (← small w n)))

/-- The width of the word that the text has for a natural number. -/
partial def widthOf (n : Expr) : Nat :=
  if (n.find? fun x => x.isAppOfArity ``BitVec.toNat 2 && natOf x.appFn!.appArg! == some 64).isSome then 64
  else 32

/-- An application of the constant `n`. -/
partial def term (e : Expr) (n : Name) (f : Expr) (a : Array Expr) : M R := do
  let width (t : Expr) : M Nat := do
    let t ← whnfR t
    if t.isConstOf ``Bool then return 1
    if t.isConstOf ``Nat then return 0
    if t.isAppOfArity ``BitVec 1 then
      if let some w := natOf (← instantiateMVars t.appArg!) then return w
    throwError "an operation on {t}"
  match n, a with
  | ``cond, #[t, c, x, y] => choose e t c x y
  | ``Bool.true, _ | ``Bool.false, _ => return ⟨.flag e, none⟩
  | ``Unit.unit, _ | ``PUnit.unit, _ => return ⟨.other e, none⟩
  | ``OfNat.ofNat, #[t, k, _] =>
    let some k := natOf k | throwError "a number: {e}"
    match ← width t with
    | 0 => return ⟨.nat (natE k), none⟩
    | 128 => constant k
    | w => return ⟨.word w (wordE w k), none⟩
  | ``BitVec.ofNat, #[w, x] =>
    let some w := natOf w | throwError "a width: {e}"
    let r ← eval x
    if let some k := natOf r.v.expr then
      if w = 128 then return ← constant k
      return ⟨.word w (wordE w k), ← congrs (mkApp f (natE w)) #[x] #[r]⟩
    let pf ← congrs (mkApp f (natE w)) #[x] #[r]
    let e' := mkApp2 f (natE w) r.v.expr
    if let (``BitVec.toNat, #[v, y]) := r.v.expr.getAppFnArgs then
      return ← rule e e' pf ``ofNat_toNat' #[natE w, v, y]
    return ⟨.word w e', pf⟩
  | ``BitVec.toNat, #[_, x] =>
    let r ← eval x
    let (w, y) ← word r
    let pf ← congrs (mkApp f (natE w)) #[x] #[r]
    let s ← toNat w y
    return s.after natT e (mkApp2 f (natE w) y) pf
  | ``BitVec.setWidth, #[_, v, x] | ``BitVec.signExtend, #[_, v, x] =>
    let some v := natOf (← whnfR v) | throwError "a width: {e}"
    let r ← eval x
    match r.v with
    | .word w y => do
      let g := mkApp2 (mkConst n) (natE w) (natE v)
      let e' := mkApp g y
      let pf ← congrs g #[x] #[r]
      if v = w && n == ``BitVec.setWidth then return ← rule e e' pf ``setWidth_same #[natE w, y]
      if v = 128 && n == ``BitVec.setWidth then
        return ← rule e e' pf (if w = 32 then ``wide_pair32 else ``wide_pair) #[y]
      if let some k := constOf y then
        let k := if n == ``BitVec.signExtend && k ≥ 2^(w-1) then k + 2^v - 2^w else k
        return ⟨.word v (wordE v k), pf⟩
      if v = 128 then return ← rule e e' pf (if w = 32 then ``signed_wide32 else ``signed_wide) #[y]
      if let (``BitVec.ofNat, #[_, i]) := y.getAppFnArgs then
        if n == ``BitVec.setWidth then
          let r := mkApp2 (mkConst ``BitVec.ofNat) (natE v) i
          return ⟨.word v r, trans (bits v) e e' r pf (some (mkApp4 (mkConst ``count_wide) (natE v) (natE w) i (← below w i)))⟩
      return ⟨.word v e', pf⟩
    | .wide h l => do
      let g := mkApp2 (mkConst n) (natE 128) (natE v)
      let pf ← congrs g #[x] #[r]
      rule e (mkApp g r.v.expr) pf (if v = 64 then ``low_pair else ``low_pair32) #[h, l]
    | _ => throwError "a word: {x}"
  | ``HAdd.hAdd, #[_, _, t, _, x, y] | ``HSub.hSub, #[_, _, t, _, x, y] | ``HMul.hMul, #[_, _, t, _, x, y]
  | ``HAnd.hAnd, #[_, _, t, _, x, y] | ``HOr.hOr, #[_, _, t, _, x, y]
  | ``HXor.hXor, #[_, _, t, _, x, y] | ``HDiv.hDiv, #[_, _, t, _, x, y]
  | ``HMod.hMod, #[_, _, t, _, x, y] => do
    let w ← width t
    if w < 128 then return ← binary n w x y
    let f ← head n 128
    match n with
    | ``HAdd.hAdd => wide "u128_add" e f x y
    | ``HSub.hSub => wide "u128_sub" e f x y
    | ``HMul.hMul =>
      if let (.wide h _, .wide h' _) := ((← eval x).v, (← eval y).v) then
        if constOf h == some 0 && constOf h' == some 0 then return ← wide "u64_mul_wide" e f x y
      wide "u128_mul" e f x y
    | ``HAnd.hAnd => both ``pair_and e f x y
    | ``HOr.hOr => both ``pair_or e f x y
    | ``HXor.hXor => both ``pair_xor e f x y
    | _ => throwError "a 128-bit division: {e}"
  | ``HShiftLeft.hShiftLeft, #[t, _, _, _, x, s] | ``HShiftRight.hShiftRight, #[t, _, _, _, x, s] => do
    let w ← width t
    let g ← head n w
    let rx ← eval x
    let rs ← eval s
    let pf ← congrs g #[x, s] #[rx, rs]
    let e' := mkApp2 g rx.v.expr rs.v.expr
    let left := n == ``HShiftLeft.hShiftLeft
    match rx.v with
    | .word _ y =>
      if let (some a, some b) := (constOf y, natOf rs.v.expr) then
        if let some c := fold n w a b then return ⟨.word w (wordE w c), pf⟩
      return ⟨.word w e', pf⟩
    | .wide h l =>
      if let some k := natOf rs.v.expr then
        if k = 0 then return ⟨rx.v, pf⟩
        let t := refl boolT (boolE true)
        let (th, l) := if k < 64 then (if left then ``pair_shl else ``pair_shr, #[h, l, natE k, t, t])
          else if k = 64 then (if left then ``pair_shl64 else ``pair_shr64, #[h, l])
          else (if left then ``pair_shl_far else ``pair_shr_far, #[h, l, natE k, t])
        return ← rule e e' pf th l
      let sp := (← read).space ++ (if left then `u128_shl else `u128_shr)
      match rs.v.expr.getAppFnArgs with
      | (``BitVec.toNat, #[k, s]) =>
        rule e e' pf (sp ++ if natOf k == some 32 then `op32 else `op) #[h, l, s] false
      | _ => throwError "a shift by {rs.v.expr}"
    | _ => throwError "a shift: {e}"
  | ``Neg.neg, #[t, _, x] => do
    let w ← width t
    let T := bits w
    let z := mkApp2 (← head ``HSub.hSub w) (mkApp2 (mkConst ``BitVec.ofNat) (natE w) (natE 0)) x
    let r ← eval z
    return r.after T e z (some (mkApp2 (mkConst ``neg_sub) (natE w) x))
  | ``Complement.complement, #[t, _, x] => do
    let w ← width t
    let g ← head n w
    let r ← eval x
    let pf ← congrs g #[x] #[r]
    let e' := mkApp g r.v.expr
    match r.v with
    | .wide h l => rule e e' pf ``not_pair #[h, l]
    | _ =>
      if let some k := constOf r.v.expr then return ⟨.word w (wordE w (2^w - 1 - k)), pf⟩
      return ⟨.word w e', pf⟩
  | ``BEq.beq, #[t, _, x, y] | ``bne, #[t, _, x, y] => do
    let w ← width t
    if w < 128 then return ← binary n w x y
    both (if n == ``bne then ``pair_bne else ``pair_beq) e (← head n w) x y
  | ``BitVec.ult, #[w, x, y] | ``BitVec.ule, #[w, x, y] | ``BitVec.slt, #[w, x, y]
  | ``BitVec.sle, #[w, x, y] => do
    let some w := natOf (← whnfR w) | throwError "a width: {e}"
    if w < 128 then return ← binary n w x y
    let g := mkApp (mkConst n) (natE 128)
    if n == ``BitVec.ult then return ← wide "u128_lt" e g x y
    let rx ← eval x
    let ry ← eval y
    rule e (mkApp2 g rx.v.expr ry.v.expr) (← congrs g #[x, y] #[rx, ry]) ``pair_ule #[rx.v.expr, ry.v.expr]
  | ``and, #[x, y] | ``or, #[x, y] | ``xor, #[x, y] => do
    let rx ← eval x
    let ry ← eval y
    return ⟨.flag (mkApp2 f rx.v.expr ry.v.expr), ← congrs f #[x, y] #[rx, ry]⟩
  | ``not, #[x] => do
    let r ← eval x
    let pf ← congrs f #[x] #[r]
    if let some b := flagOf r.v.expr then return ⟨.flag (boolE !b), pf⟩
    return ⟨.flag (mkApp f r.v.expr), pf⟩
  | ``zeros, #[w, x] => do
    let r ← eval x
    let (k, y) ← word r
    let g := mkApp f (natE k)
    let _ := w
    return ⟨.word k (mkApp g y), ← congrs g #[x] #[r]⟩
  | ``BitVec.sshiftRight, #[_, x, s] => do
    let r ← eval x
    let (w, _) ← word r
    let rs ← eval s
    let g := mkApp f (natE w)
    return ⟨.word w (mkApp2 g r.v.expr rs.v.expr), ← congrs g #[x, s] #[r, rs]⟩
  | ``Math64.ctzll, #[x] => rule e e none ``ctzll_words #[x]
  | ``MathCore.clz, #[x] => rule e e none ``clz_zeros #[x]
  | ``MathCore.clzll, #[x] => rule e e none ``clzll_zeros #[x]
  | ``Math64.dneg, #[x] => rule e e none ``dneg_xor #[x]
  | ``Math64.dabs, #[x] => rule e e none ``dabs_and #[x]
  | ``MathCore.fneg, #[x] => rule e e none ``fneg_xor #[x]
  | ``MathCore.fabsf, #[x] => rule e e none ``fabsf_and #[x]
  | ``MathCore.bit, #[b] => rule e e none ``bit_cond #[b]
  | ``Math64.udiv, #[w, x, y] | ``Math64.urem, #[w, x, y] => do
    let some w := natOf (← whnfR w) | throwError "a width: {e}"
    if w = 128 then
      let g := mkApp (mkConst n) (natE 128)
      let rx ← eval x
      let ry ← eval y
      let (.wide h l, .wide h' l') := (rx.v, ry.v) | throwError "no 128-bit words: {e}"
      unless constOf h' == some 0 do throwError "a divisor of 128 bits"
      let sp := (← read).space ++ (if n == ``Math64.udiv then `u128_divide.op_div else `u128_divide.op_rem)
      return ← rule e (mkApp2 g rx.v.expr ry.v.expr) (← congrs g #[x, y] #[rx, ry]) sp #[h, l, l']
    rule e e none (if n == ``Math64.udiv then ``udiv_cond else ``urem_cond) #[natE w, x, y]
  | ``pair, #[h, l] => do
    let rh ← eval h
    let rl ← eval l
    return ⟨.wide rh.v.expr rl.v.expr, ← congrs f a #[rh, rl]⟩
  | ``Option.none, #[t] => return ⟨.none t, none⟩
  | ``Option.some, #[t, x] => do
    let r ← eval x
    return ⟨.opt t (boolE true) r.v, ← congrs (mkApp f t) #[x] #[r]⟩
  | ``opt, #[t, b, x] => do
    let rb ← eval b
    let r ← eval x
    return ⟨.opt t rb.v.expr r.v, ← congrs (mkApp f t) #[b, x] #[rb, r]⟩
  | ``List.nil, #[t] => return ⟨.list t #[], none⟩
  | ``List.cons, #[t, x, l] => do
    let rx ← eval x
    let r ← eval l
    let .list _ m := r.v | throwError "a list with an open end: {e}"
    return ⟨.list t (#[rx.v] ++ m), ← congrs (mkApp f t) #[x, l] #[rx, r]⟩
  | ``tab, #[n, l, i] => table (natOf n).get! l i
  | ``Math64.get, #[t, _, w, l, i] => elementOf e t l (mkApp2 (mkConst ``BitVec.toNat) w i)
  | ``Math64.nth, #[t, _, l, i] | ``List.getD, #[t, l, i, _] => elementOf e t l i
  | ``MathCore.at1, #[l, i] => elementOf e (bits 32) l (mkApp2 (mkConst ``BitVec.toNat) (natE 32) i)
  | ``MathCore.at64, #[l, i] => elementOf e (bits 64) l (mkApp2 (mkConst ``BitVec.toNat) (natE 32) i)
  | ``MathCore.at2, #[l, i] => do
    let t := mkApp (.const ``List [.zero]) (bits 32)
    elementOf e t l (mkApp2 (mkConst ``BitVec.toNat) (natE 32) i)
  | ``Math64.set, #[t, w, l, i, x] => store e t l (mkApp2 (mkConst ``BitVec.toNat) w i) x
  | ``Math64.setNth, #[t, l, i, x] => store e t l i x
  | ``MathCore.put, #[l, i, x] => store e (bits 32) l (mkApp2 (mkConst ``BitVec.toNat) (natE 32) i) x
  | ``List.replicate, #[t, k, x] => do
    let rk ← eval k
    let some m := natOf rk.v.expr | throwError "a length: {k}"
    let r ← eval x
    return ⟨.list t (Array.replicate m r.v), ← congrs (mkApp f t) #[k, x] #[rk, r]⟩
  | ``Math64.limbs, #[k] =>
    eval (mkApp3 (.const ``List.replicate [.zero]) (bits 64) k (wordE 64 0))
  | ``Math64.divSize, #[r, k, d] => do
    let rr ← eval r
    let rk ← eval k
    let rd ← eval d
    let (.list _ l, some m) := (rr.v, natOf rk.v.expr) | throwError "a division of limbs: {e}"
    unless m ≤ l.size do throwError "a division of limbs: {e}"
    let D := rd.v.expr
    let pf ← congrs f #[r, k, d] #[rr, rk, rd]
    let pos ← positive D
    let le := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (natE m) (natE l.size) (refl boolT (boolE true))
    let q := mkAppN (mkConst ``Math64.divSize_eq_div_limb) #[natE m, rr.v.expr, D, pos, ← below 64 D, le]
    let some (_, a, b) := (← inferType q).eq? | throwError "a division of limbs"
    let T ← inferType b
    let s ← eval b
    return ⟨s.v, trans T e a s.v.expr pf (trans T a b s.v.expr (some q) s.pf)⟩
  | ``Nat.blt, #[x, y] => do
    let rx ← eval x
    let ry ← eval y
    let (a, b) := (rx.v.expr, ry.v.expr)
    let pf ← congrs f #[x, y] #[rx, ry]
    if let (some a, some b) := (natOf a, natOf b) then return ⟨.flag (boolE (a < b)), pf⟩
    let w := max (widthOf a) (widthOf b)
    let (i, p) ← asWord w a
    let (j, q) ← asWord w b
    let q := mkAppN (mkConst ``word_lt) #[natE w, a, b, i, j, p.getD (refl natT a), q.getD (refl natT b)]
    let some (_, l, r) := (← inferType q).eq? | throwError "a comparison of counts"
    let s ← eval r
    return ⟨s.v, trans boolT e l s.v.expr pf (trans boolT l r s.v.expr (some q) s.pf)⟩
  | ``MathCore.steps, #[x, y] | ``MathCore.stepsTo, #[x, y] => do
    let rx ← eval x
    let ry ← eval y
    let (some a, some b) := (constOf rx.v.expr, constOf ry.v.expr) | throwError "a number of steps: {e}"
    let s (v : Nat) : Int := if v < 2^31 then v else (v : Int) - 2^32
    let k := (s b - s a + if n == ``MathCore.stepsTo then 1 else 0).toNat
    return ⟨.nat (natE k), ← congrs f #[x, y] #[rx, ry]⟩
  | ``MathCore.search, #[t, F, k] => search e t F k
  | ``MathCore.whileLoop, #[t, c, F, k, s] => do
    let q := mkAppN (mkConst ``while_loop) #[t, c, F, k, s]
    let some (T, _, r) := (← inferType q).eq? | throwError "a loop"
    return (← eval r).after T e r (some q)
  | ``Math64.searchM, #[σ, ρ, B, N, k, s] => searchMore e σ ρ B N k s
  | ``Option.getD, #[t, o, d] => do
    let ro ← eval o
    let .opt _ b v := ro.v | throwError "an option: {o}"
    let g := mkApp (.const ``Option.getD [.zero]) t
    let e' := condE t b v.expr d
    return (← eval e').after t e e' (trans t e (mkApp2 g ro.v.expr d) e' (← congrs g #[o, d] #[ro, ⟨.other d, none⟩])
      (some (mkAppN (mkConst ``opt_getD) #[t, b, v.expr, d])))
  | ``Inhabited.default, #[t, _] => do
    let t ← whnfR t
    if t.isAppOfArity ``BitVec 1 then return ← eval (mkApp2 (mkConst ``BitVec.ofNat) t.appArg! (natE 0))
    if t.isConstOf ``Bool then return ⟨.flag (boolE false), none⟩
    eval (← whnf e)
  | ``MathCore.loop, #[_, F, k, s] => loop e F k s
  | _, _ =>
    if let some m ← matchMatcherApp? e then return ← arms e m
    if a.isEmpty && (← whnfR (← inferType e)).isAppOf ``List then return ⟨.other e, none⟩
    if let some i := (← getEnv).getProjectionStructureName? n then
      let some info ← getProjectionFnInfo? n | throwError "{i}"
      if a.size = info.numParams + 1 && !info.fromClass then
        return ← field e info.i a.back! (← eval a.back!)
    if let some (.ctorInfo c) := (← getEnv).find? n then
      if a.size = c.numParams + c.numFields && isStructure (← getEnv) c.induct then
        let g := mkAppN f (a.extract 0 c.numParams)
        let xs := a.extract c.numParams a.size
        let rs ← xs.mapM eval
        return ⟨.mk g (rs.map (·.v)), ← congrs g xs rs⟩
    if (← read).space.isPrefixOf n then
      -- A result of a function of the text.
      let rs ← a.mapM eval
      let e' := mkAppN f (rs.map (·.v.expr))
      return ⟨← reify e', ← congrs f a rs⟩
    call e n f a

/-- Two 128-bit operands, with the equation `n`. -/
partial def both (n : Name) (e f x y : Expr) : M R := do
  let rx ← eval x
  let ry ← eval y
  let pf ← congrs f #[x, y] #[rx, ry]
  let (.wide h l, .wide h' l') := (rx.v, ry.v) | throwError "no 128-bit words: {e}"
  rule e (mkApp2 f rx.v.expr ry.v.expr) pf n #[h, l, h', l']

/-- A constant of 128 bits. -/
partial def constant (k : Nat) : M R := do
  let k := k % 2^128
  return ⟨.wide (wordE 64 (k / 2^64)) (wordE 64 k), some (mkApp (mkConst ``pair_const) (natE k))⟩

/-- `0 < n` -/
partial def positive (n : Expr) : M Expr := do
  let lt ← mkFreshExprMVar (← mkAppM ``LT.lt #[natE 0, n])
  let (r, _) ← runTactic lt.mvarId! (← `(tactic| omega))
  unless r.isEmpty do throwError "a divisor that can be 0: {n}"
  instantiateMVars lt

/-- The numbers in the constant table `T`, by rows, or in one row. -/
partial def rowsOf (T : Expr) : M (Array (Array Nat)) := do
  if let some r := (← get).rows[T]? then return r
  let row (l : Expr) : M (Array Nat) := do
    let mut e ← whnf l
    let mut r := #[]
    repeat
      let (``List.cons, #[_, x, t]) := e.getAppFnArgs | break
      let y := (← eval x).v.expr
      let some k := constOf y | throwError "an element of a table: {x}"
      r := r.push k
      e ← whnf t
    return r
  let t ← whnfR (← inferType T)
  let deep := (← whnfR t.appArg!).isAppOf ``List
  let r ← if deep then do
      let mut e ← whnf T
      let mut r := #[]
      repeat
        let (``List.cons, #[_, x, t]) := e.getAppFnArgs | break
        r := r.push (← row x)
        e ← whnf t
      pure r
    else pure #[← row T]
  modify fun s => { s with rows := s.rows.insert T r }
  return r

/-- The table of the text with these numbers. -/
partial def tableOf (l : List Nat) (for' : Expr) : M Expr := do
  for (m, n) in (← read).tables do if m == l then return mkConst n
  throwError "a table that the text does not have: {for'}"

/-- An element of a list, a table, or a row of a table. The term `e` is `l.getD i 0`. -/
partial def elementOf (e t l i : Expr) : M R := do
  let t ← whnfR t
  let deep := t.isAppOf ``List
  let w ← if deep then pure 0 else do
    let some w := natOf (← whnfR t.appArg!) | throwError "an element of the type {t}"
    pure w
  let zero := if deep then mkApp (.const ``List.nil [.zero]) t.appArg! else
    mkApp2 (mkConst ``BitVec.ofNat) (natE w) (natE 0)
  let rl ← eval l
  let ri ← eval i
  let L := rl.v.expr
  let I := ri.v.expr
  let g := mkApp (.const ``List.getD [.zero]) t
  let pf ← congrs g #[l, i] #[rl, ri]
  let pf := pf.map fun p => mkAppN (.const ``congrFun [one, one]) #[t, .lam `x t t .default, mkApp2 g l i, mkApp2 g L I, p, zero]
  let e' := mkApp3 g L I zero
  let ends (r : R) (p : Option Expr) (a : Expr) : R := ⟨r.v, trans t e e' r.v.expr pf (trans t e' a r.v.expr p r.pf)⟩
  if let .list _ xs := rl.v then
    if let some k := natOf I then
      let some x := xs[k]? | throwError "index {k} of {xs.size}"
      return ⟨x, pf⟩
    let v := widthOf I
    let (J, q) ← asWord v I
    let q := q.map fun q => mkAppN (.const ``congrArg [one, one]) #[natT, t, I,
      mkApp2 (mkConst ``BitVec.toNat) (natE v) J, .lam `x natT (mkApp3 g L (.bvar 0) zero) .default, q]
    let mut c := zero
    for x in xs, k in [0:xs.size] do
      c := condE t (← app2 ``BEq.beq v J (wordE v k)) x.expr c
    let mid := mkApp3 g L (mkApp2 (mkConst ``BitVec.toNat) (natE v) J) zero
    let th := mkAppN (mkConst ``getD_chain) #[t, natE v, J, L, zero, refl boolT (boolE true)]
    return ends (← eval c) (trans t e' mid c q (some th)) c
  else
    let .other T := rl.v | throwError "an element of {L}"
    match T.getAppFnArgs with
    | (``List.getD, #[_, T', i', _]) => do
      -- an element of a row
      let rows ← rowsOf T'
      if let some k := natOf I then
        if let some m := natOf i' then
          return ⟨.word w (wordE w (((rows[m]?).getD #[])[k]?.getD 0)), pf⟩
        let c ← tableOf (rows.toList.map fun r => r[k]?.getD 0) e
        let LL := toExpr (rows.toList.map (·.toList))
        let f := mkApp (mkConst ``BitVec.ofNat) (natE w)
        let hT := refl (mkApp (.const ``List [.zero]) (mkApp (.const ``List [.zero]) (bits w))) T'
        let hl := refl (mkApp (.const ``List [.zero]) natT) c
        let _ := f
        let th := mkAppN (mkConst ``column_nat) #[natE w, T', LL, c, hT, natE k, hl, i']
        let r := mkApp3 (mkConst ``tab) (natE w) c i'
        return ends ⟨.word w r, none⟩ (some th) r
      let v := max (widthOf I) (widthOf i')
      let (J, q) ← asWord v I
      let (K, q') ← asWord v i'
      let n := rows.foldl (fun m r => max m r.size) 0
      let c ← tableOf (rows.toList.flatMap fun r => r.toList ++ List.replicate (n - r.size) 0) e
      let LL := toExpr (rows.toList.map (·.toList))
      let hT := refl (mkApp (.const ``List [.zero]) (mkApp (.const ``List [.zero]) (bits w))) T'
      let hl := refl (mkApp (.const ``List [.zero]) natT) c
      let yes := refl boolT (boolE true)
      let th := mkAppN (mkConst ``cell_tab) #[natE w, natE v, natE n, T', LL, c, hT, hl, yes, yes, K, J]
      let index ← app2 ``HAdd.hAdd v (← app2 ``HMul.hMul v K (wordE v n)) J
      let r := condE (bits w) (mkApp2 (mkConst ``and)
          (mkApp3 (mkConst ``BitVec.ult) (natE v) K (wordE v rows.size))
          (mkApp3 (mkConst ``BitVec.ult) (natE v) J (wordE v n)))
        (mkApp3 (mkConst ``tab) (natE w) c (mkApp2 (mkConst ``BitVec.toNat) (natE v) index)) zero
      let nat (x : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) (natE v) x
      let row (x : Expr) : Expr := mkApp4 (.const ``List.getD [.zero]) (mkApp (.const ``List [.zero]) t) T' x (mkApp (.const ``List.nil [.zero]) t)
      let f := Expr.lam `x natT (.lam `y natT (mkApp3 g (row (.bvar 1)) (.bvar 0) zero) .default) .default
      let p ← congrs f #[i', I] #[⟨.nat (nat K), q'⟩, ⟨.nat (nat J), q⟩]
      return ends (← eval r) (trans t e' (mkApp3 g (row (nat K)) (nat J) zero) r p (some th)) r
    | _ =>
      if deep then return ⟨.other e', pf⟩
      let rows ← rowsOf T
      let some row := rows[0]? | throwError "an empty table"
      if let some k := natOf I then return ⟨.word w (wordE w (row[k]?.getD 0)), pf⟩
      let c ← tableOf row.toList e
      let h := refl (mkApp (.const ``List [.zero]) (bits w)) T
      let th := mkAppN (mkConst ``getD_tab) #[natE w, T, c, h, I]
      let r := mkApp3 (mkConst ``tab) (natE w) c I
      return ends ⟨.word w r, none⟩ (some th) r

/-- `l.set i x` -/
partial def store (e t l i x : Expr) : M R := do
  let rl ← eval l
  let ri ← eval i
  let rx ← eval x
  let I := ri.v.expr
  let g := mkApp (.const ``List.set [.zero]) t
  let pf ← congrs g #[l, i, x] #[rl, ri, rx]
  let .list _ xs := rl.v | throwError "a list: {l}"
  if let some k := natOf I then
    unless k < xs.size do throwError "index {k} of {xs.size}"
    return ⟨.list t (xs.set! k rx.v), pf⟩
  let v := widthOf I
  let (J, q) ← asWord v I
  let L := rl.v.expr
  let X := rx.v.expr
  let T := mkApp (.const ``List [.zero]) t
  let nat := mkApp2 (mkConst ``BitVec.toNat) (natE v) J
  let q := q.map fun q => mkAppN (.const ``congrArg [one, one]) #[natT, T, I, nat,
    .lam `x natT (mkApp3 g L (.bvar 0) X) .default, q]
  let mut ys := #[]
  for y in xs, k in [0:xs.size] do ys := ys.push (condE t (← app2 ``BEq.beq v J (wordE v k)) X y.expr)
  let r := listE t ys
  let th := mkAppN (mkConst ``set_write) #[t, natE v, L, J, X, refl boolT (boolE true)]
  let s ← eval r
  let (e₁, e₂) := (mkApp3 g L I X, mkApp3 g L nat X)
  return ⟨s.v, trans T e e₁ s.v.expr pf (trans T e₁ e₂ s.v.expr q (trans T e₂ r s.v.expr (some th) s.pf))⟩

/-- `search F n`: the results one after another. -/
partial def search (e t F k : Expr) : M R := do
  let rk ← eval k
  let some n := natOf rk.v.expr | throwError "a number of entries: {k}"
  let T := mkApp (.const ``Option [.zero]) t
  let g := mkApp2 (mkConst ``MathCore.search) t F
  if n = 0 then return ⟨.none t, ← congrs g #[k] #[rk]⟩
  let first := (mkApp F (natE 0)).headBeta
  let mut r ← eval first
  for i in [1:n] do
    let s ← eval (mkApp F (natE i)).headBeta
    let (.opt _ a v, .opt _ b w) := (r.v, s.v) | throwError "an entry of a search: {s.v.expr}"
    let h := r.pf.getD (refl T r.v.expr)
    let h' := s.pf.getD (refl T s.v.expr)
    let th := mkAppN (mkConst ``search_step) #[t, F, natE i, a, b, v.expr, w.expr, h, h']
    let (u, q) ← merge a v w
    let c := mkApp2 (mkConst ``or) a b
    remember (.flag c)
    let o := mkApp2 (mkConst ``AsIf.TPU.HLO.opt) t c
    let q := q.map fun q => mkAppN (.const ``congrArg [one, one]) #[t, T, condE t a v.expr w.expr, u.expr, o, q]
    r := ⟨.opt t c u, trans T (mkApp g (natE (i+1))) (mkApp o (condE t a v.expr w.expr)) (mkApp o u.expr) (some th) q⟩
  return r.after T e (mkApp g (natE n)) (← congrs g #[k] #[rk])

/-- `searchM B N k s` with a constant number of steps. -/
partial def searchMore (e σ ρ B N k s : Expr) : M R := do
  let rk ← eval k
  let some n := natOf rk.v.expr | throwError "a number of entries: {k}"
  let g := mkApp4 (mkConst ``Math64.searchM) σ ρ B N
  let O := mkApp (.const ``Option [.zero]) ρ
  let T := O
  let pf ← congrs g #[k, s] #[rk, ⟨.other s, none⟩]
  let e' := mkApp2 g rk.v.expr s
  if n = 0 then return ⟨.none ρ, pf⟩
  let r ← eval (mkApp B s).headBeta
  let .opt _ f (.opt _ b v) := r.v | throwError "a step of a search: {r.v.expr}"
  unless flagOf f == some true do throwError "a step of a search: {r.v.expr}"
  let h := r.pf.getD (refl (mkApp (.const ``Option [.zero]) O) r.v.expr)
  if n = 1 then
    let th := mkAppN (mkConst ``searchM_one) #[σ, ρ, B, N, s, b, v.expr, h]
    let o := mkApp3 (mkConst ``AsIf.TPU.HLO.opt) ρ b v.expr
    return ⟨.opt ρ b v, trans T e e' o pf (some th)⟩
  let th := mkAppN (mkConst ``searchM_step) #[σ, ρ, B, N, natE (n-1), s, b, v.expr, h]
  let r' := condE T b (mkApp2 (.const ``Option.some [.zero]) ρ v.expr) (mkApp2 g (natE (n-1)) (mkApp N s).headBeta)
  return (← eval r').after T e r' (trans T e e' r' pf (some th))

/-- `match x with ...` for a structure or an option. -/
partial def arms (e : Expr) (m : MatcherApp) : M R := do
  unless m.discrs.size = 1 do throwError "a match on more than one value: {e}"
  let x := m.discrs[0]!
  let r ← eval x
  let f (d : Expr) : Expr := mkAppN (.const m.matcherName m.matcherLevels.toList)
    (m.params ++ #[m.motive, d] ++ m.alts ++ m.remaining)
  let y := r.v.expr
  let T ← inferType x
  let U ← inferType e
  let pf := r.pf.map fun p => mkAppN (.const ``congrArg [one, one]) #[T, U, x, y,
    .lam `x T (f (.bvar 0)) .default, p]
  match r.v with
  | .mk .. | .none _ =>
    match ← reduceMatcher? (f y) with
    | .reduced e' => return (← eval e').after U e e' pf
    | _ => throwError "a match that is stuck: {f y}"
  | .opt t b v =>
    let mut s : Expr := default
    let mut n : Expr := default
    for i in m.altInfos, a in m.alts do
      if i.numFields = 1 then s := (mkApp a v.expr).headBeta else n := (mkApp a (mkConst ``Unit.unit)).headBeta
    let e' := condE U b s n
    let o (b : Expr) : Expr := mkApp3 (mkConst ``AsIf.TPU.HLO.opt) t b v.expr
    let mot := .lam `b boolT (mkApp3 (.const ``Eq [one]) U (f (o (.bvar 0))) (condE U (.bvar 0) s n)) .default
    let back (k : Bool) : Expr :=
      mkApp4 (.const ``Eq.symm [one]) U (condE U (boolE k) s n) (if k then s else n) (pick U k s n)
    let q := mkAppN (.const ``Bool.rec [.zero]) #[mot, back false, back true, b]
    return (← eval e').after U e e' (trans U e (f y) e' pf (some q))
  | v => throwError "a match on {v.expr}"

/-- `loop F N s` for a constant `N`. The steps are written out if one needs to know its number. -/
partial def loop (e F N s : Expr) : M R := do
  let rn ← eval N
  let some n := natOf rn.v.expr | throwError "a number of steps: {N}"
  let rs ← eval s
  let σ ← inferType s
  let p ← congrs (mkApp2 (mkConst ``MathCore.loop) σ F) #[N, s] #[rn, rs]
  let whole := mkApp4 (mkConst ``MathCore.loop) σ F (natE n) rs.v.expr
  try
    return (← repeated F σ n rs.v).after σ e whole p
  catch x =>
    try
      let mut r : R := ⟨rs.v, none⟩
      for k in [0:n] do
        let before := mkApp4 (mkConst ``MathCore.loop) σ F (natE k) rs.v.expr
        let f := mkApp F (natE k)
        let q := r.pf.map fun p => mkAppN (.const ``congrArg [one, one]) #[σ, σ, before, r.v.expr, f, p]
        let y := (mkApp2 F (natE k) r.v.expr).headBeta
        r := (← eval y).after σ (mkApp f before) y q
      return r.after σ e whole p
    catch y => throwError "a loop:{indentD x.toMessageData}\nand with its steps written out:{indentD y.toMessageData}"

/-- The loop as a loop on the words of its state. -/
partial def repeated (F σ : Expr) (n : Nat) (shape : V) : M R := do
  let l ← ofExcept shape.leaves
  let τ := tupleT (l.map (·.1))
  let t₀ := tupleE l
  let N' := natE n
  let (d, G, h) ← withLocalDeclD `k natT fun k => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[k, N']) fun hk =>
    withLocalDeclD `t τ fun t =>
    withReader (fun c => { c with counters := c.counters.push (k, hk, n) }) do
      let v := shape.fill (parts l.size t)
      rememberAll v
      remember (.nat k)
      let x := (mkApp2 F k v.expr).headBeta
      let r ← eval x
      let l' ← ofExcept r.v.leaves
      unless l'.map (·.1) == l.map (·.1) do throwError "a loop that changes the shape of its state"
      let out := r.v.expr
      let d ← mkLambdaFVars #[t] v.expr
      let G ← mkLambdaFVars #[k, t] (tupleE l')
      let h ← mkLambdaFVars #[k, hk, t] (r.pf.getD (refl σ out))
      return (d, G, h)
  let L := mkApp4 (mkConst ``MathCore.loop) τ G N' t₀
  let v := shape.fill (parts l.size L)
  rememberAll v
  return ⟨v, some (mkAppN (mkConst ``loop_decode) #[σ, τ, d, F, G, N', h, t₀])⟩

/-- A call of a function that the text has. -/
partial def call (e : Expr) (n : Name) (f : Expr) (a : Array Expr) : M R := do
  let sp := (← read).space
  let rs ← try a.mapM eval catch x => return ← nothing e n a x
  let pf ← congrs f a rs
  let e' := mkAppN f (rs.map (·.v.expr))
  if let some g := operations.lookup n then
    return ← rule e e' pf (sp ++ Name.mkSimple g ++ `op) (rs.map (·.v.expr)) false
  -- Numbers and tables are part of the name, and then constants are, too.
  let tables := rs.any fun r => match r.v with | .other _ => true | _ => false
  let mut label := match n with | .str _ s => s | _ => ""
  let mut l := #[]
  for r in rs do
    match r.v with
    | .nat x => match natOf x with
      | some k => label := label ++ s!"_{k}"
      | none => throwError "a count as an argument: {e'}"
    | .other (.const (.str _ t) _) => label := label ++ s!"_{t}"
    | v => match v with
      | .word _ x =>
        if let (true, some k) := (tables, constOf x) then label := label ++ s!"_{k}" else l := l.push x
      | _ => l := l ++ (← ofExcept v.leaves).map (·.2)
  let th := sp ++ Name.mkSimple label ++ `eq
  if (← getEnv).contains th then return ← rule e e' pf th l false
  nothing e n a (.error .missing m!"no function {label} in the text, for {n}")

/-- The translator leaves out a function whose result is `none`, whatever its arguments are, and what
only its arguments need. Any other one is the error `x`. -/
partial def nothing (e : Expr) (n : Name) (a : Array Expr) (x : Exception) : M R := do
  let some i := (← getEnv).find? n | throw x
  unless (← whnfR (← inferType e)).isAppOf ``Option do throw x
  let some v := i.value? | throw x
  let r ← try eval (v.beta a) catch _ => throw x
  let .none _ := r.v | throw x
  return r

end

end AsIf.TPU.HLO.Lift
