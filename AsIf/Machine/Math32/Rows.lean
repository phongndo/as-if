import AsIf.Machine.Math32.Cases

/-!
Reads of a table of rows, `at1 (at2 T i) j`, with a row `i` that has a bound on the path and a
constant column `j`. The address is a linear form of `i`: `Lin` is its syntax, with the slope and
the constant. `readRow` finds the table by the constant part and the slope, the size of a row.
-/

namespace AsIf.Machine.Math32.Rows

open AsIf.MathCore Sym

/-- An address that is linear in one word. -/
inductive Lin where
  | var
  | lit (n : Nat)
  | add (a b : Lin)
  | shl (a : Lin) (k : Nat)
  | mul (a : Lin) (n : Nat)

namespace Lin

def eval (x : W64) : Lin → W64
  | var => x
  | lit n => BitVec.ofNat 64 n
  | add a b => eval x a + eval x b
  | shl a k => eval x a <<< k
  | mul a n => eval x a * BitVec.ofNat 64 n

def slope : Lin → Nat
  | var => 1
  | lit _ => 0
  | add a b => Nat.add (slope a) (slope b)
  | shl a k => Nat.mul (slope a) (2^k)
  | mul a n => Nat.mul (slope a) n

def base : Lin → Nat
  | var => 0
  | lit n => n
  | add a b => Nat.add (base a) (base b)
  | shl a k => Nat.mul (base a) (2^k)
  | mul a n => Nat.mul (base a) n

theorem eval_eq (x : W64) : ∀ e : Lin, eval x e = BitVec.ofNat 64 (slope e * x.toNat + base e)
  | var => by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    show x.toNat = (1 * x.toNat + 0) % 2^64
    rw [Nat.one_mul, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  | lit n => by
    show BitVec.ofNat 64 n = BitVec.ofNat 64 (0 * x.toNat + n)
    rw [Nat.zero_mul, Nat.zero_add]
  | add a b => by
    show eval x a + eval x b = BitVec.ofNat 64 ((slope a + slope b) * x.toNat + (base a + base b))
    rw [eval_eq x a, eval_eq x b, ← BitVec.ofNat_add, Nat.add_mul]
    congr 1; omega
  | shl a k => by
    show eval x a <<< k = BitVec.ofNat 64 (slope a * 2^k * x.toNat + base a * 2^k)
    rw [eval_eq x a]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_mul_mod]
    congr 1
    rw [Nat.add_mul, Nat.mul_right_comm]
  | mul a n => by
    show eval x a * BitVec.ofNat 64 n = BitVec.ofNat 64 (slope a * n * x.toNat + base a * n)
    rw [eval_eq x a, ← BitVec.ofNat_mul]
    congr 1
    rw [Nat.add_mul, Nat.mul_right_comm]

end Lin

def even (T : List (List W)) (w : Nat) : Bool := T.all fun r => Nat.beq r.length w

theorem flatten_row {w j : Nat} (hj : j < w) : ∀ {T : List (List W)} {i : Nat}, even T w = true →
    i < T.length → w * i + j < T.flatten.length ∧
      T.flatten.getD (w * i + j) 0#32 = (T.getD i []).getD j 0#32
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | r::T, i, e, h => by
    unfold even at e
    rw [List.all_cons, Bool.and_eq_true] at e
    have l : r.length = w := Nat.eq_of_beq_eq_true e.1
    rw [List.flatten_cons, List.length_append]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact ⟨by omega, rfl⟩
    | succ i =>
      have ih := flatten_row hj (T := T) (i := i) e.2 (Nat.lt_of_succ_lt_succ h)
      rw [List.getD_cons_succ, ← ih.2, Nat.mul_succ, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
      refine ⟨by omega, ?_⟩
      congr 1; omega

/-- What `readRow` tests: rows of `w` numbers, at most row `u`, column `j`. -/
def fits (T : List (List W)) (w u j n off : Nat) (e : Lin) : Bool :=
  even T w && (Nat.blt u T.length && (Nat.blt j w && (Nat.beq T.flatten.length n &&
    (Nat.blt j (2^32) && (Nat.beq (Lin.slope e) (4 * w) && Nat.beq (Lin.base e) (off + 4 * j))))))

section
variable {T : List (List W)} {w l u j n off : Nat} {c : Chunk} {a : W}

theorem row (F : Flat32 c off n T.flatten) (e : Lin) (ha : Word32.Within l u a)
    (ok : fits T w u j n off e = true) :
    c.get 4 (Lin.eval (up a) e) = up (at1 (at2 T a) (BitVec.ofNat 32 j)) ∧
      c.Has 4 (Lin.eval (up a) e) := by
  unfold fits at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hw, hu, hj, hn, h32, hs, hb⟩ := ok
  have hj := Nat.blt_eq.mp hj
  have hu : a.toNat < T.length := Nat.lt_of_le_of_lt (Word32.within_iff.mp ha).2 (Nat.blt_eq.mp hu)
  have hn := Nat.eq_of_beq_eq_true hn
  have r := flatten_row hj hw hu
  have small := F.small
  have p : (Lin.eval (up a) e).toNat = off + 4 * (w * a.toNat + j) := by
    rw [Lin.eval_eq, BitVec.toNat_ofNat, toNat_up, Nat.eq_of_beq_eq_true hs,
      Nat.eq_of_beq_eq_true hb, Nat.mul_assoc]
    have := r.1
    omega
  have g := F.word (i := w * a.toNat + j) (by omega) p
  refine ⟨g.1.trans ?_, g.2⟩
  show up (T.flatten.getD (w * a.toNat + j) 0#32) = _
  have e : (BitVec.ofNat 32 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.blt_eq.mp h32)]
  show _ = up ((T.getD a.toNat []).getD (BitVec.ofNat 32 j).toNat 0#32)
  rw [e, r.2]
end

open Lean Meta Simp Simproc Cases

/-- `e` as a linear form of a word `up a`, with the constant part and the slope. -/
partial def parse (e : Expr) (a : Option Expr) :
    MetaM (Option (Expr × Option Expr × Nat × Nat)) := do
  if let some n := lit? e then return some (mkApp (mkConst ``Lin.lit) (mkNatLit n), a, 0, n)
  if let some b := Goal.upArg? e then
    if let some a := a then unless a == b do return none
    return some (mkConst ``Lin.var, some b, 1, 0)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) =>
    let some (p, a, s, b) ← parse x a | return none
    let some (q, a, t, c) ← parse y a | return none
    return some (mkApp2 (mkConst ``Lin.add) p q, a, s + t, b + c)
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, x, k]) =>
    let some k := k.nat? | return none
    unless k < 32 do return none
    let some (p, a, s, b) ← parse x a | return none
    return some (mkApp2 (mkConst ``Lin.shl) p (mkNatLit k), a, s * 2^k, b * 2^k)
  | (``HMul.hMul, #[_, _, _, _, x, y]) =>
    let some n := lit? y | return none
    let some (p, a, s, b) ← parse x a | return none
    return some (mkApp2 (mkConst ``Lin.mul) p (mkNatLit n), a, s * n, b * n)
  | _ => return none

/-- The read of a row at `p` and that it is inside of the constants. -/
def row? (c n p : Expr) : MetaM (Option Expr) := do
  unless n.nat? == some 4 && !p.hasLooseBVars do return none
  let some s := c.constName?.bind Tables.space | return none
  let some (e, some a, slope, base) ← parse p none | return none
  unless slope % 4 == 0 && 4 < slope do return none
  let w := slope / 4
  for j in [0:w] do
    unless 4*j ≤ base do break
    let off := base - 4*j
    let some info := (← getEnv).find? (Tables.key s off) | continue
    let some T := info.type.getAppArgs[4]? | return none
    let (``List.flatten, #[_, T]) := T.getAppFnArgs | return none
    let some size := info.type.getAppArgs[3]?.bind (·.nat?) | return none
    let some (h, _, u) ← find (within a) | return none
    unless w * u + j < size do return none
    let ok := mkAppN (mkConst ``fits)
      #[T, mkNatLit w, mkNatLit u, mkNatLit j, mkNatLit size, mkNatLit off, e]
    let yes ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
      (← mkEq ok (mkConst ``Bool.true))
    return some (← mkAppM ``row #[mkConst (Tables.key s off), e, h, yes])
  return none

simproc_decl readRow (Sym.Chunk.get _ _ _) := fun e => do
  let (``Sym.Chunk.get, #[c, n, p]) := e.getAppFnArgs | return .continue
  let some h ← row? c n p | return .continue
  let (``And, #[r, _]) := (← inferType h).getAppFnArgs | return .continue
  let some (_, _, v) := r.eq? | return .continue
  let h ← mkExpectedTypeHint (← mkAppM ``And.left #[h]) (← mkEq e v)
  return .visit { expr := v, proof? := h }

simproc_decl hasRow (Sym.Chunk.Has _ _ _) := fun e => do
  let (``Sym.Chunk.Has, #[c, n, p]) := e.getAppFnArgs | return .continue
  let some h ← row? c n p | return .continue
  let h ← mkExpectedTypeHint (← mkAppM ``And.right #[h]) e
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue h }

attribute [machine_simp] readRow hasRow

end AsIf.Machine.Math32.Rows
