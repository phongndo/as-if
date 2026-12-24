import AsIf.Machine.InRange
import AsIf.Machine.Glue

/-!
Tables of binary32 numbers and of words of 64 bits in the constants of a binary32 image. `Flat32 c
off n t` says that the chunk `c` holds the `n` numbers of the list `t` from the offset `off` on. The
simproc `readTable` turns a read with an index below `n` into `at1 t i` or `at64 t i`. It finds the
table by its offset, among the theorems of `AsIf.X86.Tables32` and `AsIf.AArch64.Tables32`, and the
range of the index from the instances of `In`.
-/

namespace AsIf.Machine

open AsIf.MathCore Sym Range

/-- The words in the order of their addresses as one number. -/
def join (w : Nat) : List (BitVec w) → Nat
  | [] => 0
  | x::l => x.toNat + 2^w * join w l

theorem join_word {w : Nat} {t : List (BitVec w)} {i : Nat} (h : i < t.length) :
    join w t / 2^(w * i) % 2^w = (t.getD i 0#w).toNat := by
  induction t generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x l ih =>
    have hx := x.isLt
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getD_cons_zero, join,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [List.getD_cons_succ, ← ih (Nat.lt_of_succ_lt_succ h), Nat.mul_succ, Nat.add_comm (w*i),
        Nat.pow_add, ← Nat.div_div_eq_div_mul, join,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem mod_field {D x y z : Nat} (h : x + z ≤ y) : D % 2^y / 2^x % 2^z = D / 2^x % 2^z := by
  rw [show y = x + (y - x) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

/-- The `n` words `t` of `b` bytes are in `c` from the offset `off` on. -/
def FlatOf (b : Nat) (c : Chunk) (off n : Nat) (t : List (BitVec (8*b))) : Prop :=
  (Nat.beq t.length n && Nat.ble c.off off && Nat.ble (off + b * n) (c.off + c.size) &&
    Nat.ble (off + b * n) (2^32) && Nat.ble b 8 &&
    Nat.beq (Nat.shiftRight c.data (8 * (off - c.off)) % 2^(8*b*n)) (join (8*b) t)) = true

instance {b : Nat} {c : Chunk} {off n : Nat} {t : List (BitVec (8*b))} :
    Decidable (FlatOf b c off n t) := inferInstanceAs (Decidable (_ = true))

theorem FlatOf.word {b : Nat} {c : Chunk} {off n : Nat} {t : List (BitVec (8*b))}
    (h : FlatOf b c off n t) {i : Nat} (hi : i < n) {p : W64} (hp : p.toNat = off + b * i) :
    c.get b p = (t.getD i 0#(8*b)).setWidth 64 ∧ c.Has b p := by
  unfold FlatOf at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, h0⟩, h1⟩, -⟩, hb⟩, h2⟩ := h
  have hn := Nat.eq_of_beq_eq_true hn
  have h2 := Nat.eq_of_beq_eq_true h2
  have le : b * i + b ≤ b * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left b hi
  refine ⟨?_, by unfold Chunk.Has; omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, ← join_word (hn ▸ hi), ← h2]
  unfold Chunk.get
  have e : (256 : Nat) = 2^8 := rfl
  rw [BitVec.toNat_ofNat, hp, show off + b * i - c.off = off - c.off + b * i by omega, e,
    ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_add, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  change _ = (c.data >>> (8 * (off - c.off))) % 2^(8*b*n) / 2^(8*b*i) % 2^(8*b) % 2^64
  rw [mod_field (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi), Nat.shiftRight_eq_div_pow,
    Nat.mul_assoc 8 b i]

abbrev Flat32 := FlatOf 4
abbrev Flat64 := FlatOf 8

theorem lo_ushr (a : W64) (n : Nat) (h : a.toNat < 2^32) : lo (a >>> n) = lo a >>> n := by
  apply BitVec.eq_of_toNat_eq
  unfold lo
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

/-- Any word of 32 bits. -/
instance (priority := 200) {x : W} : In (up x) (.word 0 4294967295) :=
  ⟨⟨(up x).toNat, Int.natCast_nonneg _, by
    have := x.isLt
    rw [show (up x).toNat = x.toNat from toNat_up x]; omega, by simp⟩⟩

instance {x : W} {A : Range.Abs} [h : In (up x) A] {n : Nat} : In (up (x >>> n))
    (Abs.fixed n (Un.range (.zext 32) (Bi.range .shr A (.word n n)))) :=
  ⟨fixed_has fun e => up_of (Bi.range_has .shr h.has (ofNat_has n)) (by
    unfold Bi.eval
    dsimp only
    rw [← e, lo_ushr _ _ (by rw [toNat_up]; exact x.isLt), show lo (up x) = x from lo_up x])⟩

theorem In.lt {i : W64} {A : Range.Abs} [h : In i A] {n : Nat}
    (e : Nat.blt (A.ints.nats 64).2 n = true) : i.toNat < n := by
  have := (h.has.ints.nats (Nat.le_refl 64)).2
  rw [Nat.mod_eq_of_lt i.isLt] at this
  exact Nat.lt_of_le_of_lt this (Nat.blt_eq.mp e)

section
variable {b : Nat} {c : Chunk} {off n : Nat} {t : List (BitVec (8*b))}

theorem FlatOf.small (h : FlatOf b c off n t) : off + b * n ≤ 2^32 := by
  unfold FlatOf at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.1.2

theorem FlatOf.place (h : FlatOf b c off n t) {k : Nat} (hk : b = 2^k) {i : W64}
    (hi : i.toNat < n) :
    (i <<< k + BitVec.ofNat 64 off).toNat = off + b * i.toNat := by
  have s := h.small
  have := Nat.mul_le_mul_left b (Nat.le_of_lt hi)
  subst hk
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mul_comm i.toNat]
  omega

theorem FlatOf.has (h : FlatOf b c off n t) {k : Nat} (hk : b = 2^k) {i : W64} (hi : i.toNat < n) :
    c.Has b (i <<< k + BitVec.ofNat 64 off) := (h.word hi (h.place hk hi)).2
end

theorem lo_index {i : W64} {n off b : Nat} (hi : i.toNat < n) (h : off + b * n ≤ 2^32)
    (hb : 0 < b) :
    (lo i).toNat = i.toNat := by
  have := Nat.le_mul_of_pos_left n hb
  unfold lo
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem Flat32.read {c : Chunk} {off n : Nat} {t : List W} (h : Flat32 c off n t) {i : W64}
    (hi : i.toNat < n) : c.get 4 (i <<< 2 + BitVec.ofNat 64 off) = up (at1 t (lo i)) := by
  unfold at1
  rw [lo_index hi h.small (by decide)]
  exact (h.word hi (h.place rfl hi)).1

theorem Flat64.read {c : Chunk} {off n : Nat} {t : List W64} (h : Flat64 c off n t) {i : W64}
    (hi : i.toNat < n) : c.get 8 (i <<< 3 + BitVec.ofNat 64 off) = at64 t (lo i) := by
  unfold at64
  rw [lo_index hi h.small (by decide)]
  exact (h.word hi (h.place rfl hi)).1.trans (BitVec.setWidth_eq _)

/-! ### The tables of an image -/

namespace Tables
open Lean Meta

/-- The place of the theorems about the constants `c`. -/
def space (c : Name) : Option Name :=
  if c == `AsIf.Machine.X64.rodata32 then some `AsIf.X86.Tables32
  else if c == `AsIf.Machine.A64.rodata32 then some `AsIf.AArch64.Tables32
  else none

def key (space : Name) (off : Nat) : Name := space ++ .mkSimple s!"at{off}"

/-- For an address `i <<< k + off`: the theorem about the table at `off`, and that `i` is in it. -/
def find? (c p : Expr) : MetaM (Option (Expr × Expr × Nat)) := do
  let some s := c.constName?.bind space | return none
  let (``HAdd.hAdd, #[_, _, _, _, a, o]) := p.getAppFnArgs | return none
  let (``HShiftLeft.hShiftLeft, #[_, _, _, _, i, k]) := a.getAppFnArgs | return none
  let some k := k.nat? | return none
  let (``BitVec.ofNat, #[_, o]) := o.getAppFnArgs | return none
  let some off := o.nat? <|> o.rawNatLit? | return none
  let some info := (← getEnv).find? (key s off) | return none
  let some n := info.type.getAppArgs[3]? | return none
  let A ← mkFreshExprMVar (mkConst ``Range.Abs)
  let some h ← synthInstance? (mkApp2 (mkConst ``In) i A) | return none
  let ok := mkApp2 (mkConst ``Nat.blt)
    (mkProj ``Prod 1 (mkApp2 (mkConst ``Range.Ints.nats)
      (mkApp (mkConst ``Range.Abs.ints) (← instantiateMVars A)) (mkRawNatLit 64))) n
  unless (← whnfD ok).isConstOf ``Bool.true do return none
  let yes ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq (← mkAppM ``Nat.blt #[← mkAppM ``Prod.snd #[← mkAppM ``Range.Ints.nats
      #[← mkAppM ``Range.Abs.ints #[← instantiateMVars A], mkNatLit 64]], n]) (mkConst ``Bool.true))
  let lt ← mkAppOptM ``In.lt #[i, ← instantiateMVars A, h, n, yes]
  return some (mkConst (key s off), lt, k)

end Tables

open Lean Meta Simp in
/-- A read of a table with an index in its range. -/
simproc_decl readTable (Sym.Chunk.get _ _ _) := fun e => do
  let (``Sym.Chunk.get, #[c, n, p]) := e.getAppFnArgs | return .continue
  let some (t, lt, k) ← Tables.find? c p | return .continue
  match n.nat?, k with
  | some 4, 2 =>
    let h ← mkAppM ``Flat32.read #[t, lt]
    return .visit { expr := (← inferType h).appArg!, proof? := h }
  | some 8, 3 =>
    let h ← mkAppM ``Flat64.read #[t, lt]
    return .visit { expr := (← inferType h).appArg!, proof? := h }
  | _, _ => return .continue

open Lean Meta Simp in
/-- The read is inside of the constants. -/
simproc_decl hasTable (Sym.Chunk.Has _ _ _) := fun e => do
  let (``Sym.Chunk.Has, #[c, n, p]) := e.getAppFnArgs | return .continue
  let some (t, lt, k) ← Tables.find? c p | return .continue
  unless n.nat? == some (2^k) do return .continue
  let h ← mkAppM ``FlatOf.has #[t, ← mkDecideProof (← mkEq n (← mkAppM ``HPow.hPow
    #[mkNatLit 2, mkNatLit k])), lt]
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue h }

attribute [machine_simp] readTable hasTable

namespace Tables
open Lean Meta

/-- The names `T` of the image that have a number `T.offset`. -/
def names (env : Environment) (image : Name) : List Name :=
  env.constants.fold (init := []) fun l c _ => match c with
    | .str (.str p s) "offset" => if p == image then .mkSimple s :: l else l
    | _ => l

def number (e : Expr) : MetaM Nat := do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  let some n := e.rawNatLit? <|> e.nat? | throwError "no number{indentExpr e}"
  return n

end Tables

open Lean Meta Elab Command in
/-- `tables32 image chunk space` proves for each number `T.offset` of the image where `T` is a list
of numbers of `Source.lean` that the constants `chunk` have it there. A table of rows is added as
the list of all its numbers. A table with other numbers is an error, but the others are proved. -/
elab "tables32 " image:ident ppSpace chunk:ident ppSpace space:ident : command =>
    liftTermElabM do
  let c ← realizeGlobalConstNoOverloadWithInfo chunk
  let mut done := #[]
  let mut wrong := #[]
  for name in Tables.names (← getEnv) image.getId do
    let t := `AsIf.MathCore ++ name
    let some info := (← getEnv).find? t | continue
    let (b, T) ← match info.type with
      | .app (.const ``List _) (.const ``W _) => pure (4, mkConst t)
      | .app (.const ``List _) (.const ``W64 _) => pure (8, mkConst t)
      | .app (.const ``List _) (.app (.const ``List _) (.const ``W _)) =>
        pure (4, ← mkAppM ``List.flatten #[mkConst t])
      | _ => continue
    let off ← Tables.number (mkConst (image.getId ++ name ++ `offset))
    let len ← Tables.number (← mkAppM ``List.length #[T])
    let type := mkAppN (mkConst ``FlatOf) #[mkNatLit b, mkConst c, mkNatLit off, mkNatLit len, T]
    let d ← synthInstance (mkApp (mkConst ``Decidable) type)
    let same := mkApp2 (mkConst ``Decidable.decide) type d
    let ok ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
      (← mkEq same (mkConst ``Bool.true))
    let thm := Tables.key space.getId off
    if (← getEnv).contains thm then continue
    let r ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) same)
    unless r.isConstOf ``Bool.true do
      wrong := wrong.push name
      continue
    addDecl <| .thmDecl {
      name := thm, levelParams := [], type, value := mkApp3
        (mkConst ``of_decide_eq_true) type d ok }
    done := done.push name
  unless wrong.isEmpty do logError m!"the image has other numbers: {wrong}"
  logInfo m!"{done.size} tables"

end AsIf.Machine
