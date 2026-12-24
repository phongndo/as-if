import AsIf.Machine.Attr
import AsIf.Machine.Sem
import AsIf.Math64.Source.Wide

/-!
From the idioms of machine code to those of `AsIf.Math64.Source`. The simp set `machine_simp` gives
the values of a program a normal form:
* a comparison or a flag is `bit64 b` for a Boolean `b`,
* a 32-bit result is `up y` for a word `y` of 32 bits, so `lo` moves inside,
* a condition code after a comparison is one comparison.
-/

namespace AsIf.Machine

open AsIf.Math64

/-! ### Reads -/

/-- `n` bytes of the memory from the address `a` on, as a word. -/
def Mem.word (m : Mem) (n : Nat) (a : W64) : W64 := BitVec.ofNat 64 (m.read a.toNat n)

/-- The chunk has `n` bytes from the offset `p` on. -/
def Sym.Chunk.Has (c : Sym.Chunk) (n : Nat) (p : W64) : Prop :=
  c.off ≤ p.toNat ∧ p.toNat + n ≤ c.off + c.size

/-! ### Names for operations -/

/-- The high half of the product. -/
def mulhu (a b : W64) : W64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2^64)

/-- Leading and trailing zeros, 64 or 32 for zero. -/
def clz64 (a : W64) : W64 := (Un.clz 64).eval a
def clz32 (a : W64) : W64 := (Un.clz 32).eval a
def ctz64 (a : W64) : W64 := (Un.ctz 64).eval a
def ctz32 (a : W64) : W64 := (Un.ctz 32).eval a

/-! ### Flags as Boolean values -/

@[machine_simp] theorem bit64_true : bit64 true = 1#64 := rfl
@[machine_simp] theorem bit64_false : bit64 false = 0#64 := rfl

@[machine_simp] theorem bit64_beq_zero (b : Bool) : (bit64 b == 0#64) = !b := by cases b <;> rfl
@[machine_simp] theorem bit64_beq_one (b : Bool) : (bit64 b == 1#64) = b := by cases b <;> rfl
@[machine_simp] theorem bit64_beq (a b : Bool) : (bit64 a == bit64 b) = (a == b) := by
  cases a <;> cases b <;> rfl
@[machine_simp] theorem bit64_xor (a b : Bool) : bit64 a ^^^ bit64 b = bit64 (a ^^ b) := by
  cases a <;> cases b <;> rfl
@[machine_simp] theorem bit64_or (a b : Bool) : bit64 a ||| bit64 b = bit64 (a || b) := by
  cases a <;> cases b <;> rfl
@[machine_simp] theorem bit64_and (a b : Bool) : bit64 a &&& bit64 b = bit64 (a && b) := by
  cases a <;> cases b <;> rfl
@[machine_simp] theorem bit64_xor_one (a : Bool) : bit64 a ^^^ 1#64 = bit64 (!a) := by
  cases a <;> rfl
@[machine_simp] theorem bit64_and_one (a : Bool) : bit64 a &&& 1#64 = bit64 a := by cases a <;> rfl
@[machine_simp] theorem bit64_eq_zero (b : Bool) : (bit64 b = 0#64) = (b = false) := by
  cases b <;> simp [bit64]
@[machine_simp] theorem bit64_inj (a b : Bool) : (bit64 a = bit64 b) = (a = b) := by
  cases a <;> cases b <;> simp [bit64]
theorem bit64_lt (b : Bool) : (bit64 b).toNat < 2 := by cases b <;> decide

/-- A selection by a flag. -/
@[machine_simp] theorem cond_not {α : Type} (b : Bool) (x y : α) : cond (!b) x y = cond b y x := by
  cases b <;> rfl
@[machine_simp] theorem cond_same {α : Type} (b : Bool) (x : α) : cond b x x = x := by
  cases b <;> rfl
@[machine_simp] theorem cond_bit64 (c a b : Bool) :
    cond c (bit64 a) (bit64 b) = bit64 (cond c a b) := by cases c <;> rfl

attribute [machine_simp] Bool.not_not Bool.not_true Bool.not_false Bool.and_true Bool.true_and
  Bool.and_false Bool.false_and Bool.or_true Bool.true_or Bool.or_false Bool.false_or Bool.cond_true
  Bool.cond_false eq_self and_true true_and and_false false_and decide_true decide_false Bool.xor_false Bool.false_xor Bool.xor_true Bool.true_xor bne

/-! ### Words of 32 bits. `lo` goes to the operands, and `up` to the result. -/

@[machine_simp] theorem lo_up (a : W) : lo (up a) = a := by
  unfold lo up; exact BitVec.setWidth_setWidth_of_le a (by decide) |>.trans (BitVec.setWidth_eq a)
@[machine_simp] theorem setWidth_eq_lo (a : W64) : a.setWidth 32 = lo a := rfl
@[machine_simp] theorem setWidth_eq_up (a : W) : a.setWidth 64 = up a := rfl
@[machine_simp] theorem lo_bit64 (b : Bool) : lo (bit64 b) = bit b := by cases b <;> rfl
@[machine_simp] theorem up_bit (b : Bool) : up (bit b) = bit64 b := by cases b <;> rfl
@[machine_simp] theorem lo_signExtend (a : W) : lo (a.signExtend 64) = a := by
  unfold lo
  exact BitVec.eq_of_getLsbD_eq fun i h => by
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, h, decide_true, Bool.true_and,
      show i < 64 by omega, ite_true]
@[machine_simp] theorem bit_ne_zero (b : Bool) : (bit b != 0#32) = b := by cases b <;> rfl
@[machine_simp] theorem bit_beq_zero (b : Bool) : (bit b == 0#32) = !b := by cases b <;> rfl

theorem lo_ofNat (n : Nat) : lo (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  unfold lo; exact BitVec.setWidth_ofNat_of_le (by decide) n
@[machine_simp] theorem lo_add (a b : W64) : lo (a + b) = lo a + lo b :=
  BitVec.setWidth_add a b (by decide)
@[machine_simp] theorem lo_mul (a b : W64) : lo (a * b) = lo a * lo b :=
  BitVec.setWidth_mul a b (by decide)
@[machine_simp] theorem lo_sub (a b : W64) : lo (a - b) = lo a - lo b := by
  have h : lo (a - b) + lo b = lo a := by rw [← lo_add, BitVec.sub_add_cancel]
  rw [← h, BitVec.add_sub_cancel]
@[machine_simp] theorem lo_and (a b : W64) : lo (a &&& b) = lo a &&& lo b := BitVec.setWidth_and
@[machine_simp] theorem lo_or (a b : W64) : lo (a ||| b) = lo a ||| lo b := BitVec.setWidth_or
@[machine_simp] theorem lo_xor (a b : W64) : lo (a ^^^ b) = lo a ^^^ lo b := BitVec.setWidth_xor
@[machine_simp] theorem lo_shl (a : W64) (n : Nat) : lo (a <<< n) = lo a <<< n :=
  BitVec.setWidth_shiftLeft_of_le (by decide)
@[machine_simp] theorem lo_cond (c : Bool) (a b : W64) : lo (cond c a b) = cond c (lo a) (lo b) := by
  cases c <;> rfl

@[machine_simp] theorem toNat_up (a : W) : (up a).toNat = a.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)
theorem up_lt (a : W) : (up a).toNat < 2^32 := toNat_up a ▸ a.isLt
@[machine_simp] theorem up_inj (a b : W) : (up a = up b) = (a = b) :=
  propext ⟨fun h => lo_up a ▸ lo_up b ▸ congrArg lo h, congrArg up⟩
@[machine_simp] theorem up_beq (a b : W) : (up a == up b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, up_inj]
@[machine_simp] theorem up_ult (a b : W) : BitVec.ult (up a) (up b) = BitVec.ult a b := by
  unfold BitVec.ult; rw [toNat_up, toNat_up]
@[machine_simp] theorem up_ule (a b : W) : BitVec.ule (up a) (up b) = BitVec.ule a b := by
  unfold BitVec.ule; rw [toNat_up, toNat_up]
@[machine_simp] theorem up_and (a b : W) : up a &&& up b = up (a &&& b) := BitVec.setWidth_and.symm
@[machine_simp] theorem up_or (a b : W) : up a ||| up b = up (a ||| b) := BitVec.setWidth_or.symm
@[machine_simp] theorem up_xor (a b : W) : up a ^^^ up b = up (a ^^^ b) := BitVec.setWidth_xor.symm
@[machine_simp] theorem up_shr (a : W) (n : Nat) : up a >>> n = up (a >>> n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_up, toNat_up, BitVec.toNat_ushiftRight]
@[machine_simp] theorem up_cond (c : Bool) (a b : W) : cond c (up a) (up b) = up (cond c a b) := by
  cases c <;> rfl

/-- A constant that fits is a word of 32 bits next to one. -/
theorem up_ofNat {n : Nat} (h : n < 2^32) : up (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
@[machine_simp] theorem up_and_lit (a : W) (n : Nat) :
    up a &&& BitVec.ofNat 64 n = up (a &&& BitVec.ofNat 32 n) := by
  have h : up a = up a &&& up 0xffffffff#32 := by
    rw [up_and, show (0xffffffff#32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold up
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  by_cases l : i < 32
  · simp only [l, decide_true, Bool.true_and]
  · rw [BitVec.getLsbD_of_ge a i (by omega), Bool.false_and, Bool.false_and]
@[machine_simp] theorem up_or_lit (a : W) (n : Nat) (h : n < 2^32) :
    up a ||| BitVec.ofNat 64 n = up (a ||| BitVec.ofNat 32 n) := by rw [← up_ofNat h, up_or]
@[machine_simp] theorem up_xor_lit (a : W) (n : Nat) (h : n < 2^32) :
    up a ^^^ BitVec.ofNat 64 n = up (a ^^^ BitVec.ofNat 32 n) := by rw [← up_ofNat h, up_xor]
@[machine_simp] theorem up_beq_lit (a : W) (n : Nat) (h : n < 2^32) :
    (up a == BitVec.ofNat 64 n) = (a == BitVec.ofNat 32 n) := by rw [← up_ofNat h, up_beq]
@[machine_simp] theorem up_ult_lit (a : W) (n : Nat) (h : n < 2^32) :
    BitVec.ult (up a) (BitVec.ofNat 64 n) = BitVec.ult a (BitVec.ofNat 32 n) := by
  rw [← up_ofNat h, up_ult]
@[machine_simp] theorem lit_ult_up (a : W) (n : Nat) (h : n < 2^32) :
    BitVec.ult (BitVec.ofNat 64 n) (up a) = BitVec.ult (BitVec.ofNat 32 n) a := by
  rw [← up_ofNat h, up_ult]

/-! ### Shift counts. A machine takes them modulo 64. These rules come before the others (`↓`), so
that a count of 32 bits is that of the word it comes from. -/

@[machine_simp ↓] theorem and_mod_64 {w : Nat} (a : BitVec w) (n : Nat) (hw : n < 2^w)
    (h : n % 64 = 63) : (a &&& BitVec.ofNat w n).toNat % 64 = a.toNat % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have e : ∀ x : Nat, x % 64 = x &&& 63 := fun x => (Nat.and_two_pow_sub_one_eq_mod x 6).symm
  rw [e, e, Nat.and_assoc, ← e n, h]

@[machine_simp ↓] theorem up_mod_64 (a : W) : (up a).toNat % 64 = a.toNat % 64 := by rw [toNat_up]
@[machine_simp ↓] theorem lo_mod_64 (a : W64) : (lo a).toNat % 64 = a.toNat % 64 := by
  unfold lo; rw [BitVec.toNat_setWidth]; omega

/-! A sum or a difference of low halves, as a count, is that of the words. -/

section
variable (a b : W64) (n : Nat)
@[machine_simp ↓] theorem lo_add_mod_64 : (lo a + lo b).toNat % 64 = (a + b).toNat % 64 := by
  rw [← lo_add, lo_mod_64]
@[machine_simp ↓] theorem lo_sub_mod_64 : (lo a - lo b).toNat % 64 = (a - b).toNat % 64 := by
  rw [← lo_sub, lo_mod_64]
@[machine_simp ↓] theorem lo_add_lit_mod_64 :
    (lo a + BitVec.ofNat 32 n).toNat % 64 = (a + BitVec.ofNat 64 n).toNat % 64 := by
  rw [← lo_ofNat, lo_add_mod_64]
@[machine_simp ↓] theorem lo_sub_lit_mod_64 :
    (lo a - BitVec.ofNat 32 n).toNat % 64 = (a - BitVec.ofNat 64 n).toNat % 64 := by
  rw [← lo_ofNat, lo_sub_mod_64]
@[machine_simp ↓] theorem lit_sub_lo_mod_64 :
    (BitVec.ofNat 32 n - lo a).toNat % 64 = (BitVec.ofNat 64 n - a).toNat % 64 := by
  rw [← lo_ofNat, lo_sub_mod_64]
end

theorem toNat_mod_64 {w : Nat} {a : BitVec w} (h : a.toNat < 64) : a.toNat % 64 = a.toNat :=
  Nat.mod_eq_of_lt h

/-- A byte that was put in a register. -/
@[machine_simp] theorem and_or_and {w : Nat} (a b c d : BitVec w) (h : b &&& d = 0#w) :
    (a &&& b ||| c) &&& d = c &&& d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at e
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases hb : b.getLsbD i <;> cases hd : d.getLsbD i <;> simp [hb, hd] at e ⊢

/-! ### Leading zeros -/

theorem clz64_eq {a : W64} (h : a ≠ 0#64) : clz64 a = BitVec.ofNat 64 (63 - a.toNat.log2) := by
  have n : a.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  show cond (Nat.beq (a.toNat % 2^64) 0) _ _ = _
  rw [Nat.mod_eq_of_lt a.isLt]
  cases e : Nat.beq a.toNat 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) n

/-- `(uint64_t)__builtin_clzll(a)` for `a` that is not zero. -/
theorem signExtend_clzll {a : W64} (h : a ≠ 0#64) : (clzll a).signExtend 64 = clz64 a := by
  rw [clz64_eq h]
  exact (by decide +kernel : ∀ n < 64, (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n)
    (63 - a.toNat.log2) (by omega)

theorem clz64_le (a : W64) : (clz64 a).toNat ≤ 64 := by
  show (cond _ _ _ : W64).toNat ≤ 64
  cases Nat.beq (a.toNat % 2^64) 0
  · show (BitVec.ofNat 64 _).toNat ≤ 64
    rw [BitVec.toNat_ofNat]; omega
  · exact Nat.le_refl 64

/-! ### Constants. They stand on the right, and `x + 0xfff..f` is `x - 1`. -/

theorem add_lit (x : W64) {c d : Nat} (h : c + d = 2^64) :
    x + BitVec.ofNat 64 c = x - BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt
  omega

namespace Simproc
open Lean Meta Simp

/-- The value of a word literal. -/
def lit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``BitVec.ofNat 2 then
    match e.appArg! with
    | .lit (.natVal n) => some n
    | a => if a.isAppOfArity ``OfNat.ofNat 3 then a.appFn!.appArg!.rawNatLit? else none
  else none

/-- The low half of a constant is a constant. -/
simproc_decl loLit (lo (BitVec.ofNat _ _)) := fun e => do
  let some n := lit? e.appArg! | return .continue
  let r := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit (n % 2^32))
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

simproc_decl upLit (up (BitVec.ofNat _ _)) := fun e => do
  let some n := lit? e.appArg! | return .continue
  if n ≥ 2^32 then return .continue
  let r := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

/-- Swap the operands if the first one is a constant and the second one is not. -/
def swap (e : Expr) (name : Name) : SimpM Step := do
  let a := e.appFn!.appArg!
  let b := e.appArg!
  if (lit? a).isSome && (lit? b).isNone then
    let h ← mkAppM name #[a, b]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := h }
  return .continue

simproc_decl swapAnd ((_ : BitVec _) &&& _) := fun e => swap e ``BitVec.and_comm
simproc_decl swapOr ((_ : BitVec _) ||| _) := fun e => swap e ``BitVec.or_comm
simproc_decl swapXor ((_ : BitVec _) ^^^ _) := fun e => swap e ``BitVec.xor_comm
simproc_decl swapMul ((_ : BitVec _) * _) := fun e => swap e ``BitVec.mul_comm

/-- `x + c` for a constant `c` from `2^63` on is a difference. -/
simproc_decl addLit ((_ : W64) + _) := fun e => do
  match ← swap e ``BitVec.add_comm with
  | .continue _ =>
    let some c := lit? e.appArg! | return .continue
    if c < 2^63 || c ≥ 2^64 then return .continue
    let d := mkNatLit (2^64 - c)
    let x := e.appFn!.appArg!
    let h ← mkAppM ``add_lit #[x, ← mkExpectedTypeHint (← mkEqRefl (mkNatLit (2^64)))
      (← mkEq (← mkAppM ``HAdd.hAdd #[e.appArg!.appArg!, d]) (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]))]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := h }
  | r => return r

/-! Arithmetic of constants, which `simp only` does not do by itself -/

attribute [machine_simp] BitVec.reduceNeg BitVec.reduceNot BitVec.reduceAnd BitVec.reduceOr
  BitVec.reduceXOr BitVec.reduceAdd BitVec.reduceMul BitVec.reduceSub BitVec.reduceUDiv
  BitVec.reduceUMod BitVec.reduceHShiftLeft BitVec.reduceHShiftRight BitVec.reduceShiftLeft
  BitVec.reduceUShiftRight BitVec.reduceSShiftRight BitVec.reduceAppend BitVec.reduceToNat
  BitVec.reduceToInt BitVec.reduceOfNat BitVec.reduceEq BitVec.reduceNe BitVec.reduceBEq
  BitVec.reduceBNe BitVec.reduceULT BitVec.reduceULE BitVec.reduceSLT BitVec.reduceSLE
  BitVec.reduceSetWidth BitVec.reduceSignExtend
attribute [machine_simp] Nat.reduceAdd Nat.reduceMul Nat.reduceSub Nat.reduceDiv Nat.reduceMod
  Nat.reducePow Nat.reduceBEq Nat.reduceBNe Nat.reduceEqDiff Nat.reduceLT Nat.reduceLeDiff
  Nat.reduceSubDiff

attribute [machine_simp] swapAnd swapOr swapXor swapMul addLit loLit upLit

end Simproc

end AsIf.Machine
