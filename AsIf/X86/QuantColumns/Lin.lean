import AsIf.X86.ISA.Semantics

/-!
Sums of the 16 integer registers with factors and a constant, for the symbols of `Lanes.lean`.
`eval` is the value of such a sum modulo 2^64, and `toNat_eval` says when it does not wrap.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA

/-- A sum of the 16 registers with factors, and a constant. -/
structure Lin where
  c : List Nat
  off : Int
  deriving DecidableEq, Repr

namespace Lin

def plus : List Nat → List Nat → List Nat
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: plus a b

def dot : List Nat → List QWord → QWord
  | x :: a, v :: l => BitVec.ofNat 64 x * v + dot a l
  | _, _ => 0#64

def num : List Nat → List QWord → Nat
  | x :: a, v :: l => x * v.toNat + num a l
  | _, _ => 0

def regs (s : Machine) : List QWord :=
  [s.reg 0, s.reg 1, s.reg 2, s.reg 3, s.reg 4, s.reg 5, s.reg 6, s.reg 7, s.reg 8, s.reg 9,
    s.reg 10, s.reg 11, s.reg 12, s.reg 13, s.reg 14, s.reg 15]

def eval (s : Machine) (l : Lin) : QWord := dot l.c (regs s) + BitVec.ofInt 64 l.off

def unit (r : Reg) : Lin := ⟨List.replicate r.val 0 ++ [1], 0⟩
def add (a b : Lin) : Lin := ⟨plus a.c b.c, a.off + b.off⟩
def times (n : Nat) (a : Lin) : Lin := ⟨a.c.map (n * ·), n * a.off⟩
def shift (l : Lin) (d : Int) : Lin := ⟨l.c, l.off + d⟩

theorem dot_nil (v : List QWord) : dot [] v = 0#64 := by cases v <;> rfl

theorem dot_plus : ∀ a b v, dot (plus a b) v = dot a v + dot b v
  | [], b, v => by rw [plus, dot_nil, BitVec.zero_add]
  | x :: a, [], v => by rw [plus, dot_nil, BitVec.add_zero]
  | x :: a, y :: b, [] => by simp only [plus, dot]; rfl
  | x :: a, y :: b, w :: v => by
    simp only [plus, dot]
    rw [dot_plus a b v, BitVec.ofNat_add, BitVec.add_mul]
    ac_rfl

theorem dot_times (n : Nat) : ∀ a v, dot (a.map (n * ·)) v = BitVec.ofNat 64 n * dot a v
  | [], v => by rw [List.map_nil, dot_nil, BitVec.mul_zero]
  | x :: a, [] => by simp only [List.map_cons, dot]; rw [BitVec.mul_zero]
  | x :: a, w :: v => by
    simp only [List.map_cons, dot]
    rw [dot_times n a v, BitVec.ofNat_mul, BitVec.mul_add, BitVec.mul_assoc]

theorem dot_num : ∀ a v, dot a v = BitVec.ofNat 64 (num a v)
  | [], v => by rw [dot_nil]; cases v <;> rfl
  | x :: a, [] => rfl
  | x :: a, w :: v => by
    simp only [dot, num]
    rw [dot_num a v, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable (s : Machine)

theorem eval_unit (r : Reg) : (unit r).eval s = s.reg r := by
  have one (v : QWord) : BitVec.ofNat 64 1 * v = v := BitVec.one_mul v
  have none (v : QWord) : BitVec.ofNat 64 0 * v = 0#64 := BitVec.zero_mul
  have zero : BitVec.ofInt 64 0 = 0#64 := rfl
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩
  | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩ =>
    simp only [unit, eval, regs, List.replicate, List.nil_append, List.cons_append, dot, one, none,
      zero, BitVec.add_zero, BitVec.zero_add]
    rfl
  | ⟨n+16, h⟩ => exact absurd h (by omega)

theorem eval_add (a b : Lin) : (a.add b).eval s = a.eval s + b.eval s := by
  simp only [eval, add, dot_plus, BitVec.ofInt_add]
  ac_rfl

theorem eval_times (n : Nat) (a : Lin) : (a.times n).eval s = a.eval s * BitVec.ofNat 64 n := by
  simp only [eval, times, dot_times, BitVec.ofInt_mul, BitVec.ofInt_natCast]
  rw [← BitVec.mul_add, BitVec.mul_comm]

theorem eval_shift (a : Lin) (d : Int) : (a.shift d).eval s = a.eval s + BitVec.ofInt 64 d := by
  simp only [eval, shift, BitVec.ofInt_add, BitVec.add_assoc]

/-- The number, if the sum does not wrap. -/
theorem toNat_eval {l : Lin} {n : Nat} (h : (num l.c (regs s) : Int) + l.off = n) (lt : n < 2^64) :
    (l.eval s).toNat = n := by
  rw [eval, dot_num, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, h, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

theorem toNat_shift {l : Lin} {n d : Nat} (h : (l.eval s).toNat = n) (lt : n + d < 2^64) :
    ((l.shift d).eval s).toNat = n + d := by
  rw [eval_shift, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  omega

end Lin

end AsIf.X86.QuantColumns
