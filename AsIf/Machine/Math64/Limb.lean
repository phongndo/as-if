import AsIf.Machine.Transforms
import AsIf.Math64.C

/-!
Loops over arrays of limbs: addresses, the number of a step as a word, and what a load sees.

An invariant says that the heap is the first one with a list in one array, `K = h.fill 8 r l`.
`read_same` is a load from that array and `read_apart` one from an array that does not meet it. The
lemmas about tests have the form that the executor gives them on x86-64 (`x86_`) and on AArch64
(`arm_`).
-/

namespace AsIf.Machine.Limb

open AsIf.Math64

/-! Addresses -/

/-- `p + (i << 3)`, as x86-64 computes it from a base and an index. -/
theorem shl_at {p i : W64} (h : p.toNat + 8*i.toNat < 2^64) :
    (Bi.add.eval p (Bi.shl.eval i 3#64)).toNat = p.toNat + 8*i.toNat := by
  show (p + i <<< (3 % 64)).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod,
    Nat.reducePow]
  omega

/-- The address of limb `i`, for code that moves a pointer. -/
theorem mul_at {p i : W64} (h : p.toNat + 8*i.toNat < 2^64) :
    (p + 8#64 * i).toNat = p.toNat + 8*i.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  omega

theorem mul_next (p i : W64) : p + 8#64 * i + 8#64 = p + 8#64 * (i + 1#64) := by
  rw [BitVec.mul_add, BitVec.mul_one, BitVec.add_assoc]

/-- Each limb of an array has an address that does not wrap. -/
theorem limit {h : Heap} {p n i : Nat} {w : Bool} (a : h.Array 8 p n w) (lt : i < n) :
    p + 8*i < 2^64 := by
  have := a.room
  omega

/-! The number of a step as a word -/

theorem succ {n i : W64} (lt : i.toNat < n.toNat) : (i + 1#64).toNat = i.toNat + 1 := by
  have := n.isLt
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)

/-- A counter that goes down. -/
theorem sub_next (n i : W64) : n - i + 18446744073709551615#64 = n - (i + 1#64) := by
  rw [show (18446744073709551615#64 : W64) = -(1#64) from by decide, BitVec.sub_eq_add_neg n i,
    BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-! Tests -/

theorem zero_iff {n : W64} : (Bi.eq.eval n 0#64 == 0#64) = false ↔ n = 0#64 := by
  show ((cond (n == 0#64) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [← beq_iff_eq (a := n)]
  cases n == 0#64 <;> decide

theorem zero_not {n : W64} : (Bi.eq.eval n 0#64 == 0#64) = true ↔ 0 < n.toNat := by
  rw [← Bool.not_eq_false, zero_iff, Nat.pos_iff_ne_zero, ne_eq, ← BitVec.toNat_inj]; rfl

theorem zero_ne {n : W64} : (Bi.eq.eval n 0#64 == 0#64) = true ↔ n ≠ 0#64 := by
  rw [← Bool.not_eq_false, zero_iff]

/-- `cmp n, m` and `jb`. -/
theorem lt_iff {n m : W64} : (Bi.ult.eval n m == 0#64) = false ↔ n.toNat < m.toNat := by
  show ((cond (BitVec.ult n m) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [← BitVec.lt_def, ← BitVec.ult_iff_lt]
  cases BitVec.ult n m <;> decide

theorem le_iff {n m : W64} : (Bi.ult.eval n m == 0#64) = true ↔ m.toNat ≤ n.toNat := by
  rw [← Bool.not_eq_false, lt_iff, Nat.not_lt]

/-- `cmp n, m` and `jne`. -/
theorem x86_more {n m : W64} : (Bi.xor.eval (Bi.eq.eval n m) 1#64 == 0#64) = false ↔ n ≠ m := by
  show ((cond (n == m) 1#64 0#64 : W64) ^^^ 1#64 == 0#64) = false ↔ _
  rw [ne_eq, ← beq_iff_eq (a := n)]
  cases n == m <;> decide

theorem x86_last {n m : W64} : (Bi.xor.eval (Bi.eq.eval n m) 1#64 == 0#64) = true ↔ n = m := by
  rw [← Bool.not_eq_false, x86_more, Decidable.not_not]

/-- `subs n - i, 1` and `b.ne`. -/
theorem arm_more {n i : W64} :
    (Bi.eq.eval (Bi.eq.eval (n - i) 1#64) 0#64 == 0#64) = false ↔ n ≠ i + 1#64 := by
  have e : (n - i == 1#64) = (n == i + 1#64) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor <;> intro h
    · rw [← h, BitVec.add_comm, BitVec.sub_add_cancel]
    · rw [h, BitVec.add_comm, BitVec.add_sub_cancel]
  show ((cond (cond (n - i == 1#64) 1#64 0#64 == 0#64) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [e, ne_eq, ← beq_iff_eq (a := n)]
  cases n == i + 1#64 <;> decide

theorem arm_last {n i : W64} :
    (Bi.eq.eval (Bi.eq.eval (n - i) 1#64) 0#64 == 0#64) = true ↔ n = i + 1#64 := by
  rw [← Bool.not_eq_false, arm_more, Decidable.not_not]

/-- `cmp n, m` and `b.lo`. -/
theorem arm_lt {n m : W64} :
    (Bi.eq.eval (Bi.xor.eval (Bi.ult.eval n m) 1#64) 0#64 == 0#64) = false ↔ n.toNat < m.toNat := by
  show ((cond ((cond (BitVec.ult n m) 1#64 0#64 : W64) ^^^ 1#64 == 0#64) 1#64 0#64 : W64) == 0#64) =
    false ↔ _
  rw [← BitVec.lt_def, ← BitVec.ult_iff_lt]
  cases BitVec.ult n m <;> decide

theorem arm_le {n m : W64} :
    (Bi.eq.eval (Bi.xor.eval (Bi.ult.eval n m) 1#64) 0#64 == 0#64) = true ↔ m.toNat ≤ n.toNat := by
  rw [← Bool.not_eq_false, arm_lt, Nat.not_lt]

/-- `cmp n, m` and `b.ne`. -/
theorem arm_ne {n m : W64} : (Bi.eq.eval (Bi.eq.eval n m) 0#64 == 0#64) = false ↔ n ≠ m := by
  show ((cond ((cond (n == m) 1#64 0#64 : W64) == 0#64) 1#64 0#64 : W64) == 0#64) = false ↔ _
  rw [ne_eq, ← beq_iff_eq (a := n)]
  cases n == m <;> decide

theorem arm_eq {n m : W64} : (Bi.eq.eval (Bi.eq.eval n m) 0#64 == 0#64) = true ↔ n = m := by
  rw [← Bool.not_eq_false, arm_ne, Decidable.not_not]

/-- `asif_m64_more` compares `n >> 54` with 0. -/
theorem lt_of_shr {n : W64} (h : Bi.shr.eval n 54#64 = 0#64) : n.toNat < 2^54 := by
  have h : (n >>> (54 % 64)).toNat = 0 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
  simp only [Nat.reduceMod, Nat.reducePow] at h ⊢
  omega

theorem shl_one (n : W64) : Bi.shl.eval n 1#64 = n + n := by
  apply BitVec.eq_of_toNat_eq
  show (n <<< (1 % 64)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]
  simp only [Nat.reduceMod, Nat.reducePow]
  omega

/-! Loads and stores -/

variable {h : Heap} {l : List W64} {r a n i : Nat} {w : Bool}

/-- A load from the array that changes. -/
theorem read_same (p : h.Array 8 r n true) (len : l.length = n) (lt : i < n) :
    BitVec.ofNat 64 ((h.fill 8 r l).mem.read (r + 8*i) 8) = nth l i := by
  subst len
  apply BitVec.eq_of_toNat_eq
  have := (l.getD i 0#64).isLt
  rw [BitVec.toNat_ofNat, Heap.read_fill p lt]
  show _ % 256^8 % 2^64 = (l.getD i 0#64).toNat
  omega

/-- A load from an array that does not meet it. -/
theorem read_apart (o : Apart r (8*l.length) a (8*n)) (lt : i < n) :
    BitVec.ofNat 64 ((h.fill 8 r l).mem.read (a + 8*i) 8) = nth (h.words 8 a n) i := by
  rw [← Heap.words_getD (h := h.fill 8 r l) lt, Heap.words_fill_apart o.symm]; rfl

/-- A store to limb `i`. -/
theorem store_same (len : l.length = n) (lt : i < n) (v : W64) :
    (h.fill 8 r l).store (r + 8*i) 8 v.toNat = h.fill 8 r (setNth l i v) :=
  Heap.store_fill (len ▸ lt) v

end AsIf.Machine.Limb
