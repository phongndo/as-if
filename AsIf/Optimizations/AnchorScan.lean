import Init.Data.BitVec.Bitblast

/-!
A packed scan over toggle and reset masks, in increasing bit order.
For disjoint masks a reset observes the incoming bit and clears the
state for the next bit. Both initial states and every width are allowed.
Only the low `n` bits of the masks and result matter.
-/
namespace AsIf.Optimizations.AnchorScan

/-- Carryless product of `T` and `2^n - 1`. -/
def product : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, T => T ^^^ (product n T <<< 1)

/-- Equivalently, xor the shifts by `0` through `n`. -/
theorem product_succ (n T : Nat) :
    product (n + 1) T = product n T ^^^ (T <<< n) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    calc
      product (n + 2) T = T ^^^ ((product n T ^^^ (T <<< n)) <<< 1) := by
        rw [product, ih]
      _ = product (n + 1) T ^^^ (T <<< (n + 1)) := by
        rw [Nat.shiftLeft_xor_distrib, ← Nat.xor_assoc, Nat.shiftLeft_add, product]

/-- State before position `i`, starting from `j`. -/
def before (T R : Nat) (j : Bool) : Nat → Bool
  | 0 => j
  | i + 1 => if R.testBit i then false else T.testBit i ^^ before T R j i

/-- For disjoint masks, sample the entering state at all resets with
one carryless product and ordinary addition. -/
def act (n T R : Nat) (j : Bool) : Nat :=
  let P := product n T
  let A := P &&& R
  let U := (2 ^ n - 1) ^^^ R
  R &&& (P ^^^ (U + 2 * A + j.toNat))

variable {n T R i : Nat} {j : Bool}

/-- Parity of the first `i` toggles, ignoring resets. -/
def parity (T : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => T.testBit i ^^ parity T i

theorem testBit_product (hi : i < n) :
    (product n T).testBit i = parity T (i + 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [product, parity]
    | succ i => simp [product, parity, ih (i := i) (by omega)]

/-- `U` and `A` are disjoint below `n`, so their sum has the same
low bits as their bitwise union. -/
private theorem left_bit {P : Nat} (hi : i < n) :
    (BitVec.ofNat n (((2 ^ n - 1) ^^^ R) + (P &&& R))).getLsbD i =
      (!R.testBit i || P.testBit i) := by
  rw [BitVec.ofNat_add, BitVec.add_eq_or_of_and_eq_zero]
  · cases hr : R.testBit i <;> simp [BitVec.getElem_eq_testBit_toNat, hi, hr]
  · ext k hk
    cases hr : R.testBit k <;> simp [BitVec.getElem_eq_testBit_toNat, hk, hr]

private theorem sum_bit (x y : Nat) (hi : i < n) :
    (x + y + j.toNat).testBit i =
      ((BitVec.ofNat n x).getLsbD i ^^ ((BitVec.ofNat n y).getLsbD i ^^
        BitVec.carry i (BitVec.ofNat n x) (BitVec.ofNat n y) j)) := by
  rw [← BitVec.getLsbD_add_add_bool hi]
  simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_ofBool, Nat.mod_add_mod, Nat.add_mod_mod, Nat.testBit_mod_two_pow, hi,
    decide_true, Bool.true_and]

/-- At a reset the two addends agree, setting the next carry to the
current prefix parity. Elsewhere they are 1 and 0, propagating the carry. -/
private theorem carry_eq (hi : i ≤ n) :
    BitVec.carry i
      (BitVec.ofNat n (((2 ^ n - 1) ^^^ R) + (product n T &&& R)))
      (BitVec.ofNat n (product n T &&& R)) j =
      (parity T i ^^ before T R j i) := by
  induction i with
  | zero => simp [parity, before]
  | succ i ih =>
    have lt : i < n := hi
    rw [BitVec.carry_succ, left_bit lt, BitVec.getLsbD_ofNat, decide_eq_true lt,
      Bool.true_and, Nat.testBit_and, testBit_product lt, ih (by omega), before]
    cases R.testBit i
    · cases ht : T.testBit i <;> simp [parity, ht]
    · cases parity T (i + 1) <;> simp

/-- A toggle overlapping a reset flips the reported bit at that
position. Clearing the state still takes precedence for the next bit. -/
theorem testBit_act_general (hi : i < n) :
    (act n T R j).testBit i = (R.testBit i && (T.testBit i ^^ before T R j i)) := by
  simp only [act, Nat.testBit_and, Nat.testBit_xor]
  rw [Nat.two_mul, ← Nat.add_assoc, sum_bit _ _ hi, left_bit hi, BitVec.getLsbD_ofNat,
    decide_eq_true hi, Bool.true_and, Nat.testBit_and, carry_eq (Nat.le_of_lt hi),
    testBit_product hi]
  cases R.testBit i <;> cases ht : T.testBit i <;> simp [parity, ht]

/-- At a reset, disjointness makes the inclusive toggle parity in `P`
equal to the parity strictly before this position. -/
theorem testBit_act (hd : ∀ k < n, (T.testBit k && R.testBit k) = false) (hi : i < n) :
    (act n T R j).testBit i = (R.testBit i && before T R j i) := by
  rw [testBit_act_general hi, Bool.and_xor_distrib_left, Bool.and_comm _ (T.testBit i),
    hd i hi, Bool.false_xor]

theorem testBit_act_mod (hd : ∀ k < n, (T.testBit k && R.testBit k) = false) (hi : i < n) :
    (act n T R j % 2 ^ n).testBit i = (R.testBit i && before T R j i) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, testBit_act hd hi]

/-- Truncate the carryless product to `n` bits and compute the rest of
the expression with `n`-bit complement and wrapping arithmetic. -/
theorem act_mod (n T R : Nat) (j : Bool) :
    act n T R j % 2 ^ n =
      let p := BitVec.ofNat n (product n T)
      let r := BitVec.ofNat n R
      let a := p &&& r
      (r &&& (p ^^^ (~~~r + 2 * a + BitVec.ofNat n j.toNat))).toNat := by
  have ones : BitVec.ofNat n (2 ^ n - 1) = BitVec.allOnes n := by
    rw [BitVec.allOnes, BitVec.ofNatLT_eq_ofNat]
  rw [← BitVec.toNat_ofNat]
  simp only [act, BitVec.ofNat_and, BitVec.ofNat_xor, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_eq_ofNat, ones, BitVec.allOnes_xor]

end AsIf.Optimizations.AnchorScan
