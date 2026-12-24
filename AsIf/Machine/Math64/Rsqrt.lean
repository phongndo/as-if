import AsIf.Machine.Arith
import AsIf.Machine.Float
import AsIf.Machine.InRom
import AsIf.Machine.Lift
import AsIf.Machine.Math64.Bisect
import AsIf.Machine.Math64.Public
import AsIf.Math64.Rsqrt

/-!
The contracts of the functions behind the reciprocal square root, for any registers, and what their
proofs on both machines share. That of `as_if_rsqrt_cr` is `unary'` in `Public.lean`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_rsqrt_guess(m, r)` for a significand of 53 bits and the parity of an exponent. -/
def rsqrt_guess (c : Call) : Callee where
  call := c
  pre
    | [m, r] => 2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ r.toNat ≤ 1
    | _ => False
  f
    | 0, [m, r] => asif_m64_rsqrt_guess m r
    | _, _ => 0#64

/-- `asif_m64_rsqrt_search(m)`. -/
def rsqrt_search (c : Call) : Callee where
  call := c
  f
    | 0, [m] => asif_m64_rsqrt_search m
    | _, _ => 0#64

namespace Rsqrt

/-- The argument of the root in the guess, as both machines add it. -/
theorem add_swap (m c r : W64) : m + c + r = m + r + c := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm c]

/-- The step of the guess for the argument `a` and the first value `y`, with the operands in the
order of the two machines. -/
theorem guess_step (a y : W64) :
    let e := dfma (dneg a) (dfma y y (dneg (dmul y y)))
      (dfma (dneg a) (dmul y y) 0x3ff0000000000000#64)
    dfma e (dmul y 0x3fe0000000000000#64) y = dfma (dmul 0x3fe0000000000000#64 y) e y ∧
      dfma (dmul y 0x3fe0000000000000#64) e y = dfma (dmul 0x3fe0000000000000#64 y) e y := by
  intro e
  rw [dfma_comm e, dmul_comm y]
  exact ⟨rfl, rfl⟩

/-! ### The test of a midpoint -/

/-- The high word of `t^2 * m / 2^64`. -/
def squareHigh (t m : W64) : W64 :=
  mulhu (mulhu t t) m + bit64 (carryOut (mulhu t t * m) (mulhu (t * t) m) false)

theorem mul_high_square (t m : W64) :
    asif_m64_mul_high (BitVec.setWidth 128 t * BitVec.setWidth 128 t) m =
      wide (squareHigh t m) (mulhu t t * m + mulhu (t * t) m) := by
  have e (h l : W64) : shrLo h l 64 = h := wide_high h l
  have z (x : W64) : x >>> 64 = 0#64 := BitVec.ushiftRight_eq_zero (Nat.le_refl 64)
  unfold asif_m64_mul_high squareHigh
  simp only [machine_wide, e, z, BitVec.add_zero]

theorem rsqrt_above_eq (m y : W64) : (asif_m64_rsqrt_above m y != 0) =
    BitVec.ult (squareHigh (2#64 * y - 1#64) m) 0x100000000#64 := by
  have b : ∀ c : Bool, (bit c != 0) = c := by decide
  unfold asif_m64_rsqrt_above
  dsimp only
  rw [b, mul_high_square, Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, wide_toNat, BitVec.ult, decide_eq_true_iff,
    show (0x100000000#64).toNat = 2^32 from rfl, show (0#128).toNat = 0 from rfl]
  have := (mulhu (2#64 * y - 1#64) (2#64 * y - 1#64) * m +
    mulhu ((2#64 * y - 1#64) * (2#64 * y - 1#64)) m).isLt
  omega

/-- The same number as the AArch64 code adds it. -/
theorem squareHigh_swap (t m : W64) : mulhu (mulhu t t) m +
    bit64 (carryOut (mulhu m (t * t)) (mulhu t t * m) false) = squareHigh t m := by
  unfold squareHigh
  rw [carryOut_comm, show mulhu m (t * t) = mulhu (t * t) m by unfold mulhu; rw [Nat.mul_comm]]

/-- AArch64 tests the bits from 32 on. -/
theorem high_bits (x : W64) :
    (x &&& 0xffffffff00000000#64 == 0#64) = BitVec.ult x 0x100000000#64 := by
  have e : x &&& 0xffffffff00000000#64 = x >>> 32 <<< 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have k : ∀ i < 64, (0xffffffff00000000#64).getLsbD i = !decide (i < 32) := by decide
    rw [BitVec.getLsbD_and, k i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : i < 32
    · simp [c]
    · simp [c, hi, show 32 + (i - 32) = i by omega]
  have h := x.isLt
  rw [e, Bool.eq_iff_iff, beq_iff_eq, BitVec.ult, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (0x100000000#64).toNat = 2^32 from rfl, show (0#64).toNat = 0 from rfl]
  omega

/-- The bit 63 does not count if the word is small. -/
theorem high_bits_63 {x : W64} (h : x.toNat < 2^63) :
    (x &&& 0x7fffffff00000000#64 == 0#64) = BitVec.ult x 0x100000000#64 := by
  rw [← high_bits]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k : ∀ i < 64, i ≠ 63 → (0xffffffff00000000#64).getLsbD i =
    (0x7fffffff00000000#64).getLsbD i := by decide
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases c : i = 63
  · subst c
    rw [show x.getLsbD 63 = false from Nat.testBit_lt_two_pow h, Bool.false_and, Bool.false_and]
  · rw [k i hi c]

/-- The high word for a number of 55 bits. -/
theorem squareHigh_lt {t : W64} (m : W64) (h : t.toNat < 2^55) : (squareHigh t m).toNat < 2^63 := by
  have e := mulhu_toNat t t
  have e' := mulhu_toNat (mulhu t t) m
  have a : t.toNat * t.toNat ≤ (2^55-1) * (2^55-1) := Nat.mul_le_mul (by omega) (by omega)
  have b : (mulhu t t).toNat * m.toNat ≤ 2^46 * 2^64 :=
    Nat.mul_le_mul (by omega) (Nat.le_of_lt m.isLt)
  have c := bit64_lt (carryOut (mulhu t t * m) (mulhu (t * t) m) false)
  unfold squareHigh
  rw [BitVec.toNat_add]
  omega

/-! ### The search -/

theorem search_done (m : W64) : (Bisect.search (fun y => asif_m64_rsqrt_above m y != 0) 54).1 =
    asif_m64_rsqrt_search m := by
  unfold Bisect.search asif_m64_rsqrt_search
  generalize 54 = n
  rfl

/-- The test in the loop of the x86 code. -/
theorem rsqrt_x86_test (m y b : W64) :
    let t := Bi.shl.eval (Bi.add.eval b y) 1#64 + 0xffffffffffffffff#64
    let p := Bi.mulhu.eval t t
    (Bi.xor.eval (Bi.eq.eval (Bi.shr.eval (Bi.add.eval (Bi.mulhu.eval p m) (Tr.carry.eval
      (Bi.mul.eval p m) (Bi.mulhu.eval (Bi.mul.eval t t) m) 0#64)) 32#64) 0#64) 1#64 == 0#64) =
      (asif_m64_rsqrt_above m (y + b) != 0) := by
  intro t p
  have ht : t = _ := Bisect.twice_pred y b
  rw [rsqrt_above_eq, ← ht, carry_zero]
  show (bit64 (squareHigh t m >>> ((32#64).toNat % 64) == 0#64) ^^^ 1#64 == 0#64) = _
  generalize squareHigh t m = x
  simp only [machine_simp]

/-- One step of the AArch64 code. -/
theorem rsqrt_arm_step (m y b : W64) :
    let t := Bi.shl.eval (Bi.add.eval b y) 1#64 + 0xffffffffffffffff#64
    let p := Bi.mulhu.eval t t
    Tr.sel.eval (Bi.eq.eval (Bi.eq.eval (Bi.and.eval (Tr.sel.eval (Bi.eq.eval (Tr.carry.eval
      (Bi.mulhu.eval m (Bi.mul.eval t t)) (Bi.mul.eval p m) 0#64) 0#64) (Bi.mulhu.eval p m)
      (Bi.mulhu.eval p m + 1#64)) 0xffffffff00000000#64) 0#64) 0#64) y (Bi.add.eval b y) =
      cond (asif_m64_rsqrt_above m (y + b) != 0) (y + b) y := by
  intro t p
  have ht : t = _ := Bisect.twice_pred y b
  have sel (c : Bool) (x : W64) :
      Tr.sel.eval (Bi.eq.eval (bit64 c) 0#64) x (x + 1#64) = x + bit64 c := by
    cases c
    · exact (BitVec.add_zero x).symm
    · rfl
  rw [rsqrt_above_eq, ← ht, carry_zero, sel, ← high_bits, ← squareHigh_swap]
  show cond (bit64 (bit64 (_ &&& _ == 0#64) == 0#64) == 0#64) (b + y) y = _
  rw [Bisect.beq_bit, Bisect.beq_bit, Bool.not_not, BitVec.add_comm b y]
  rfl

/-! ### The public function -/

theorem and_one (e : W64) : e &&& 1#64 = urem e 2#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [urem, BitVec.toNat_and, BitVec.toNat_umod]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

/-- The number after the guess: the guess if it passes the test. -/
def rsqrtPick (m g : W64) : W64 :=
  cond (!(((BitVec.ult g 0x40000000000000#64) && ((asif_m64_rsqrt_above m g) != 0)) &&
    (!((asif_m64_rsqrt_above m (g + 1#64)) != 0)))) (asif_m64_rsqrt_search m) g

theorem rsqrt_cr_special {x : W64} (h : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = true) :
    as_if_rsqrt_cr x = ddiv 0x3ff0000000000000#64 (dsqrt x) := by
  unfold as_if_rsqrt_cr
  dsimp only
  rw [h, Bool.cond_true]

theorem rsqrt_cr_finite {x : W64} (h : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = false) :
    as_if_rsqrt_cr x = ((0x616#64 - udiv (asif_m64_normalize x).e 2#64) <<< 52) +
      rsqrtPick ((asif_m64_normalize x).m <<< ((asif_m64_normalize x).e &&& 1#64).toNat)
        (asif_m64_rsqrt_guess (asif_m64_normalize x).m ((asif_m64_normalize x).e &&& 1#64)) := by
  rw [and_one]
  unfold as_if_rsqrt_cr rsqrtPick
  dsimp only
  rw [h, Bool.cond_false]

/-- The test for a finite positive number, as the two machines make it. -/
theorem rsqrt_test_x86 (x : W64) : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) =
    !BitVec.ult (x - 1#64) 0x7fefffffffffffff#64 := by
  unfold BitVec.ule BitVec.ult
  rw [← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt.symm
theorem rsqrt_test_arm (x : W64) : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) =
    !(BitVec.ult x 0x7ff0000000000000#64 && !x == 0#64) := by
  rw [Bool.eq_iff_iff, special_iff, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    beq_iff_eq, BitVec.ult, decide_eq_false_iff_not, ← BitVec.toNat_inj,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
    show (0#64).toNat = 0 from rfl]
  omega

/-- The conditions of the calls. -/
theorem rsqrt_calls {x : W64} (h : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = false) :
    (0 < x.toNat ∧ x.toNat < 9223372036854775808) ∧
      4503599627370496 ≤ (asif_m64_normalize x).m.toNat ∧
      (asif_m64_normalize x).m.toNat < 9007199254740992 ∧
      ((asif_m64_normalize x).e &&& 1#64).toNat ≤ 1 := by
  have r : 0 < x.toNat ∧ x.toNat < 0x7ff0000000000000 := by
    have := mt (special_iff x).mpr (by rw [h]; decide)
    omega
  have n := normalize_eq r.1 r.2
  refine ⟨by omega, n.1, n.2.1, ?_⟩
  rw [and_one, urem, BitVec.toNat_umod, show (2#64).toNat = 2 from rfl]
  omega

theorem mask_shift (e : W64) : e <<< 51 &&& 0xfff0000000000000#64 = e >>> 1 <<< 52 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k : ∀ i < 64, (0xfff0000000000000#64).getLsbD i = !decide (i < 52) := by decide
  rw [BitVec.getLsbD_and, k i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases c : i < 52
  · simp [c]
  · simp [c, hi, show ¬ i < 51 by omega, show i - 51 = 1 + (i - 52) by omega]

theorem half_eq (e : W64) : udiv e 2#64 = e >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [udiv, BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem exponent_shift (q : W64) : (0x616#64 - q) <<< 52 = 0x6160000000000000#64 - q <<< 52 := by
  have := q.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (0x616#64).toNat = 0x616 from rfl,
    show (0x6160000000000000#64).toNat = 0x616 * 2^52 from rfl]
  generalize q.toNat = n at *
  omega

/-- The word of the result, as the two machines add it. -/
theorem rsqrt_out_arm (y e : W64) : y - e >>> 1 <<< 52 + 0x6160000000000000#64 =
    ((0x616#64 - udiv e 2#64) <<< 52) + y := by
  rw [half_eq, exponent_shift, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_comm y,
    BitVec.add_assoc, BitVec.add_comm y, ← BitVec.add_assoc, BitVec.add_comm (-_)]
theorem rsqrt_out_x86 (y e : W64) :
    y - (e <<< 51 &&& 0xfff0000000000000#64) + 0x6160000000000000#64 = ((0x616#64 - udiv e 2#64) <<< 52) + y := by
  rw [mask_shift, rsqrt_out_arm]

/-- The two odd numbers of the tests. -/
theorem odd_below (g : W64) : g <<< 1 - 1#64 = 2#64 * g - 1#64 := by
  have e : g <<< 1 = 2#64 * g := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, Nat.mul_comm]
    rfl
  rw [e]
theorem odd_above (g : W64) : g + g + 1#64 = 2#64 * (g + 1#64) - 1#64 ∧
    g <<< 1 + 1#64 = 2#64 * (g + 1#64) - 1#64 := by
  have := g.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat] <;> omega

/-- The two tests of the x86 code. -/
theorem below_x86 (m g : W64) : (asif_m64_rsqrt_above m g != 0) =
    BitVec.ult (squareHigh (g <<< 1 - 1#64) m) 0x100000000#64 := by
  rw [odd_below, rsqrt_above_eq]
theorem next_x86 (m g : W64) : (asif_m64_rsqrt_above m (g + 1#64) != 0) =
    BitVec.ult (squareHigh (g + g + 1#64) m) 0x100000000#64 := by
  rw [(odd_above g).1, rsqrt_above_eq]

/-- The two tests of the AArch64 code. The second one is made for a guess below `2^54`. -/
theorem below_arm (m g : W64) : (asif_m64_rsqrt_above m g != 0) =
    (squareHigh (g <<< 1 - 1#64) m &&& 0xffffffff00000000#64 == 0#64) := by
  rw [high_bits, below_x86]
theorem next_arm (m : W64) {g : W64} (h : BitVec.ult g 0x40000000000000#64 = true) :
    (asif_m64_rsqrt_above m (g + 1#64) != 0) =
      (squareHigh (g <<< 1 + 1#64) m &&& 0x7fffffff00000000#64 == 0#64) := by
  rw [BitVec.ult, decide_eq_true_iff, show (0x40000000000000#64).toNat = 2^54 from rfl] at h
  rw [high_bits_63 (squareHigh_lt m ?_), (odd_above g).2, rsqrt_above_eq]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl]
  omega

/-- The same tests with the sum as the AArch64 code has it. -/
theorem lowSwap {t m k : W64} {c : Bool} (h : (mulhu (mulhu t t) m +
    bit64 (carryOut (mulhu m (t * t)) (mulhu t t * m) false) &&& k == 0#64) = c) :
    (squareHigh t m &&& k == 0#64) = c := by rwa [← squareHigh_swap]

/-- What the code returns on each way. -/
theorem rsqrtPick_eq {m g : W64} {a b c : Bool} (ha : BitVec.ult g 0x40000000000000#64 = a)
    (hb : (asif_m64_rsqrt_above m g != 0) = b) (hc : (asif_m64_rsqrt_above m (g + 1#64) != 0) = c) :
    rsqrtPick m g = cond (!((a && b) && !c)) (asif_m64_rsqrt_search m) g := by
  unfold rsqrtPick; rw [ha, hb, hc]
theorem rsqrtPick_big {m g : W64} (h : BitVec.ult g 0x40000000000000#64 = false) :
    rsqrtPick m g = asif_m64_rsqrt_search m := by
  rw [rsqrtPick_eq h rfl rfl, Bool.false_and, Bool.false_and, Bool.not_false, Bool.cond_true]
theorem rsqrtPick_below {m g : W64} (h : (asif_m64_rsqrt_above m g != 0) = false) :
    rsqrtPick m g = asif_m64_rsqrt_search m := by
  rw [rsqrtPick_eq rfl h rfl, Bool.and_false, Bool.false_and, Bool.not_false, Bool.cond_true]
theorem rsqrtPick_next {m g : W64} (h : (asif_m64_rsqrt_above m (g + 1#64) != 0) = true) :
    rsqrtPick m g = asif_m64_rsqrt_search m := by
  rw [rsqrtPick_eq rfl rfl h, Bool.not_true, Bool.and_false, Bool.not_false, Bool.cond_true]
theorem rsqrtPick_good {m g : W64} (ha : BitVec.ult g 0x40000000000000#64 = true)
    (hb : (asif_m64_rsqrt_above m g != 0) = true)
    (hc : (asif_m64_rsqrt_above m (g + 1#64) != 0) = false) : rsqrtPick m g = g := by
  rw [rsqrtPick_eq ha hb hc, Bool.and_true, Bool.not_false, Bool.and_true, Bool.not_true,
    Bool.cond_false]

/-- The end of each way. -/
theorem exit_x86 {m g y : W64} (e : W64) (k : rsqrtPick m g = y) :
    y - (e <<< 51 &&& 0xfff0000000000000#64) + 0x6160000000000000#64 =
      ((0x616#64 - udiv e 2#64) <<< 52) + rsqrtPick m g := by rw [k, rsqrt_out_x86]
theorem exit_arm {m g y : W64} (e : W64) (k : rsqrtPick m g = y) :
    y - e >>> 1 <<< 52 + 0x6160000000000000#64 =
      ((0x616#64 - udiv e 2#64) <<< 52) + rsqrtPick m g := by rw [k, rsqrt_out_arm]

end Rsqrt

end AsIf.Machine.Math64
