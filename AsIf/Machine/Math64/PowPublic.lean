import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.Exp
import AsIf.Machine.Math64.ExpWays
import AsIf.Machine.Math64.Log
import AsIf.Machine.Math64.Pow
import AsIf.Machine.Math64.PowerRound
import AsIf.Math64.DefinedLogRound

/-!
What the proofs of `as_if_pow_cr` on both machines share: the tests of the machine code in the terms
of the source, and the way through `pow_ln`, `pow_exp` and `pow_near`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range Places

/-- A function that does not depend on the number of steps. -/
theorem leaf {α : Type} [Inhabited α] {g : Nat → Option α} {r : α} (h : ∀ n, g n = some r) :
    r = limit g := by
  rw [show g = fun _ => some r from funext h, limit_some]

/-- The two ways of a condition, for every number of steps. `simp` would leave the choice to the
kernel, which then unfolds the functions in it. -/
theorem way_true {α : Type} {c : Bool} {f g h : Nat → α} (e : ∀ n, f n = cond c (g n) (h n))
    (t : c = true) : ∀ n, f n = g n := fun n => by rw [e, t, Bool.cond_true]
theorem way_false {α : Type} {c : Bool} {f g h : Nat → α} (e : ∀ n, f n = cond c (g n) (h n))
    (t : c = false) : ∀ n, f n = h n := fun n => by rw [e, t, Bool.cond_false]

theorem bne_true {a b : W} (h : (a == b) = false) : (a != b) = true := by rw [bne, h]; rfl
theorem bne_false {a b : W} (h : (a == b) = true) : (a != b) = false := by rw [bne, h]; rfl

/-! ### Tests -/

theorem ult_next {w : Nat} {a c d : BitVec w} (h : d.toNat = c.toNat + 1) :
    BitVec.ult c a = !BitVec.ult a d := by
  rw [BitVec.ult, BitVec.ult, ← decide_not, decide_eq_decide]
  omega

theorem ule_not {w : Nat} (a c : BitVec w) : BitVec.ule c a = !BitVec.ult a c := by
  rw [BitVec.ule, BitVec.ult, ← decide_not, decide_eq_decide]
  omega

/-- The rest of a register does not count in a test of its low byte. -/
theorem low_byte (u : W64) {k : W64} (hk : k &&& 255#64 = 0#64) (b : Bool) :
    (u &&& k ||| bit64 b) &&& 255#64 = bit64 b := by
  have e : (u &&& k ||| bit64 b) &&& 255#64 = u &&& (k &&& 255#64) ||| bit64 b &&& 255#64 := by
    rw [← BitVec.and_assoc]
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_or, Bool.and_or_distrib_right]
  rw [e, hk, BitVec.and_zero, BitVec.zero_or]
  cases b <;> decide

theorem both_bytes (u v : W64) {j k : W64} (hj : j &&& 255#64 = 0#64) (hk : k &&& 255#64 = 0#64)
    (a b : Bool) : ((u &&& j ||| bit64 a) &&& 255#64 &&& ((v &&& k ||| bit64 b) &&& 255#64) &&&
      255#64 == 1#64) = (a && b) := by
  rw [low_byte u hj, low_byte v hk]
  cases a <;> cases b <;> decide

theorem one_byte (u : W64) {j : W64} (hj : j &&& 255#64 = 0#64) (a b : Bool) :
    ((u &&& j ||| bit64 a) &&& 255#64 &&& bit64 b &&& 255#64 == 1#64) = (a && b) := by
  rw [low_byte u hj]
  cases a <;> cases b <;> decide

theorem either_byte (a b : Bool) :
    (((bit64 a ||| 0x7ff0000000000000#64) &&& 255#64 ||| bit64 b) == 1#64) = (b || a) := by
  cases a <;> cases b <;> decide

/-- The test for a NaN with `ccmp`. -/
theorem nan_arm64 (a b : W64) :
    ((!BitVec.ult b 0x7ff0000000000001#64 || !BitVec.ult a 0x7ff0000000000000#64) &&
      !(BitVec.ult b 0x7ff0000000000001#64 && a == 0x7ff0000000000000#64)) =
    (!BitVec.ult a 0x7ff0000000000001#64 || !BitVec.ult b 0x7ff0000000000001#64) := by
  have e : BitVec.ult a 0x7ff0000000000001#64 =
      (BitVec.ult a 0x7ff0000000000000#64 || a == 0x7ff0000000000000#64) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, BitVec.ult, BitVec.ult, decide_eq_true_eq,
      decide_eq_true_eq, ← BitVec.toNat_inj]
    change _ < 0x7ff0000000000001 ↔ _ < 0x7ff0000000000000 ∨ _ = 0x7ff0000000000000
    omega
  rw [e]
  cases BitVec.ult b 0x7ff0000000000001#64 <;> cases BitVec.ult a 0x7ff0000000000000#64 <;>
    cases a == 0x7ff0000000000000#64 <;> rfl

/-! ### The parts of `x` and `y` -/

theorem abs64_toNat (u : W64) : (u &&& 0x7fffffffffffffff#64).toNat = u.toNat % 2^63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2^63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem negative64 (u : W64) : BitVec.slt u 0#64 = decide (2^63 ≤ u.toNat) := by
  rw [← msb_slt, BitVec.msb_eq_decide]

/-- A comparison of the exponent of `y`. -/
theorem exponent_ult (y : W64) {c d : W64} (hc : c.toNat < 2^11) (h : d.toNat = c.toNat * 2^52) :
    BitVec.ult (y >>> 52 &&& 0x7ff#64) c = BitVec.ult (y &&& 0x7fffffffffffffff#64) d := by
  have l := y.isLt
  have e : (y >>> 52 &&& 0x7ff#64).toNat = y.toNat / 2^52 % 2^11 := by
    rw [BitVec.toNat_and, show (0x7ff#64).toNat = 2^11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, shr64_toNat]
  rw [BitVec.ult, BitVec.ult, e, abs64_toNat, h, decide_eq_decide]
  omega

theorem negative_zero {x : W64} (h : BitVec.slt x 0#64 = true) :
    BitVec.slt (x &&& 0#64 - x) 0#64 = (x == 0x8000000000000000#64) := by
  have l := x.isLt
  have g : 2^63 ≤ x.toNat := of_decide_eq_true (negative64 x ▸ h)
  have m : BitVec.msb x = true := by rw [msb_slt, h]
  rw [← msb_slt, BitVec.msb_and, m, Bool.true_and, BitVec.msb_eq_decide,
    Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_sub,
    show (0#64).toNat = 0 from rfl, show (0x8000000000000000#64).toNat = 2^63 from rfl]
  omega

theorem abs_ne (x : W64) : (x != x &&& 0x7fffffffffffffff#64) = BitVec.slt x 0#64 := by
  have l := x.isLt
  rw [negative64, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, Ne, ← BitVec.toNat_inj,
    abs64_toNat]
  omega

/-- The test of a negative `x` for `c`. -/
theorem abs_neg {x c d : W64} (h : BitVec.slt x 0#64 = true) (hc : c.toNat = d.toNat + 2^63) :
    (x == c) = (x &&& 0x7fffffffffffffff#64 == d) := by
  have l := x.isLt
  have k := c.isLt
  have g : 2^63 ≤ x.toNat := of_decide_eq_true (negative64 x ▸ h)
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, abs64_toNat]
  omega

theorem abs_pos {x : W64} (h : BitVec.slt x 0#64 = false) : x &&& 0x7fffffffffffffff#64 = x := by
  have g : ¬ 2^63 ≤ x.toNat := of_decide_eq_false (negative64 x ▸ h)
  apply BitVec.eq_of_toNat_eq
  rw [abs64_toNat]
  omega

/-- The value for a zero or an infinity. -/
theorem special64 (x y : W64) :
    cond ((BitVec.signExtend 64 (cond (BitVec.ult 0x3ff0000000000000#64 x) 1#32 0#32)) ^^^
      (y >>> 63) != 0#64) 0x7ff0000000000000#64 0#64 =
    cond (BitVec.slt y 0#64 == !BitVec.ult x 0x3ff0000000000001#64) 0#64
      0x7ff0000000000000#64 := by
  rw [ult_next (d := 0x3ff0000000000001#64) (by decide), top64]
  cases BitVec.ult x 0x3ff0000000000001#64 <;> cases BitVec.slt y 0#64 <;> decide

/-! ### The function -/

/-- `x^y` before rounding. -/
def powSum (x y : W64) : Sdd :=
  asif_m64_dd_mul_d (asif_m64_pow_ln (asif_m64_normalize (x &&& 0x7fffffffffffffff#64))) y

def powSign (x y : W64) : W64 :=
  cond (asif_m64_parity64 (y &&& 0x7fffffffffffffff#64) == 1#32) (x &&& 0x8000000000000000#64)
    0#64

/-- The end of `as_if_pow_cr`, for a number `x` that is not zero and `|y| < 2^64`. -/
def powMain (n : Nat) (x y : W64) : Option W64 :=
  cond (dlt 0x40862e6666666666#64 (powSum x y).hi) (some (powSign x y ||| 0x7ff0000000000000#64))
    (cond (dlt (powSum x y).hi 0xc08749999999999a#64) (some (powSign x y))
      (cond ((asif_m64_pow_exp (powSum x y)).sure != 0#32)
        (some (powSign x y ||| (asif_m64_pow_exp (powSum x y)).c))
        ((asif_m64_pow_near n (asif_m64_pow_exp (powSum x y)).c (x &&& 0x7fffffffffffffff#64)
          y).bind fun w => some (powSign x y ||| w))))

theorem pow_eq (n : Nat) (x y : W64) : as_if_pow_cr n x y =
    let ax := x &&& 0x7fffffffffffffff#64
    let ay := y &&& 0x7fffffffffffffff#64
    let p := asif_m64_parity64 ay
    cond (ay == 0#64 || x == 0x3ff0000000000000#64) (some 0x3ff0000000000000#64)
      (cond (!BitVec.ult ax 0x7ff0000000000001#64 || !BitVec.ult ay 0x7ff0000000000001#64)
        (some (dadd x y))
        (cond (ax == 0x3ff0000000000000#64 && p != 0#32)
          (some (powSign x y ||| 0x3ff0000000000000#64))
          (cond ((ax == 0#64 || ax == 0x7ff0000000000000#64) ||
              !BitVec.ult ay 0x43f0000000000000#64)
            (some (powSign x y ||| cond (BitVec.slt y 0#64 == !BitVec.ult ax 0x3ff0000000000001#64)
              0#64 0x7ff0000000000000#64))
            (cond (BitVec.slt x 0#64 && p == 0#32) (some (ddiv (dsub x x) (dsub x x)))
              (cond (BitVec.ult ay 0x3bf0000000000000#64) (some 0x3ff0000000000000#64)
                (powMain n x y)))))) := by
  dsimp only
  have above (a : W64) : (!BitVec.ult a 0x7ff0000000000001#64) =
      BitVec.ult 0x7ff0000000000000#64 a := (ult_next (by decide)).symm
  rw [← special64, above, above, ← ule_not, ← abs_ne x]
  unfold as_if_pow_cr powMain
  rw [show dneg 0x408749999999999a#64 = 0xc08749999999999a#64 by decide +kernel]
  dsimp only
  unfold powSum powSign
  cases asif_m64_pow_near n _ _ y <;> rfl

/-- What holds at the call of `normalize` and after it. -/
structure PowArgs (x y : W64) : Prop where
  x0 : 0 < (x &&& 0x7fffffffffffffff#64).toNat
  x1 : (x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000
  y0 : y &&& 0x7fffffffffffffff#64 ≠ 0#64
  y1 : (y &&& 0x7fffffffffffffff#64).toNat < 0x43f0000000000000

variable {x y : W64}

theorem pow_args (x0 : (x &&& 0x7fffffffffffffff#64 == 0#64) = false)
    (xi : (x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) = false)
    (xn : BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x7ff0000000000001#64 = true)
    (y0 : (y &&& 0x7fffffffffffffff#64 == 0#64) = false)
    (y1 : BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x43f0000000000000#64 = true) :
    PowArgs x y := by
  rw [beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj] at x0 xi
  rw [BitVec.ult, decide_eq_true_eq] at xn y1
  rw [show (0#64).toNat = 0 from rfl] at x0
  rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at xi
  rw [show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl] at xn
  exact ⟨by omega, by omega, beq_eq_false_iff_ne.mp y0, y1⟩

theorem PowArgs.significand (h : PowArgs x y) :
    let n := asif_m64_normalize (x &&& 0x7fffffffffffffff#64)
    2^52 ≤ n.m.toNat ∧ n.m.toNat < 2^53 := by
  obtain ⟨a, b, -⟩ := normalize_eq h.x0 h.x1
  exact ⟨a, b⟩

theorem pow_ln_pair {n : Sscaled} (h0 : 2^52 ≤ n.m.toNat) (h1 : n.m.toNat < 2^53)
    (he : n.e.toNat ≤ 2097) : Pair 0x4100000000000000 (asif_m64_pow_ln n) := by
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) he
  constructor <;> num64_range [asif_m64_pow_ln, asif_m64_ln_reduce, asif_m64_pow_tail,
    asif_m64_dd_mul, asif_m64_two_prod, asif_m64_fast_two_sum]

theorem PowArgs.sum (h : PowArgs x y) : isNaN64 (powSum x y).hi = false ∧
    In (powSum x y).lo (within 0x45f0000000000000) := by
  obtain ⟨a, b, c, -⟩ := normalize_eq h.x0 h.x1
  obtain ⟨p, q⟩ := pow_ln_pair a b c
  have : In y (within 0x43f0000000000000) :=
    Places.In.of_abs (Nat.le_of_lt h.y1) (by decide)
  unfold powSum
  generalize asif_m64_pow_ln _ = l at *
  constructor <;> num64_range [asif_m64_dd_mul_d, asif_m64_two_prod]

/-- The precondition of `pow_exp`. -/
theorem PowArgs.exp (h : PowArgs x y) (c0 : dlt 0x40862e6666666666#64 (powSum x y).hi = false)
    (c1 : dlt (powSum x y).hi 0xc08749999999999a#64 = false) :
    In (powSum x y).hi (within 0x4087500000000000) ∧
      In (powSum x y).lo (within 0x45f0000000000000) := by
  obtain ⟨n, l⟩ := h.sum
  refine ⟨.of_key n ?_ ?_, l⟩
  · have : ¬ key (powSum x y).hi < key 0xc08749999999999a#64 := fun a => by
      rw [dlt_key.mpr ⟨n, by decide +kernel, a⟩] at c1
      cases c1
    have e : key 0xc08749999999999a#64 = -0x408749999999999a := by decide +kernel
    omega
  · have : ¬ key 0x40862e6666666666#64 < key (powSum x y).hi := fun a => by
      rw [dlt_key.mpr ⟨by decide +kernel, n, a⟩] at c0
      cases c0
    have e : key 0x40862e6666666666#64 = 0x40862e6666666666 := by decide +kernel
    omega

/-- The precondition of `pow_near`, and its result. -/
theorem PowArgs.near (h : PowArgs x y) (en : Ends (as_if_pow_cr · x y))
    (eq : ∀ n, as_if_pow_cr n x y = (asif_m64_pow_near n (asif_m64_pow_exp (powSum x y)).c
      (x &&& 0x7fffffffffffffff#64) y).bind fun w => some (powSign x y ||| w)) :
    (x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧ y &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
      (y &&& 0x7fffffffffffffff#64).toNat < 0x43f0000000000000 ∧
      Ends fun n => asif_m64_pow_near n (asif_m64_pow_exp (powSum x y)).c
        (x &&& 0x7fffffffffffffff#64) y) ∧
      powSign x y ||| (limit fun n => asif_m64_pow_near n (asif_m64_pow_exp (powSum x y)).c
        (x &&& 0x7fffffffffffffff#64) y) = limit (as_if_pow_cr · x y) := by
  simp only [eq] at en ⊢
  have r := limit_map (f := fun w => powSign x y ||| w) (pow_near_mono ..) en
  exact ⟨⟨fun e => absurd (congrArg BitVec.toNat e) (Nat.ne_of_gt h.x0), h.y0, h.y1, r.1⟩,
    r.2.symm⟩

/-- The end of the function, for the sum `t` of the machine code. -/
theorem PowArgs.main (h : PowArgs x y) (en : Ends (as_if_pow_cr · x y))
    (eq : ∀ n, as_if_pow_cr n x y = powMain n x y) {t : Sdd} (ht : powSum x y = t) :
    let r := limit (as_if_pow_cr · x y)
    let g := asif_m64_pow_exp t
    isNaN64 t.hi = false ∧
    (dlt 0x40862e6666666666#64 t.hi = true → powSign x y ||| 0x7ff0000000000000#64 = r) ∧
    (dlt 0x40862e6666666666#64 t.hi = false →
      (dlt t.hi 0xc08749999999999a#64 = true → powSign x y = r) ∧
      (dlt t.hi 0xc08749999999999a#64 = false →
        (In t.hi (within 0x4087500000000000) ∧ In t.lo (within 0x45f0000000000000)) ∧
        ((g.sure == 0#32) = false → powSign x y ||| g.c = r) ∧
        ((g.sure == 0#32) = true →
          (x &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧ y &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
            (y &&& 0x7fffffffffffffff#64).toNat < 0x43f0000000000000 ∧
            Ends fun n => asif_m64_pow_near n g.c (x &&& 0x7fffffffffffffff#64) y) ∧
            powSign x y ||| (limit fun n => asif_m64_pow_near n g.c
              (x &&& 0x7fffffffffffffff#64) y) = r))) := by
  subst ht
  dsimp only
  unfold powMain at eq
  refine ⟨h.sum.1, fun a => leaf (way_true eq a), fun a => ⟨fun b => ?_, fun b => ⟨h.exp a b,
    fun c => ?_, fun c => ?_⟩⟩⟩ <;> replace eq := way_false eq a
  · exact leaf (way_true eq b)
  · exact leaf (way_true (way_false eq b) (bne_true c))
  · exact h.near en (way_false (way_false eq b) (bne_false c))

/-- The sum in the order of the operands on x86-64. -/
theorem powSum_x86 (x y : W64) :
    let l := asif_m64_pow_ln (asif_m64_normalize (x &&& 0x7fffffffffffffff#64))
    powSum x y = ⟨dmul y l.hi, dfma y l.lo (dfma y l.hi (dneg (dmul y l.hi)))⟩ := by
  intro l
  unfold powSum asif_m64_dd_mul_d asif_m64_two_prod
  dsimp only
  rw [dmul_comm _ y, dfma_comm _ y, dfma_comm _ y]

/-- The sum in the order of the operands on AArch64. -/
theorem powSum_arm (x y : W64) :
    let l := asif_m64_pow_ln (asif_m64_normalize (x &&& 0x7fffffffffffffff#64))
    powSum x y = ⟨dmul y l.hi, dfma l.lo y (dfma l.hi y (dneg (dmul y l.hi)))⟩ := by
  intro l
  unfold powSum asif_m64_dd_mul_d asif_m64_two_prod
  dsimp only
  rw [dmul_comm _ y]

/-- `b.gt` after a comparison of numbers. -/
theorem above_arm64 {a b : W64} (n : isNaN64 a = false) (m : isNaN64 b = false) :
    (!deq a b && dlt a b == (isNaN64 a || isNaN64 b)) = dlt b a := by
  rw [n, m, ← ExpWays.not_equal n m]
  cases c : dlt a b <;> cases d : dlt b a <;> try rfl
  have c := (dlt_key.mp c).2.2
  have d := (dlt_key.mp d).2.2
  omega

end AsIf.Machine.Math64
