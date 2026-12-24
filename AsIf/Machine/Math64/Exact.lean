import AsIf.Machine.Arith
import AsIf.Machine.Convert
import AsIf.Machine.Float
import AsIf.Machine.Lift
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Shared
import AsIf.Math64.Source.Fma
import AsIf.Math64.Source.Fmaf

/-!
The contracts of `asif_m64_round_even`, `as_if_fma_cr` and `as_if_fmaf_cr` for any registers, and
what their proofs on both machines share. They have no precondition.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- A function of three doubles without a number of steps. -/
def ternary' (f : W64 → W64 → W64 → W64) (c : Call) : Callee where
  call := c
  f
    | 0, [x, y, z] => f x y z
    | _, _ => 0#64

/-- `asif_m64_round_even(m, e)` with the halves of `m`. -/
def round_even (c : Call) : Callee where
  call := c
  f
    | 0, [l, h, e] => asif_m64_round_even (h ++ l) e
    | _, _ => 0#64

/-- `as_if_fmaf_cr(x, y, z)`, with binary32 words in the low halves. -/
def fmaf_cr (c : Call) : Callee where
  call := c
  f
    | 0, [x, y, z] => up (as_if_fmaf_cr (lo x) (lo y) (lo z))
    | _, _ => 0#64

namespace Exact

/-! ### `asif_m64_round_even` -/

/-- The amount of the shift. -/
def amount (e : W64) : W64 := bif BitVec.ult e 0x498#64 then 0x4e2#64 - e else 74#64

theorem amount_range {e : W64} (t : BitVec.ult (amount e) 128#64 = true) :
    74 ≤ (amount e).toNat ∧ (amount e).toNat < 128 := by
  refine ⟨?_, of_decide_eq_true t⟩
  unfold amount
  cases c : BitVec.ult e 0x498#64
  · exact Nat.le_refl 74
  · have := of_decide_eq_true c
    rw [Bool.cond_true, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat] at *
    omega

theorem shl_sub (x a : W64) (n : Nat) : (x - a) <<< n = x <<< n - a <<< n := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.shiftLeft_eq_mul_twoPow, BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.neg_mul,
    ← BitVec.sub_eq_add_neg]

/-- The code of the exponent. -/
theorem base_eq (e : W64) : (bif BitVec.ult e 0x498#64 then 0#64 else e - 0x498#64) <<< 52 =
    bif BitVec.ult e 0x498#64 then 0#64 else e <<< 52 - 0x4980000000000000#64 := by
  cases BitVec.ult e 0x498#64
  · rw [Bool.cond_false, Bool.cond_false, shl_sub,
      show (0x498#64 : W64) <<< 52 = 0x4980000000000000#64 by decide]
  · rw [Bool.cond_true, Bool.cond_true]; exact BitVec.zero_shiftLeft _

def cap (c : W64) : W64 := bif BitVec.ult c 0x7ff0000000000000#64 then c else 0x7ff0000000000000#64

/-- The function in the names of the machine: `q` is the quotient, `r1` and `r0` are the halves of
the rest, `h1` and `h0` those of one half of a unit. -/
theorem round_even_of {l h e s q r1 r0 h1 h0 c : W64} (hs : s = amount e)
    (t : BitVec.ult s 128#64 = true) (hq : q = shrLo h l (s.toNat % 128))
    (e0 : r0 = l - q <<< (s.toNat % 128))
    (e1 : r1 = h - shlHi (h >>> (s.toNat % 128)) q (s.toNat % 128) -
      bit64 (BitVec.ult l (q <<< (s.toNat % 128))))
    (g1 : h1 = bif decide ((s - 1#64).toNat % 128 < 64) then 0#64
      else 1#64 <<< ((s - 1#64).toNat % 64))
    (g0 : h0 = bif decide ((s - 1#64).toNat % 128 < 64) then 1#64 <<< ((s - 1#64).toNat % 64)
      else 0#64)
    (hc : c = (bif BitVec.ult e 0x498#64 then 0#64 else e <<< 52 - 0x4980000000000000#64) + q) :
    asif_m64_round_even (h ++ l) e =
      cap (c + bit64 (borrowOut h1 r1 (BitVec.ult h0 r0) ||
        (r1 == h1 && r0 == h0 && !(q &&& 1#64 == 0#64)))) := by
  have b := amount_range (hs ▸ t)
  rw [← hs] at b
  have p : (s - 1#64).toNat = s.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  rw [Nat.mod_eq_of_lt b.2] at hq e0 e1
  rw [BitVec.ushiftRight_eq_zero (by omega : 64 ≤ s.toNat)] at e1
  have d : decide ((s - 1#64).toNat % 128 < 64) = false := decide_eq_false (by omega)
  rw [d, Bool.cond_false] at g1 g0
  have z1 : shlHi 0#64 1#64 (s - 1#64).toNat = h1 := by
    rw [g1, ← Nat.mod_eq_of_lt (show (s - 1#64).toNat < 128 by omega), ← shlHi_one, d,
      Bool.cond_false, Nat.mod_mod_of_dvd _ (by decide)]
  have z0 : 1#64 <<< (s - 1#64).toNat = h0 := by
    rw [g0]; exact BitVec.shiftLeft_eq_zero (by omega)
  show asif_m64_round_even (wide h l) e = _
  simp only [asif_m64_round_even, machine_wide, machine_simp]
  rw [show (bif BitVec.ult e 0x498#64 then 0x4e2#64 - e else 74#64) = s from hs.symm, t,
    Bool.cond_true, z1, z0, ← hq, ← e0, ← e1, base_eq, ← hc]
  rfl

theorem cap_stay (c : W64) : cap (c + bit64 false) = cap c := by
  rw [show bit64 false = 0#64 from rfl, BitVec.add_zero]

/-- The test for a half after the two comparisons, in the order of each machine. -/
theorem tie_x86 {a b z v : Bool} (h : (z || !(a && b)) = v) : (false || a && b && !z) = !v := by
  revert h; cases a <;> cases b <;> cases z <;> cases v <;> decide
theorem tie_arm {a b z v : Bool} (h : (!z && a && b) = v) : (false || a && b && !z) = v := by
  revert h; cases a <;> cases b <;> cases z <;> cases v <;> decide

/-- The number is less than one half of the least subnormal number. -/
theorem round_even_big {l h e s : W64} (hs : s = amount e) (t : BitVec.ult s 128#64 = false) :
    asif_m64_round_even (h ++ l) e = 0#64 := by
  show asif_m64_round_even (wide h l) e = _
  simp only [asif_m64_round_even, machine_wide, machine_simp]
  rw [show (bif BitVec.ult e 0x498#64 then 0x4e2#64 - e else 74#64) = s from hs.symm, t,
    Bool.cond_false]

/-! ### NaNs -/

theorem see_nan {a : W64} (h : isNaN64 a = true) : see a = .nan := by
  have h : 0x7ff0000000000000 < a.toNat % 2^63 := of_decide_eq_true h
  exact ite_eq_left h

theorem dadd_right_nan (a : W64) {b : W64} (h : isNaN64 b = true) :
    dadd a b = 0x7ff8000000000000#64 := by
  rw [dadd_eq, see_nan h]
  cases see a <;> rfl

theorem dadd_left_nan {a : W64} (b : W64) (h : isNaN64 a = true) :
    dadd a b = 0x7ff8000000000000#64 := by rw [dadd_comm, dadd_right_nan b h]

theorem dsub_left_nan {a : W64} (b : W64) (h : isNaN64 a = true) :
    dsub a b = 0x7ff8000000000000#64 := dadd_left_nan (dneg b) h

theorem dsub_right_nan (a : W64) : dsub a 0x7ff8000000000000#64 = 0x7ff8000000000000#64 :=
  dadd_right_nan a (b := dneg 0x7ff8000000000000#64) (by decide +kernel)

theorem d2f_of_nan {a : W64} (h : isNaN64 a = true) : d2f a = 0x7fc00000#32 := by
  have r : Fused.read Format.binary64 a.toNat = .nan := see_nan h
  unfold d2f
  rw [r]

/-! ### `as_if_fmaf_cr` -/

/-- The error of the sum `t` of `p` and `z`, with the operands in the order of the machine. -/
def rest (p z t : W64) : W64 := dadd (dsub z (dsub t p)) (dsub p (dsub t (dsub t p)))

theorem rest_nan (p z : W64) {t : W64} (h : isNaN64 t = true) :
    rest p z t = 0x7ff8000000000000#64 := by
  unfold rest
  rw [dsub_left_nan p h, dsub_right_nan]
  exact dadd_left_nan _ (by decide +kernel)

/-- The result from the sum `t` and its error `r`. -/
def odd (t r : W64) : W64 :=
  bif dlt 0#64 (dabs r) && t &&& 1#64 == 0#64 then
    bif dlt 0#64 t == dlt 0#64 r then t + 1#64 else t - 1#64
  else t

theorem fmaf_eq (x y z : W) :
    let p := dmul (f2d x) (f2d y)
    let t := dadd p (f2d z)
    as_if_fmaf_cr x y z = d2f (odd t (rest p (f2d z) t)) := by
  dsimp only
  unfold rest
  rw [dadd_comm (dsub (f2d z) _)]
  rfl

theorem fmaf_nan {x y z : W} (h : isNaN64 (dadd (dmul (f2d x) (f2d y)) (f2d z)) = true) :
    as_if_fmaf_cr x y z = 0x7fc00000#32 := by
  rw [fmaf_eq, rest_nan _ _ h, ← d2f_of_nan h]
  unfold odd
  rw [show dlt 0#64 (dabs 0x7ff8000000000000#64) = false by decide +kernel, Bool.false_and,
    Bool.cond_false]

/-! Tests of a number against zero, from the flags of each machine. -/

theorem key_dabs (a : W64) : Range.key (dabs a) = (Range.key a).natAbs := by
  have := a.isLt
  rw [Range.key_abs, Range.key_eq, Range.abs_toNat, ite_eq_right (by omega), Nat.mod_mod]

theorem nan_dabs (a : W64) : isNaN64 (dabs a) = isNaN64 a := by
  unfold isNaN64
  rw [Range.abs_toNat, Nat.mod_mod]

theorem deq_eq (a b : W64) : deq a b = (dle a b && dle b a) := by
  unfold deq dle Ordered.ordEq Ordered.ordLe
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem flags_x86 (a : W64) :
    (dlt a 0#64 || dlt 0#64 a) = dlt 0#64 (dabs a) ∧
      (!(!dle 0#64 a || !(dlt a 0#64 || dlt 0#64 a))) = dlt 0#64 a := by
  have z : isNaN64 0#64 = false := by decide
  have k : Range.key 0#64 = 0 := rfl
  cases n : isNaN64 a <;> constructor <;> rw [Bool.eq_iff_iff] <;>
    simp [Range.dlt_key, Range.dle_key, nan_dabs, key_dabs, z, k, n] <;> omega

theorem flags_arm {a : W64} (n : isNaN64 a = false) :
    (!deq a 0#64) = dlt 0#64 (dabs a) ∧
      (!deq a 0#64 && dlt a 0#64 == (isNaN64 a || isNaN64 0#64)) = dlt 0#64 a := by
  have z : isNaN64 0#64 = false := by decide
  have k : Range.key 0#64 = 0 := rfl
  rw [deq_eq, n, z]
  constructor <;> rw [Bool.eq_iff_iff] <;>
    simp only [Bool.not_eq_true', Bool.or_false, beq_false, ← Bool.not_eq_true, Bool.and_eq_true,
      Range.dlt_key, Range.dle_key, nan_dabs, key_dabs, n, z, k, true_and] <;> omega

/-- No number is greater than zero in size if it is zero or a NaN. -/
theorem zero_arm {a : W64} (h : deq a 0#64 = true) : dlt 0#64 (dabs a) = false := by
  have n : isNaN64 a = false := by
    rw [deq_eq, Bool.and_eq_true] at h
    exact (Range.dle_key.mp h.1).1
  rw [← (flags_arm n).1, h]; rfl

theorem zero_nan {a : W64} (h : isNaN64 a = true) : dlt 0#64 (dabs a) = false := by
  rw [← Bool.not_eq_true, Range.dlt_key, nan_dabs, h]
  simp

theorem not_beq (a b : Bool) : (a == !b) = !(a == b) := by cases a <;> cases b <;> rfl

theorem odd_stay {t r : W64} (h : dlt 0#64 (dabs r) = false) : odd t r = t := by
  unfold odd
  rw [h, Bool.false_and, Bool.cond_false]

theorem odd_odd {t : W64} (r : W64) (h : (t &&& 1#64 == 0#64) = false) : odd t r = t := by
  unfold odd
  rw [h, Bool.and_false, Bool.cond_false]

theorem odd_move {t r : W64} (o : (t &&& 1#64 == 0#64) = true) (v : dlt 0#64 (dabs r) = true) :
    odd t r = bif dlt 0#64 t == dlt 0#64 r then t + 1#64 else t - 1#64 := by
  unfold odd
  rw [o, v, Bool.and_true, Bool.cond_true]

end Exact

end AsIf.Machine.Math64
