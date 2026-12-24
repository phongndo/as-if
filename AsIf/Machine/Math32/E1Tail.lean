import AsIf.Machine.Math32.Cases
import AsIf.MathCore.Source

/-!
The value of `asif_mc_e1e_tail` for an argument from `2^25` to `2^126`, as the two machines compute
it. The definition compares a product of 64 bits with a power of 2, the machines shift the product.
-/

namespace AsIf.Machine.E1Tail

open AsIf.MathCore

/-- The arguments with which `as_if_e1ef_cr` calls the function. -/
abbrev Arg (ux : W) : Prop := Span.Is ux [(0x4c000000, 0x7e7fffff)]

variable {ux q : W}

theorem Arg.nat (h : Arg ux) : 0x4c000000 ≤ ux.toNat ∧ ux.toNat ≤ 0x7e7fffff := by
  unfold Arg Span.Is Span.mem Span.mem at h
  rw [Bool.or_false, Span.within_iff] at h
  exact h

theorem field (ux : W) : (ux >>> 23).toNat = ux.toNat / 8388608 := by
  rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow _ 23

theorem less_power (p : W64) {n : Nat} (h : n < 64) :
    BitVec.ult p (BitVec.signExtend 64 1#32 <<< n) = (p >>> n == 0#64) := by
  have e : (BitVec.signExtend 64 1#32 <<< n).toNat = 2^n := by
    rw [BitVec.toNat_shiftLeft, show (BitVec.signExtend 64 1#32).toNat = 1 by decide,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, beq_iff_eq, e]
  constructor
  · intro l
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt l]
    rfl
  · intro l
    have l := congrArg BitVec.toNat l
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at l
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).1 l

theorem small (h : Arg ux) (lt : ux.toNat / 8388608 < 175) :
    BitVec.sle 48#32 (ux >>> 23 - 127#32) = false := by
  have n := h.nat
  have a : (ux >>> 23 - 127#32).toNat = ux.toNat / 8388608 - 127 := by
    rw [BitVec.toNat_sub, field, show (127#32).toNat = 127 from rfl]; omega
  rw [Bool.eq_false_iff]
  intro t
  have t := BitVec.sle_iff_toInt_le.1 t
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, a,
    show (48#32).toNat = 48 from rfl] at t
  split at t <;> split at t <;> omega

theorem large (h : Arg ux) (le : 175 ≤ ux.toNat / 8388608) : asif_mc_e1e_tail ux q = q := by
  have n := h.nat
  have a : (ux >>> 23 - 127#32).toNat = ux.toNat / 8388608 - 127 := by
    rw [BitVec.toNat_sub, field, show (127#32).toNat = 127 from rfl]; omega
  have s : BitVec.sle 48#32 (ux >>> 23 - 127#32) = true := by
    rw [BitVec.sle_iff_toInt_le, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, a,
      show (48#32).toNat = 48 from rfl]
    split <;> split <;> omega
  unfold asif_mc_e1e_tail
  dsimp only
  rw [s]
  rfl

/-- The result, from the gap `g`, the mantissa `m` and the two shifts. -/
theorem tail_of {g m : W} {p : W64} {i j : Nat} (h : Arg ux) (lt : ux.toNat / 8388608 < 175)
    (hm : m = asif_mc_sig ux) (hg : g = asif_mc_recip_gap (asif_mc_sig ux) q 0#32)
    (hi : i = ux.toNat / 8388608 - 150) (hj : j = 198 - ux.toNat / 8388608)
    (hp : p = up (g >>> i) + up g * up m) :
    q - bit (p >>> j == 0#64) = asif_mc_e1e_tail ux q := by
  have n := h.nat
  have a : (ux >>> 23 - 127#32).toNat = ux.toNat / 8388608 - 127 := by
    rw [BitVec.toNat_sub, field, show (127#32).toNat = 127 from rfl]; omega
  have b : (ux >>> 23 - 127#32 - 23#32).toNat = i := by
    rw [BitVec.toNat_sub, a, hi, show (23#32).toNat = 23 from rfl]; omega
  have d : (71#32 - (ux >>> 23 - 127#32)).toNat = j := by
    rw [BitVec.toNat_sub, a, hj, show (71#32).toNat = 71 from rfl]; omega
  unfold asif_mc_e1e_tail
  dsimp only
  rw [small h lt, ← hg, ← hm, b, d, less_power _ (by omega), hp, BitVec.add_comm]
  rfl

/-! ### The gap -/

theorem sig_add (u : W) : asif_mc_sig u = (u &&& 0x7fffff#32) + 0x800000#32 := by
  have k : 0x7fffff#32 &&& 0x800000#32 = 0#32 := by decide
  exact or_eq_add (by rw [BitVec.and_assoc, k, BitVec.and_zero])

theorem sub_product (m c : W) : 0#32 - m * c = (0#32 - c) * m := by
  rw [BitVec.zero_sub, BitVec.zero_sub, BitVec.neg_mul, BitVec.mul_comm]

theorem sig_one (ux : W) : (asif_mc_sig ux == 0x800000#32) = (ux &&& 0x7fffff#32 == 0#32) := by
  rw [sig_add, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact BitVec.add_left_eq_self

theorem odd_factor (f : W) :
    0xff000001#32 - f <<< 1 = 0#32 - (2#32 * (f + 0x800000#32) - 1#32) := by
  have two : BitVec.twoPow 32 1 = 2#32 := by decide
  have c : 2#32 * 0x800000#32 + -1#32 = 0xffffff#32 := by decide
  have n : -0xffffff#32 = 0xff000001#32 := by decide
  rw [BitVec.shiftLeft_eq_mul_twoPow, two, BitVec.mul_comm f, BitVec.mul_add]
  generalize 2#32 * f = g
  rw [BitVec.sub_eq_add_neg (g + _), BitVec.add_assoc, c, BitVec.zero_sub, BitVec.neg_add,
    BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, n, BitVec.add_comm]

theorem gap_eq (m q : W) : asif_mc_recip_gap m q 0#32 =
    0#32 - m * (2#32 * (bif m == 0x800000#32 then 0x1000000#32 else asif_mc_sig q) - 1#32) := by
  unfold asif_mc_recip_gap
  dsimp only
  rw [show ((0#32 : W) != 0) = false by decide, Bool.cond_false]

theorem gap_of {a : W} (ha : a = (q &&& 0x7fffff#32) <<< 1) :
    (bif ux &&& 0x7fffff#32 == 0#32 then 0xfe000001#32 else 0xff000001#32 - a) *
      ((ux &&& 0x7fffff#32) + 0x800000#32) = asif_mc_recip_gap (asif_mc_sig ux) q 0#32 := by
  rw [gap_eq, sig_one, sub_product, ← sig_add ux]
  cases ux &&& 0x7fffff#32 == 0#32 with
  | true =>
    rw [Bool.cond_true, Bool.cond_true,
      show 0#32 - (2#32 * 0x1000000#32 - 1#32) = 0xfe000001#32 by decide]
  | false => rw [Bool.cond_false, Bool.cond_false, ha, odd_factor, sig_add q]

/-- The mantissa of the quotient times 2, as AArch64 computes it. -/
theorem twice_a (q : W) :
    lo (BitVec.setWidth 64 (BitVec.setWidth 23 (up q))) <<< 1 = (q &&& 0x7fffff#32) <<< 1 := by
  refine congrArg (fun w : W => w <<< 1) (BitVec.eq_of_toNat_eq ?_)
  have := q.isLt
  rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold lo up
  simp only [BitVec.toNat_setWidth]
  omega

/-- The same on x86-64. -/
theorem twice_x (q : W) : q + q &&& 0xfffffe#32 = (q &&& 0x7fffff#32) <<< 1 := by
  have t : ∀ i < 31, (0xfffffe#32).getLsbD (i + 1) = (0x7fffff#32).getLsbD i := by decide
  have d : q + q = q <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega
  rw [d]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  cases i with
  | zero => rfl
  | succ i => rw [t i (by omega), Nat.add_sub_cancel, Bool.and_assoc]

/-! ### The shifts -/

theorem shift_a (h : Arg ux) :
    BitVec.toNat (ux >>> 23 - 150#32 &&& 31#32) = (ux.toNat / 8388608 - 150) % 32 := by
  have n := h.nat
  rw [BitVec.toNat_and, show (31#32).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_sub, field, show (150#32).toNat = 150 from rfl]
  omega

theorem shift_x (h : Arg ux) :
    BitVec.toNat (ux >>> 23 + 106#32 &&& 31#32) = (ux.toNat / 8388608 - 150) % 32 := by
  have n := h.nat
  rw [BitVec.toNat_and, show (31#32).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add, field, show (106#32).toNat = 106 from rfl]
  omega

theorem last_a (h : Arg ux) (lt : ux.toNat / 8388608 < 175) :
    BitVec.toNat (198#32 - ux >>> 23) % 64 = 198 - ux.toNat / 8388608 := by
  have n := h.nat
  rw [BitVec.toNat_sub, field, show (198#32).toNat = 198 from rfl]
  omega

/-- x86-64 computes the shift in the low byte of a register with other bits above it. -/
theorem last_x (h : Arg ux) (lt : ux.toNat / 8388608 < 175) (y : W) :
    BitVec.toNat ((y &&& 0xffffff00#32) + (198#32 - (ux >>> 23 &&& 255#32) &&& 255#32)) % 64 =
      198 - ux.toNat / 8388608 := by
  have n := h.nat
  have k : (y &&& 0xffffff00#32).toNat % 256 = 0 := by
    rw [BitVec.toNat_and, show 256 = 2^8 from rfl, Nat.and_mod_two_pow,
      show (0xffffff00#32).toNat % 2^8 = 0 from rfl, Nat.and_zero]
  have b : (198#32 - (ux >>> 23 &&& 255#32) &&& 255#32).toNat = 198 - ux.toNat / 8388608 := by
    rw [BitVec.toNat_and, show (255#32).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_sub, BitVec.toNat_and, show (255#32).toNat = 2^8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, field, show (198#32).toNat = 198 from rfl]
    omega
  rw [BitVec.toNat_add, b]
  generalize (y &&& 0xffffff00#32).toNat = z at k
  omega

/-! ### The two programs -/

theorem tail_a (h : Arg ux) (c : (ux >>> 23).ult 175#32 = true) :
    let w1 := (ux &&& 0x7fffff#32) + 0x800000#32
    let w2 := (bif ux &&& 0x7fffff#32 == 0#32 then 0xfe000001#32
        else 0xff000001#32 - lo (BitVec.setWidth 64 (BitVec.setWidth 23 (up q))) <<< 1) * w1
    q - bit ((up (w2 >>> BitVec.toNat (ux >>> 23 - 150#32 &&& 31#32)) + up w2 * up w1) >>>
        (BitVec.toNat (198#32 - ux >>> 23) % 64) == 0#64) = asif_mc_e1e_tail ux q := by
  have lt : ux.toNat / 8388608 < 175 := by
    have c := BitVec.ult_iff_toNat_lt.1 c
    rwa [field] at c
  have n := h.nat
  dsimp only
  refine tail_of h lt (sig_add ux).symm (gap_of (twice_a q)) ?_ (last_a h lt) rfl
  rw [shift_a h]
  omega

theorem done_a (h : Arg ux) (c : (ux >>> 23).ult 175#32 = false) : q = asif_mc_e1e_tail ux q := by
  refine (large h (Nat.le_of_not_lt fun l => ?_)).symm
  have t : (ux >>> 23).ult 175#32 = true := BitVec.ult_iff_toNat_lt.2 (by rw [field]; exact l)
  exact Bool.noConfusion (t.symm.trans c)

theorem tail_x (h : Arg ux) (c : BitVec.ult ux 0x57800000#32 = true) :
    let w1 := (ux &&& 0x7fffff#32) + 0x800000#32
    let w2 := (bif ux &&& 0x7fffff#32 == 0#32 then 0xfe000001#32
        else 0xff000001#32 - (q + q &&& 0xfffffe#32)) * w1
    q - bit ((up (w2 >>> BitVec.toNat (ux >>> 23 + 106#32 &&& 31#32)) + up w1 * up w2) >>>
        (BitVec.toNat (((w1 * w2 &&& 0xffffff00#32) + 198#32 &&& 0xffffff00#32) +
          (198#32 - (ux >>> 23 &&& 255#32) &&& 255#32)) % 64) == 0#64) = asif_mc_e1e_tail ux q := by
  have lt : ux.toNat / 8388608 < 175 := by
    have c : ux.toNat < 1468006400 := BitVec.ult_iff_toNat_lt.1 c
    omega
  have n := h.nat
  dsimp only
  refine tail_of (i := BitVec.toNat (ux >>> 23 + 106#32 &&& 31#32)) h lt (sig_add ux).symm
    (gap_of (twice_x q)) ?_ (last_x h lt _) ?_
  · rw [shift_x h]
    omega
  · rw [BitVec.mul_comm (up ((ux &&& 0x7fffff#32) + 0x800000#32))]

theorem done_x (h : Arg ux) (c : BitVec.ult ux 0x57800000#32 = false) :
    q = asif_mc_e1e_tail ux q := by
  refine (large h (Nat.le_of_not_lt fun l => ?_)).symm
  have t : BitVec.ult ux 0x57800000#32 = true :=
    BitVec.ult_iff_toNat_lt.2 (show ux.toNat < 1468006400 by omega)
  exact Bool.noConfusion (t.symm.trans c)

end AsIf.Machine.E1Tail
