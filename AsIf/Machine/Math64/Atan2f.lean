import AsIf.Machine.Math64.AtanWays

/-!
The arithmetic of `atan2f`: the quotient and the table index of `atan2_fast`, the 24-bit numbers of
`atan2_slow`, and the ways through the public function.
-/

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace AsIf.Machine.Math64.Atan

/-! ### `atan2_fast` -/

/-- How many of 1, 3, 5 and 7 are below `8n / d`. -/
def fastStep (n d : W64) : W :=
  bit (dlt d (dmul 0x4020000000000000#64 n)) +
    bit (dlt (dmul 0x4008000000000000#64 d) (dmul 0x4020000000000000#64 n)) +
    bit (dlt (dmul 0x4014000000000000#64 d) (dmul 0x4020000000000000#64 n)) +
    bit (dlt (dmul 0x401c000000000000#64 d) (dmul 0x4020000000000000#64 n))

theorem fastStep_le (n d : W64) : (fastStep n d).toNat ≤ 4 := by
  unfold fastStep
  generalize dlt d _ = a, dlt (dmul 0x4008000000000000#64 d) _ = b,
    dlt (dmul 0x4014000000000000#64 d) _ = c, dlt (dmul 0x401c000000000000#64 d) _ = e
  revert a b c e; decide

/-- The sum of four compares, in the order of x86. -/
theorem fastStep_x86 (a b c e : Bool) :
    (bit e + bit c) + (bit b + bit a) = bit a + bit b + bit c + bit e := by
  revert a b c e; decide

/-- The same as AArch64 has it, with `cinc`. -/
theorem fastStep_arm (a b c e : Bool) :
    lo (bif e then up (lo (bif c then up (lo (bif a then up (bit b + 1#32) else bit64 b) + 1#32)
      else bif a then up (bit b + 1#32) else bit64 b) + 1#32)
      else bif c then up (lo (bif a then up (bit b + 1#32) else bit64 b) + 1#32)
      else bif a then up (bit b + 1#32) else bit64 b) = bit a + bit b + bit c + bit e := by
  revert a b c e; decide

theorem step_i32d {i : W} (h : i.toNat ≤ 4) : i32d i = u32d i := by
  unfold i32d u32d
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]

/-- The table index. -/
def fastIndex (s : Bool) (left i : W) : W := 5#32 * ((2#32 * bit s) + left) + i

theorem fastIndex_le (s : Bool) {left i : W} (hl : left.toNat ≤ 1) (hi : i.toNat ≤ 4) :
    (fastIndex s left i).toNat ≤ 19 := by
  have k : ((2#32 * bit s) + left).toNat ≤ 3 := by
    rw [BitVec.toNat_add]
    cases s
    · rw [show (2#32 * bit false).toNat = 0 from rfl]; omega
    · rw [show (2#32 * bit true).toNat = 2 from rfl]; omega
  unfold fastIndex
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (5#32).toNat = 5 from rfl,
    Nat.mod_eq_of_lt (a := 5 * _) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem fastIndex_x86 (s : Bool) (left i : W) :
    i + (left + bit s <<< 1) * 5#32 = fastIndex s left i := by
  unfold fastIndex
  cases s
  · rw [show bit false <<< 1 = 0#32 from rfl, show 2#32 * bit false = 0#32 from rfl]; bv_omega
  · rw [show bit true <<< 1 = 2#32 from rfl, show 2#32 * bit true = 2#32 from rfl]; bv_omega

theorem fastIndex_arm (s : Bool) (left i : W) :
    i + ((bif s then 2#32 else 0#32) + left) * 5#32 = fastIndex s left i := by
  unfold fastIndex
  cases s
  · rw [Bool.cond_false, show 2#32 * bit false = 0#32 from rfl]; bv_omega
  · rw [Bool.cond_true, show 2#32 * bit true = 2#32 from rfl]; bv_omega

theorem fastIndex_ptx (s : Bool) (left i : W) :
    ((bif s then 2#32 else 0#32) + left) * 5#32 + i = fastIndex s left i :=
  (BitVec.add_comm ..).trans (fastIndex_arm s left i)

/-- The sum at the end, for the reduced quotient `t` and the table entry `e`. -/
def fastSum (n d c e : W64) (same : Bool) : W64 :=
  dadd e (asif_m64_atan_series (ddiv
    (cond same (dsub (dmul 0x4010000000000000#64 n) (dmul c d))
      (dsub (dmul c d) (dmul 0x4010000000000000#64 n)))
    (dadd (dmul 0x4010000000000000#64 d) (dmul c n))))

theorem atan2_fast_eq (b a : W64) (left : W) : asif_m64_atan2_fast b a left =
    fastSum (cond (dlt a b) a b) (cond (dlt a b) b a)
      (u32d (fastStep (cond (dlt a b) a b) (cond (dlt a b) b a)))
      (get ASIF_M64_ATAN2_BASE (fastIndex (dlt a b) left
        (fastStep (cond (dlt a b) a b) (cond (dlt a b) b a)))) (bit (dlt a b) == left) := by
  unfold asif_m64_atan2_fast
  dsimp only
  rw [show (bit (dlt a b) != 0#32) = dlt a b by cases dlt a b <;> rfl]
  rfl

/-! ### `atan2_slow` -/

/-- The first 24 bits of a significand, as both machines take them. -/
def sig24 (v : W64) : W64 := (v >>> 29 &&& 0x7fffff#64) + 0x800000#64

theorem sig24_eq (v : W64) :
    (v &&& 0xfffffffffffff#64 ||| 0x10000000000000#64) >>> 29 = sig24 v := by
  rw [BitVec.ushiftRight_or_distrib, BitVec.ushiftRight_and_distrib]
  exact or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero)

/-- The larger exponent. -/
def topField (b a : W64) : W64 := cond (BitVec.ult (a >>> 52) (b >>> 52)) (b >>> 52) (a >>> 52)

theorem topField_eq (b a : W64) : cond (BitVec.ult (lo (b >>> 52)) (lo (a >>> 52))) (lo (a >>> 52))
    (lo (b >>> 52)) = lo (topField b a) := by
  have e : ∀ v : W64, (lo (v >>> 52)).toNat = (v >>> 52).toNat := fun v => by
    unfold lo
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have p := e b
  have q := e a
  unfold topField
  generalize a >>> 52 = i at *
  generalize b >>> 52 = j at *
  cases h : BitVec.ult (lo j) (lo i) <;> cases g : BitVec.ult i j <;>
    simp only [Bool.cond_true, Bool.cond_false]
  · rw [ult_false] at h g; exact BitVec.eq_of_toNat_eq (by omega)
  · rw [ult_true] at h g; omega

/-- The same as a maximum in 64 bits. -/
theorem topField_max (b a : W64) :
    cond (BitVec.ult (b >>> 52) (a >>> 52)) (a >>> 52) (b >>> 52) = topField b a := by
  unfold topField
  generalize a >>> 52 = i, b >>> 52 = j
  cases h : BitVec.ult j i <;> cases g : BitVec.ult i j <;>
    simp only [Bool.cond_true, Bool.cond_false]
  · rw [ult_false] at h g; exact BitVec.eq_of_toNat_eq (by omega)
  · rw [ult_true] at h g; omega

/-- The midpoint above the binary32 number `c`. -/
def mid24 (c : W) : W64 := 2#64 * up (c &&& 0x7fffff#32 ||| 0x800000#32) + 1#64

theorem mid24_toNat (c : W) : (mid24 c).toNat = 2 * (c.toNat % 2^23) + 0x1000001 := by
  have a : (c &&& 0x7fffff#32).toNat = c.toNat % 2^23 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 23
  unfold mid24 up
  rw [or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero), BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_add, a]
  simp only [BitVec.toNat_ofNat]
  omega

theorem mid24_x86 (c : W) : up ((c <<< 1 &&& 0xfffffe#32) + 0x1000001#32) = mid24 c := by
  apply BitVec.eq_of_toNat_eq
  have a : (c <<< 1 &&& 0xfffffe#32) = (c &&& 0x7fffff#32) <<< 1 := by
    rw [BitVec.shiftLeft_and_distrib]; rfl
  have b : (c &&& 0x7fffff#32).toNat = c.toNat % 2^23 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 23
  rw [mid24_toNat, a]
  unfold up
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, b,
    BitVec.toNat_ofNat]
  omega

theorem mid24_arm (c : W) : (up c <<< 1 &&& 0xfffffe#64) + 0x1000001#64 = mid24 c := by
  apply BitVec.eq_of_toNat_eq
  have a : (up c <<< 1 &&& 0xfffffe#64) = (up c &&& 0x7fffff#64) <<< 1 := by
    rw [BitVec.shiftLeft_and_distrib]; rfl
  have b : (up c &&& 0x7fffff#64).toNat = c.toNat % 2^23 := by
    rw [BitVec.toNat_and]
    unfold up
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))]
    exact Nat.and_two_pow_sub_one_eq_mod _ 23
  rw [mid24_toNat, a, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, b,
    BitVec.toNat_ofNat]
  omega

theorem atan2_slow_eq (b a : W64) (left c : W) (n : Nat) : asif_m64_atan2_slow n b a left c =
    cond (BitVec.ule 0x40490fdb#32 c) (some c)
      ((asif_m64_atan2_above n (sig24 b) (lo (topField b a) - lo (b >>> 52)) (sig24 a)
        (lo (topField b a) - lo (a >>> 52)) left (mid24 c) (151#32 - c >>> 23)).bind
        fun s => some (c + s)) := by
  rw [← sig24_eq, ← sig24_eq, ← topField_eq]
  unfold asif_m64_atan2_slow mid24 lo up
  dsimp only
  cases asif_m64_atan2_above n .. <;> rfl

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atan2_slow_mono (b a : W64) (left c : W) :
    Mono fun n => asif_m64_atan2_slow n b a left c := by
  simp only [Atan.atan2_slow_eq]
  exact .cond (.some _) (.bind (atan2_above_mono ..) fun _ => .some _)

end AsIf.Machine.Math64

namespace AsIf.Machine.Math64.Atan

/-- What is left of `atan2_slow` on both machines. -/
theorem atan2_slow_goal {b a : W64} {left c : W}
    (hp : Ends fun n => asif_m64_atan2_slow n b a left c) :
    if* BitVec.ult c 0x40490fdb#32 then
      (Ends fun n => asif_m64_atan2_above n (sig24 b) (lo (topField b a) - lo (b >>> 52)) (sig24 a)
        (lo (topField b a) - lo (a >>> 52)) left (mid24 c) (151#32 - c >>> 23)) ∧
      c + (limit fun n => asif_m64_atan2_above n (sig24 b) (lo (topField b a) - lo (b >>> 52))
        (sig24 a) (lo (topField b a) - lo (a >>> 52)) left (mid24 c) (151#32 - c >>> 23)) =
        limit fun n => asif_m64_atan2_slow n b a left c
    else c = limit fun n => asif_m64_atan2_slow n b a left c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have g : BitVec.ule 0x40490fdb#32 c = false := ule_false.mpr (ult_true.mp h)
    obtain ⟨e, l⟩ := near_limit (fun n => by rw [atan2_slow_eq, g]; rfl)
      (Math64.atan2_above_mono ..) hp
    exact ⟨e, l.symm⟩
  · have g : BitVec.ule 0x40490fdb#32 c = true := ule_true.mpr (ult_false.mp h)
    exact (limit_some fun n => by rw [atan2_slow_eq, g]; rfl).symm

end AsIf.Machine.Math64.Atan

/-! ### `as_if_atan2f_cr` -/

namespace AsIf.Machine.Math64.Atan

/-- A positive finite binary32 number. -/
def Pos32 (b : W) : Prop := 0 < b.toNat ∧ b.toNat < 0x7f800000

section
variable {b : W}

/-- The test of the source for every other word without a sign. -/
def special (b : W) : Bool := BitVec.ule 0x7f7fffff#32 (b - 1#32)

theorem special_false (h : special b = false) : Pos32 b := by
  have h := ule_false.mp h
  rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff
    from rfl] at h
  have := b.isLt
  constructor <;> omega

theorem special_x86 : BitVec.ult (b - 0x7f800000#32) 0x80800001#32 = special b := by
  unfold special
  rw [Bool.eq_iff_iff, ult_true, ule_true, BitVec.toNat_sub, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem special_arm : BitVec.ult (b - 1#32) 0x7f7fffff#32 = !special b := by
  unfold special
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ult_true, ule_false]
end

theorem sign32_bit (w : W) : w &&& 0x80000000#32 =
    cond (BitVec.slt w 0#32) 0x80000000#32 0#32 := by
  rw [show 0x80000000#32 = BitVec.twoPow 32 31 from rfl, BitVec.and_twoPow,
    show BitVec.slt w 0#32 = w.getLsbD 31 from BitVec.slt_zero_eq_msb.trans rfl]
  cases w.getLsbD 31 <;> rfl

theorem left32_bit (w : W) : w >>> 31 = bit (BitVec.slt w 0#32) := by
  have l := w.isLt
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : 2^31 ≤ w.toNat
  · rw [show decide (2^(32-1) ≤ w.toNat) = true from decide_eq_true h]
    show _ = 1; omega
  · rw [show decide (2^(32-1) ≤ w.toNat) = false from decide_eq_false h]
    show _ = 0; omega

/-- The sign of a `float` as x86 has it from `movmskps`: the other three bits are shifted out. -/
theorem sign32_mask {u v r : W64} {y : W} (h : lo u = y) :
    (bit (BitVec.slt v 0#64) <<< 1 + (lo (u >>> 31) &&& 1#32) ||| lo (r >>> 31) <<< 2 &&& 4#32 |||
      bit (BitVec.slt r 0#64) <<< 3) <<< 31 = y &&& 0x80000000#32 := by
  have e : lo (u >>> 31) &&& 1#32 = bit (BitVec.slt y 0#32) := by
    rw [← left32_bit, ← h]
    apply BitVec.eq_of_toNat_eq
    unfold lo
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    refine (Nat.and_one_is_mod _).trans ?_
    omega
  rw [e, sign32_bit, show 4#32 = BitVec.twoPow 32 2 from rfl, BitVec.and_twoPow]
  cases BitVec.slt y 0#32 <;> cases BitVec.slt v 0#64 <;> cases BitVec.slt r 0#64 <;>
    cases (lo (r >>> 31) <<< 2).getLsbD 2 <;> rfl

/-- A positive constant with the sign of `y`. -/
theorem sign32_add (y v : W) (h : v &&& 0x7fffffff#32 = v) :
    (v &&& 0x7fffffff#32) + (y &&& 0x80000000#32) = v ||| y &&& 0x80000000#32 := by
  refine (or_eq_add ?_).symm.trans (by rw [h])
  rw [BitVec.and_assoc, ← BitVec.and_assoc 0x7fffffff#32, BitVec.and_comm 0x7fffffff#32 y,
    BitVec.and_assoc y, show 0x7fffffff#32 &&& 0x80000000#32 = 0#32 from rfl, BitVec.and_zero,
    BitVec.and_zero]

theorem mag_up (x : W64) : x &&& 0x7fffffff#64 = up (lo x &&& 0x7fffffff#32) := by
  apply BitVec.eq_of_toNat_eq
  unfold up lo
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth,
    show (0x7fffffff#64).toNat = 2^31 - 1 from rfl, show (0x7fffffff#32).toNat = 2^31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The test `x > -1` of AArch64 for 32 bits. -/
theorem not_left32 (x : W) : (!x == 0xffffffff#32 && BitVec.slt (x + 1#32) 0#32 ==
    BitVec.slt ((x ^^^ x + 1#32) &&& (x + 1#32 ^^^ 1#32)) 0#32) = !BitVec.slt x 0#32 := by
  simp only [BitVec.slt_zero_eq_msb, BitVec.msb_and, BitVec.msb_xor]
  rw [show (1#32).msb = false from rfl, Bool.xor_false]
  have l := x.isLt
  have a : (x + 1#32).toNat = (x.toNat + 1) % 2^32 := BitVec.toNat_add ..
  cases p : x.msb <;> cases q : (x + 1#32).msb <;> cases r : x == 0xffffffff#32 <;>
    first
    | rfl
    | (exfalso
       rw [BitVec.msb_eq_decide] at p q
       first
       | rw [beq_iff_eq] at r
         rw [r] at p
         simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat] at p q
         omega
       | rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj] at r
         simp only [decide_eq_true_eq, decide_eq_false_iff_not, a, BitVec.toNat_ofNat] at p q r
         omega)

theorem bit64_one (p : Bool) : (bit64 p == 1#64) = p := by cases p <;> rfl

theorem above_inf (a : W) : (!BitVec.ult a 0x7f800001#32) = BitVec.ult 0x7f800000#32 a := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ult_false, ult_true]
  exact Iff.rfl

/-- The compares of AArch64 for a NaN: `ccmp` after `cmp`. -/
theorem nan_arm (a b : W) : ((!BitVec.ult a 0x7f800001#32 || !BitVec.ult b 0x7f800000#32) &&
    !(BitVec.ult a 0x7f800001#32 && b == 0x7f800000#32)) =
      (BitVec.ult 0x7f800000#32 b || BitVec.ult 0x7f800000#32 a) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, ult_true,
    ult_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  omega

/-! The results for infinities and zeros. -/

theorem edge_both {b a : W} (s : Bool) (h : (a == 0x7f800000#32 && b == 0x7f800000#32) = true) :
    asif_m64_atan2_edge b a (bit s) = bif s then 0x4016cbe4#32 else 0x3f490fdb#32 := by
  rw [Bool.and_comm] at h
  unfold asif_m64_atan2_edge
  rw [h]; cases s <;> rfl

theorem edge_axis {b a : W} (s : Bool) (h : (a == 0x7f800000#32 && b == 0x7f800000#32) = false)
    (g : (b == 0#32 || a == 0x7f800000#32) = true) :
    asif_m64_atan2_edge b a (bit s) = bif s then 0x40490fdb#32 else 0#32 := by
  rw [Bool.and_comm] at h
  unfold asif_m64_atan2_edge
  rw [h, g]; cases s <;> rfl

theorem edge_half {b a : W} (s : Bool) (h : (a == 0x7f800000#32 && b == 0x7f800000#32) = false)
    (g : (b == 0#32 || a == 0x7f800000#32) = false) :
    asif_m64_atan2_edge b a (bit s) = 0x3fc90fdb#32 := by
  rw [Bool.and_comm] at h
  unfold asif_m64_atan2_edge
  rw [h, g]; rfl

/-- Two flags in the low bytes of two registers, as x86 joins them. -/
theorem flags_x86 (v w : W) (p q : Bool) :
    ((up (w &&& 0xffffff00#32) ||| bit64 q) &&& 0xffffffffffffff00#64 |||
      ((up (w &&& 0xffffff00#32) ||| bit64 q) &&& 255#64 |||
        (up (v &&& 0xffffff00#32) ||| bit64 p) &&& 255#64)) &&& 255#64 = bit64 (p || q) := by
  have h : ∀ (w : W) (p : Bool), (up (w &&& 0xffffff00#32) ||| bit64 p) &&& 255#64 = bit64 p := by
    intro w p
    rw [BitVec.and_or_distrib_right, show up (w &&& 0xffffff00#32) = up w &&& 0xffffff00#64 from
      BitVec.setWidth_and, BitVec.and_assoc, show 0xffffff00#64 &&& 255#64 = 0#64 from rfl,
      BitVec.and_zero, BitVec.zero_or]
    cases p <;> rfl
  rw [h, h, BitVec.and_or_distrib_right, BitVec.and_assoc,
    show 0xffffffffffffff00#64 &&& 255#64 = 0#64 from rfl, BitVec.and_zero, BitVec.zero_or]
  cases p <;> cases q <;> rfl

/-- The approximation, and the two roundings that have to agree. -/
def fastValue (b a : W) (s : Bool) : W64 := asif_m64_atan2_fast (f2d b) (f2d a) (bit s)
def fastDown (b a : W) (s : Bool) : W := d2f (dmul (fastValue b a s) 0x3feffffffffffff0#64)
def fastUp (b a : W) (s : Bool) : W := d2f (dmul (fastValue b a s) 0x3ff0000000000008#64)

section
variable {y x b a : W} {s : Bool} (hb : y &&& 0x7fffffff#32 = b) (ha : x &&& 0x7fffffff#32 = a)
  (hs : BitVec.slt x 0#32 = s)
include hb ha hs

theorem atan2f_cr_eq (n : Nat) : as_if_atan2f_cr n y x =
    cond (special b || special a)
      (cond (BitVec.ult 0x7f800000#32 b || BitVec.ult 0x7f800000#32 a) (some 0x7fc00000#32)
        (some (asif_m64_atan2_edge b a (bit s) ||| y &&& 0x80000000#32)))
      (cond (fastDown b a s == fastUp b a s) (some (fastDown b a s ||| y &&& 0x80000000#32))
        (cond (dlt (fastValue b a s) 0x3e60000000000000#64)
          (some (d2f (ddiv (f2d b) (f2d a) - 1#64) ||| y &&& 0x80000000#32))
          ((asif_m64_atan2_slow n (f2d b) (f2d a) (bit s) (fastDown b a s)).bind
            fun r => some (r ||| y &&& 0x80000000#32)))) := by
  rw [← hb, ← ha, ← hs, ← left32_bit]
  unfold as_if_atan2f_cr special fastDown fastUp fastValue
  rw [← left32_bit]
  dsimp only
  cases asif_m64_atan2_slow n .. <;> rfl

theorem atan2f_nan (h : (special b || special a) = true)
    (g : (BitVec.ult 0x7f800000#32 b || BitVec.ult 0x7f800000#32 a) = true) :
    limit (as_if_atan2f_cr · y x) = 0x7fc00000#32 :=
  limit_some fun n => by rw [atan2f_cr_eq hb ha hs, h, g]; rfl

theorem atan2f_edge (h : (special b || special a) = true)
    (g : (BitVec.ult 0x7f800000#32 b || BitVec.ult 0x7f800000#32 a) = false) :
    limit (as_if_atan2f_cr · y x) = asif_m64_atan2_edge b a (bit s) ||| y &&& 0x80000000#32 :=
  limit_some fun n => by rw [atan2f_cr_eq hb ha hs, h, g]; rfl

variable (h : (special b || special a) = false)
include h

theorem atan2f_equal (g : (fastDown b a s == fastUp b a s) = true) :
    limit (as_if_atan2f_cr · y x) = fastDown b a s ||| y &&& 0x80000000#32 :=
  limit_some fun n => by rw [atan2f_cr_eq hb ha hs, h, g]; rfl

theorem atan2f_tiny (g : (fastDown b a s == fastUp b a s) = false)
    (t : dlt (fastValue b a s) 0x3e60000000000000#64 = true) : limit (as_if_atan2f_cr · y x) =
      d2f (ddiv (f2d b) (f2d a) - 1#64) ||| y &&& 0x80000000#32 :=
  limit_some fun n => by rw [atan2f_cr_eq hb ha hs, h, g, t]; rfl

theorem atan2f_near (g : (fastDown b a s == fastUp b a s) = false)
    (t : dlt (fastValue b a s) 0x3e60000000000000#64 = false) (hp : Ends (as_if_atan2f_cr · y x)) :
    (Ends fun n => asif_m64_atan2_slow n (f2d b) (f2d a) (bit s) (fastDown b a s)) ∧
      limit (as_if_atan2f_cr · y x) =
        (limit fun n => asif_m64_atan2_slow n (f2d b) (f2d a) (bit s) (fastDown b a s)) |||
          y &&& 0x80000000#32 :=
  near_limit (fun n => by rw [atan2f_cr_eq hb ha hs, h, g, t]; rfl)
    (Math64.atan2_slow_mono ..) hp
end

/-- No step of the short path gives a NaN. -/
theorem atan2f_range (P : Places) {b a : W} (hb : Pos32 b) (ha : Pos32 a) (s : Bool) :
    isNaN32 (fastDown b a s) = false ∧ isNaN32 (fastUp b a s) = false ∧
      isNaN64 (f2d b) = false ∧ isNaN64 (f2d a) = false ∧
      isNaN64 (ddiv (f2d b) (f2d a)) = false ∧
      isNaN32 (d2f (ddiv (f2d b) (f2d a) - 1#64)) = false := by
  have d : In (fastValue b a s) _ := P.fast b a (bit s) hb.1 hb.2 ha.1 ha.2 (by cases s <;> decide)
  have := In.of_nat32 hb.1 (Nat.le_sub_one_of_lt hb.2)
  have := In.of_nat32 ha.1 (Nat.le_sub_one_of_lt ha.2)
  unfold fastDown fastUp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> num64_range

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem atan2f_mono (y x : W) : Mono (as_if_atan2f_cr · y x) := by
  simp only [Atan.atan2f_cr_eq rfl rfl rfl]
  exact .cond (.cond (.some _) (.some _)) (.cond (.some _) (.cond (.some _)
    (.bind (atan2_slow_mono ..) fun _ => .some _)))

end AsIf.Machine.Math64
