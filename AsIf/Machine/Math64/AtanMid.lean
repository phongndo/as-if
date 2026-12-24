import AsIf.Machine.Arith
import AsIf.Machine.Math64.Shared

/-!
What the last steps of the inverse trigonometric functions share: the midpoint `asif_m64_mid` as
both machines compute it, and a function that does one thing with the result of a search.
-/

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace AsIf.Machine.Math64.Atan

/-! ### The midpoint -/

/-- Twice the significand, and one. -/
def atanMid (c : W64) : W64 := 2#64 * (cond (lo (c >>> 52) == 0#32) (c &&& 0xfffffffffffff#64)
  (c &&& 0xfffffffffffff#64 ||| 0x10000000000000#64)) + 1#64

/-- The biased exponent, 1 for a subnormal number. -/
def atanExp (c : W64) : W := cond (lo (c >>> 52) == 0#32) 1#32 (lo (c >>> 52))

theorem atan_subnormal (c : W64) : (lo (c >>> 52) == 0#32) = BitVec.ult c 0x10000000000000#64 := by
  have l := c.isLt
  have e : (lo (c >>> 52)).toNat = c.toNat / 2^52 := by
    unfold lo
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.ult_iff_lt, BitVec.lt_def, ← BitVec.toNat_inj, e]
  show c.toNat / 2^52 = 0 ↔ c.toNat < 2^52
  omega

theorem atan_fraction (c : W64) : (c &&& 0xfffffffffffff#64).toNat = c.toNat % 2^52 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 52

theorem atan_double (c : W64) :
    c <<< 1 &&& 0x1ffffffffffffe#64 = 2#64 * (c &&& 0xfffffffffffff#64) := by
  have e : 2#64 * (c &&& 0xfffffffffffff#64) = (c &&& 0xfffffffffffff#64) <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [e, BitVec.shiftLeft_and_distrib]
  rfl

theorem atan_normal (c : W64) : 2#64 * (c &&& 0xfffffffffffff#64 ||| 0x10000000000000#64) =
    2#64 * (c &&& 0xfffffffffffff#64) + 0x20000000000000#64 := by
  rw [or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero), BitVec.mul_add]
  rfl

theorem atanMid_eq (c : W64) : atanMid c = (bif BitVec.ult c 0x10000000000000#64 then
    2#64 * (c &&& 0xfffffffffffff#64)
    else 2#64 * (c &&& 0xfffffffffffff#64) + 0x20000000000000#64) + 1#64 := by
  unfold atanMid
  rw [atan_subnormal, ← atan_normal]
  cases BitVec.ult c 0x10000000000000#64 <;> rfl

theorem atanMid_x86 (c : W64) : (bif BitVec.ult c 0x10000000000000#64 then
    c + c &&& 0x1ffffffffffffe#64
    else (c + c &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) + 1#64 = atanMid c := by
  have e : c + c = c <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [atanMid_eq, e, atan_double]

theorem or_one {x : W64} (h : x.toNat % 2 = 0) : x ||| 1#64 = x + 1#64 := or_eq_add (by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_one_is_mod _).trans h)

theorem atanMid_arm (c : W64) : (bif BitVec.ult c 0x10000000000000#64 then
    BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1
    else (c <<< 1 &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) ||| 1#64 = atanMid c := by
  have s : BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1 = 2#64 * (c &&& 0xfffffffffffff#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, atan_fraction,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have f := atan_fraction c
  rw [atanMid_eq, s, atan_double]
  cases BitVec.ult c 0x10000000000000#64
  · refine or_one ?_
    rw [Bool.cond_false, BitVec.toNat_add, BitVec.toNat_mul, f, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  · refine or_one ?_
    rw [Bool.cond_true, BitVec.toNat_mul, f, BitVec.toNat_ofNat]
    omega

/-- The code in PTX, with `|||` for both sums. -/
theorem atanMid_ptx (c : W64) : (bif BitVec.ult c 0x10000000000000#64 then
    c <<< 1 &&& 0x1ffffffffffffe#64
    else c <<< 1 &&& 0x1ffffffffffffe#64 ||| 0x20000000000000#64) ||| 1#64 = atanMid c := by
  have n : c <<< 1 &&& 0x1ffffffffffffe#64 ||| 0x20000000000000#64 =
      (c <<< 1 &&& 0x1ffffffffffffe#64) + 0x20000000000000#64 :=
    or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero)
  rw [n, atanMid_eq, atan_double]
  have f := atan_fraction c
  cases BitVec.ult c 0x10000000000000#64
  · refine or_one ?_
    rw [Bool.cond_false, BitVec.toNat_add, BitVec.toNat_mul, f, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  · refine or_one ?_
    rw [Bool.cond_true, BitVec.toNat_mul, f, BitVec.toNat_ofNat]
    omega

theorem atanMid_ne (c : W64) : atanMid c ≠ 0#64 := by
  intro h
  have := congrArg (·.toNat % 2) h
  unfold atanMid at this
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at this
  omega

theorem mid_m (c : W64) :
    (asif_m64_mid c).m = atanMid c <<< ((clz64 (atanMid c)).toNat % 64) := by
  rw [clz64_up (atanMid_ne c), up_mod_64, Nat.mod_eq_of_lt (clzll_lt _)]
  rfl

theorem mid_e (c : W64) :
    (asif_m64_mid c).e = atanExp c - 0x434#32 - lo (clz64 (atanMid c)) := by
  rw [clz64_up (atanMid_ne c), lo_up]
  rfl

theorem atanExp_eq (c : W64) : atanExp c =
    bif BitVec.ult c 0x10000000000000#64 then 1#32 else lo (c >>> 52) := by
  unfold atanExp; rw [atan_subnormal]

/-- The number of the last bit before the midpoint, for `atan2` and the functions in half turns. -/
theorem mid_10_x86 (c : W64) (z : W) : z + (bif BitVec.ult c 0x10000000000000#64 then 0x429#32
    else 0x42a#32 - lo (c >>> 52)) = -10#32 - (atanExp c - 0x434#32 - z) := by
  rw [atanExp_eq]
  cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    bv_omega

theorem mid_10_arm (c : W64) (z : W) : z - (bif BitVec.ult c 0x10000000000000#64 then 973#32
    else lo (c >>> 52) + 972#32) + 0x7f6#32 = -10#32 - (atanExp c - 0x434#32 - z) := by
  rw [atanExp_eq]
  cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    bv_omega

/-- The same for `asin` and `acos`. -/
theorem mid_61_x86 (c : W64) (z : W) : (bif BitVec.ult c 0x10000000000000#64 then 1014#32
    else 1015#32 - lo (c >>> 52)) + z = -61#32 - (atanExp c - 0x434#32 - z) := by
  rw [atanExp_eq]
  cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    bv_omega

theorem mid_61_arm (c : W64) (z : W) : z - (bif BitVec.ult c 0x10000000000000#64 then 973#32
    else lo (c >>> 52) + 972#32) + 0x7c3#32 = -61#32 - (atanExp c - 0x434#32 - z) := by
  rw [atanExp_eq]
  cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    bv_omega

/-- The midpoint without its last 10 bits, as every search takes it. -/
def midArg (c : W64) : W64 := atanMid c <<< ((clz64 (atanMid c)).toNat % 64) >>> 10

/-- The exponent of the midpoint, modulo `2^11`, for a value scaled by `2^k`. -/
def midBits (k : W) (c : W64) : W :=
  (k - (atanExp c - 0x434#32 - lo (clz64 (atanMid c)))) &&& 0x7ff#32

theorem mid_arg (c : W64) : (asif_m64_mid c).m >>> 10 = midArg c := by rw [mid_m]; rfl
theorem mid_bits (k : W) (c : W64) : (k - (asif_m64_mid c).e) &&& 0x7ff#32 = midBits k c := by
  rw [mid_e]; rfl

section
variable {c x1 : W64} {w : W}

theorem midArg_x86 (h : x1 = bif BitVec.ult c 0x10000000000000#64 then c + c &&& 0x1ffffffffffffe#64
    else (c + c &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) :
    (x1 + 1#64) <<< ((clz64 (x1 + 1#64)).toNat % 64) >>> 10 = midArg c := by
  rw [h, atanMid_x86]; rfl

theorem midBits_10_x86 (h : x1 = bif BitVec.ult c 0x10000000000000#64 then
    c + c &&& 0x1ffffffffffffe#64 else (c + c &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) :
    (lo (clz64 (x1 + 1#64)) + (bif BitVec.ult c 0x10000000000000#64 then 0x429#32
      else 0x42a#32 - lo (c >>> 52))) &&& 0x7ff#32 = midBits (-10#32) c := by
  rw [h, atanMid_x86, mid_10_x86]; rfl

theorem midBits_61_x86 (h : x1 = bif BitVec.ult c 0x10000000000000#64 then
    c + c &&& 0x1ffffffffffffe#64 else (c + c &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) :
    ((bif BitVec.ult c 0x10000000000000#64 then 1014#32 else 1015#32 - lo (c >>> 52)) +
      lo (clz64 (x1 + 1#64))) &&& 0x7ff#32 = midBits (-61#32) c := by
  rw [h, atanMid_x86, mid_61_x86]; rfl

theorem midArg_arm (h : x1 = (bif BitVec.ult c 0x10000000000000#64 then
    BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1
    else (c <<< 1 &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) ||| 1#64) :
    x1 <<< ((clz64 x1).toNat % 64) >>> 10 = midArg c := by
  rw [h, atanMid_arm]; rfl

theorem midBits_10_arm (h : x1 = (bif BitVec.ult c 0x10000000000000#64 then
    BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1
    else (c <<< 1 &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) ||| 1#64) :
    (lo (clz64 x1) - (bif BitVec.ult c 0x10000000000000#64 then 973#32
      else lo (c >>> 52) + 972#32) + 0x7f6#32) &&& 0x7ff#32 = midBits (-10#32) c := by
  rw [h, atanMid_arm, mid_10_arm]; rfl

theorem midBits_61_arm (h : x1 = (bif BitVec.ult c 0x10000000000000#64 then
    BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1
    else (c <<< 1 &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) ||| 1#64) :
    (lo (clz64 x1) - (bif BitVec.ult c 0x10000000000000#64 then 973#32
      else lo (c >>> 52) + 972#32) + 0x7c3#32) &&& 0x7ff#32 = midBits (-61#32) c := by
  rw [h, atanMid_arm, mid_61_arm]; rfl

theorem midArg_ptx (h : x1 = (bif BitVec.ult c 0x10000000000000#64 then
    c <<< 1 &&& 0x1ffffffffffffe#64
    else c <<< 1 &&& 0x1ffffffffffffe#64 ||| 0x20000000000000#64) ||| 1#64) :
    (bif BitVec.ult (clz64 x1) 64#64 then x1 <<< ((clz64 x1).toNat % 64) else 0#64) >>> 10 =
      midArg c := by
  have n : BitVec.ult (clz64 (atanMid c)) 64#64 = true := by
    rw [clz64_up (atanMid_ne c), BitVec.ult, decide_eq_true_iff, toNat_up]
    exact clzll_lt _
  rw [h, atanMid_ptx, n]; rfl

theorem midBits_10_ptx (h : x1 = (bif BitVec.ult c 0x10000000000000#64 then
    c <<< 1 &&& 0x1ffffffffffffe#64
    else c <<< 1 &&& 0x1ffffffffffffe#64 ||| 0x20000000000000#64) ||| 1#64) :
    ((bif BitVec.ult c 0x10000000000000#64 then 0x429#32 else 0x42a#32 - lo (c >>> 52)) +
      lo (clz64 x1)) &&& 0x7ff#32 = midBits (-10#32) c := by
  rw [h, atanMid_ptx, BitVec.add_comm, mid_10_x86]; rfl

theorem midBits_61_ptx (h : x1 = (bif BitVec.ult c 0x10000000000000#64 then
    c <<< 1 &&& 0x1ffffffffffffe#64
    else c <<< 1 &&& 0x1ffffffffffffe#64 ||| 0x20000000000000#64) ||| 1#64) :
    ((bif BitVec.ult c 0x10000000000000#64 then 1014#32 else 1015#32 - lo (c >>> 52)) +
      lo (clz64 x1)) &&& 0x7ff#32 = midBits (-61#32) c := by
  rw [h, atanMid_ptx, mid_61_x86]; rfl
end

/-! ### The number beside the midpoint -/

/-- The significand of `u`, as both machines compute it. -/
def atanSig (u : W64) : W64 := cond (BitVec.ult u 0x10000000000000#64) (u &&& 0xfffffffffffff#64)
  ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64)

/-- The biased exponent of `u` in 64 bits. -/
def atanField (u : W64) : W64 := cond (BitVec.ult u 0x10000000000000#64) 1#64 (u >>> 52)

theorem atanSig_normal (u : W64) : u &&& 0xfffffffffffff#64 ||| 0x10000000000000#64 =
    (u &&& 0xfffffffffffff#64) + 0x10000000000000#64 :=
  or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero)

theorem atanField_lo (u : W64) : atanExp u = lo (atanField u) := by
  rw [atanExp_eq]; unfold atanField; cases BitVec.ult u 0x10000000000000#64 <;> rfl

theorem atanField_toNat (u : W64) : (atanField u).toNat < 2^12 := by
  unfold atanField
  cases BitVec.ult u 0x10000000000000#64
  · rw [Bool.cond_false, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · exact (by decide : (1#64).toNat < 2^12)

/-- The two shifts of `atanpi_near`. -/
theorem atanpi_down (u : W64) : cond (BitVec.ult (atanExp u) 0x433#32) (0x433#32 - atanExp u) 0#32 =
    cond (BitVec.ult (atanField u) 0x434#64) (0x433#32 - lo (atanField u)) 0#32 := by
  have l := atanField_toNat u
  rw [atanField_lo]
  generalize atanField u = f at l ⊢
  have e : (lo f).toNat = f.toNat := by unfold lo; rw [BitVec.toNat_setWidth]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ult, Bool.cond_decide]
  split <;> split <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, e] at * <;> omega

theorem atanpi_up (u : W64) : cond (BitVec.ult (atanExp u) 0x433#32) 0#32 (atanExp u - 0x433#32) =
    cond (BitVec.ult (atanField u) 0x433#64) 0#32 (lo (atanField u) - 0x433#32) := by
  have l := atanField_toNat u
  rw [atanField_lo]
  generalize atanField u = f at l ⊢
  have e : (lo f).toNat = f.toNat := by unfold lo; rw [BitVec.toNat_setWidth]; omega
  simp only [BitVec.ult, BitVec.toNat_ofNat, e]

/-- The same shifts by a maximum, as PTX has them. -/
theorem atanpi_max (u : W64) :
    lo (cond (BitVec.ult (atanField u) 0x433#64) 0x433#64 (atanField u)) - lo (atanField u) =
      cond (BitVec.ult (atanField u) 0x434#64) (0x433#32 - lo (atanField u)) 0#32 ∧
    lo (cond (BitVec.ult (atanField u) 0x433#64) 0x433#64 (atanField u)) - 0x433#32 =
      cond (BitVec.ult (atanField u) 0x433#64) 0#32 (lo (atanField u) - 0x433#32) := by
  have l := atanField_toNat u
  generalize atanField u = f at l ⊢
  have e : (lo f).toNat = f.toNat := by unfold lo; rw [BitVec.toNat_setWidth]; omega
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.ult, Bool.cond_decide]
  · split <;> split <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, e,
      show lo 0x433#64 = 0x433#32 from rfl] at * <;> omega
  · split
    · rfl
    · rfl

/-- The three ways to add or subtract the answer of a search. -/
theorem side_sub (c s : W64) : c - s + 1#64 = c + 1#64 - s := by bv_omega

/-! ### One step after a search -/

section
variable {α β : Type} {f : Nat → Option β} {g : Nat → Option α} {k : α → β}

theorem near_mono (e : ∀ n, f n = (g n).bind fun a => some (k a)) (m : Mono g) : Mono f := by
  rw [show f = _ from funext e]
  exact Mono.bind m fun _ => .some _

/-- The search ends when the function does, and gives its result. -/
theorem near_limit [Inhabited α] [Inhabited β] (e : ∀ n, f n = (g n).bind fun a => some (k a))
    (m : Mono g) (h : Ends f) : Ends g ∧ limit f = k (limit g) := by
  rw [show f = _ from funext e] at h ⊢
  exact ⟨h.of_bind, (limit_bind m (fun _ => .some _) h).2.trans (limit_eq (n := 0) (.some _) rfl)⟩
end

end AsIf.Machine.Math64.Atan
