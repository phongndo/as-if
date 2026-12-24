import AsIf.Machine.Math64.AtanMid
import AsIf.Machine.Math64.Tan
import AsIf.Machine.Math64.TrigReduce

/-!
The four functions that decide between two neighbours with a search: `trig_near`, `sinpi_near`,
`tan_near` and `tanpi_near`. Their arguments of the search as both machines compute them.
-/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64 AsIf.Machine.Math64.Atan

/-! ### The arguments of the search -/

/-- The exponent of the angle, above and below that of one half. -/
def expUp (u : W64) : W :=
  cond (BitVec.ult 1022#32 (lo (u >>> 52))) (lo (u >>> 52) - 1022#32) 0#32
def expDown (u : W64) : W :=
  cond (BitVec.ult 1022#32 (lo (u >>> 52))) 0#32 (1022#32 - lo (u >>> 52))

theorem exp_low (u : W64) : BitVec.ult 1022#32 (lo (u >>> 52)) =
    !BitVec.ult (u >>> 52) 1023#64 := by
  have l := u.isLt
  unfold BitVec.ult
  rw [lo_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (1022#32).toNat = 1022 from rfl, show (1023#64).toNat = 1023 from rfl, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem expUp_eq (u : W64) : (bif BitVec.ult (u >>> 52) 1023#64 then 0#32
    else lo (u >>> 52) - 1022#32) = expUp u := by
  unfold expUp; rw [exp_low]; cases BitVec.ult (u >>> 52) 1023#64 <;> rfl

theorem expDown_eq (u : W64) : (bif BitVec.ult (u >>> 52) 1023#64 then 1022#32 - lo (u >>> 52)
    else 0#32) = expDown u := by
  unfold expDown; rw [exp_low]; cases BitVec.ult (u >>> 52) 1023#64 <;> rfl

/-- The significand and the exponent of a number that can be subnormal. -/
def anyM (g : W64) : W64 := cond (lo (g >>> 52) == 0#32) (g &&& 0xfffffffffffff#64)
  (g &&& 0xfffffffffffff#64 ||| 0x10000000000000#64)
def anyE (g : W64) : W := cond (lo (g >>> 52) == 0#32) 0x432#32 (0x433#32 - lo (g >>> 52))

theorem anyM_eq (g : W64) : (bif BitVec.ult g 0x10000000000000#64 then g &&& 0xfffffffffffff#64
    else (g &&& 0xfffffffffffff#64) + 0x10000000000000#64) = anyM g := by
  unfold anyM; rw [atan_subnormal, significand]

theorem anyE_eq (g : W64) : (bif BitVec.ult g 0x10000000000000#64 then 0x432#32
    else 0x433#32 - lo (g >>> 52)) = anyE g := by
  unfold anyE; rw [atan_subnormal]

theorem anyE_mask (g : W64) : (bif BitVec.ult g 0x10000000000000#64 then 0x432#32
    else 0x433#32 - lo (g >>> 52) &&& 0x7ff#32) = anyE g &&& 0x7ff#32 := by
  unfold anyE
  rw [atan_subnormal]
  cases BitVec.ult g 0x10000000000000#64
  · rfl
  · rw [Bool.cond_true, Bool.cond_true]; decide

theorem shift_mask (a : W) : (a + 0x800#32) &&& 0x7ff#32 = a &&& 0x7ff#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_add,
    show (0x7ff#32).toNat = 2^11 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show (0x800#32).toNat = 2048 from rfl]
  omega

/-- The number of the last bit before the midpoint, for the tangent. The programs add another
constant, which is the same in the 11 bits that the search takes. -/
theorem mid_0 (c : W64) (z : W) : (z - (bif BitVec.ult c 0x10000000000000#64 then 973#32
    else lo (c >>> 52) + 972#32)) &&& 0x7ff#32 =
      (0#32 - (atanExp c - 0x434#32 - z)) &&& 0x7ff#32 := by
  have h : z - (bif BitVec.ult c 0x10000000000000#64 then 973#32 else lo (c >>> 52) + 972#32) +
      0x800#32 = 0#32 - (atanExp c - 0x434#32 - z) := by
    rw [atanExp_eq]
    generalize lo (c >>> 52) = e
    cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
      bv_omega
  rw [← shift_mask (z - _), h]

/-- The midpoint after the number `c`, as the searches take it: its significand, and its exponent
with `r` more bits. -/
theorem mid_sig (c : W64) : (asif_m64_mid c).m >>> 10 =
    atanMid c <<< ((clz64 (atanMid c)).toNat % 64) >>> 10 := by rw [mid_m]
theorem mid_exp (c : W64) (r : W) : (r - (asif_m64_mid c).e) &&& 0x7ff#32 =
    (r - (atanExp c - 0x434#32 - lo (clz64 (atanMid c)))) &&& 0x7ff#32 := by rw [mid_e]

/-! ### The results -/

theorem trig_near_limit {s : W} {u c : W64} (h : Ends fun n => asif_m64_trig_near n s u c) :
    let g := fun n => asif_m64_trig_above n s ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
      (expUp u) (expDown u) ((asif_m64_mid c).m >>> 10) ((-10#32 - (asif_m64_mid c).e) &&& 0x7ff#32)
    Ends g ∧ limit (fun n => asif_m64_trig_near n s u c) = c + up (limit g) :=
  near_limit (k := fun a => c + up a)
    (fun n => by
      unfold asif_m64_trig_near
      dsimp only
      split <;> rename_i e <;>
        exact Eq.trans rfl (congrArg (fun o => Option.bind o fun a => some (c + up a)) e).symm)
    (trig_above_mono ..) h

theorem sinpi_near_limit {s : W} {g c : W64} (h : Ends fun n => asif_m64_sinpi_near n s g c) :
    let f := fun n => asif_m64_sinpi_above n s (anyM g) (anyE g) ((asif_m64_mid c).m >>> 10)
      ((-10#32 - (asif_m64_mid c).e) &&& 0x7ff#32)
    Ends f ∧ limit (fun n => asif_m64_sinpi_near n s g c) = c + up (limit f) :=
  near_limit (k := fun a => c + up a)
    (fun n => by
      unfold asif_m64_sinpi_near
      dsimp only
      split <;> rename_i e <;>
        exact Eq.trans rfl (congrArg (fun o => Option.bind o fun a => some (c + up a)) e).symm)
    (sinpi_above_mono ..) h

theorem tan_near_limit {u c : W64} (h : Ends fun n => asif_m64_tan_near n u c) :
    let g := fun n => asif_m64_tan_above n ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
      (expUp u) (expDown u) ((asif_m64_mid c).m >>> 10) ((0#32 - (asif_m64_mid c).e) &&& 0x7ff#32)
    Ends g ∧ limit (fun n => asif_m64_tan_near n u c) = c + up (limit g) :=
  near_limit (k := fun a => c + up a)
    (fun n => by
      unfold asif_m64_tan_near
      dsimp only
      split <;> rename_i e <;>
        exact Eq.trans rfl (congrArg (fun o => Option.bind o fun a => some (c + up a)) e).symm)
    (tan_above_mono ..) h

theorem tanpi_near_limit {g c : W64} (h : Ends fun n => asif_m64_tanpi_near n g c) :
    let f := fun n => asif_m64_tanpi_above n (anyM g) (anyE g &&& 0x7ff#32)
      ((asif_m64_mid c).m >>> 10) ((0#32 - (asif_m64_mid c).e) &&& 0x7ff#32)
    Ends f ∧ limit (fun n => asif_m64_tanpi_near n g c) = c + up (limit f) :=
  near_limit (k := fun a => c + up a)
    (fun n => by
      unfold asif_m64_tanpi_near
      dsimp only
      split <;> rename_i e <;>
        exact Eq.trans rfl (congrArg (fun o => Option.bind o fun a => some (c + up a)) e).symm)
    (tanpi_above_mono ..) h

end AsIf.Machine.Math64.Trig
