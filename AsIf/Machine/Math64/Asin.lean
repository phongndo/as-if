import AsIf.Machine.Math64.Atan
import AsIf.Math64.Source.Acos
import AsIf.Math64.Source.Acospi
import AsIf.Math64.Source.Asin
import AsIf.Math64.Source.Asinpi

/-!
The contracts of the functions behind the arc sine and the arc cosine, for any registers, and what
their proofs on both machines share. Those of the public functions are in `Public`.
-/

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace AsIf.Machine.Math64

/-- `asif_m64_acos_near(u, left, c)`. -/
noncomputable def acos_near (c : Call) : Callee where
  call := c
  pre
    | [u, left, c] => Ends fun n => asif_m64_acos_near n u (lo left) c
    | _ => False
  f
    | 0, [u, left, c] => limit fun n => asif_m64_acos_near n u (lo left) c
    | _, _ => 0#64

/-- `asif_m64_acospi_near(u, left, c)`. -/
noncomputable def acospi_near (c : Call) : Callee where
  call := c
  pre
    | [u, left, c] => Ends fun n => asif_m64_acospi_near n u (lo left) c
    | _ => False
  f
    | 0, [u, left, c] => limit fun n => asif_m64_acospi_near n u (lo left) c
    | _, _ => 0#64

/-- `asif_m64_asin_near(u, c)`. -/
noncomputable def asin_near (c : Call) : Callee where
  call := c
  pre
    | [u, c] => Ends fun n => asif_m64_asin_near n u c
    | _ => False
  f
    | 0, [u, c] => limit fun n => asif_m64_asin_near n u c
    | _, _ => 0#64

/-- `asif_m64_asinpi_near(u, c)`. -/
noncomputable def asinpi_near (c : Call) : Callee where
  call := c
  pre
    | [u, c] => Ends fun n => asif_m64_asinpi_near n u c
    | _ => False
  f
    | 0, [u, c] => limit fun n => asif_m64_asinpi_near n u c
    | _, _ => 0#64

end AsIf.Machine.Math64

namespace AsIf.Machine.Math64.Atan

theorem acos_near_eq (u : W64) (left : W) (c : W64) (n : Nat) : asif_m64_acos_near n u left c =
    (asif_m64_trig_above n 1#32 (midArg c) 2#32 (midBits (-61#32) c)
      ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64) (0x433#32 - lo (u >>> 52))).bind
      fun side => some (c + up (side ^^^ left)) := by
  rw [← mid_arg, ← mid_bits, ← atanSig_normal]
  unfold asif_m64_acos_near lo
  dsimp only
  cases asif_m64_trig_above n .. <;> rfl

theorem asin_near_eq (u c : W64) (n : Nat) : asif_m64_asin_near n u c =
    (asif_m64_trig_above n 0#32 (midArg c) 2#32 (midBits (-61#32) c)
      ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64) (0x433#32 - lo (u >>> 52))).bind
      fun side => some (c - up side + 1#64) := by
  rw [← mid_arg, ← mid_bits, ← atanSig_normal]
  simp only [side_sub]
  unfold asif_m64_asin_near lo
  dsimp only
  cases asif_m64_trig_above n .. <;> rfl

theorem acospi_near_eq (u : W64) (left : W) (c : W64) (n : Nat) : asif_m64_acospi_near n u left c =
    (asif_m64_sinpi_above n 1#32
      (cond (left == 0#32) (midArg c) (0x40000000000000#64 - midArg c)) (midBits (-10#32) c)
      ((u &&& 0xfffffffffffff#64) + 0x10000000000000#64) (0x433#32 - lo (u >>> 52))).bind
      fun side => some (c + up (side ^^^ left)) := by
  rw [← mid_arg, ← mid_bits, ← atanSig_normal, ← Bool.cond_not]
  unfold asif_m64_acospi_near lo bne
  dsimp only
  cases asif_m64_sinpi_above n .. <;> rfl

theorem asinpi_near_eq (u c : W64) (n : Nat) : asif_m64_asinpi_near n u c =
    (asif_m64_sinpi_above n 0#32 (midArg c) (midBits (-10#32) c) (atanSig u)
      (cond (BitVec.ult u 0x10000000000000#64) 0x432#32 (0x433#32 - lo (u >>> 52)))).bind
      fun side => some (c - up side + 1#64) := by
  rw [← mid_arg, ← mid_bits, atanSig, ← atan_subnormal, ← atanSig_normal]
  simp only [side_sub]
  unfold asif_m64_asinpi_near lo
  dsimp only
  cases asif_m64_sinpi_above n .. <;> rfl

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

theorem acos_near_mono (u : W64) (left : W) (c : W64) :
    Mono fun n => asif_m64_acos_near n u left c :=
  Atan.near_mono (Atan.acos_near_eq u left c) (trig_above_mono ..)
theorem asin_near_mono (u c : W64) : Mono fun n => asif_m64_asin_near n u c :=
  Atan.near_mono (Atan.asin_near_eq u c) (trig_above_mono ..)
theorem acospi_near_mono (u : W64) (left : W) (c : W64) :
    Mono fun n => asif_m64_acospi_near n u left c :=
  Atan.near_mono (Atan.acospi_near_eq u left c) (sinpi_above_mono ..)
theorem asinpi_near_mono (u c : W64) : Mono fun n => asif_m64_asinpi_near n u c :=
  Atan.near_mono (Atan.asinpi_near_eq u c) (sinpi_above_mono ..)

end AsIf.Machine.Math64
