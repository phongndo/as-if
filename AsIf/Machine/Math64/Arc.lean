import AsIf.Machine.Proof
import AsIf.Machine.Divisions
import AsIf.Machine.Math64.Log1pWays
import AsIf.Math64.Source.Acosh
import AsIf.Math64.Source.Asinh
import AsIf.Math64.Source.Atanh

/-!
The contracts of the functions behind `as_if_acosh_cr`, `as_if_asinh_cr` and `as_if_atanh_cr`, for
any registers, and what their proofs on both machines share.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range PowerRound

/-- `asif_m64_acosh_core(x)` between 1 and `2^40`. -/
def acosh_core (c : Call) : Callee where
  call := c
  pre
    | [x] => 0x3ff0000000000000 < x.toNat ∧ x.toNat < 0x4270000000000000
    | _ => False
  f
    | 0, [x] => (asif_m64_acosh_core x).hi
    | 1, [x] => (asif_m64_acosh_core x).lo
    | _, _ => 0#64

/-- `asif_m64_asinh_core(x)` from `2^-26` to `2^40`. -/
def asinh_core (c : Call) : Callee where
  call := c
  pre
    | [x] => 0x3e50000000000000 ≤ x.toNat ∧ x.toNat < 0x4270000000000000
    | _ => False
  f
    | 0, [x] => (asif_m64_asinh_core x).hi
    | 1, [x] => (asif_m64_asinh_core x).lo
    | _, _ => 0#64

/-- `asif_m64_atanh_core(x)` from 0 to 1. -/
def atanh_core (c : Call) : Callee where
  call := c
  pre
    | [x] => x.toNat < 0x3ff0000000000000
    | _ => False
  f
    | 0, [x] => (asif_m64_atanh_core x).hi
    | 1, [x] => (asif_m64_atanh_core x).lo
    | _, _ => 0#64

/-- `asif_m64_arc_near(kind, u, c)` for a positive number `u`. -/
noncomputable def arc_near (c : Call) : Callee where
  call := c
  pre
    | [i, u, c] => (0 < u.toNat ∧ u.toNat < 2^63) ∧ Ends fun n => asif_m64_arc_near n (lo i) u c
    | _ => False
  f
    | 0, [i, u, c] => limit fun n => asif_m64_arc_near n (lo i) u c
    | _, _ => 0#64

/-! ### The arguments -/

/-- The range of a positive number from its bits. -/
theorem range_of_bits {x : W64} {a b : Nat} (h0 : a ≤ x.toNat) (h1 : x.toNat ≤ b)
    (hb : Nat.ble b 0x7ff0000000000000 = true) : In x (.num a b) := by
  have b2 := Nat.ble_eq.mp hb
  have k : key x = x.toNat := by rw [key_eq]; split <;> omega
  refine .of_key (nan_iff.mpr ?_) (by omega) (by omega)
  change (-0x7ff0000000000000 : Int) ≤ _ ∧ _ ≤ (0x7ff0000000000000 : Int)
  omega

/-! ### `arc_near` -/

theorem sub_mask (z a b : W) (h : a.toNat % 2048 = b.toNat % 2048) :
    (z - a) &&& 0x7ff#32 = (z - b) &&& 0x7ff#32 := by
  have := a.isLt
  have := b.isLt
  have := z.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and, show (0x7ff#32).toNat = 2^11 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub,
    BitVec.toNat_sub]
  omega

/-- The scale of the midpoint modulo `2^11`, as both machines compute it. -/
theorem mid_args_11 (c : W64) :
    (lo (clz64 (midM c)) - (bif BitVec.ult c 0x10000000000000#64 then 973#32
      else lo (c >>> 52) + 972#32)) &&& 0x7ff#32 = (0#32 - (asif_m64_mid c).e) &&& 0x7ff#32 := by
  rw [← (mid_args c).2]
  apply sub_mask
  cases BitVec.ult c 0x10000000000000#64
  · dsimp only [Bool.cond_false]
    have := (lo (c >>> 52)).isLt
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  · exact (by decide : (973#32).toNat % 2048 = (0xfffffbcd#32).toNat % 2048)

theorem arc_near_eq (n : Nat) (i : W) (u c : W64) : asif_m64_arc_near n i u c =
    (asif_m64_hyper_above n i (asif_m64_mid c).m ((0#32 - (asif_m64_mid c).e) &&& 0x7ff#32)
      ((asif_m64_normalize u).m <<< 11) (lo (asif_m64_normalize u).e - 0x471#32)).bind
      fun above => some (c + up (above ^^^ 1#32)) := by
  have k (o : Option W) (g : W → W64) :
      (match o with | none => none | some above => some (g above)) =
        o.bind fun above => some (g above) := by cases o <;> rfl
  exact k _ _

theorem arc_near_mono (i : W) (u c : W64) : Mono fun n => asif_m64_arc_near n i u c :=
  (one_way (fun n => arc_near_eq n i u c) (hyper_above_mono ..)).1

/-- The way through `arc_near`. The code gives `y` and `s`. -/
theorem arc_near_way {i : W} {u c y : W64} {s : W} (hy : y = (asif_m64_mid c).m)
    (hs : s = (0#32 - (asif_m64_mid c).e) &&& 0x7ff#32)
    (h : Ends fun n => asif_m64_arc_near n i u c) :
    (Ends fun n => asif_m64_hyper_above n i y s ((asif_m64_normalize u).m <<< 11)
      (lo (asif_m64_normalize u).e - 0x471#32)) ∧
    c + up ((limit fun n => asif_m64_hyper_above n i y s ((asif_m64_normalize u).m <<< 11)
      (lo (asif_m64_normalize u).e - 0x471#32)) ^^^ 1#32) =
      limit fun n => asif_m64_arc_near n i u c := by
  subst hy hs
  exact (one_way (fun n => arc_near_eq n i u c) (hyper_above_mono ..)).2 h

end AsIf.Machine.Math64
