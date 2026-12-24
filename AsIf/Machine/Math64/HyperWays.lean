import AsIf.Machine.Math64.ExpWays
import AsIf.Machine.Math64.Hyper

/-!
What the proofs of `as_if_expm1_cr`, `as_if_cosh_cr`, `as_if_sinh_cr` and `as_if_tanh_cr` share:
their end, a guess and the search where it is not sure, and the tests and signs of both machines.
The ways through each function are in `HyperPublic.lean`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range Places

namespace HyperWays

open ExpWays Hyper

variable {g : Nat → Option W64} {x : W64}

/-- The magnitude and the sign of an argument. -/
abbrev mag (x : W64) : W64 := x &&& 0x7fffffffffffffff#64
abbrev top (x : W64) : W64 := x &&& 0x8000000000000000#64

/-! ### The end of all four functions -/

/-- A guess with its sign, and the search where it is not sure. -/
def finish (kind : W) (s u : W64) (r : Sguess) (n : Nat) : Option W64 :=
  cond (r.sure != 0#32) (some (s ||| r.c))
    ((asif_m64_hyper_near n kind u r.c).bind fun c => some (s ||| c))

theorem finish_eq (kind : W) (s u : W64) (r : Sguess) (n : Nat) :
    (cond (r.sure != 0#32) (some (s ||| r.c))
      (match asif_m64_hyper_near n kind u r.c with
        | none => none
        | some c => some (s ||| c))) = finish kind s u r n := by
  unfold finish
  cases asif_m64_hyper_near n kind u r.c <;> rfl

theorem finish_mono (kind : W) (s u : W64) (r : Sguess) : Mono (finish kind s u r) :=
  Mono.cond (Mono.some _) (Mono.bind (hyper_near_mono ..) fun _ => Mono.some _)

theorem finish_way {kind : W} {s u : W64} {r : Sguess} (h : Ends g)
    (e : ∀ n, g n = finish kind s u r n) :
    if* r.sure == 0#32 then
      (Ends fun n => asif_m64_hyper_near n kind u r.c) ∧
        (limit fun n => asif_m64_hyper_near n kind u r.c) ||| s = limit g
      else r.c ||| s = limit g := by
  obtain rfl : g = finish kind s u r := funext e
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have t : finish kind s u r = fun n =>
        (asif_m64_hyper_near n kind u r.c).bind fun c => some (s ||| c) := by
      funext n
      unfold finish
      rw [show (r.sure != 0#32) = false from by rw [bne, c]; rfl, Bool.cond_false]
    rw [t] at h ⊢
    refine ⟨h.of_bind, ?_⟩
    rw [(limit_bind (hyper_near_mono ..) (fun _ => Mono.some _) h).2, BitVec.or_comm]
    exact (limit_some fun _ => rfl).symm
  · refine (limit_some fun n => ?_).symm
    unfold finish
    rw [show (r.sure != 0#32) = true from by rw [bne, c]; rfl, Bool.cond_true, BitVec.or_comm]

/-- The same without a sign. -/
theorem finish_plain {kind : W} {u : W64} {r : Sguess} (h : Ends g)
    (e : ∀ n, g n = finish kind 0#64 u r n) :
    if* r.sure == 0#32 then
      (Ends fun n => asif_m64_hyper_near n kind u r.c) ∧
        (limit fun n => asif_m64_hyper_near n kind u r.c) = limit g
      else r.c = limit g := by
  have w := finish_way h e
  simp only [BitVec.or_zero] at w
  exact w

/-! ### Tests -/

theorem mag_toNat (x : W64) : (mag x).toNat = x.toNat % 2^63 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63

theorem field_toNat (x : W64) (k n : Nat) :
    (x >>> k &&& BitVec.ofNat 64 (2^n - 1)).toNat = x.toNat / 2^k % 2^n % 2^64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have h := x.isLt
  have l : x.toNat / 2^k < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h
  rw [← Nat.mod_eq_of_lt l, ← Nat.and_mod_two_pow, Nat.mod_eq_of_lt l,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A bound of the exponent field, on both machines. -/
theorem small52 (x : W64) {k : Nat} (h : k < 2048) :
    BitVec.ult (x >>> 52 &&& 0x7ff#64) (BitVec.ofNat 64 k) =
      BitVec.ult (mag x) (BitVec.ofNat 64 (k * 2^52)) := by
  have a := field_toNat x 52 11
  rw [ult_toNat, ult_toNat, mag_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (x >>> 52 &&& 0x7ff#64).toNat = _ from a]
  exact decide_eq_decide.mpr (by omega)

theorem small54 (x : W64) {k : Nat} (h : k < 512) :
    BitVec.ult (x >>> 54 &&& 0x1ff#64) (BitVec.ofNat 64 k) =
      BitVec.ult (mag x) (BitVec.ofNat 64 (k * 2^54)) := by
  have a := field_toNat x 54 9
  rw [ult_toNat, ult_toNat, mag_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (x >>> 54 &&& 0x1ff#64).toNat = _ from a]
  exact decide_eq_decide.mpr (by omega)

theorem small11 (x : W64) {k : Nat} (h : k < 2048) :
    BitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 11 (x >>> 52))) (BitVec.ofNat 64 k) =
      BitVec.ult (mag x) (BitVec.ofNat 64 (k * 2^52)) := by
  rw [ult_toNat, ult_toNat, mag_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  exact decide_eq_decide.mpr (by omega)

/-- `c < u` as the machines test it. -/
theorem ult_next (c : Nat) (u : W64) (h : c + 1 < 2^64) :
    BitVec.ult (BitVec.ofNat 64 c) u = !BitVec.ult u (BitVec.ofNat 64 (c+1)) := by
  rw [ult_toNat, ult_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by omega), ← decide_not]
  exact decide_eq_decide.mpr (by omega)

/-- "Greater or equal, or no order" of AArch64 after `fcmp`, negated. -/
theorem at_least (a b : W64) : (dlt a b == (isNaN64 a || isNaN64 b)) = dle b a := by
  rw [Bool.eq_iff_iff, dle_key]
  cases na : isNaN64 a with
  | true =>
    have : dlt a b = false := Bool.eq_false_iff.mpr fun h => by
      rw [(dlt_key.mp h).1] at na; cases na
    simp [this]
  | false =>
    cases nb : isNaN64 b with
    | true =>
      have : dlt a b = false := Bool.eq_false_iff.mpr fun h => by
        rw [(dlt_key.mp h).2.1] at nb; cases nb
      simp [this]
    | false =>
      have l : dlt a b = decide (key a < key b) := by
        rw [Bool.eq_iff_iff, dlt_key, decide_eq_true_eq]; simp only [na, nb, true_and]
      rw [l]
      simp only [Bool.or_false, beq_false, Bool.not_eq_true', decide_eq_false_iff_not, true_and]
      omega

theorem sign_zero (x : W64) : (top x == 0#64) = !BitVec.slt x 0#64 := by
  have e : top x = (x >>> 63) <<< 63 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      show (0x8000000000000000#64) = 1#64 <<< 63 from rfl, BitVec.getLsbD_shiftLeft]
    by_cases c : i = 63
    · subst c; simp
    · simp [show i < 63 by omega]
  rw [e, top64]
  cases BitVec.slt x 0#64 <;> rfl

/-- The sign that x86 takes with `vmovmskpd`; the other lane of the register does not matter. -/
theorem sign_mask (x y : W64) : (bit64 (BitVec.slt x 0#64) ||| y <<< 1) <<< 63 = top x := by
  rw [← top64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, show (0x8000000000000000#64) = 1#64 <<< 63 from rfl,
    BitVec.getLsbD_shiftLeft]
  by_cases c : i = 63
  · subst c; simp
  · simp [show i < 63 by omega]

/-- A constant with the sign of `x`. -/
theorem sign_add {c : W64} (x : W64) (h : 0x8000000000000000#64 &&& c = 0#64) :
    top x + c = top x ||| c :=
  (or_eq_add (by rw [BitVec.and_assoc, h, BitVec.and_zero])).symm

/-- The same as AArch64 does it with `bif`. -/
theorem sign_select {c : W64} (x : W64) (h : dneg 0xffffffffffffffff#64 &&& c = c) :
    dneg 0xffffffffffffffff#64 &&& c ||| x &&& ~~~dneg 0xffffffffffffffff#64 = top x ||| c := by
  rw [h, BitVec.or_comm]; rfl

/-- What a comparison of a magnitude with a constant says about its code. -/
theorem below {u c : W64} (hu : u.toNat < 2^63) (h : dlt u c = true) (hc : c.toNat < 2^63) :
    u.toNat < c.toNat := by
  obtain ⟨-, -, l⟩ := dlt_key.mp h
  rw [key_eq, key_eq, ite_eq_right (by omega), ite_eq_right (by omega)] at l
  omega

theorem mag_lt (x : W64) : (mag x).toNat < 2^63 := by rw [mag_toNat]; omega

theorem ult_false {u c : W64} (h : BitVec.ult u c = false) : c.toNat ≤ u.toNat := by
  rw [ult_toNat, decide_eq_false_iff_not] at h; omega

/-- The range of `exp` for a magnitude. -/
theorem mag_range {k : Nat} (h : (mag x).toNat ≤ k) (hk : Nat.ble k 0x7ff0000000000000 = true) :
    In (mag x) (within k) :=
  In.of_abs (by
    rw [abs_toNat, Nat.mod_eq_of_lt (mag_lt x)]; exact h) hk

end HyperWays

end AsIf.Machine.Math64
