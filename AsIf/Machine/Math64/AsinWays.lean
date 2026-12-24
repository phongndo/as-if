import AsIf.Machine.Math64.Asin
import AsIf.Machine.Math64.AtanWays

/-!
The ways through the public arc sines and arc cosines. `u` is the number without its sign and `s`
its sign.
-/

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace AsIf.Machine.Math64.Atan

/-- The quotients of `atan_core` for a leg of the triangle are finite. -/
theorem leg_finite (P : Places) {v : W64} (h0 : 0x3c80000000000000 ≤ v.toNat)
    (h1 : v.toNat < 0x3ff0000000000000) :
    Places.FiniteDD (atanQuotient ⟨v, 0#64⟩ (asif_m64_atan_leg v)) ∧
      Places.FiniteDD (atanQuotient (asif_m64_atan_leg v) ⟨v, 0#64⟩) := by
  obtain ⟨a, b⟩ := P.leg v h0 h1
  have := In.of_nat h0 (Nat.le_of_lt h1)
  have x := Places.dd_div (p := ⟨v, 0#64⟩) (q := asif_m64_atan_leg v) (by num64_range)
    (by num64_range) (by num64_range) (by num64_range)
  have y := Places.dd_div (p := asif_m64_atan_leg v) (q := ⟨v, 0#64⟩) (by num64_range)
    (by num64_range) (by num64_range) (by num64_range)
  unfold atanQuotient
  constructor
  · cases dlt (asif_m64_atan_leg v).hi v
    · exact x.finite rfl
    · exact y.finite rfl
  · cases dlt v (asif_m64_atan_leg v).hi
    · exact y.finite rfl
    · exact x.finite rfl

theorem one_true {u : W64} (h : 0x3ff0000000000000 ≤ u.toNat) :
    BitVec.ule 0x3ff0000000000000#64 u = true := ule_true.mpr h
theorem one_false {u : W64} (h : u.toNat < 0x3ff0000000000000) :
    BitVec.ule 0x3ff0000000000000#64 u = false := ule_false.mpr h

/-! ### The rounded pairs -/

def asinGuess (u : W64) : Sguess :=
  asif_m64_dd_near (asif_m64_atan_core ⟨u, 0#64⟩ (asif_m64_atan_leg u) 0#32) 67#32
def acosGuess (u : W64) (left : W) : Sguess :=
  asif_m64_dd_near (asif_m64_atan_core (asif_m64_atan_leg u) ⟨u, 0#64⟩ left) 67#32
def asinpiGuess (u : W64) : Sguess := asif_m64_dd_near (asif_m64_atan_half_turns
  (asif_m64_atan_core ⟨u, 0#64⟩ (asif_m64_atan_leg u) 0#32)) 67#32
def acospiGuess (u : W64) (left : W) : Sguess := asif_m64_dd_near (asif_m64_atan_half_turns
  (asif_m64_atan_core (asif_m64_atan_leg u) ⟨u, 0#64⟩ left)) 67#32

/-! ### The definitions, with the last step as `finish` -/

section
variable {x u : W64} (hu : x &&& 0x7fffffffffffffff#64 = u)
include hu

theorem asin_cr_eq (n : Nat) : as_if_asin_cr n x =
    cond (BitVec.ule 0x3ff0000000000000#64 u)
      (cond (u == 0x3ff0000000000000#64)
        (some (x &&& 0x8000000000000000#64 ||| 0x3ff921fb54442d18#64))
        (some (ddiv (dsub x x) (dsub x x))))
      (cond (BitVec.ult u 0x3e50000000000000#64) (some x)
        (finish (asinGuess u) (fun c n => asif_m64_asin_near n u c)
          (x &&& 0x8000000000000000#64 ||| ·) n)) := by
  rw [← hu]
  unfold as_if_asin_cr finish asinGuess
  dsimp only
  rw [bne, Bool.cond_not]
  cases asif_m64_asin_near n .. <;> rfl

theorem asinpi_cr_eq (n : Nat) : as_if_asinpi_cr n x =
    cond (BitVec.ule 0x3ff0000000000000#64 u)
      (cond (u == 0x3ff0000000000000#64)
        (some (x &&& 0x8000000000000000#64 ||| 0x3fe0000000000000#64))
        (some (ddiv (dsub x x) (dsub x x))))
      (cond (u == 0#64) (some x)
        (finish (cond (BitVec.ult u 0x3db0000000000000#64) (asif_m64_atanpi_tiny u) (asinpiGuess u))
          (fun c n => asif_m64_asinpi_near n u c) (x &&& 0x8000000000000000#64 ||| ·) n)) := by
  rw [← hu]
  unfold as_if_asinpi_cr finish asinpiGuess
  dsimp only
  rw [bne, Bool.cond_not]
  cases asif_m64_asinpi_near n .. <;> rfl

variable {s : Bool} (hs : BitVec.slt x 0#64 = s)
include hs

theorem acos_cr_eq (n : Nat) : as_if_acos_cr n x =
    cond (BitVec.ule 0x3ff0000000000000#64 u)
      (cond (u == 0x3ff0000000000000#64) (some (cond s 0x400921fb54442d18#64 0#64))
        (some (ddiv (dsub x x) (dsub x x))))
      (cond (BitVec.ult u (cond s 0x3c80000000000000#64 0x3ca0000000000000#64))
        (some 0x3ff921fb54442d18#64)
        (finish (acosGuess u (bit s)) (fun c n => asif_m64_acos_near n u (bit s) c) id n)) := by
  have l : BitVec.setWidth 32 (x >>> 63) = bit s := hs ▸ left_bit x
  rw [← hu]
  unfold as_if_acos_cr finish acosGuess
  dsimp only
  rw [l, show (bit s != 0#32) = s by cases s <;> rfl, bne, Bool.cond_not]
  cases asif_m64_acos_near n .. <;> rfl

theorem acospi_cr_eq (n : Nat) : as_if_acospi_cr n x =
    cond (BitVec.ule 0x3ff0000000000000#64 u)
      (cond (u == 0x3ff0000000000000#64) (some (cond s 0x3ff0000000000000#64 0#64))
        (some (ddiv (dsub x x) (dsub x x))))
      (cond (BitVec.ult u 0x3c80000000000000#64) (some 0x3fe0000000000000#64)
        (finish (acospiGuess u (bit s)) (fun c n => asif_m64_acospi_near n u (bit s) c) id n)) := by
  have l : BitVec.setWidth 32 (x >>> 63) = bit s := hs ▸ left_bit x
  rw [← hu]
  unfold as_if_acospi_cr finish acospiGuess
  dsimp only
  rw [l, show (bit s != 0#32) = s by cases s <;> rfl, bne, Bool.cond_not]
  cases asif_m64_acospi_near n .. <;> rfl
end

/-! ### What is left of the public functions on both machines -/

theorem bit_le (b : Bool) : (bit b).toNat ≤ 1 := by cases b <;> decide

/-- The second test for a small number, for `acospi`. -/
theorem below_3c8 {x u : W64} (hu : x &&& 0x7fffffffffffffff#64 = u) :
    BitVec.ult (x >>> 55 &&& 255#64) 121#64 = true ↔ u.toNat < 0x3c80000000000000 := by
  have e : (x >>> 55 &&& 255#64).toNat = x.toNat / 2^55 % 2^8 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  rw [ult_true, e, ← hu, mag_toNat, show (121#64).toNat = 121 from rfl]
  omega

/-- The limit for a small number in `acos`, as x86 computes it. -/
theorem acos_limit (x : W64) : (~~~x >>> 10 &&& 0x20000000000000#64) + 0x3c80000000000000#64 =
    cond (BitVec.slt x 0#64) 0x3c80000000000000#64 0x3ca0000000000000#64 := by
  rw [show 0x20000000000000#64 = BitVec.twoPow 64 53 from rfl, BitVec.and_twoPow,
    show BitVec.slt x 0#64 = x.getLsbD 63 from BitVec.slt_zero_eq_msb.trans rfl,
    show (~~~x >>> 10).getLsbD 53 = !x.getLsbD 63 by
      rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not]; rfl]
  cases x.getLsbD 63 <;> rfl

/-- The result for 1 and -1: the sign is already in `x`. -/
theorem asin_one {x : W64} (h : x &&& 0x7fffffffffffffff#64 = 0x3ff0000000000000#64) :
    x ||| 0x3ff921fb54442d18#64 = x &&& 0x8000000000000000#64 ||| 0x3ff921fb54442d18#64 := by
  have e : x = x &&& 0x8000000000000000#64 ||| 0x3ff0000000000000#64 := by
    rw [← h, ← BitVec.and_or_distrib_left]
    exact BitVec.and_allOnes.symm
  conv => lhs; rw [e]
  rw [BitVec.or_assoc]; rfl

section
variable {x u : W64} (P : Places) (hu : x &&& 0x7fffffffffffffff#64 = u)
include P hu

theorem asin_goal (hp : Ends (as_if_asin_cr · x)) :
    if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 1023#64 then
      if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 997#64 then x = limit (as_if_asin_cr · x) else
      Places.FiniteDD (atanQuotient ⟨u, 0#64⟩ (asif_m64_atan_leg u)) ∧
        (Float64.finite (asif_m64_atan_core ⟨u, 0#64⟩ (asif_m64_atan_leg u) 0#32).hi ∧
          Float64.finite (asif_m64_atan_core ⟨u, 0#64⟩ (asif_m64_atan_leg u) 0#32).lo) ∧
        if* (asinGuess u).sure == 0#32 then
          (Ends fun n => asif_m64_asin_near n u (asinGuess u).c) ∧
            (limit fun n => asif_m64_asin_near n u (asinGuess u).c) |||
              x &&& 0x8000000000000000#64 =
              limit (as_if_asin_cr · x) else
        (asinGuess u).c ||| x &&& 0x8000000000000000#64 = limit (as_if_asin_cr · x)
    else if* u == 0x3ff0000000000000#64 then
      x ||| 0x3ff921fb54442d18#64 = limit (as_if_asin_cr · x)
    else ddiv (dsub x x) (dsub x x) = limit (as_if_asin_cr · x) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h1 : u.toNat < 0x3ff0000000000000 := (below_field hu _).mp h1
    have b1 := one_false h1
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have b0 : BitVec.ult u 0x3e50000000000000#64 = true := ult_true.mpr ((below_field hu _).mp h0)
      exact (limit_some fun n => by rw [asin_cr_eq hu, b1, b0]; rfl).symm
    · have h0 : 0x3e50000000000000 ≤ u.toNat := above_field hu h0
      have b0 : BitVec.ult u 0x3e50000000000000#64 = false := ult_false.mpr h0
      have fin := (P.asin u (Nat.le_trans (by decide) h0) h1).finite rfl
      refine ⟨(leg_finite P (Nat.le_trans (by decide) h0) h1).1, ⟨fin.hi, fin.lo⟩, ?_⟩
      exact finish_goal (fun n => by rw [asin_cr_eq hu, b1, b0]; rfl)
        (Math64.asin_near_mono u) hp fun w => BitVec.or_comm ..
  · have b1 := one_true (above_field hu h1)
    exact ⟨fun h => (asin_one (hu.trans (beq_iff_eq.mp h))).trans
        (limit_some fun n => by rw [asin_cr_eq hu, b1, h]; rfl).symm,
      fun h => (limit_some fun n => by rw [asin_cr_eq hu, b1, h]; rfl).symm⟩

theorem asinpi_goal (hp : Ends (as_if_asinpi_cr · x)) :
    if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 1023#64 then
      if* u == 0#64 then x = limit (as_if_asinpi_cr · x) else
      if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 987#64 then
        (0 < u.toNat ∧ u.toNat < 0x7ff0000000000000) ∧
          if* (asif_m64_atanpi_tiny u).sure == 0#32 then
            (Ends fun n => asif_m64_asinpi_near n u (asif_m64_atanpi_tiny u).c) ∧
              (limit fun n => asif_m64_asinpi_near n u (asif_m64_atanpi_tiny u).c) |||
                x &&& 0x8000000000000000#64 =
                limit (as_if_asinpi_cr · x) else
          (asif_m64_atanpi_tiny u).c ||| x &&& 0x8000000000000000#64 =
            limit (as_if_asinpi_cr · x) else
      Places.FiniteDD (atanQuotient ⟨u, 0#64⟩ (asif_m64_atan_leg u)) ∧
        (Float64.finite (asif_m64_atan_half_turns
          (asif_m64_atan_core ⟨u, 0#64⟩ (asif_m64_atan_leg u) 0#32)).hi ∧
          Float64.finite (asif_m64_atan_half_turns
          (asif_m64_atan_core ⟨u, 0#64⟩ (asif_m64_atan_leg u) 0#32)).lo) ∧
        if* (asinpiGuess u).sure == 0#32 then
          (Ends fun n => asif_m64_asinpi_near n u (asinpiGuess u).c) ∧
            (limit fun n => asif_m64_asinpi_near n u (asinpiGuess u).c) |||
              x &&& 0x8000000000000000#64 =
              limit (as_if_asinpi_cr · x) else
        (asinpiGuess u).c ||| x &&& 0x8000000000000000#64 = limit (as_if_asinpi_cr · x)
    else if* u == 0x3ff0000000000000#64 then
      x &&& 0x8000000000000000#64 ||| 0x3fe0000000000000#64 = limit (as_if_asinpi_cr · x)
    else ddiv (dsub x x) (dsub x x) = limit (as_if_asinpi_cr · x) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h1 : u.toNat < 0x3ff0000000000000 := (below_field hu _).mp h1
    have b1 := one_false h1
    refine ⟨fun z => (limit_some fun n => by rw [asinpi_cr_eq hu, b1, z]; rfl).symm, fun z => ?_⟩
    refine ⟨fun h0 => ⟨⟨pos_of_ne z, Nat.lt_trans h1 (by decide)⟩, ?_⟩, fun h0 => ?_⟩
    · have b0 : BitVec.ult u 0x3db0000000000000#64 = true := ult_true.mpr ((below_field hu _).mp h0)
      exact finish_goal (fun n => by rw [asinpi_cr_eq hu, b1, z, b0]; rfl)
        (Math64.asinpi_near_mono u) hp fun w => BitVec.or_comm ..
    · have h0 : 0x3db0000000000000 ≤ u.toNat := above_field hu h0
      have b0 : BitVec.ult u 0x3db0000000000000#64 = false := ult_false.mpr h0
      have fin := Places.atan_half_turns (P.asin u (Nat.le_trans (by decide) h0) h1)
      refine ⟨(leg_finite P (Nat.le_trans (by decide) h0) h1).1, ⟨fin.hi, fin.lo⟩, ?_⟩
      exact finish_goal (fun n => by rw [asinpi_cr_eq hu, b1, z, b0]; rfl)
        (Math64.asinpi_near_mono u) hp fun w => BitVec.or_comm ..
  · have b1 := one_true (above_field hu h1)
    exact ⟨fun h => (limit_some fun n => by rw [asinpi_cr_eq hu, b1, h]; rfl).symm,
      fun h => (limit_some fun n => by rw [asinpi_cr_eq hu, b1, h]; rfl).symm⟩

theorem acos_goal {s : Bool} (hs : BitVec.slt x 0#64 = s) (hp : Ends (as_if_acos_cr · x)) :
    if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 1023#64 then
      if* BitVec.ult u (cond (s) 0x3c80000000000000#64 0x3ca0000000000000#64) then
        0x3ff921fb54442d18#64 = limit (as_if_acos_cr · x) else
      Places.FiniteDD (atanQuotient (asif_m64_atan_leg u) ⟨u, 0#64⟩) ∧
        (Float64.finite (asif_m64_atan_core (asif_m64_atan_leg u) ⟨u, 0#64⟩ (bit s)).hi ∧
          Float64.finite (asif_m64_atan_core (asif_m64_atan_leg u) ⟨u, 0#64⟩ (bit s)).lo) ∧
        if* (acosGuess u (bit s)).sure == 0#32 then
          (Ends fun n => asif_m64_acos_near n u (bit s) (acosGuess u (bit s)).c) ∧
            (limit fun n => asif_m64_acos_near n u (bit s) (acosGuess u (bit s)).c) =
              limit (as_if_acos_cr · x) else
        (acosGuess u (bit s)).c = limit (as_if_acos_cr · x)
    else if* u == 0x3ff0000000000000#64 then
      cond (s) 0x400921fb54442d18#64 0#64 = limit (as_if_acos_cr · x)
    else ddiv (dsub x x) (dsub x x) = limit (as_if_acos_cr · x) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h1 : u.toNat < 0x3ff0000000000000 := (below_field hu _).mp h1
    have b1 := one_false h1
    refine ⟨fun b0 => (limit_some fun n => by
      rw [acos_cr_eq hu hs, b1, b0]; rfl).symm, fun b0 => ?_⟩
    · have h0 : 0x3c80000000000000 ≤ u.toNat := by
        refine Nat.le_trans ?_ (ult_false.mp b0)
        cases s <;> decide
      have fin := (P.acos u (bit s) h0 h1 (bit_le _)).finite rfl
      exact ⟨(leg_finite P h0 h1).2, ⟨fin.hi, fin.lo⟩, finish_goal (fun n => by
        rw [acos_cr_eq hu hs, b1, b0]; rfl) (Math64.acos_near_mono u _) hp fun w => rfl⟩
  · have b1 := one_true (above_field hu h1)
    exact ⟨fun h => (limit_some fun n => by rw [acos_cr_eq hu hs, b1, h]; rfl).symm,
      fun h => (limit_some fun n => by rw [acos_cr_eq hu hs, b1, h]; rfl).symm⟩

theorem acospi_goal {s : Bool} (hs : BitVec.slt x 0#64 = s) (hp : Ends (as_if_acospi_cr · x)) :
    if* BitVec.ult (x >>> 52 &&& 0x7ff#64) 1023#64 then
      if* BitVec.ult (x >>> 55 &&& 255#64) 121#64 then
        0x3fe0000000000000#64 = limit (as_if_acospi_cr · x) else
      Places.FiniteDD (atanQuotient (asif_m64_atan_leg u) ⟨u, 0#64⟩) ∧
        (Float64.finite (asif_m64_atan_half_turns
          (asif_m64_atan_core (asif_m64_atan_leg u) ⟨u, 0#64⟩ (bit s))).hi ∧
          Float64.finite (asif_m64_atan_half_turns
          (asif_m64_atan_core (asif_m64_atan_leg u) ⟨u, 0#64⟩ (bit s))).lo) ∧
        if* (acospiGuess u (bit s)).sure == 0#32 then
          (Ends fun n => asif_m64_acospi_near n u (bit s) (acospiGuess u (bit s)).c) ∧
            (limit fun n => asif_m64_acospi_near n u (bit s) (acospiGuess u (bit s)).c) =
              limit (as_if_acospi_cr · x) else
        (acospiGuess u (bit s)).c = limit (as_if_acospi_cr · x)
    else if* u == 0x3ff0000000000000#64 then
      cond (s) 0x3ff0000000000000#64 0#64 = limit (as_if_acospi_cr · x)
    else ddiv (dsub x x) (dsub x x) = limit (as_if_acospi_cr · x) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h1 : u.toNat < 0x3ff0000000000000 := (below_field hu _).mp h1
    have b1 := one_false h1
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have b0 : BitVec.ult u 0x3c80000000000000#64 = true := ult_true.mpr ((below_3c8 hu).mp h0)
      exact (limit_some fun n => by rw [acospi_cr_eq hu hs, b1, b0]; rfl).symm
    · have h0 := Nat.not_lt.mp (mt (below_3c8 hu).mpr (Bool.eq_false_iff.mp h0))
      have b0 : BitVec.ult u 0x3c80000000000000#64 = false := ult_false.mpr h0
      have fin := Places.atan_half_turns (P.acos u (bit s) h0 h1 (bit_le _))
      exact ⟨(leg_finite P h0 h1).2, ⟨fin.hi, fin.lo⟩, finish_goal (fun n => by
        rw [acospi_cr_eq hu hs, b1, b0]; rfl) (Math64.acospi_near_mono u _) hp fun w => rfl⟩
  · have b1 := one_true (above_field hu h1)
    exact ⟨fun h => (limit_some fun n => by rw [acospi_cr_eq hu hs, b1, h]; rfl).symm,
      fun h => (limit_some fun n => by rw [acospi_cr_eq hu hs, b1, h]; rfl).symm⟩

end

end AsIf.Machine.Math64.Atan

namespace AsIf.Machine.Math64

open Atan

theorem asin_mono (x : W64) : Mono (as_if_asin_cr · x) := by
  simp only [asin_cr_eq rfl]
  exact .cond (.cond (.some _) (.some _)) (.cond (.some _) (finish_mono (asin_near_mono _)))
theorem asinpi_mono (x : W64) : Mono (as_if_asinpi_cr · x) := by
  simp only [asinpi_cr_eq rfl]
  exact .cond (.cond (.some _) (.some _)) (.cond (.some _) (finish_mono (asinpi_near_mono _)))
theorem acos_mono (x : W64) : Mono (as_if_acos_cr · x) := by
  simp only [acos_cr_eq rfl rfl]
  exact .cond (.cond (.some _) (.some _)) (.cond (.some _) (finish_mono (acos_near_mono _ _)))
theorem acospi_mono (x : W64) : Mono (as_if_acospi_cr · x) := by
  simp only [acospi_cr_eq rfl rfl]
  exact .cond (.cond (.some _) (.some _)) (.cond (.some _) (finish_mono (acospi_near_mono _ _)))

end AsIf.Machine.Math64
