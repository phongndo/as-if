import AsIf.Machine.Math64.Arc
import AsIf.Machine.Math64.TrigFloat

/-!
The ways through `as_if_acosh_cr`, `as_if_asinh_cr` and `as_if_atanh_cr`, in the terms of the
machine code.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range PowerRound

namespace ArcWays

/-! ### Tests on the exponent field -/

theorem ult_shift (x : W64) (s k : Nat) (h : k * 2^s < 2^64) :
    BitVec.ult (x >>> s) (BitVec.ofNat 64 k) = BitVec.ult x (BitVec.ofNat 64 (k * 2^s)) := by
  have p : 0 < 2^s := Nat.pow_pos (by decide)
  have : k < 2^64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right k p) h
  rw [ult_toNat, ult_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]
  exact decide_eq_decide.mpr (Nat.div_lt_iff_lt_mul p)

/-- The same for the field without the sign. `m` is the mask as the code has it. -/
theorem ult_field (x : W64) (s k : Nat) (h : k * 2^s < 2^64) {m : W64}
    (hm : 0x7fffffffffffffff#64 >>> s = m) : BitVec.ult (x >>> s &&& m) (BitVec.ofNat 64 k) =
      BitVec.ult (x &&& 0x7fffffffffffffff#64) (BitVec.ofNat 64 (k * 2^s)) := by
  subst hm
  rw [← BitVec.ushiftRight_and_distrib]
  exact ult_shift _ s k h

section
variable (x : W64)

theorem field_7ff : BitVec.ult (x >>> 52 &&& 0x7ff#64) 0x7ff#64 =
    !BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) := by
  rw [BitVec.ule_eq_not_ult, Bool.not_not]
  exact ult_field x 52 0x7ff (by decide) (by decide)

theorem field_3ff : BitVec.ult (x >>> 52 &&& 0x7ff#64) 1023#64 =
    !BitVec.ule 0x3ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) := by
  rw [BitVec.ule_eq_not_ult, Bool.not_not]
  exact ult_field x 52 1023 (by decide) (by decide)

theorem field_3e5 : BitVec.ult (x >>> 52 &&& 0x7ff#64) 997#64 =
    BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3e50000000000000#64 :=
  ult_field x 52 997 (by decide) (by decide)

theorem field_427 : BitVec.ult (x >>> 52 &&& 0x7ff#64) 0x427#64 =
    BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x4270000000000000#64 :=
  ult_field x 52 0x427 (by decide) (by decide)

theorem field_3fd : BitVec.ult (x >>> 52 &&& 0x7ff#64) 1021#64 =
    BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3fd0000000000000#64 :=
  ult_field x 52 1021 (by decide) (by decide)

theorem field_3fe : BitVec.ult (x >>> 53 &&& 1023#64) 511#64 =
    BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3fe0000000000000#64 :=
  ult_field x 53 511 (by decide) (by decide)

theorem field_3e4 : BitVec.ult (x >>> 54 &&& 511#64) 249#64 =
    BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3e40000000000000#64 :=
  ult_field x 54 249 (by decide) (by decide)

theorem top_427 : BitVec.ult (x >>> 52) 0x427#64 = BitVec.ult x 0x4270000000000000#64 :=
  ult_shift _ 52 0x427 (by decide)

theorem top_3ff2 : BitVec.ult (x >>> 49) 0x1ff9#64 = BitVec.ult x 0x3ff2000000000000#64 :=
  ult_shift _ 49 0x1ff9 (by decide)

end

theorem lo_accuracy (p : Bool) : lo (cond p 64#64 70#64) = cond p 64#32 70#32 := by
  cases p <;> decide

/-! ### `ln_twice` -/

/-- `ln_twice` with the last difference in the order of both machines. The two are equal because the
low part is a sum with a constant and so is not `-0`. -/
theorem ln_twice_form (u : W64) :
    let y := asif_m64_ln (asif_m64_normalize u)
    let s := dadd y.hi 0x3fe62e42fefa3800#64
    let v := dsub s y.hi
    let t := dadd (dadd y.lo 0x3d2ef35793c76730#64)
      (dadd (dsub 0x3fe62e42fefa3800#64 v) (dsub y.hi (dsub s v)))
    asif_m64_ln_twice u = ⟨dadd s t, dadd t (dsub s (dadd s t))⟩ := by
  intro y s v t
  have t0 : t ≠ Trig.minus0 := by
    rw [show t = _ from dadd_comm ..]
    exact Trig.dadd_ne _ (Trig.dadd_ne _ (by decide))
  have e : dadd (dadd (dsub y.hi (dsub s v)) (dsub 0x3fe62e42fefa3800#64 v))
      (dadd y.lo 0x3d2ef35793c76730#64) = t := by
    rw [dadd_comm, dadd_comm (dsub y.hi _)]
  have g (r : W64) (h : dadd (dadd (dsub y.hi (dsub s v)) (dsub 0x3fe62e42fefa3800#64 v))
      (dadd y.lo 0x3d2ef35793c76730#64) = r) :
      asif_m64_ln_twice u = ⟨dadd s r, dsub r (dsub (dadd s r) s)⟩ := by
    subst h
    rfl
  rw [← Trig.flip_sub t0]
  exact g t e

/-- What `normalize` and `ln` ask for. -/
theorem positive_normal {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000) :
    (0 < u.toNat ∧ u.toNat < 9223372036854775808) ∧
    4503599627370496 ≤ (asif_m64_normalize u).m.toNat ∧
      (asif_m64_normalize u).m.toNat < 9007199254740992 :=
  ⟨⟨h0, by omega⟩, (Defined.normalize_of_positive h0 h).2⟩

theorem ln_twice_finite {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000) :
    Places.FiniteDD (asif_m64_ln_twice u) :=
  have n := (positive_normal h0 h).2
  Places.ln_twice n.1 n.2

/-! ### The end of the three functions -/

/-- The conditions of `dd_near`. -/
theorem near_pre {p : Sdd} (h : Places.FiniteDD p) (t : Bool) :
    Float64.finite p.hi ∧ Float64.finite p.lo ∧ 0 < (cond t 64#32 70#32).toNat ∧
      (cond t 64#32 70#32).toNat < 128 :=
  ⟨h.hi, h.lo, by cases t <;> decide, by cases t <;> decide⟩

/-- What `machine_goal` leaves after the call of `dd_near` with the result `r`. `F` and `G` put the
sign in, in the order of the code. -/
theorem arc_end {f : Nat → Option W64} {r : Sguess} {i : W} {u : W64} {F G H : W64 → W64}
    (way : ((r.sure != 0#32) = true → H r.c = limit f) ∧ ((r.sure != 0#32) = false → Ends f →
      Ends (fun n => asif_m64_arc_near n i u r.c) ∧
        H (limit fun n => asif_m64_arc_near n i u r.c) = limit f))
    (h : Ends f) (hu : 0 < u.toNat ∧ u.toNat < 9223372036854775808)
    (hF : ∀ c, F c = H c) (hG : ∀ c, G c = H c) :
    if* r.sure == 0#32 then
      ((0 < u.toNat ∧ u.toNat < 9223372036854775808) ∧
        Ends fun n => asif_m64_arc_near n i u r.c) ∧
        F (limit fun n => asif_m64_arc_near n i u r.c) = limit f
    else G r.c = limit f := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain ⟨e, v⟩ := way.2 (by rw [bne, z]; rfl) h
    exact ⟨⟨hu, e⟩, (hF _).trans v⟩
  · exact (hG _).trans (way.1 (by rw [bne, z]; rfl))

/-- The same without a sign. With `id` for `F` the kernel opens `limit` before `id`. -/
theorem arc_end_plain {f : Nat → Option W64} {r : Sguess} {i : W} {u : W64}
    (way : ((r.sure != 0#32) = true → r.c = limit f) ∧ ((r.sure != 0#32) = false → Ends f →
      Ends (fun n => asif_m64_arc_near n i u r.c) ∧
        (limit fun n => asif_m64_arc_near n i u r.c) = limit f))
    (h : Ends f) (hu : 0 < u.toNat ∧ u.toNat < 9223372036854775808) :
    if* r.sure == 0#32 then
      ((0 < u.toNat ∧ u.toNat < 9223372036854775808) ∧
        Ends fun n => asif_m64_arc_near n i u r.c) ∧
        (limit fun n => asif_m64_arc_near n i u r.c) = limit f
    else r.c = limit f := by
  refine ⟨fun z => ?_, fun z => way.1 (by rw [bne, z]; rfl)⟩
  obtain ⟨e, v⟩ := way.2 (by rw [bne, z]; rfl) h
  exact ⟨⟨hu, e⟩, v⟩

theorem sign_part (x : W64) :
    x ^^^ (x &&& 0x7fffffffffffffff#64) = x &&& 0x8000000000000000#64 := by
  have key : ∀ i < 64, (0x7fffffffffffffff#64).getLsbD i = !(0x8000000000000000#64).getLsbD i := by
    decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_and, key i hi]
  cases x.getLsbD i <;> cases (0x8000000000000000#64).getLsbD i <;> rfl

/-! ### `as_if_asinh_cr` -/

def asinhR (u : W64) : Sguess := asif_m64_dd_near
  (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_asinh_core u) (asif_m64_ln_twice u))
  (cond (BitVec.ult u 0x3fe0000000000000#64) 64#32 70#32)

theorem some_eta (o : Option W64) (g : W64 → W64) :
    (match o with | none => none | some above => some (g above)) =
      o.bind fun above => some (g above) := by cases o <;> rfl

theorem asinh_eq (n : Nat) (x : W64) : as_if_asinh_cr n x =
    cond (BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64)) (some (dadd x x))
      (cond (BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3e50000000000000#64) (some x)
        (cond ((asinhR (x &&& 0x7fffffffffffffff#64)).sure != 0#32)
          (some (x &&& 0x8000000000000000#64 ||| (asinhR (x &&& 0x7fffffffffffffff#64)).c))
          ((asif_m64_arc_near n 2#32 (x &&& 0x7fffffffffffffff#64)
            (asinhR (x &&& 0x7fffffffffffffff#64)).c).bind fun c =>
              some (x &&& 0x8000000000000000#64 ||| c)))) := by
  unfold as_if_asinh_cr
  dsimp only
  rw [sign_part]
  refine congrArg (fun z => cond _ _ (cond _ _ (cond _ _ z))) ?_
  exact some_eta _ _

theorem below {u : W64} {a : Nat} (k : BitVec.ult u (BitVec.ofNat 64 a) = true) : u.toNat < a := by
  rw [ult_toNat, decide_eq_true_eq, BitVec.toNat_ofNat] at k
  exact Nat.lt_of_lt_of_le k (Nat.mod_le ..)

/-- The range of the argument after the first two tests. -/
theorem between {u : W64} {a b : Nat} (h : a < 2^64) (p : BitVec.ule (BitVec.ofNat 64 b) u = false)
    (q : BitVec.ult u (BitVec.ofNat 64 a) = false) : a ≤ u.toNat ∧ u.toNat < b := by
  rw [BitVec.ule_eq_not_ult, Bool.not_eq_false'] at p
  rw [ult_toNat, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at q
  exact ⟨Nat.le_of_not_lt q, below p⟩

/-! ### `as_if_atanh_cr` -/

def atanhR (u : W64) : Sguess := asif_m64_dd_near (asif_m64_atanh_core u)
  (cond (BitVec.ult u 0x3fd0000000000000#64) 64#32 70#32)

theorem atanh_eq (n : Nat) (x : W64) : as_if_atanh_cr n x =
    cond (BitVec.ule 0x3ff0000000000000#64 (x &&& 0x7fffffffffffffff#64))
      (some (cond (x &&& 0x7fffffffffffffff#64 == 0x3ff0000000000000#64)
        (x ^^^ 0x4000000000000000#64) 0x7ff8000000000000#64))
      (cond (BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3e40000000000000#64) (some x)
        (cond ((atanhR (x &&& 0x7fffffffffffffff#64)).sure != 0#32)
          (some (x &&& 0x8000000000000000#64 ||| (atanhR (x &&& 0x7fffffffffffffff#64)).c))
          ((asif_m64_arc_near n 4#32 (x &&& 0x7fffffffffffffff#64)
            (atanhR (x &&& 0x7fffffffffffffff#64)).c).bind fun c =>
              some (x &&& 0x8000000000000000#64 ||| c)))) := by
  unfold as_if_atanh_cr
  dsimp only
  rw [sign_part]
  refine congrArg (fun z => cond _ _ (cond _ _ (cond _ _ z))) ?_
  exact some_eta _ _

/-! ### `as_if_acosh_cr` -/

def acoshR (u : W64) : Sguess := asif_m64_dd_near
  (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_acosh_core u) (asif_m64_ln_twice u))
  (cond (BitVec.ult u 0x3ff2000000000000#64) 64#32 70#32)

abbrev acoshOut (x : W64) : Bool :=
  BitVec.ule 0x3fffffffffffffff#64 (x - 0x3ff0000000000001#64)

theorem acosh_eq (n : Nat) (x : W64) : as_if_acosh_cr n x =
    cond (acoshOut x) (some (asif_m64_acosh_special x)) (cond false (some 0#64)
      (cond ((acoshR x).sure != 0#32) (some (acoshR x).c)
        ((asif_m64_arc_near n 3#32 x (acoshR x).c).bind fun c => some c))) := by
  unfold as_if_acosh_cr
  dsimp only
  refine congrArg (fun z => cond _ _ (cond _ _ z)) ?_
  exact some_eta _ id

/-- The numbers above 1, from the two tests of the machines. -/
theorem acosh_test (x : W64) :
    (BitVec.ult (x - 0x3ff0000000000000#64) 0x4000000000000000#64 &&
      !x == 0x3ff0000000000000#64) = !acoshOut x ∧
    (acoshOut x = false → 0x3ff0000000000000 < x.toNat ∧ x.toNat < 0x7ff0000000000000) := by
  have l := x.isLt
  have e : (x == 0x3ff0000000000000#64) = decide (x.toNat = 0x3ff0000000000000) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  have o : acoshOut x = !decide (0x3ff0000000000000 < x.toNat ∧ x.toNat < 0x7ff0000000000000) := by
    rw [acoshOut, BitVec.ule_eq_not_ult, ult_toNat, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    exact congrArg _ (decide_eq_decide.mpr (by omega))
  constructor
  · rw [e, o, Bool.not_not, ult_toNat, BitVec.toNat_sub, ← decide_not, Bool.eq_iff_iff,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  · intro h
    rw [o, Bool.not_eq_false', decide_eq_true_eq] at h
    exact h

/-- The same test in the other direction. -/
theorem acosh_test_out (x : W64) :
    (!BitVec.ult (x - 0x3ff0000000000000#64) 0x4000000000000000#64 ||
      x == 0x3ff0000000000000#64) = acoshOut x := by
  have := congrArg (!·) (acosh_test x).1
  simpa only [Bool.not_and, Bool.not_not] using this

end ArcWays

theorem asinh_mono (x : W64) : Mono (as_if_asinh_cr · x) :=
  (guess_ways (ArcWays.asinh_eq · x) (arc_near_mono ..)).1

theorem atanh_mono (x : W64) : Mono (as_if_atanh_cr · x) :=
  (guess_ways (ArcWays.atanh_eq · x) (arc_near_mono ..)).1

theorem acosh_mono (x : W64) : Mono (as_if_acosh_cr · x) :=
  (guess_ways (ArcWays.acosh_eq · x) (arc_near_mono ..)).1

end AsIf.Machine.Math64
