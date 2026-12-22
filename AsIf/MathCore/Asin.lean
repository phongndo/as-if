import AsIf.MathCore.AsinCore

/-!
The branches of `as_if_asinf_cr`, and its value on one input in a form that the kernel evaluates.
-/

namespace AsIf.Asin
open Arc Alg Grid EFT EFT.Lane MathCore

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_ASIN.map fun l => at1 l 0#32

/-- The pair before the last rounding, for a magnitude. -/
def core (a : W) : DF :=
  cond (BitVec.ule a 0x3f000000#32) (small a) (asif_df_add halfPi (opp (twice a)))

variable {x : W}

theorem ordinary (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (soft : x &&& 0x7fffffff#32 ∉ hardWords) : as_if_asinf_cr x = (x &&& 0x80000000#32) |||
      fadd (core (x &&& 0x7fffffff#32)).hi (core (x &&& 0x7fffffff#32)).lo := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = false := mag_ult_f (by simp; omega)
  have c4 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have none := table_miss (t := ASIF_HARD_ASIN) (v := fun k => (x &&& 0x80000000#32) |||
    at1 (at2 ASIF_HARD_ASIN (BitVec.ofNat 32 k)) 1#32) 5 soft (by decide +kernel)
  unfold as_if_asinf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact Bool.cond_self _ ((x &&& 0x80000000#32) |||
      fadd (core (x &&& 0x7fffffff#32)).hi (core (x &&& 0x7fffffff#32)).lo)

/-- The table has the same entries for both signs. -/
theorem signs : hardWords.all (fun a => as_if_asinf_cr (0x80000000#32 ||| a) ==
    0x80000000#32 ||| as_if_asinf_cr a) = true := by decide +kernel

theorem magnitude (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    as_if_asinf_cr x = (x &&& 0x80000000#32) ||| as_if_asinf_cr (x &&& 0x7fffffff#32) := by
  have m := mag_eq x
  have m' : (x &&& 0x7fffffff#32) &&& 0x7fffffff#32 = x &&& 0x7fffffff#32 := by
    rw [BitVec.and_assoc]; rfl
  have s' : (x &&& 0x7fffffff#32) &&& 0x80000000#32 = 0#32 := by
    rw [BitVec.and_assoc, show (0x7fffffff#32 : W) &&& 0x80000000#32 = 0#32 by decide, BitVec.and_zero]
  by_cases h : x &&& 0x7fffffff#32 ∈ hardWords
  · have split : x = (x &&& 0x80000000#32) ||| (x &&& 0x7fffffff#32) := by
      rw [← BitVec.and_or_distrib_left, show (0x80000000#32 : W) ||| 0x7fffffff#32 = BitVec.allOnes 32 by
        decide, BitVec.and_allOnes]
    by_cases g : 2^31 ≤ x.toNat
    · have e : x &&& 0x80000000#32 = 0x80000000#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [sign_eq]
        have := x.isLt
        simp; omega
      have := List.all_eq_true.mp signs _ h
      rw [beq_iff_eq] at this
      rw [e, ← this, ← e, ← split]
    · have e : x &&& 0x80000000#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [sign_eq]
        simp; omega
      rw [e, BitVec.zero_or]
      congr 1
      rw [e, BitVec.zero_or] at split
      exact split
  · rw [ordinary lo hi h, ordinary (x := x &&& 0x7fffffff#32) (by omega) (by omega) (by rwa [m']), m',
      s', BitVec.zero_or]

/-- The function for a magnitude, for the kernel. -/
noncomputable def fast (a : W) : W :=
  cond (hardWords.contains a) (as_if_asinf_cr a) (cond (BitVec.ule a 0x3f000000#32)
    (smallF a fun r => addF r.hi r.lo fun w => w)
    (twiceF a fun q => dfNegF q fun q => dfAddF halfPi q fun r => addF r.hi r.lo fun w => w))

theorem fast_eq {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) :
    fast a = as_if_asinf_cr a := by
  have m := mag_eq a
  have m' : a &&& 0x7fffffff#32 = a := BitVec.eq_of_toNat_eq (by omega)
  have s' : a &&& 0x80000000#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [sign_eq]
    simp; omega
  simp only [fast, smallF_eq, addF_eq, twiceF_eq, dfNegF_eq, dfAddF_eq]
  cases c : hardWords.contains a with
  | true => rfl
  | false =>
    rw [cond_f, ordinary (by omega) (by omega) (by
      rw [m']; intro mem; rw [List.contains_iff_mem.mpr mem] at c; cases c), m', s', BitVec.zero_or]
    unfold core opp
    cases BitVec.ule a 0x3f000000#32 <;> rfl

/-- The result lies between the right midpoints. -/
noncomputable def good (a : W) : Bool := forceWord (fast a) fun y => between taylor false 77 0x3fc90fdb a y

theorem entries_ok : hardWords.all good = true := by decide +kernel

/-! The other branches. -/

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_asinf_cr x = fadd x x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_asinf_cr
  dsimp only
  rw [c1, cond_t]

theorem of_outside (h : 0x3f800000 < x.toNat % 2^31) (f : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_asinf_cr x = 0x7fc00000#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simpa using f)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_asinf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_tiny (h : x.toNat % 2^31 < 0x39800000) : as_if_asinf_cr x = x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = true := mag_ult_t (by simpa using h)
  unfold as_if_asinf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

theorem of_one : as_if_asinf_cr 0x3f800000#32 = 0x3fc90fdb#32 ∧
    as_if_asinf_cr 0xbf800000#32 = 0xbfc90fdb#32 := by decide +kernel

end AsIf.Asin
