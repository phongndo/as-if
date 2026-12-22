import AsIf.MathCore.AsinCore

/-!
The branches of `as_if_acosf_cr`, and its value on one input in a form that the kernel evaluates.
-/

namespace AsIf.Acos
open Arc Alg Grid EFT EFT.Lane MathCore

/-- The inputs of the table. They have signs. -/
def hardWords : List W := ASIF_HARD_ACOS.map fun l => at1 l 0#32

def fullPi : DF := ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩

/-- The pair before the last rounding, for a sign and a magnitude. -/
def core (neg : Bool) (a : W) : DF :=
  cond (BitVec.ule a 0x3f000000#32)
    (cond neg (asif_df_add halfPi (small a)) (asif_df_add halfPi (opp (small a))))
    (cond neg (asif_df_add fullPi (opp (twice a))) (twice a))

variable {x : W}

theorem ordinary (lo : 0x32000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (soft : x ∉ hardWords) : as_if_acosf_cr x =
      fadd (core (x &&& 0x80000000#32 != 0) (x &&& 0x7fffffff#32)).hi
        (core (x &&& 0x80000000#32 != 0) (x &&& 0x7fffffff#32)).lo := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x32000000#32 = false := mag_ult_f (by simp; omega)
  have none := table_miss (t := ASIF_HARD_ACOS) (v := fun k =>
    at1 (at2 ASIF_HARD_ACOS (BitVec.ofNat 32 k)) 1#32) 10 soft (by decide +kernel)
  unfold as_if_acosf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  refine (Bool.cond_self _ _).trans ?_
  change (cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3f000000#32)
    (let r := cond (x &&& 0x80000000#32 != 0) (asif_df_add halfPi (small (x &&& 0x7fffffff#32)))
      (asif_df_add halfPi (opp (small (x &&& 0x7fffffff#32))))
    fadd r.hi r.lo)
    (cond (!(x &&& 0x80000000#32 != 0)) (fadd (twice (x &&& 0x7fffffff#32)).hi
        (twice (x &&& 0x7fffffff#32)).lo)
      (let r := asif_df_add fullPi (opp (twice (x &&& 0x7fffffff#32)))
      fadd r.hi r.lo))) = _
  unfold core
  generalize (x &&& 0x80000000#32 != 0) = b
  generalize BitVec.ule (x &&& 0x7fffffff#32) 0x3f000000#32 = c
  cases c <;> cases b <;> simp only [Bool.not_true, Bool.not_false, cond_t, cond_f]

/-- The function, for the kernel. -/
noncomputable def fast (x : W) : W :=
  cond (hardWords.contains x) (as_if_acosf_cr x) (
    forceWord (x &&& 0x7fffffff#32) fun a =>
    cond (BitVec.ule a 0x3f000000#32)
      (smallF a fun s => cond (x &&& 0x80000000#32 != 0)
        (dfAddF halfPi s fun r => addF r.hi r.lo fun w => w)
        (dfNegF s fun s => dfAddF halfPi s fun r => addF r.hi r.lo fun w => w))
      (twiceF a fun q => cond (x &&& 0x80000000#32 != 0)
        (dfNegF q fun q => dfAddF fullPi q fun r => addF r.hi r.lo fun w => w)
        (addF q.hi q.lo fun w => w)))

theorem fast_eq (lo : 0x32000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    fast x = as_if_acosf_cr x := by
  simp only [fast, forceWord_eq, smallF_eq, addF_eq, twiceF_eq, dfNegF_eq, dfAddF_eq]
  cases c : hardWords.contains x with
  | true => rfl
  | false =>
    rw [cond_f, ordinary lo hi (by
      intro mem; rw [List.contains_iff_mem.mpr mem] at c; cases c)]
    unfold core opp
    generalize (x &&& 0x80000000#32 != 0) = b
    generalize BitVec.ule (x &&& 0x7fffffff#32) 0x3f000000#32 = c
    cases c <;> cases b <;> simp only [cond_t, cond_f]

/-- The result lies between the right midpoints. -/
noncomputable def good (x : W) : Bool :=
  forceWord (fast x) fun y => between taylor true 77 0x40490fdb x y

theorem entries_ok : hardWords.all good = true := by decide +kernel

/-! The other branches. -/

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_acosf_cr x = fadd x x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_acosf_cr
  dsimp only
  rw [c1, cond_t]

theorem of_outside (h : 0x3f800000 < x.toNat % 2^31) (f : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_acosf_cr x = 0x7fc00000#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simpa using f)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_acosf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_tiny (h : x.toNat % 2^31 < 0x32000000) : as_if_acosf_cr x = 0x3fc90fdb#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x32000000#32 = true := mag_ult_t (by simpa using h)
  unfold as_if_acosf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

theorem of_one : as_if_acosf_cr 0x3f800000#32 = 0#32 ∧
    as_if_acosf_cr 0xbf800000#32 = 0x40490fdb#32 := by decide +kernel

end AsIf.Acos
