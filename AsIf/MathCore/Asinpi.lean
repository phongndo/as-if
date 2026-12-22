import AsIf.MathCore.Acospi

/-!
The branches of `as_if_asinpif_cr`, and its value on one input in a form that the kernel evaluates.
Below `2^-25` the function is the tiny branch of `atanpif`.
-/

namespace AsIf.Asinpi
open Arc hiding low
open Alg Grid EFT EFT.Lane MathCore Acospi

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_ASINPI.map fun l => at1 l 0#32

/-- The pair before the last rounding, for a magnitude from `2^-25` on. -/
def core (a : W) : DF :=
  cond (BitVec.ule a 0x3f000000#32) (low a) (asif_df_add_f (opp (high a)) 0x3f000000#32)

/-- The result for a magnitude. -/
def next (a : W) : W :=
  cond (BitVec.ult a 0x33000000#32) (Atanpi.tinyOf a) (fadd (core a).hi (core a).lo)

variable {x : W}

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (sign ax : W) : W :=
  let inv_pi : DF := (DF.mk 0x3ea2f983#32 0x325c9c88#32)
  cond (BitVec.ult ax 0x33000000#32)
      (let k_shift : W := default
      let sx : W := default
      let (sx, k_shift) :=
        cond (BitVec.ult ax 0x800000#32)
          (let lz : W := ((clz ax) - 8#32)
          let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
          let k_shift := ((-126#32) - lz)
          (sx, k_shift))
          (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
          let k_shift := ((ax >>> 23) - 127#32)
          (sx, k_shift))
      let p : DF := (asif_df_mul_f inv_pi sx)
      (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
    <|
  let a : W := ax
  let res : DF := default
  let res :=
    cond (BitVec.ule ax 0x3f000000#32)
      (let a2 : DF := (asif_df_2prod a a)
      let a3 : DF := (asif_df_mul_f a2 a)
      let p : DF := (asif_asin_poly_df a2)
      let as : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
      let res := (asif_df_mul as inv_pi)
      res)
      (let z : W := (fmul (fsub 0x3f800000#32 a) 0x3f000000#32)
      let s : DF := (asif_sqrt_df z)
      let p : DF := (asif_asin_poly_df (DF.mk z 0x00000000#32))
      let s3 : DF := (asif_df_mul_f s z)
      let q : DF := (asif_df_add s (asif_df_mul s3 p))
      let twoq_pi : DF := (asif_df_mul (DF.mk (fmul 0x40000000#32 q.hi) (fmul 0x40000000#32 q.lo)) inv_pi)
      let res := (asif_df_add_f (DF.mk (fneg twoq_pi.hi) (fneg twoq_pi.lo)) 0x3f000000#32)
      res)
  (sign ||| (fadd res.hi res.lo))

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg asif_df_add asif_df_add_f asif_asin_poly_df
  asif_sqrt_df asif_df_mul asif_df_mul_f asif_df_2prod asif_mc_scale_df_pow2 in
theorem raw_eq (s a : W) : raw s a = s ||| next a := by
  unfold raw next
  cases h : BitVec.ult a 0x33000000#32 with
  | true =>
    unfold Atanpi.tinyOf Sincos.splitOf Atanpi.invPair
    cases BitVec.ult a 0x800000#32 <;> dsimp only [Bool.cond_true, Bool.cond_false]
  | false =>
    unfold core low high small twice Arc.root rest opp Atanpi.invPair
    dsimp only [Bool.cond_true, Bool.cond_false]

theorem ordinary (lo : 0 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (soft : x &&& 0x7fffffff#32 ∉ hardWords) :
    as_if_asinpif_cr x = (x &&& 0x80000000#32) ||| next (x &&& 0x7fffffff#32) := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0#32) = false := mag_beq_f (by simp; omega)
  have c4 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have none := table_miss (t := ASIF_HARD_ASINPI) (v := fun k => (x &&& 0x80000000#32) |||
    at1 (at2 ASIF_HARD_ASINPI (BitVec.ofNat 32 k)) 1#32) 8 soft (by decide +kernel)
  unfold as_if_asinpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact (Bool.cond_self _ (raw (x &&& 0x80000000#32) (x &&& 0x7fffffff#32))).trans (raw_eq _ _)

/-- The table has the same entries for both signs. -/
theorem signs : hardWords.all (fun a => as_if_asinpif_cr (0x80000000#32 ||| a) ==
    0x80000000#32 ||| as_if_asinpif_cr a) = true := by decide +kernel

theorem magnitude (lo : 0 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    as_if_asinpif_cr x = (x &&& 0x80000000#32) ||| as_if_asinpif_cr (x &&& 0x7fffffff#32) := by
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
  cond (hardWords.contains a) (as_if_asinpif_cr a) (cond (BitVec.ule a 0x3f000000#32)
    (smallF a fun s => dfMulF s Atanpi.invPair fun p => addF p.hi p.lo fun w => w)
    (twiceF a fun q => dfMulF q Atanpi.invPair fun p => dfNegF p fun p =>
      dfAddWordF p 0x3f000000#32 fun r => addF r.hi r.lo fun w => w))

theorem mag_id {a : W} (h : a.toNat < 2^31) : a &&& 0x7fffffff#32 = a ∧ a &&& 0x80000000#32 = 0#32 := by
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [mag_eq]; omega
  · rw [sign_eq]; simp; omega

theorem fast_eq {a : W} (lo : 0x33000000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) :
    fast a = as_if_asinpif_cr a := by
  obtain ⟨m', s'⟩ := mag_id (a := a) (by omega)
  simp only [fast, smallF_eq, addF_eq, twiceF_eq, dfNegF_eq, dfAddWordF_eq, dfMulF_eq]
  cases c : hardWords.contains a with
  | true => rfl
  | false =>
    have t : BitVec.ult a 0x33000000#32 = false := by
      rw [BitVec.ult]; exact decide_eq_false (by simp; omega)
    rw [cond_f, ordinary (by omega) (by omega) (by
      rw [m']; intro mem; rw [List.contains_iff_mem.mpr mem] at c; cases c), m', s', BitVec.zero_or]
    unfold next core
    rw [t, cond_f]
    cases BitVec.ule a 0x3f000000#32 <;> rfl

/-- The result lies between the right midpoints. -/
noncomputable def good (a : W) : Bool := forceWord (fast a) fun y => between taylorPi false 77 0x3effffff a y

theorem entries_ok : hardWords.all good = true := by decide +kernel
theorem entries_main : hardWords.all (fun a => decide (0x33000000 ≤ a.toNat)) = true := by decide +kernel

/-! The other branches. -/

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_asinpif_cr x = fadd x x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_asinpif_cr
  dsimp only
  rw [c1, cond_t]

theorem of_outside (h : 0x3f800000 < x.toNat % 2^31) (f : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_asinpif_cr x = 0x7fc00000#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simpa using f)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_asinpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_zero (h : x.toNat % 2^31 = 0) : as_if_asinpif_cr x = x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0#32) = true := mag_beq_t (by simpa using h)
  unfold as_if_asinpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

theorem of_one : as_if_asinpif_cr 0x3f800000#32 = 0x3f000000#32 ∧
    as_if_asinpif_cr 0xbf800000#32 = 0xbf000000#32 := by decide +kernel

end AsIf.Asinpi
