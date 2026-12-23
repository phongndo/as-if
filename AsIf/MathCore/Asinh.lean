import AsIf.MathCore.AsinhCell

/-!
The branches of `as_if_asinhf_cr`, and its value on one input in a form that the kernel evaluates.
-/

namespace AsIf.Asinh
open Arc Alg Grid EFT EFT.Lane MathCore

/-- The inputs of the table, all positive. -/
def hardWords : List W := ASIF_HARD_ASINH.map fun l => at1 l 0#32

/-- The low coefficients of the series, in plain arithmetic. -/
def lowPoly (t : W) : W :=
  fmaf t (fmaf t (fmaf t (fmaf t (fmaf t 0x3af71fec#32 0xbba399f3#32) 0x3bf9c491#32) 0xbc1d2577#32)
    0x3c3cd86e#32) 0xbc64c1dc#32

/-- `(asinh a - a)/a^3` for the square `t` of `a`. -/
def poly (t : DF) : DF :=
  let p := asif_df_add_f ⟨0x3c8e2704#32, 0xb050c924#32⟩ (fmul t.hi (lowPoly t.hi))
  let p := asif_df_add ⟨0xbcb745cd#32, 0xb034638f#32⟩ (asif_df_mul p t)
  let p := asif_df_add ⟨0x3cf8e38e#32, 0x2f6fb809#32⟩ (asif_df_mul p t)
  let p := asif_df_add ⟨0xbd36db6e#32, 0x3092a4ca#32⟩ (asif_df_mul p t)
  let p := asif_df_add ⟨0x3d99999a#32, 0xb14ccd0a#32⟩ (asif_df_mul p t)
  asif_df_add ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ (asif_df_mul p t)

/-- Up to 1/2. -/
def low (a : W) : DF :=
  asif_df_add ⟨a, 0x00000000#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a) (poly (asif_df_2prod a a)))

/-- `a + sqrt (a^2 + 1)`. -/
def sum (a : W) : DF := asif_df_add_f (asif_sqrt_df2 (asif_df_add_f (asif_df_2prod a a) 0x3f800000#32)) a

/-- `log (2*a) + 1/(4*a^2)`. -/
def large (a : W) : DF :=
  cond (BitVec.ult a 0x4c800000#32)
    (asif_df_add_f (asif_log_df ⟨a, 0x00000000#32⟩ 1#32)
      (fmul (fmul 0x3e800000#32 (fdiv 0x3f800000#32 a)) (fdiv 0x3f800000#32 a)))
    (asif_log_df ⟨a, 0x00000000#32⟩ 1#32)

/-- The pair before the last rounding, for a magnitude. -/
def core (a : W) : DF :=
  cond (BitVec.ule a 0x3f000000#32) (low a) (cond (BitVec.ult a 0x47800000#32) (asif_log_df (sum a) 0#32) (large a))

variable {x : W}

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (sign ax : W) : W :=
    let a : W := ax
    cond (BitVec.ule ax 0x3f000000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let t : W := a2.hi
        let pt : W := (fmaf t 0x3af71fec#32 0xbba399f3#32)
        let pt := (fmaf t pt 0x3bf9c491#32)
        let pt := (fmaf t pt 0xbc1d2577#32)
        let pt := (fmaf t pt 0x3c3cd86e#32)
        let pt := (fmaf t pt 0xbc64c1dc#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3c8e2704#32 0xb050c924#32) (fmul t pt))
        let p := (asif_df_add (DF.mk 0xbcb745cd#32 0xb034638f#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3cf8e38e#32 0x2f6fb809#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0xbd36db6e#32 0x3092a4ca#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3d99999a#32 0xb14ccd0a#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul p a2))
        let res : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        (sign ||| (fadd res.hi res.lo)))
      <|
    cond (BitVec.ult ax 0x47800000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let rad : DF := (asif_df_add_f a2 0x3f800000#32)
        let rt : DF := (asif_sqrt_df2 rad)
        let y : DF := (asif_df_add_f rt a)
        let res : DF := (asif_log_df y 0#32)
        (sign ||| (fadd res.hi res.lo)))
      <|
    let res : DF := (asif_log_df (DF.mk a 0x00000000#32) 1#32)
    let res :=
      cond (BitVec.ult ax 0x4c800000#32)
        (let inv_a : W := (fdiv 0x3f800000#32 a)
        let res := (asif_df_add_f res (fmul (fmul 0x3e800000#32 inv_a) inv_a))
        res)
        (res)
    (sign ||| (fadd res.hi res.lo))

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg asif_df_add asif_df_add_f asif_sqrt_df2
  asif_df_mul asif_df_mul_f asif_df_2prod asif_log_df in
theorem raw_eq (s a : W) : raw s a = s ||| fadd (core a).hi (core a).lo := by
  unfold raw core
  cases BitVec.ule a 0x3f000000#32 with
  | true => rfl
  | false =>
    cases BitVec.ult a 0x47800000#32 with
    | true => rfl
    | false =>
      unfold large
      cases BitVec.ult a 0x4c800000#32 <;> rfl

theorem ordinary (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (soft : x &&& 0x7fffffff#32 ∉ hardWords) : as_if_asinhf_cr x = (x &&& 0x80000000#32) |||
      fadd (core (x &&& 0x7fffffff#32)).hi (core (x &&& 0x7fffffff#32)).lo := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := mag_beq_f (by simp; omega)
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = false := mag_ult_f (by simp; omega)
  have none := table_miss (t := ASIF_HARD_ASINH) (v := fun k => (x &&& 0x80000000#32) |||
    at1 (at2 ASIF_HARD_ASINH (BitVec.ofNat 32 k)) 1#32) 31 soft (by decide +kernel)
  unfold as_if_asinhf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, none]
  exact (Bool.cond_self _ (raw (x &&& 0x80000000#32) (x &&& 0x7fffffff#32))).trans (raw_eq _ _)

/-- The table has the same entries for both signs. -/
theorem signs : hardWords.all (fun a => as_if_asinhf_cr (0x80000000#32 ||| a) ==
    0x80000000#32 ||| as_if_asinhf_cr a) = true := by decide +kernel

theorem magnitude (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_asinhf_cr x = (x &&& 0x80000000#32) ||| as_if_asinhf_cr (x &&& 0x7fffffff#32) := by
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

/-! The fast form. -/

variable {α : Type}

noncomputable def polyF (t : DF) (k : DF → α) : α :=
  fmaF t.hi 0x3af71fec#32 0xbba399f3#32 fun p => fmaF t.hi p 0x3bf9c491#32 fun p =>
  fmaF t.hi p 0xbc1d2577#32 fun p => fmaF t.hi p 0x3c3cd86e#32 fun p =>
  fmaF t.hi p 0xbc64c1dc#32 fun p => mulF t.hi p fun p =>
  dfAddWordF ⟨0x3c8e2704#32, 0xb050c924#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0xbcb745cd#32, 0xb034638f#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3cf8e38e#32, 0x2f6fb809#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0xbd36db6e#32, 0x3092a4ca#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3d99999a#32, 0xb14ccd0a#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ p k

theorem polyF_eq (t : DF) (k : DF → α) : polyF t k = k (poly t) := by
  simp only [polyF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def lowF (a : W) (k : DF → α) : α :=
  twoProdF a a fun t => dfMulWordF t a fun c => polyF t fun p => dfMulF c p fun p =>
  dfAddF ⟨a, 0x00000000#32⟩ p k

theorem lowF_eq (a : W) (k : DF → α) : lowF a k = k (low a) := by
  simp only [lowF, twoProdF_eq, dfMulWordF_eq, polyF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def largeF (a : W) (k : DF → α) : α :=
  logF ⟨a, 0x00000000#32⟩ 1#32 fun r => cond (BitVec.ult a 0x4c800000#32)
    (divF 0x3f800000#32 a fun i => mulF 0x3e800000#32 i fun q => mulF q i fun q => dfAddWordF r q k) (k r)

theorem largeF_eq (a : W) (k : DF → α) : largeF a k = k (large a) := by
  simp only [largeF, logF_eq, divF_eq, mulF_eq, dfAddWordF_eq, large]
  cases BitVec.ult a 0x4c800000#32 <;> rfl

noncomputable def coreF (a : W) (k : DF → α) : α :=
  cond (BitVec.ule a 0x3f000000#32) (lowF a k) (cond (BitVec.ult a 0x47800000#32)
    (twoProdF a a fun t => dfAddWordF t 0x3f800000#32 fun t => rootF t fun r => dfAddWordF r a fun y =>
      logF y 0#32 k) (largeF a k))

theorem coreF_eq (a : W) (k : DF → α) : coreF a k = k (core a) := by
  simp only [coreF, lowF_eq, twoProdF_eq, dfAddWordF_eq, rootF_eq, logF_eq, largeF_eq]
  unfold core
  cases BitVec.ule a 0x3f000000#32 <;> cases BitVec.ult a 0x47800000#32 <;> rfl

/-- The function for a magnitude, for the kernel. -/
noncomputable def fast (a : W) : W :=
  cond (hardWords.contains a) (as_if_asinhf_cr a) (coreF a fun r => addF r.hi r.lo fun w => w)

theorem mag_id {a : W} (h : a.toNat < 2^31) : a &&& 0x7fffffff#32 = a ∧ a &&& 0x80000000#32 = 0#32 := by
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [mag_eq]; omega
  · rw [sign_eq]; simp; omega

theorem ordinary' {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) (soft : a ∉ hardWords) :
    as_if_asinhf_cr a = fadd (core a).hi (core a).lo := by
  obtain ⟨m, s⟩ := mag_id (a := a) (by omega)
  rw [ordinary (by omega) (by omega) (by rwa [m]), m, s, BitVec.zero_or]

theorem fast_eq {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) : fast a = as_if_asinhf_cr a := by
  unfold fast
  rw [coreF_eq, addF_eq]
  cases c : hardWords.contains a with
  | true => rfl
  | false =>
    rw [cond_f, ordinary' lo hi (by intro mem; rw [List.contains_iff_mem.mpr mem] at c; cases c)]

/-- The result lies between the right midpoints. -/
noncomputable def good (a : W) : Bool := forceWord (fast a) fun y => between (-1) a y

theorem entries_ok : hardWords.all good = true := by decide +kernel
theorem entries_main : hardWords.all (fun a => decide (0x39800000 ≤ a.toNat) && decide (a.toNat < 0x7f800000)) =
    true := by decide +kernel

/-! The other branches. -/

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_asinhf_cr x = fadd x x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_asinhf_cr
  dsimp only
  rw [c1, cond_t]

theorem of_inf (h : x.toNat % 2^31 = 0x7f800000) : as_if_asinhf_cr x = x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = true := mag_beq_t (by simpa using h)
  unfold as_if_asinhf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_tiny (h : x.toNat % 2^31 < 0x39800000) : as_if_asinhf_cr x = x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := mag_beq_f (by simp; omega)
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = true := mag_ult_t (by simpa using h)
  unfold as_if_asinhf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

end AsIf.Asinh
