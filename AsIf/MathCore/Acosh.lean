import AsIf.MathCore.AsinhCell

/-!
The branches of `as_if_acoshf_cr`, and its value on one input in a form that the kernel evaluates. The logarithm
and the walk over the midpoints are those of `asinhf`.
-/

namespace AsIf.Acosh
open Arc Alg Grid EFT EFT.Lane MathCore
open Asinh (logF logF_eq rootF rootF_eq)

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_ACOSH.map fun l => at1 l 0#32

/-- The low coefficients of the series, in plain arithmetic. -/
def lowPoly (t : W) : W := fmaf t (fmaf t 0xbe000000#32 0x3e124925#32) 0xbe2aaaab#32

/-- `(log (1+u) - u)/u^2`. -/
def poly (t : DF) : DF :=
  let p := asif_df_add_f ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ (fmul t.hi (lowPoly t.hi))
  let p := asif_df_add ⟨0xbe800000#32, 0x00000000#32⟩ (asif_df_mul p t)
  let p := asif_df_add ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ (asif_df_mul p t)
  asif_df_add ⟨0xbf000000#32, 0x00000000#32⟩ (asif_df_mul p t)

/-- `x - 1 + sqrt (x^2 - 1)`, below 2. -/
def rest (x : W) : DF :=
  asif_df_add_f (asif_sqrt_df2 (asif_df_mul_f (asif_df_2sum x 0x3f800000#32) (fsub x 0x3f800000#32)))
    (fsub x 0x3f800000#32)

/-- `log (1+u)`. -/
def near (u : DF) : DF :=
  cond (flt u.hi 0x3d800000#32) (asif_df_add u (asif_df_mul (poly u) (asif_df_mul u u)))
    (asif_log_df (asif_df_add_f u 0x3f800000#32) 0#32)

/-- `x + sqrt (x^2 - 1)`. -/
def sum (x : W) : DF :=
  asif_df_add_f (asif_sqrt_df2 (asif_df_add_f (asif_df_2prod x x) (fneg 0x3f800000#32))) x

/-- `log (2*x) - 1/(4*x^2)`. -/
def large (x : W) : DF :=
  cond (BitVec.ult x 0x4c800000#32)
    (asif_df_add_f (asif_log_df ⟨x, 0x00000000#32⟩ 1#32)
      (fmul (fmul (fneg 0x3e800000#32) (fdiv 0x3f800000#32 x)) (fdiv 0x3f800000#32 x)))
    (asif_log_df ⟨x, 0x00000000#32⟩ 1#32)

/-- The pair before the last rounding. -/
def core (x : W) : DF :=
  cond (BitVec.ule 0x47800000#32 x) (large x)
    (cond (BitVec.ult x 0x40000000#32) (near (rest x)) (asif_log_df (sum x) 0#32))

variable {x : W}

/-- The text of the C function after its table. -/
def raw (ux x : W) : W :=
    cond (BitVec.ule 0x47800000#32 ux)
        (let res : DF := (asif_log_df (DF.mk x 0x00000000#32) 1#32)
        let res :=
          cond (BitVec.ult ux 0x4c800000#32)
            (let inv_x : W := (fdiv 0x3f800000#32 x)
            let res := (asif_df_add_f res (fmul (fmul (fneg 0x3e800000#32) inv_x) inv_x))
            res)
            (res)
        (fadd res.hi res.lo))
      <|
    cond (BitVec.ult ux 0x40000000#32)
        (let t : W := (fsub x 0x3f800000#32)
        let xp1 : DF := (asif_df_2sum x 0x3f800000#32)
        let d2 : DF := (asif_df_mul_f xp1 t)
        let s : DF := (asif_sqrt_df2 d2)
        let u : DF := (asif_df_add_f s t)
        cond (flt u.hi 0x3d800000#32)
            (let uh : W := u.hi
            let pt : W := (fmaf uh 0xbe000000#32 0x3e124925#32)
            let pt := (fmaf uh pt 0xbe2aaaab#32)
            let p : DF := (asif_df_add_f (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (fmul uh pt))
            let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul p u))
            let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p u))
            let p := (asif_df_add (DF.mk 0xbf000000#32 0x00000000#32) (asif_df_mul p u))
            let res : DF := (asif_df_add u (asif_df_mul p (asif_df_mul u u)))
            (fadd res.hi res.lo))
          <|
        let y : DF := (asif_df_add_f u 0x3f800000#32)
        let res : DF := (asif_log_df y 0#32)
        (fadd res.hi res.lo))
      <|
    let x2 : DF := (asif_df_2prod x x)
    let rad : DF := (asif_df_add_f x2 (fneg 0x3f800000#32))
    let rt : DF := (asif_sqrt_df2 rad)
    let y : DF := (asif_df_add_f rt x)
    let res : DF := (asif_log_df y 0#32)
    (fadd res.hi res.lo)

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg flt asif_df_add asif_df_add_f asif_sqrt_df2
  asif_df_mul asif_df_mul_f asif_df_2prod asif_df_2sum asif_log_df in
theorem raw_eq (x : W) : raw x x = fadd (core x).hi (core x).lo := by
  unfold raw core
  cases BitVec.ule 0x47800000#32 x with
  | true =>
    unfold large
    cases BitVec.ult x 0x4c800000#32 <;> rfl
  | false =>
    cases BitVec.ult x 0x40000000#32 with
    | true =>
      unfold near
      cases c : flt (rest x).hi 0x3d800000#32 with
      | true => exact (congrArg (cond · _ _) c).trans rfl
      | false => exact (congrArg (cond · _ _) c).trans rfl
    | false => rfl

theorem ordinary (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x7f800000) (soft : x ∉ hardWords) :
    as_if_acoshf_cr x = fadd (core x).hi (core x).lo := by
  have m : (x &&& 0x7fffffff#32) = x := by apply BitVec.eq_of_toNat_eq; rw [mag_eq]; omega
  have c1 : BitVec.ult 0x7f800000#32 x = false := by
    rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not]; change ¬ 0x7f800000 < x.toNat; omega
  have c2 : BitVec.ult x 0x3f800000#32 = false := by
    rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not]; change ¬ x.toNat < 0x3f800000; omega
  have c3 : (x == 0x3f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at lo; exact absurd lo (by decide)
  have c4 : (x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at hi; exact absurd hi (by decide)
  have none := table_miss (t := ASIF_HARD_ACOSH) (v := fun k => at1 (at2 ASIF_HARD_ACOSH (BitVec.ofNat 32 k)) 1#32)
    28 soft (by decide +kernel)
  unfold as_if_acoshf_cr
  dsimp only
  rw [m, c1, cond_f, c2, Bool.or_false, cond_f, c3, cond_f, c4, cond_f, none]
  exact (Bool.cond_self _ (raw x x)).trans (raw_eq x)

/-! The fast form. -/

variable {α : Type}

noncomputable def polyF (t : DF) (k : DF → α) : α :=
  fmaF t.hi 0xbe000000#32 0x3e124925#32 fun p => fmaF t.hi p 0xbe2aaaab#32 fun p => mulF t.hi p fun p =>
  dfAddWordF ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0xbe800000#32, 0x00000000#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0xbf000000#32, 0x00000000#32⟩ p k

theorem polyF_eq (t : DF) (k : DF → α) : polyF t k = k (poly t) := by
  simp only [polyF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def nearF (u : DF) (k : DF → α) : α :=
  cond (flt u.hi 0x3d800000#32)
    (polyF u fun p => dfMulF u u fun q => dfMulF p q fun p => dfAddF u p k)
    (dfAddWordF u 0x3f800000#32 fun y => logF y 0#32 k)

theorem nearF_eq (u : DF) (k : DF → α) : nearF u k = k (near u) := by
  simp only [nearF, polyF_eq, dfMulF_eq, dfAddF_eq, dfAddWordF_eq, logF_eq]
  unfold near
  cases flt u.hi 0x3d800000#32 <;> rfl

noncomputable def largeF (x : W) (k : DF → α) : α :=
  logF ⟨x, 0x00000000#32⟩ 1#32 fun r => cond (BitVec.ult x 0x4c800000#32)
    (divF 0x3f800000#32 x fun i => negF 0x3e800000#32 fun n => mulF n i fun q => mulF q i fun q =>
      dfAddWordF r q k) (k r)

theorem largeF_eq (x : W) (k : DF → α) : largeF x k = k (large x) := by
  simp only [largeF, logF_eq, divF_eq, negF_eq, mulF_eq, dfAddWordF_eq, large]
  cases BitVec.ult x 0x4c800000#32 <;> rfl

noncomputable def restF (x : W) (k : DF → α) : α :=
  subF x 0x3f800000#32 fun t => twoSumF x 0x3f800000#32 fun p => dfMulWordF p t fun d => rootF d fun s =>
  dfAddWordF s t k

theorem restF_eq (x : W) (k : DF → α) : restF x k = k (rest x) := by
  unfold restF rest
  rw [subF_eq, twoSumF_eq, dfMulWordF_eq, rootF_eq, dfAddWordF_eq]

noncomputable def sumF (x : W) (k : DF → α) : α :=
  twoProdF x x fun t => negF 0x3f800000#32 fun n => dfAddWordF t n fun t => rootF t fun r => dfAddWordF r x k

theorem sumF_eq (x : W) (k : DF → α) : sumF x k = k (sum x) := by
  unfold sumF sum
  rw [twoProdF_eq, negF_eq, dfAddWordF_eq, rootF_eq, dfAddWordF_eq]

noncomputable def coreF (x : W) (k : DF → α) : α :=
  cond (BitVec.ule 0x47800000#32 x) (largeF x k)
    (cond (BitVec.ult x 0x40000000#32) (restF x fun u => nearF u k) (sumF x fun y => logF y 0#32 k))

theorem coreF_eq (x : W) (k : DF → α) : coreF x k = k (core x) := by
  unfold coreF core
  rw [largeF_eq, restF_eq, nearF_eq, sumF_eq, logF_eq]
  cases BitVec.ule 0x47800000#32 x with
  | true => rw [cond_t, cond_t]
  | false =>
    rw [cond_f, cond_f]
    cases BitVec.ult x 0x40000000#32 with
    | true => rw [cond_t, cond_t]
    | false => rw [cond_f, cond_f]

/-- The function between 1 and infinity, for the kernel. -/
noncomputable def fast (x : W) : W :=
  cond (hardWords.contains x) (as_if_acoshf_cr x) (coreF x fun r => addF r.hi r.lo fun w => w)

theorem fast_eq (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x7f800000) : fast x = as_if_acoshf_cr x := by
  unfold fast
  rw [coreF_eq, addF_eq]
  cases c : hardWords.contains x with
  | true => rfl
  | false =>
    rw [cond_f, ordinary lo hi (by intro mem; rw [List.contains_iff_mem.mpr mem] at c; cases c)]

/-- The result lies between the right midpoints. -/
noncomputable def good (x : W) : Bool := forceWord (fast x) fun y => Asinh.between 1 x y

theorem entries_ok : hardWords.all good = true := by decide +kernel

/-! The other branches. -/

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_acoshf_cr x = fadd x x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_acoshf_cr
  dsimp only
  rw [c1, cond_t]

/-- Inputs below 1, with all negative ones. -/
theorem of_outside (n : x.toNat % 2^31 ≤ 0x7f800000) (h : x.toNat < 0x3f800000 ∨ 2^31 ≤ x.toNat) :
    as_if_acoshf_cr x = 0x7fc00000#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simpa using n)
  have c2 : (BitVec.ult x 0x3f800000#32 || BitVec.ult 0x7f800000#32 x) = true := by
    rw [BitVec.ult_eq_decide_lt, BitVec.ult_eq_decide_lt, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    change x.toNat < 0x3f800000 ∨ 0x7f800000 < x.toNat
    omega
  unfold as_if_acoshf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_one : as_if_acoshf_cr 0x3f800000#32 = 0#32 := by decide +kernel
theorem of_inf : as_if_acoshf_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

end AsIf.Acosh
