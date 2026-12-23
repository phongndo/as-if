import AsIf.MathCore.Asinh

/-!
The branches of `as_if_atanhf_cr`, and its value on one input in a form that the kernel evaluates. The logarithm
is that of `asinhf`.
-/

namespace AsIf.Atanh
open Arc Alg Grid EFT EFT.Lane MathCore
open Sweep (forceNat forceNat_eq)
open Asinh (logF logF_eq mag_id numerator scaleOf)
open Hyp (Mix)
open AsIf.Exp (units offset inCell cellOf)

/-- The inputs of the table, all positive. -/
def hardWords : List W := ASIF_HARD_ATANH.map fun l => at1 l 0#32

/-- The low coefficients of the series, in plain arithmetic. -/
def lowPoly (t : W) : W :=
  fmaf t (fmaf t (fmaf t (fmaf t 0x3d8bda39#32 0x3d690c3d#32) 0x3d88c9ee#32) 0x3d9d8767#32) 0x3dba2e99#32

/-- `(atanh a - a)/a^3` for the square `t` of `a`. -/
def poly (t : DF) : DF :=
  let p := asif_df_add_f ⟨0x3de38e39#32, 0xb10e3f7c#32⟩ (fmul t.hi (lowPoly t.hi))
  let p := asif_df_add ⟨0x3e124925#32, 0xb1db2af9#32⟩ (asif_df_mul p t)
  let p := asif_df_add ⟨0x3e4ccccd#32, 0xb14ccd1d#32⟩ (asif_df_mul p t)
  asif_df_add ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ (asif_df_mul p t)

/-- Up to 1/4. -/
def low (a : W) : DF :=
  asif_df_add ⟨a, 0x00000000#32⟩ (asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a) (poly (asif_df_2prod a a)))

/-- `(1+a)/(1-a)`. -/
def ratio (a : W) : DF := asif_df_div (asif_df_2sum 0x3f800000#32 a) (asif_df_2sum 0x3f800000#32 (fneg a))

/-- `2*atanh a`, above 1/4. -/
def twice (a : W) : DF := asif_log_df (ratio a) 0#32

/-- The result for a magnitude that is not in the table. -/
def main (a : W) : W :=
  cond (BitVec.ule a 0x3e800000#32) (fadd (low a).hi (low a).lo)
    (fmul 0x3f000000#32 (fadd (twice a).hi (twice a).lo))

variable {x : W}

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (sign ax : W) : W :=
    let a : W := ax
    cond (BitVec.ule ax 0x3e800000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let a3 : DF := (asif_df_mul_f a2 a)
        let t : W := a2.hi
        let pt : W := (fmaf t 0x3d8bda39#32 0x3d690c3d#32)
        let pt := (fmaf t pt 0x3d88c9ee#32)
        let pt := (fmaf t pt 0x3d9d8767#32)
        let pt := (fmaf t pt 0x3dba2e99#32)
        let p : DF := (asif_df_add_f (DF.mk 0x3de38e39#32 0xb10e3f7c#32) (fmul t pt))
        let p := (asif_df_add (DF.mk 0x3e124925#32 0xb1db2af9#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccd1d#32) (asif_df_mul p a2))
        let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p a2))
        let res : DF := (asif_df_add (DF.mk a 0x00000000#32) (asif_df_mul a3 p))
        (sign ||| (fadd res.hi res.lo)))
      <|
    let num : DF := (asif_df_2sum 0x3f800000#32 a)
    let den : DF := (asif_df_2sum 0x3f800000#32 (fneg a))
    let q : DF := (asif_df_div num den)
    let lg : DF := (asif_log_df q 0#32)
    let mag : W := (fmul 0x3f000000#32 (fadd lg.hi lg.lo))
    (sign ||| mag)

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg asif_df_add asif_df_add_f asif_df_div asif_df_2sum
  asif_df_mul asif_df_mul_f asif_df_2prod asif_log_df in
theorem raw_eq (s a : W) : raw s a = s ||| main a := by
  unfold raw main
  cases BitVec.ule a 0x3e800000#32 <;> rfl

theorem ordinary (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (soft : x &&& 0x7fffffff#32 ∉ hardWords) :
    as_if_atanhf_cr x = (x &&& 0x80000000#32) ||| main (x &&& 0x7fffffff#32) := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = false := mag_ult_f (by simp; omega)
  have none := table_miss (t := ASIF_HARD_ATANH) (v := fun k => (x &&& 0x80000000#32) |||
    at1 (at2 ASIF_HARD_ATANH (BitVec.ofNat 32 k)) 1#32) 5 soft (by decide +kernel)
  unfold as_if_atanhf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact (Bool.cond_self _ (raw (x &&& 0x80000000#32) (x &&& 0x7fffffff#32))).trans (raw_eq _ _)

/-- The table has the same entries for both signs. -/
theorem signs : hardWords.all (fun a => as_if_atanhf_cr (0x80000000#32 ||| a) ==
    0x80000000#32 ||| as_if_atanhf_cr a) = true := by decide +kernel

theorem magnitude (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) :
    as_if_atanhf_cr x = (x &&& 0x80000000#32) ||| as_if_atanhf_cr (x &&& 0x7fffffff#32) := by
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
  fmaF t.hi 0x3d8bda39#32 0x3d690c3d#32 fun p => fmaF t.hi p 0x3d88c9ee#32 fun p =>
  fmaF t.hi p 0x3d9d8767#32 fun p => fmaF t.hi p 0x3dba2e99#32 fun p => mulF t.hi p fun p =>
  dfAddWordF ⟨0x3de38e39#32, 0xb10e3f7c#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3e124925#32, 0xb1db2af9#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3e4ccccd#32, 0xb14ccd1d#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p k

theorem polyF_eq (t : DF) (k : DF → α) : polyF t k = k (poly t) := by
  simp only [polyF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def mainF (a : W) (k : W → α) : α :=
  cond (BitVec.ule a 0x3e800000#32)
    (twoProdF a a fun t => dfMulWordF t a fun c => polyF t fun p => dfMulF c p fun p =>
      dfAddF ⟨a, 0x00000000#32⟩ p fun r => addF r.hi r.lo k)
    (twoSumF 0x3f800000#32 a fun n => negF a fun b => twoSumF 0x3f800000#32 b fun d => dfDivF n d fun q =>
      logF q 0#32 fun r => addF r.hi r.lo fun s => mulF 0x3f000000#32 s k)

theorem mainF_eq (a : W) (k : W → α) : mainF a k = k (main a) := by
  simp only [mainF, twoProdF_eq, dfMulWordF_eq, polyF_eq, dfMulF_eq, dfAddF_eq, addF_eq, twoSumF_eq, negF_eq,
    dfDivF_eq, logF_eq, mulF_eq]
  unfold main
  cases BitVec.ule a 0x3e800000#32 <;> rfl

/-- The function for a magnitude, for the kernel. -/
noncomputable def fast (a : W) : W := cond (hardWords.contains a) (as_if_atanhf_cr a) (mainF a fun w => w)

theorem ordinary' {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) (soft : a ∉ hardWords) :
    as_if_atanhf_cr a = main a := by
  obtain ⟨m, s⟩ := mag_id (a := a) (by omega)
  rw [ordinary (by omega) (by omega) (by rwa [m]), m, s, BitVec.zero_or]

theorem fast_eq {a : W} (lo : 0x39800000 ≤ a.toNat) (hi : a.toNat < 0x3f800000) : fast a = as_if_atanhf_cr a := by
  unfold fast
  rw [mainF_eq]
  cases c : hardWords.contains a with
  | true => rfl
  | false =>
    rw [cond_f, ordinary' lo hi (by intro mem; rw [List.contains_iff_mem.mpr mem] at c; cases c)]

/-! The result `y` of the input `X/2^149`: `(1-x)*e^t - (1+x)*e^-t` changes its sign at `t = atanh x`. -/

/-- `2^149*((1-x)*e^t - (1+x)*e^-t)`. -/
def balance (X : Int) : Mix := ⟨2^149 - X, -(2^149 + X), 0⟩

/-- The sign of the balance at the midpoint after the word `i`. -/
noncomputable def side (above : Bool) (i : Nat) (X : Int) : Bool :=
  Nat.ble (2^23) i && Nat.blt i (2^23*151) &&
  forceNat (scaleOf i) fun g => forceNat (numerator i) fun s => forceInt (cellOf (2^100) g s) fun c =>
  Nat.ble g 60 && inCell (offset (2^100) g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  Nat.ble s (2^(g+7)) &&
  forceInt ((balance X).precise g s c) fun P => forceInt ((balance X).slack c) fun d =>
    cond above (decide (d < P)) (decide (P + d < 0))

/-- The result lies between the right midpoints. -/
noncomputable def good (a : W) : Bool := forceWord (fast a) fun y => forceNat y.toNat fun i => forceInt (val a) fun X =>
  Nat.blt i 0x7f800000 && side false (i-1) X && side true i X

theorem entries_ok : hardWords.all good = true := by decide +kernel

/-! The other branches. -/

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_atanhf_cr x = fadd x x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_atanhf_cr
  dsimp only
  rw [c1, cond_t]

theorem of_outside (lo : 0x3f800000 < x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_atanhf_cr x = 0x7fc00000#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simpa using hi)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using lo)
  unfold as_if_atanhf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_one : as_if_atanhf_cr 0x3f800000#32 = 0x7f800000#32 ∧
    as_if_atanhf_cr 0xbf800000#32 = 0xff800000#32 := by decide +kernel

theorem of_tiny (h : x.toNat % 2^31 < 0x39800000) : as_if_atanhf_cr x = x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = true := mag_ult_t (by simpa using h)
  unfold as_if_atanhf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

end AsIf.Atanh
