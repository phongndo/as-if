import AsIf.MathCore.Rsqrt1p

/-!
The branches of `as_if_rsqrt1pf_cr`, and the entries of its table. The inputs that the sweeps skip
follow in separate modules.
-/

namespace AsIf.Rsqrt1p
open Alg Grid EFT EFT.Lane MathCore

set_option Elab.async false

def hardWords : List W := ASIF_HARD_RSQRT1P.map fun l => at1 l 0#32

/-- The result before the last rounding for `|x| ≥ 2^-15`. -/
def main (x : W) : DF := asif_rsqrt_df_pos (asif_df_2sum 0x3f800000#32 x)
/-- For `|x| < 2^-15`, the terms after `1 - x/2`. -/
def coef (x : W) : DF := asif_df_2sum 0x3ec00000#32 (fmul (fneg 0x3ea00000#32) x)
def tail (x : W) : DF := asif_df_mul (asif_df_2prod x x) (coef x)
def line (x : W) : DF := asif_df_2sum 0x3f800000#32 (fmul (fneg 0x3f000000#32) x)
def small (x : W) : W :=
  asif_mc_rto_add3 (line x).hi (asif_df_2sum (line x).lo (tail x).hi).hi
    (fadd (asif_df_2sum (line x).lo (tail x).hi).lo (tail x).lo)
def rest (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x38000000#32) (small x) (fadd (main x).hi (main x).lo)

theorem ordinary {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31)
    (hi : x.toNat < 0x5c000000 ∨ x.toNat % 2^31 < 0x3f800000) (soft : x ∉ hardWords) :
    as_if_rsqrt1pf_cr x = rest x := by
  have := x.isLt
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : ((x &&& 0x80000000#32 != 0) && BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32)) =
      false := by
    rw [sign_test]
    by_cases h : 2^31 ≤ x.toNat
    · rw [ult_mag_f (by simp; omega), Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  have c3 : (x == 0xbf800000#32) = false := word_beq_f (by simp; omega)
  have c4 : (x == 0x7f800000#32) = false := word_beq_f (by simp; omega)
  have c5 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = false := mag_ult_f (by simp; omega)
  have c6 : ((!(x &&& 0x80000000#32 != 0)) && BitVec.ule 0x5c000000#32 (x &&& 0x7fffffff#32)) =
      false := by
    rw [ule_mag_f (by simp; omega), Bool.and_false]
  have none := table_none 10 soft (by decide +kernel)
  unfold as_if_rsqrt1pf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f, c6, cond_f, none]
  exact Bool.cond_self _ (rest x)

/-! The other branches. -/

theorem of_huge {x : W} (lo : 0x5c000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_rsqrt1pf_cr x = as_if_rsqrtf_cr x := by
  unfold as_if_rsqrt1pf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, sign_test, decide_eq_false (by omega), Bool.false_and,
    cond_f, word_beq_f (by simp; omega), cond_f, word_beq_f (by simp; omega), cond_f,
    mag_ult_f (by simp; omega), cond_f, ule_mag_t (by simp; omega), Bool.not_false, Bool.true_and,
    cond_t]

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_rsqrt1pf_cr x = fadd x x := by
  unfold as_if_rsqrt1pf_cr
  dsimp only
  rw [ult_mag_t (by simp; omega), cond_t]

theorem of_special : as_if_rsqrt1pf_cr 0xbf800000#32 = 0x7f800000#32 ∧
    as_if_rsqrt1pf_cr 0x7f800000#32 = 0#32 := by decide +kernel

theorem of_below {x : W} (h : 0xbf800000 < x.toNat) (n : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_rsqrt1pf_cr x = 0x7fc00000#32 := by
  have := x.isLt
  unfold as_if_rsqrt1pf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, sign_test, decide_eq_true (by omega), Bool.true_and,
    ult_mag_t (by simp; omega), cond_t]

/-- Inputs so small that the result is 1. -/
theorem of_tiny {x : W} (hi : x.toNat % 2^31 < 0x33000000) : as_if_rsqrt1pf_cr x = 0x3f800000#32 := by
  have := x.isLt
  unfold as_if_rsqrt1pf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, ult_mag_f (n := 0x3f800000#32) (by simp; omega),
    Bool.and_false, cond_f, word_beq_f (by simp; omega), cond_f, word_beq_f (by simp; omega), cond_f,
    mag_ult_t (by simp; omega), cond_t]

/-! The same function, for the kernel. -/

noncomputable def mainF (x : W) : W :=
  twoSumF 0x3f800000#32 x fun y => dfRsqrtF y fun r => addF r.hi r.lo fun w => w
/-- The last step of `asif_mc_rto_add3`: `t` is made odd unless `e` is zero. -/
def oddF (hi t e : W) : W := fadd hi (cond (!(feq e 0#32))
  (cond (((t &&& 1#32) == 0#32) && ((t &&& 0x7fffffff#32) != 0#32))
    (cond ((flt 0#32 t) == (flt 0#32 e)) (t + 1#32) (t - 1#32)) t) t)
noncomputable def smallF (x : W) : W :=
  twoProdF x x fun p => mulF (fneg 0x3ea00000#32) x fun a => twoSumF 0x3ec00000#32 a fun c =>
  dfMulF p c fun q => mulF (fneg 0x3f000000#32) x fun h => twoSumF 0x3f800000#32 h fun l =>
  twoSumF l.lo q.hi fun s => addF s.lo q.lo fun e => twoSumF s.hi e fun t => oddF l.hi t.hi t.lo

theorem rto_eq (a b c : W) : asif_mc_rto_add3 a b c =
    oddF a (asif_df_2sum b c).hi (asif_df_2sum b c).lo := by
  unfold asif_mc_rto_add3 oddF
  dsimp only
  generalize asif_df_2sum b c = t
  cases (!(feq t.lo 0#32)) <;>
    cases (((t.hi &&& 1#32) == 0#32) && ((t.hi &&& 0x7fffffff#32) != 0#32)) <;>
    cases ((flt 0#32 t.hi) == (flt 0#32 t.lo)) <;> rfl

noncomputable def fast (x : W) : W :=
  cond (hardWords.contains x) (as_if_rsqrt1pf_cr x) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x38000000#32) (smallF x) (mainF x)

theorem fast_eq {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31)
    (hi : x.toNat < 0x5c000000 ∨ x.toNat % 2^31 < 0x3f800000) : fast x = as_if_rsqrt1pf_cr x := by
  simp only [fast, smallF, mainF, twoProdF_eq, addF_eq, twoSumF_eq, mulF_eq, dfMulF_eq, dfRsqrtF_eq]
  cases c : hardWords.contains x with
  | true => rfl
  | false =>
    rw [cond_f, ordinary lo hi fun mem => by rw [List.contains_iff_mem.mpr mem] at c; cases c]
    unfold rest small
    rw [rto_eq]
    rfl

/-- The table entries. -/
theorem entries_ok : hardWords.all (fun x =>
    pointOk (if 2^31 ≤ x.toNat then curveNeg else curvePos) fast (decide (2^31 ≤ x.toNat)) false
      (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)) = true := by
  decide +kernel

end AsIf.Rsqrt1p
