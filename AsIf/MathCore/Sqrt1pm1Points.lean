import AsIf.MathCore.Sqrt1pm1

/-!
The branches of `as_if_sqrt1pm1f_cr`, and the entries of its table. The inputs that the sweeps skip
follow in separate modules.
-/

namespace AsIf.Sqrt1pm1
open Alg Grid EFT EFT.Lane MathCore

set_option Elab.async false

def hardWords : List W := ASIF_HARD_SQRT1PM1.map fun l => at1 l 0#32

/-- The square root of `1+x`, as a pair. -/
def rootPair (x : W) : DF := asif_sqrt_df2 (asif_df_2sum 0x3f800000#32 x)
/-- The result before the last rounding for `x ≥ 16`, and for the smaller `x` with `|x| ≥ 2^-15`. -/
def large (x : W) : DF := asif_df_add_f (rootPair x) (fneg 0x3f800000#32)
def middle (x : W) : DF := asif_df_div ⟨x, 0#32⟩ (asif_df_add_f (rootPair x) 0x3f800000#32)
/-- For `|x| < 2^-15`, the coefficient of `x^2` and the terms after `x/2`. -/
def coef (x : W) : DF := asif_df_2sum (fneg 0x3e000000#32)
  (fmaf (fmul (fneg 0x3d200000#32) x) x (fmul 0x3d800000#32 x))
def tail (x : W) : DF := asif_df_mul (asif_df_2prod x x) (coef x)
def small (x : W) : W :=
  asif_mc_rto_add3 (asif_df_2sum (fmul 0x3f000000#32 x) (tail x).hi).hi
    (asif_df_2sum (fmul 0x3f000000#32 x) (tail x).hi).lo (tail x).lo
def rest (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x38000000#32) (small x)
    (cond ((!(x &&& 0x80000000#32 != 0)) && fle 0x41800000#32 x) (fadd (large x).hi (large x).lo)
      (fadd (middle x).hi (middle x).lo))

theorem start {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x3f800000) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false ∧ (x &&& 0x7fffffff#32 == 0#32) = false ∧
    ((x &&& 0x80000000#32 != 0) && BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32)) = false ∧
    (x == 0xbf800000#32) = false ∧ (x == 0x7f800000#32) = false ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x1000000#32 = false ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = false := by
  refine ⟨ult_mag_f (by simp; omega), mag_beq_f (by simp; omega), ?_, word_beq_f (by simp; omega),
    word_beq_f (by simp; omega), mag_ult_f (by simp; omega), mag_ult_f (by simp; omega)⟩
  rw [sign_test]
  by_cases h : 2^31 ≤ x.toNat
  · rw [ult_mag_f (by have := neg h; simp; omega), Bool.and_false]
  · rw [decide_eq_false h, Bool.false_and]

theorem ordinary {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7e800000)
    (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x3f800000) (soft : x ∉ hardWords) :
    as_if_sqrt1pm1f_cr x = rest x := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := start lo (by omega) neg
  have c8 : BitVec.ule 0x7e800000#32 (x &&& 0x7fffffff#32) = false := ule_mag_f (by simp; omega)
  have none := table_none 59 soft (by decide +kernel)
  unfold as_if_sqrt1pm1f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f, c6, cond_f, c7, cond_f, c8,
    Bool.and_false, cond_f, none]
  exact Bool.cond_self _ (rest x)

theorem of_huge {x : W} (lo : 0x7e800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_sqrt1pm1f_cr x = sqrtf x := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := start (x := x) (by omega) (by omega) (by omega)
  have c8 : BitVec.ule 0x7e800000#32 (x &&& 0x7fffffff#32) = true := ule_mag_t (by simp; omega)
  unfold as_if_sqrt1pm1f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f, c6, cond_f, c7, cond_f, c8, sign_test,
    decide_eq_false (by omega), Bool.not_false, Bool.true_and, cond_t]

/-! The other branches. -/

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_sqrt1pm1f_cr x = fadd x x := by
  unfold as_if_sqrt1pm1f_cr
  dsimp only
  rw [ult_mag_t (by simp; omega), cond_t]

theorem of_special : as_if_sqrt1pm1f_cr 0#32 = 0#32 ∧
    as_if_sqrt1pm1f_cr 0x80000000#32 = 0x80000000#32 ∧
    as_if_sqrt1pm1f_cr 0xbf800000#32 = 0xbf800000#32 ∧
    as_if_sqrt1pm1f_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

theorem of_below {x : W} (h : 0xbf800000 < x.toNat) (n : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_sqrt1pm1f_cr x = 0x7fc00000#32 := by
  have := x.isLt
  unfold as_if_sqrt1pm1f_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, sign_test,
    decide_eq_true (by omega), Bool.true_and, ult_mag_t (by simp; omega), cond_t]

/-- Half of a subnormal or a smallest normal number, rounded towards `-inf`. -/
theorem of_tiny {x : W} (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x1000000) :
    (as_if_sqrt1pm1f_cr x).toNat = if 2^31 ≤ x.toNat
      then 2^31 + (x.toNat % 2^31 + 1)/2 else x.toNat/2 := by
  have m := mag_eq x
  have := x.isLt
  have g : ((x &&& 0x80000000#32 != 0) && BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32)) = false := by
    rw [ult_mag_f (by simp; omega), Bool.and_false]
  unfold as_if_sqrt1pm1f_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, g, cond_f,
    word_beq_f (by simp; omega), cond_f, word_beq_f (by simp; omega), cond_f, mag_ult_t (by simp; omega),
    cond_t, sign_test]
  have half : ((x &&& 0x7fffffff#32) >>> 1).toNat = x.toNat % 2^31 / 2 := by
    rw [BitVec.toNat_ushiftRight, m, Nat.shiftRight_eq_div_pow]
  by_cases s : 2^31 ≤ x.toNat
  · rw [decide_eq_true s, Bool.not_true, cond_f, ite_eq_left s]
    have odd : ((x &&& 0x7fffffff#32) &&& 1#32).toNat = x.toNat % 2 := by
      rw [and_low _ (k := 1) rfl, m]; omega
    have low : ((x &&& 0x7fffffff#32) >>> 1 + ((x &&& 0x7fffffff#32) &&& 1#32)).toNat =
        (x.toNat % 2^31 + 1)/2 := by
      rw [BitVec.toNat_add, half, odd]; omega
    generalize (x &&& 0x7fffffff#32) >>> 1 + ((x &&& 0x7fffffff#32) &&& 1#32) = h at *
    rw [or_eq_add (x := h) (y := 0x80000000#32) (k := 31) (by rw [low]; omega) (by rfl),
      low, show (0x80000000#32).toNat = 2^31 from rfl]
  · rw [decide_eq_false s, Bool.not_false, cond_t, ite_eq_right s, half, Nat.mod_eq_of_lt (by omega)]

theorem of_half {x : W} (lo : 0x1000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x33000000) :
    as_if_sqrt1pm1f_cr x = fmul 0x3f000000#32 x := by
  have := x.isLt
  have g : ((x &&& 0x80000000#32 != 0) && BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32)) = false := by
    rw [ult_mag_f (by simp; omega), Bool.and_false]
  unfold as_if_sqrt1pm1f_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, g, cond_f,
    word_beq_f (by simp; omega), cond_f, word_beq_f (by simp; omega), cond_f, mag_ult_f (by simp; omega),
    cond_f, mag_ult_t (by simp; omega), cond_t]

/-! The same function, for the kernel. -/

noncomputable def rootF {α : Type} (x : W) (k : DF → α) : α :=
  twoSumF 0x3f800000#32 x fun y => dfSqrtF y k
noncomputable def largeF (x : W) : W :=
  rootF x fun r => dfAddWordF r (fneg 0x3f800000#32) fun r => addF r.hi r.lo fun w => w
noncomputable def middleF (x : W) : W :=
  rootF x fun r => dfAddWordF r 0x3f800000#32 fun d => dfDivF ⟨x, 0#32⟩ d fun r =>
    addF r.hi r.lo fun w => w
/-- The last step of `asif_mc_rto_add3`: `t` is made odd unless `e` is zero. -/
def oddF (hi t e : W) : W := fadd hi (cond (!(feq e 0#32))
  (cond (((t &&& 1#32) == 0#32) && ((t &&& 0x7fffffff#32) != 0#32))
    (cond ((flt 0#32 t) == (flt 0#32 e)) (t + 1#32) (t - 1#32)) t) t)
noncomputable def smallF (x : W) : W :=
  twoProdF x x fun p => mulF (fneg 0x3d200000#32) x fun a => mulF 0x3d800000#32 x fun b =>
  fmaF a x b fun c => twoSumF (fneg 0x3e000000#32) c fun c => dfMulF p c fun q =>
  mulF 0x3f000000#32 x fun h => twoSumF h q.hi fun s => twoSumF s.lo q.lo fun t => oddF s.hi t.hi t.lo

theorem rto_eq (a b c : W) : asif_mc_rto_add3 a b c =
    oddF a (asif_df_2sum b c).hi (asif_df_2sum b c).lo := by
  unfold asif_mc_rto_add3 oddF
  dsimp only
  generalize asif_df_2sum b c = t
  cases (!(feq t.lo 0#32)) <;>
    cases (((t.hi &&& 1#32) == 0#32) && ((t.hi &&& 0x7fffffff#32) != 0#32)) <;>
    cases ((flt 0#32 t.hi) == (flt 0#32 t.lo)) <;> rfl

noncomputable def fast (x : W) : W :=
  cond (hardWords.contains x) (as_if_sqrt1pm1f_cr x) <|
  cond (Nat.ble 0x7e800000 (x.toNat % 2^31)) (sqrtF x fun w => w) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x38000000#32) (smallF x) <|
  cond ((!(x &&& 0x80000000#32 != 0)) && fle 0x41800000#32 x) (largeF x) (middleF x)

theorem fast_eq {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x3f800000) : fast x = as_if_sqrt1pm1f_cr x := by
  simp only [fast, smallF, largeF, middleF, rootF, twoProdF_eq, dfAddWordF_eq, dfSqrtF_eq, addF_eq,
    twoSumF_eq, mulF_eq, fmaF_eq, dfMulF_eq, dfDivF_eq, sqrtF_eq]
  cases c : hardWords.contains x with
  | true => rfl
  | false =>
    rw [cond_f]
    cases h : Nat.ble 0x7e800000 (x.toNat % 2^31) with
    | true =>
      rw [Nat.ble_eq] at h
      rw [cond_t, of_huge (by omega) (by omega)]
    | false =>
      have h : ¬ 0x7e800000 ≤ x.toNat % 2^31 := by rw [← Nat.ble_eq, h]; decide
      rw [cond_f, ordinary lo (by omega) neg fun mem => by rw [List.contains_iff_mem.mpr mem] at c; cases c]
      unfold rest small
      rw [rto_eq]
      rfl

/-- The table entries. -/
theorem entries_ok : hardWords.all (fun x =>
    pointOk (if 2^31 ≤ x.toNat then curveNeg else curvePos) fast (decide (2^31 ≤ x.toNat))
      (decide (2^31 ≤ x.toNat)) (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)) = true := by
  decide +kernel

end AsIf.Sqrt1pm1
