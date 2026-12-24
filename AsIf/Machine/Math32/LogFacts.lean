import AsIf.Machine.Math32.Binades
import AsIf.MathCore.Source

/-!
Facts about the results of the binary32 logarithms, for the functions that take the logarithm of a
logarithm. `asif_lgamma_log_df_pos` is not for a zero, and the result of the first logarithm is no
minus zero, because a sum is a minus zero only if both terms are.
-/

namespace AsIf.Machine.LogFacts

open AsIf.MathCore Range32

/-- The first term of a sum that is a minus zero. -/
theorem add_minus {u v : DF} (h : (asif_df_add u v).hi = 0x80000000#32) : u.hi = 0x80000000#32 := by
  have e : (asif_df_add u v).hi = fadd (fadd (fadd u.hi v.hi)
      (fadd (asif_df_2sum u.hi v.hi).lo (asif_df_2sum u.lo v.lo).hi))
      (fadd (asif_df_fast2sum (asif_df_2sum u.hi v.hi).hi
        (fadd (asif_df_2sum u.hi v.hi).lo (asif_df_2sum u.lo v.lo).hi)).lo
        (asif_df_2sum u.lo v.lo).lo) := rfl
  rw [e] at h
  exact (fadd_minus_zero _ _ (fadd_minus_zero _ _ (fadd_minus_zero _ _ h).1).1).1

theorem add_f_minus {u : DF} {w : W} (h : (asif_df_add_f u w).hi = 0x80000000#32) :
    w = 0x80000000#32 := by
  have e : (asif_df_add_f u w).hi = fadd (fadd u.hi w) (fadd (asif_df_2sum u.hi w).lo u.lo) := rfl
  rw [e] at h
  exact (fadd_minus_zero _ _ (fadd_minus_zero _ _ h).1).2

theorem mul_minus {u v : DF} (h : (asif_df_mul u v).hi = 0x80000000#32) :
    fmul u.hi v.hi = 0x80000000#32 := by
  have e : (asif_df_mul u v).hi = fadd (fmul u.hi v.hi) (fmaf u.hi v.lo (fmaf u.lo v.hi
      (fmaf u.hi v.hi (fneg (fmul u.hi v.hi))))) := rfl
  rw [e] at h
  exact (fadd_minus_zero _ _ h).1

theorem key_minus : key 0x80000000#32 = 0 := by decide +kernel

/-- An integer is no minus zero. -/
theorem ofInt_minus (i : W) : ofInt i ≠ 0x80000000#32 := by
  intro h
  have r : Rounds (i.toInt * 2^149) 1 (ofInt i) := store_rounds (i.toInt * 2^149) false
  rw [h] at r
  have big : (1:Int) ≤ 2^149 := by decide +kernel
  rcases Int.lt_trichotomy i.toInt 0 with n | z | p
  · have le : i.toInt * 2^149 ≤ num (-1) * (1 : Nat) := by
      have a := Int.mul_le_mul_of_nonneg_right (show i.toInt ≤ -1 by omega)
        (show (0:Int) ≤ 2^149 by omega)
      rw [show num (-1) * (1 : Nat) = -1 by decide +kernel]
      generalize (2:Int)^149 = B at *
      omega
    have := r.high (k := -1) (by decide) le
    rw [key_minus] at this
    omega
  · have e : ofInt i = 0x00000000#32 := by
      unfold ofInt ofInteger
      rw [z]
      decide +kernel
    rw [e] at h
    exact absurd h (by decide)
  · have le : num 1 * (1 : Nat) ≤ i.toInt * 2^149 := by
      have a := Int.mul_le_mul_of_nonneg_right (show 1 ≤ i.toInt by omega)
        (show (0:Int) ≤ 2^149 by omega)
      rw [show num 1 * (1 : Nat) = 1 by decide +kernel]
      generalize (2:Int)^149 = B at *
      omega
    have := r.low (k := 1) (by decide) le
    rw [key_minus] at this
    omega

/-- The product with `ln 2` is a minus zero only for a minus zero. -/
theorem ln2_minus {a : W} (h : fmul a 0x3f317218#32 = 0x80000000#32) : a = 0x80000000#32 := by
  have lt := a.isLt
  have num : isNaN32 a = false := (fmul_number (b := 0x3f317218#32) a (by rw [h]; decide)).1
  have le : a.toNat % 2^31 ≤ 0x7f800000 := Nat.not_lt.mp (of_decide_eq_false num)
  by_cases top : a.toNat % 2^31 = 0x7f800000
  · by_cases s : a.toNat < 2^31
    · rw [show a = 0x7f800000#32 from BitVec.eq_of_toNat_eq (by
        change _ = 0x7f800000; omega)] at h
      exact absurd h (by decide +kernel)
    · rw [show a = 0xff800000#32 from BitVec.eq_of_toNat_eq (by
        change _ = 0xff800000; omega)] at h
      exact absurd h (by decide +kernel)
  have fa : EFT.Lane.finite a := by
    change a.toNat % 2^31 < 0x7f800000
    omega
  have fc : EFT.Lane.finite 0x3f317218#32 := by unfold EFT.Lane.finite; decide
  have r := fmul_rounds fa fc
  rw [h] at r
  have e := r.error (by unfold EFT.Lane.finite; decide)
  rw [key_minus, show gap (0 : Int).natAbs = 1 by decide +kernel,
    show EFT.Lane.val 0x80000000#32 = 0 by decide +kernel] at e
  have c : (2:Int) * EFT.Lane.val 0x3f317218#32 = 2^149 + 0x317218 * 2^126 := by decide +kernel
  have v0 : EFT.Lane.val a = 0 := by
    have p : ((1 * 2^149 : Nat) : Int) = 2^149 := by decide +kernel
    have q : (0:Int) < 0x317218 * 2^126 := by decide +kernel
    rw [p, Int.zero_mul, Int.mul_zero] at e
    generalize EFT.Lane.val 0x3f317218#32 = C at *
    generalize (0x317218 : Int) * 2^126 = D at *
    generalize (2:Int)^149 = B at *
    generalize EFT.Lane.val a = v at *
    by_cases pos : 1 ≤ v
    · have := Int.mul_le_mul_of_nonneg_right pos (show 0 ≤ C by omega)
      omega
    · by_cases neg : v ≤ -1
      · have := Int.mul_le_mul_of_nonneg_right neg (show 0 ≤ C by omega)
        omega
      · omega
  have z : a.toNat % 2^31 = 0 := (val_zero_iff a).mp v0
  by_cases s : a.toNat < 2^31
  · rw [show a = 0x00000000#32 from BitVec.eq_of_toNat_eq (by change _ = 0; omega)] at h
    exact absurd h (by decide +kernel)
  · exact BitVec.eq_of_toNat_eq (by change _ = 2^31; omega)

/-- The last steps of the logarithm, for any table entry, exponent and polynomial. -/
theorem last_minus (T z : DF) (e l : W) : (asif_df_add ⟨(asif_df_mul (asif_df_add_f T (ofInt e))
    ⟨0x3f317218#32, 0xb102e308#32⟩).hi, l⟩ z).hi ≠ 0x80000000#32 := by
  intro h
  have h1 : (asif_df_mul (asif_df_add_f T (ofInt e)) ⟨0x3f317218#32, 0xb102e308#32⟩).hi =
    0x80000000#32 := add_minus (u := ⟨_, l⟩) h
  have h2 : fmul (asif_df_add_f T (ofInt e)).hi 0x3f317218#32 = 0x80000000#32 :=
    mul_minus (v := ⟨0x3f317218#32, 0xb102e308#32⟩) h1
  exact ofInt_minus e (add_f_minus (u := T) (ln2_minus h2))

attribute [local irreducible] asif_df_add asif_df_mul asif_df_add_f asif_df_mul_f ofInt fmaf fmul
  in
theorem log_minus (y : DF) : (asif_lgamma_log_df_pos y).hi ≠ 0x80000000#32 := by
  unfold asif_lgamma_log_df_pos
  dsimp only
  cases BitVec.ult y.hi 0x800000#32 with
  | true => rw [Bool.cond_true]; exact last_minus _ _ _ _
  | false => rw [Bool.cond_false]; exact last_minus _ _ _ _

theorem neg_range {a : W} (h : a ≠ 0x80000000#32) : Span.Is (fneg a) [(1, 0xffffffff)] := by
  have lt := (fneg a).isLt
  have n : (fneg a).toNat ≠ 0 := fun z => h (by
    have e : fneg a = 0x00000000#32 := BitVec.eq_of_toNat_eq z
    rw [← fneg_fneg (a := a), e]
    decide)
  exact Word32.within_iff.mpr ⟨by omega, by omega⟩

@[machine_range] theorem log_neg {y : DF} :
    Span.Is (fneg (asif_lgamma_log_df_pos y).hi) [(1, 0xffffffff)] := neg_range (log_minus y)

/-- `-log(1 - x)` is positive. -/
@[machine_range] theorem log1p_neg {x : W} (h : Span.Is x [(0x32800000, 0x3f000000)]) :
    Span.Is (fneg (asif_lgamma_log1p_df ⟨fneg x, 0x00000000#32⟩).hi) [(1, 0xffffffff)] := by
  unfold asif_lgamma_log1p_df
  dsimp only
  cases flt (fabsf (fneg x)) 0x3c800000#32 with
  | false => exact neg_range (log_minus _)
  | true =>
    rw [Bool.cond_true]
    by_span

end AsIf.Machine.LogFacts
