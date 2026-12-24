import AsIf.Machine.Math32.Lgamma
import AsIf.Machine.Math32.SineRange
import AsIf.Machine.Math32.Exps

/-!
# The calls of `as_if_lgammaf_cr`

The logarithms and `asif_lgamma_pos_df` need arguments that are not `+0`. The theorems here say this
for the arguments that `as_if_lgammaf_cr` makes from `x`. The range of `x` is the test of a `cond`,
so that `word_cases` can use them on each path.
-/

namespace AsIf.Machine.Math32.LgammaCall

open AsIf.MathCore Range32

variable (x : W)

/-- The sine for `-2^23 < x ≤ -1/2`. -/
theorem sine : Span.Is (cond (BitVec.ule 0xbf000000#32 x && BitVec.ult x 0xcb000000#32 &&
      (BitVec.ult x 0xbf800000#32 || !feq (floorf x) x))
    (asif_lgamma_sinpi_half_df (fabsf (fsub x (floorf (fadd x 0x3f000000#32))))).hi 1#32)
      [(1, 0xffffffff)] := Sine.reflected x

/-- `x + 1` for `-1/2 < x < 0`. -/
theorem next : Span.Is (cond (BitVec.ult 0x80000000#32 x && BitVec.ult x 0xbf000000#32)
    (asif_df_add_f ⟨x, 0#32⟩ 0x3f800000#32).hi 1#32) [(1, 0xffffffff)] := by
  cases c : BitVec.ult 0x80000000#32 x && BitVec.ult x 0xbf000000#32 with
  | false => rw [Bool.cond_false]; unfold Span.Is; decide +kernel
  | true =>
    rw [Bool.and_eq_true] at c
    have c0 : 0x80000000 < x.toNat := of_decide_eq_true c.1
    have c1 : x.toNat < 0xbf000000 := of_decide_eq_true c.2
    have r := addWord_has (p := ⟨x, 0#32⟩) (P := ⟨one 0x80000001 0xbeffffff, point 0#32⟩)
      ⟨one_has c0 (Nat.le_of_lt_succ c1), point_has 0#32⟩ (point_has 0x3f800000#32)
    rw [Bool.cond_true]
    exact r.1.nonzero (by decide +kernel)

/-- The second part of `1 - x` for `x` from `-2^23` on. -/
theorem low : Span.Is (cond (BitVec.ult 0x80000000#32 x && BitVec.ult x 0xcb000000#32)
    (cond (fle 0x41200000#32 (asif_df_2sum 0x3f800000#32 (fneg x)).hi) 0#32
      (asif_df_2sum 0x3f800000#32 (fneg x)).lo) 0#32)
      [(0, 0x37800000), (0x80000000, 0xb7800000)] := by
  cases c : BitVec.ult 0x80000000#32 x && BitVec.ult x 0xcb000000#32 with
  | false => rw [Bool.cond_false]; unfold Span.Is; decide +kernel
  | true =>
    rw [Bool.and_eq_true] at c
    have c0 : 0x80000000 < x.toNat := of_decide_eq_true c.1
    have c1 : x.toNat < 0xcb000000 := of_decide_eq_true c.2
    rw [Bool.cond_true]
    refine (Lgamma.fine_sum ?_).2
    rw [Exps.neg_toNat]
    omega

/-- The argument of the sine for `-2^23 < x ≤ -1/2`. -/
theorem turn : Span.Is (cond (BitVec.ule 0xbf000000#32 x && BitVec.ult x 0xcb000000#32 &&
      (BitVec.ult x 0xbf800000#32 || !feq (floorf x) x))
    (fabsf (fsub x (floorf (fadd x 0x3f000000#32)))) 0#32) [(0, 0x3f000000)] := by
  cases c : BitVec.ule 0xbf000000#32 x && BitVec.ult x 0xcb000000#32 &&
      (BitVec.ult x 0xbf800000#32 || !feq (floorf x) x) with
  | false => rw [Bool.cond_false]; unfold Span.Is; decide +kernel
  | true =>
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at c
    obtain ⟨⟨c0, c1⟩, c2⟩ := c
    have c0 : 0xbf000000 ≤ x.toNat := of_decide_eq_true c0
    have c1 : x.toNat < 0xcb000000 := of_decide_eq_true c1
    have d := is_one.mp (Reflect.distance (is_one.mpr ⟨c0, by omega⟩)
      (c2.imp (fun h => of_decide_eq_true h) id))
    rw [Bool.cond_true]
    exact is_one.mpr ⟨Nat.zero_le _, d.2⟩

open EFT EFT.Lane Grid Alg in
/-- The two roundings to an integer are exact below `2^23`. -/
theorem whole_values {x : W} (h : BitVec.ult (x &&& 0x7fffffff#32) 0x4b000000#32 = true) :
    finite x ∧
    (finite (struncf x) ∧ val (struncf x) = (val x).tdiv (2^149) * 2^149) ∧
    (finite (floorf x) ∧ val (floorf x) = val x / 2^149 * 2^149) := by
  have h : (x &&& 0x7fffffff#32).toNat < 0x4b000000 := of_decide_eq_true h
  rw [abs_toNat] at h
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have m := increasing F.nt h
  rw [Reflect.big_code] at m
  have m : (val x).natAbs < 2^172 := by rw [val_signed]; split <;> omega
  have e (f : Int → Int) (n : (f (val x)).natAbs ≤ 2^23) :
      finite (integral f x) ∧ val (integral f x) = f (val x) * 2^149 := by
    unfold integral
    rw [ite_eq_left (show x.toNat % F.sign < F.inf from fx)]
    exact Reflect.whole n _
  refine ⟨fx, e (·.tdiv (2^149)) ?_, e (· / 2^149) ?_⟩
  · show (Int.tdiv (val x) (2^149)).natAbs ≤ 2^23
    rw [Int.natAbs_tdiv]
    exact Nat.div_le_of_le_mul (Nat.le_of_lt m)
  · show (val x / 2^149).natAbs ≤ 2^23
    omega

open EFT EFT.Lane Alg in
/-- The compilers test for an integer with the other rounding. -/
theorem trunc_whole {x : W} (h : BitVec.ult (x &&& 0x7fffffff#32) 0x4b000000#32 = true) :
    feq (struncf x) x = feq (floorf x) x := by
  obtain ⟨fx, a, b⟩ := whole_values h
  rw [feq_eq a.1 fx, feq_eq b.1 fx, a.2, b.2]
  refine decide_eq_decide.mpr ⟨fun g => ?_, fun g => ?_⟩
  · exact Int.ediv_mul_cancel ⟨_, (Int.mul_comm .. ▸ g).symm⟩
  · exact Int.tdiv_mul_cancel ⟨_, (Int.mul_comm .. ▸ g).symm⟩

open EFT EFT.Lane in
/-- `x` is not positive. -/
theorem trunc_up {x : W} (s : BitVec.ult x 0x80000000#32 = false) :
    (val x).tdiv (2^149) = -(-val x / 2^149) := by
  have s : ¬ x.toNat < 2^31 := of_decide_eq_false s
  have n : 0 ≤ -val x := by rw [val_signed]; split <;> omega
  rw [← Int.tdiv_eq_ediv_of_nonneg n, Int.neg_tdiv, Int.neg_neg]

open EFT EFT.Lane Alg in
/-- For a negative number the rounding is upwards. x86 tests the two orders. -/
theorem trunc_not_below {x : W} (s : BitVec.ult x 0x80000000#32 = false)
    (h : BitVec.ult (x &&& 0x7fffffff#32) 0x4b000000#32 = true) :
    flt (struncf x) x = false := by
  obtain ⟨fx, a, -⟩ := whole_values h
  rw [flt_eq a.1 fx, a.2, trunc_up s]
  refine decide_eq_false ?_
  omega

open EFT EFT.Lane Alg in
theorem trunc_above {x : W} (s : BitVec.ult x 0x80000000#32 = false)
    (h : BitVec.ult (x &&& 0x7fffffff#32) 0x4b000000#32 = true) :
    flt x (struncf x) = !feq (floorf x) x := by
  obtain ⟨fx, a, b⟩ := whole_values h
  rw [flt_eq fx a.1, a.2, trunc_up s, feq_eq b.1 fx, b.2, ← decide_not]
  refine decide_eq_decide.mpr ?_
  omega

end AsIf.Machine.Math32.LgammaCall
