import AsIf.MathCore.Source
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Exps

/-!
Bounds for the inverses of the error function in binary32. `asif_erfcinv_tail_df` starts with an
approximation `y` from the logarithm of its input `mq * 2^eq`, and calls the exponential function
with `y*y`. That call has the condition `|y*y| ≤ 2^22`, which follows here from `1 ≤ mq < 2` and
`-160 ≤ eq ≤ -3`.
-/

namespace AsIf.Machine.Math32.Erfinv

open AsIf.MathCore Fused EFT.Lane

/-- A power of two and its sign: the addition carries into the highest bit. -/
theorem scale_neg (a : W) : a <<< 23 - 0x40800000#32 = fneg (a <<< 23 + 0x3f800000#32) := by
  apply BitVec.eq_of_toNat_eq
  have lt := (a <<< 23).isLt
  rw [Exps.neg_toNat, BitVec.toNat_sub, BitVec.toNat_add,
    show (0x3f800000#32 : W).toNat = 1065353216 from rfl,
    show (0x40800000#32 : W).toNat = 1082130432 from rfl]
  omega

/-- The sign as x86-64 makes it from a test. -/
theorem sign_true : bit true <<< 31 = 0x80000000#32 := rfl
theorem sign_false : bit false <<< 31 = 0#32 := rfl

/-- An addition does not see which NaN an operand is. -/
theorem fadd_see {a b c : W} (h : see32 b = see32 c) : fadd a b = fadd a c := by
  rw [fadd_eq, fadd_eq, h]
theorem fsub_see {a b c : W} (h : see32 b = see32 c) : fsub b a = fsub c a := by
  show fadd b (fneg a) = fadd c (fneg a)
  rw [fadd_comm b, fadd_comm c, fadd_see h]

theorem see_product (a b : W) : see32 (fneg (fmul a b)) = see32 (fnmul a b) := by
  cases h : isNaN32 (fmul a b) with
  | false => rw [Exps.neg_product h]
  | true =>
    cases g : isNaN32 (fnmul a b) with
    | true => rw [see32_nan (nan_fneg _ h), see32_nan g]
    | false =>
      have e := Exps.neg_product (a := fneg a) (b := b) g
      rw [fnmul_fneg_left] at e
      have n : isNaN32 (fneg (fmul a b)) = false := by rw [← e, fneg_fneg]; exact g
      exact absurd (fneg_number _ n) (by rw [h]; decide)

theorem two_sum_see {a b c : W} (h : see32 b = see32 c) :
    asif_df_2sum a b = asif_df_2sum a c := by
  unfold asif_df_2sum
  dsimp only
  rw [fadd_see h, fsub_see h]

/-- The programs change the sign of a factor. This gives another NaN only. -/
theorem add_product (p : DF) (a b : W) :
    asif_df_add_f p (fneg (fmul a b)) = asif_df_add_f p (fnmul a b) := by
  unfold asif_df_add_f
  rw [two_sum_see (see_product a b)]

theorem add_products (p : DF) (a b c d : W) :
    asif_df_add p ⟨fneg (fmul a b), fneg (fmul c d)⟩ = asif_df_add p ⟨fnmul a b, fnmul c d⟩ := by
  unfold asif_df_add
  dsimp only
  rw [two_sum_see (see_product a b), two_sum_see (see_product c d)]

/-- The next word up or down has at most one more in its magnitude. -/
theorem step_is {u : W} {k : Nat} (hk : k < 0x7fffffff)
    (h : Span.Is u [(0, k), (0x80000000, 0x80000000 + k)]) (z : (u &&& 0x7fffffff#32) != 0#32)
    (c : Bool) :
    Span.Is (cond c (u + 1#32) (u - 1#32)) [(0, k+1), (0x80000000, 0x80000000 + (k+1))] := by
  have z : u.toNat % 2^31 ≠ 0 := fun e => by
    have : u &&& 0x7fffffff#32 = 0#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and]
      exact (Nat.and_two_pow_sub_one_eq_mod u.toNat 31).trans e)
    rw [this] at z
    exact absurd z (by decide)
  have lt := u.isLt
  unfold Span.Is Span.mem Span.mem Span.mem at *
  rw [Bool.or_false, Bool.or_eq_true, Span.within_iff, Span.within_iff] at h ⊢
  cases c with
  | true =>
    rw [Bool.cond_true, BitVec.toNat_add, show (1#32 : W).toNat = 1 from rfl]
    omega
  | false =>
    rw [Bool.cond_false, BitVec.toNat_sub, show (1#32 : W).toNat = 1 from rfl]
    omega

theorem wider {u : W} {k : Nat} (h : Span.Is u [(0, k), (0x80000000, 0x80000000 + k)]) :
    Span.Is u [(0, k+1), (0x80000000, 0x80000000 + (k+1))] := by
  unfold Span.Is Span.mem Span.mem Span.mem at *
  rw [Bool.or_false, Bool.or_eq_true, Span.within_iff, Span.within_iff] at h ⊢
  omega

/-- The sum of three floats with the last addition from a sum that is rounded to odd. -/
theorem rto_has {hi lo corr : W} {A : Range32.Abs} {k : Nat} (hk : k < 0x7fffffff) (ha : A.Has hi)
    (h : Span.Is (fadd lo corr) [(0, k), (0x80000000, 0x80000000 + k)]) :
    (Range32.addRange A (Range32.hull [(0, k+1), (0x80000000, 0x80000000 + (k+1))])).Has
      (asif_mc_rto_add3 hi lo corr) := by
  unfold asif_mc_rto_add3
  refine Range32.addRange_has ha (Range32.hull_has ?_)
  dsimp only
  cases !feq (asif_df_2sum lo corr).lo 0x00000000#32 with
  | false => exact wider h
  | true =>
    cases c : (((asif_df_2sum lo corr).hi &&& 1#32) == 0#32) &&
        (((asif_df_2sum lo corr).hi &&& 0x7fffffff#32) != 0#32) with
    | false => exact wider h
    | true => exact step_is hk h (Bool.and_eq_true _ _ ▸ c).2 _

theorem rto_is {hi lo corr : W} {U S : Span} {k : Nat} (hk : k < 0x7fffffff)
    (c : Span.minus (Range32.addRange (Range32.hull U)
      (Range32.hull [(0, k+1), (0x80000000, 0x80000000 + (k+1))])).span S = [])
    (ha : Span.Is hi U) (h : Span.Is (fadd lo corr) [(0, k), (0x80000000, 0x80000000 + k)]) :
    Span.Is (asif_mc_rto_add3 hi lo corr) S :=
  in_span (rto_has hk (Range32.hull_has ha) h).span c

/-- The fraction of a number from 1 to 2. -/
theorem fraction {m : W} {a b : Nat} (h : Span.Is m [(a, b)]) (ha : 0x3f800000 ≤ a)
    (hb : b ≤ 0x3fffffff) : m &&& 0x7fffff#32 = m - 0x3f800000#32 := by
  unfold Span.Is Span.mem Span.mem at h
  rw [Bool.or_false, Span.within_iff] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub, show (0x3f800000#32 : W).toNat = 1065353216 from rfl]
  refine (Nat.and_two_pow_sub_one_eq_mod m.toNat 23).trans ?_
  omega

theorem fraction_one {m : W} {a b : Nat} (h : Span.Is m [(a, b)]) (ha : 0x3f800000 ≤ a)
    (hb : b ≤ 0x3fffffff) : m - 0x3f800000#32 ||| 0x3f800000#32 = m := by
  unfold Span.Is Span.mem Span.mem at h
  rw [Bool.or_false, Span.within_iff] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_sub, show (0x3f800000#32 : W).toNat = 127 <<< 23 from rfl,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.shiftLeft_eq]
  omega

theorem log_near {m : W} (h : Span.Is m [(0x3f800000, 0x3f820000)]) :
    Span.Is (as_if_logf_cr m) [(0, 0x40000000), (0x80000000, 0xc0000000)] := by
  word_cases [as_if_logf_cr]
  all_goals
    refine rto_is (U := [(0, 0x3e000000), (0x80000000, 0xbe000000)]) (k := 0x3e000000) (by decide)
      (by decide +kernel) ?_ ?_
    all_goals word_cases []

theorem log_low {m : W} (h : Span.Is m [(0x3f820001, 0x3fbfffff)]) :
    Span.Is (as_if_logf_cr m) [(0, 0x40000000), (0x80000000, 0xc0000000)] := by
  word_cases [as_if_logf_cr, fraction h (by decide) (by decide),
    fraction_one h (by decide) (by decide)]

theorem log_high {m : W} (h : Span.Is m [(0x3fc00000, 0x3fffffff)]) :
    Span.Is (as_if_logf_cr m) [(0, 0x40000000), (0x80000000, 0xc0000000)] := by
  word_cases [as_if_logf_cr, fraction h (by decide) (by decide),
    fraction_one h (by decide) (by decide)]

/-- `|ln m| ≤ 2` for `1 ≤ m < 2`. The bound is not sharp. -/
theorem log_is {m : W} (h : Span.Is m [(0x3f800000, 0x3fffffff)]) :
    Span.Is (as_if_logf_cr m) [(0, 0x40000000), (0x80000000, 0xc0000000)] :=
  h.cut 0x3f820000 log_near fun h => h.cut 0x3fbfffff log_low log_high

/-- `|y| ≤ 2^10` for the approximation, from the condition of the caller. -/
theorem guess_is {m e : W} (h : Span.Is (lo (up m)) [(0x3f800000, 0x3fffffff)] ∧
      Span.Is (lo (up e)) [(0xffffff60, 0xfffffffd)]) :
    Span.Is (asif_erfcinv_guess m e) [(0, 0x44800000), (0x80000000, 0xc4800000)] := by
  rw [lo_up, lo_up] at h
  obtain ⟨hm, he⟩ := h
  have log := log_is hm
  word_cases [asif_erfcinv_guess] <;> trivial

end AsIf.Machine.Math32.Erfinv
