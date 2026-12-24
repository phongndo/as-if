import AsIf.MathCore.Source
import AsIf.Machine.Math32.Float
import AsIf.Machine.Math32.Span

/-!
Laws of words for the binary32 exponential and hyperbolic functions. They split an integer `k` into
`64*q + j`. The C code computes `q` as `(k - j) >> 6`, and the compilers drop the subtraction. They
add to the exponent of 1 with shifts and with the sign in the constant, and they join a sign with a
product.

Two callees have a condition in Contracts.lean. `asif_exp_df_scaled_regs` needs `|arg.hi| <= 2^22`
and `|arg.lo| <= 2^22`, and `asif_exp2_df_core_regs` needs `|x| <= 2^24`. They convert a multiple of
the argument to an integer. If that does not fit, x86-64 and AArch64 give different words. The
bounds are not sharp. Each caller must prove its condition, and `word_cases` does it from the tests
on the path to the call:

* `expf`: the argument is `x`, with `-104 < x < 88.8`; the low part is 0 here and below.
* `sechf`: `-|x|` with `|x| < 106`. `sigmoid_derivf`: `-|x|` with `|x| < 104`.
* `tanh_derivf`: `-2*|x|` with `|x| < 53`.
* `exp2f`, which calls the second one: `x`, with `-150 < x < 128`.
-/

namespace AsIf.Machine.Math32.Exps

open AsIf.MathCore Grid Format Fused EFT EFT.Lane

/-- The shift removes the lowest six bits, so it does not matter if they were cleared before. -/
theorem shift_index (k : W) : (k - (k &&& 63#32)).sshiftRight 6 = k.sshiftRight 6 := by
  have low : (k &&& 63#32).toNat = k.toNat % 64 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod k.toNat 6
  have lt := k.isLt
  have e : (k - (k &&& 63#32)).toInt = k.toInt - (k.toNat % 64 : Nat) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, low]
    split <;> split <;> omega
  have m : (k.toInt - (k.toNat % 64 : Nat)) / 64 = k.toInt / 64 := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_sshiftRight, e, Int.shiftRight_eq_div_pow,
    Int.shiftRight_eq_div_pow]
  exact m

/-! ### The exponent from the bits of `k` -/

theorem high_mask : ∀ i < 32, (0xff800000#32).getLsbD i = decide (23 ≤ i) := by decide +kernel

theorem quotient_bit (k : W) (i : Nat) (hi : i < 32) :
    (k.sshiftRight 6 <<< 23).getLsbD i = (decide (23 ≤ i) && k.getLsbD (i - 17)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight, decide_eq_true hi]
  by_cases h : 23 ≤ i
  · rw [decide_eq_false (show ¬ i < 23 by omega), decide_eq_false (show ¬ 32 ≤ i - 23 by omega),
      ite_eq_left (show 6 + (i - 23) < 32 by omega), show 6 + (i - 23) = i - 17 by omega,
      decide_eq_true h]
    rfl
  · rw [decide_eq_true (show i < 23 by omega), decide_eq_false h]
    rfl

/-- Two forms of `(k >> 6) << 23`: one shift and a mask, and the shift without a sign. -/
theorem quotient_17 (k : W) : k <<< 17 &&& 0xff800000#32 = k.sshiftRight 6 <<< 23 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [quotient_bit k i hi, BitVec.getLsbD_and, high_mask i hi, BitVec.getLsbD_shiftLeft,
    decide_eq_true hi]
  by_cases h : 23 ≤ i
  · rw [decide_eq_true h, decide_eq_false (show ¬ i < 17 by omega)]
    cases k.getLsbD (i - 17) <;> rfl
  · rw [decide_eq_false h, Bool.and_false]
    rfl

theorem quotient_unsigned (k : W) : k >>> 6 <<< 23 = k.sshiftRight 6 <<< 23 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [quotient_bit k i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, decide_eq_true hi]
  by_cases h : 23 ≤ i
  · rw [decide_eq_true h, decide_eq_false (show ¬ i < 23 by omega),
      show 6 + (i - 23) = i - 17 by omega]
    rfl
  · rw [decide_eq_false h, decide_eq_true (show i < 23 by omega)]
    rfl

theorem top_mask : ∀ i < 32, (0xff000000#32).getLsbD i = decide (24 ≤ i) := by decide +kernel

/-- `2*e << 23`. The mask removes nothing. -/
theorem double_exponent (a : W) : a <<< 1 <<< 23 &&& 0xff000000#32 = a <<< 24 := by
  rw [show a <<< 1 <<< 23 = a <<< 24 from (BitVec.shiftLeft_add a 1 23).symm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, top_mask i hi, BitVec.getLsbD_shiftLeft, decide_eq_true hi]
  by_cases h : 24 ≤ i
  · rw [decide_eq_true h, Bool.and_true]
  · rw [decide_eq_false h, Bool.and_false, decide_eq_true (show i < 24 by omega)]
    rfl

theorem mul_2 (a : W) : a * 2#32 = a <<< 1 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem mul_2_24 (a : W) : a * 0x1000000#32 = a <<< 24 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem zero_less (a : W) : 0#32 - a = -a := BitVec.zero_sub a

theorem magnitude' (x : W) : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 31

/-- The other sign is the other top bit. -/
theorem neg_toNat (x : W) : (fneg x).toNat = (x.toNat + 2^31) % 2^32 := by
  have lt := x.isLt
  have n : (fneg x).toNat = x.toNat ^^^ 2^31 := BitVec.toNat_xor ..
  have m : (fneg x).toNat % 2^31 = x.toNat % 2^31 := by
    rw [n, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have z : 2^31 ≤ (fneg x).toNat ↔ ¬ 2^31 ≤ x.toNat := neg_zero_iff x
  have l := (fneg x).isLt
  omega

/-- `-(1 * 2^-k)`, with the exponent changed by an addition of words. -/
theorem neg_one_less (t : W) : fneg (0x3f800000#32 - t) = 0xbf800000#32 - t := by
  apply BitVec.eq_of_toNat_eq
  have lt := t.isLt
  rw [neg_toNat, BitVec.toNat_sub, BitVec.toNat_sub,
    show (0x3f800000#32 : W).toNat = 1065353216 from rfl,
    show (0xbf800000#32 : W).toNat = 3212836864 from rfl]
  omega

theorem neg_pack (s : Bool) (m : Nat) :
    BitVec.ofNat 32 (F.pack (!s) m) = fneg (BitVec.ofNat 32 (F.pack s m)) := by
  apply BitVec.eq_of_toNat_eq
  have p (s : Bool) : F.pack s m = if s then 2^31 + m else m := rfl
  rw [neg_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, p, p]
  cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- The sign of a result that is no NaN can be changed before the rounding. -/
theorem write_neg {e : Exact}
    (h : isNaN32 (BitVec.ofNat 32 (write F .nearest 0x7fc00000 e)) = false) :
    BitVec.ofNat 32 (write F .nearest 0x7fc00000 e.neg) =
      fneg (BitVec.ofNat 32 (write F .nearest 0x7fc00000 e)) := by
  cases e with
  | nan => exact absurd h (by decide +kernel)
  | infinity s => cases s <;> decide +kernel
  | finite v z =>
    show BitVec.ofNat 32 (F.pack (negative (-v) !z)
        (magnitude _ .nearest (negative (-v) !z) (-v).natAbs)) =
      fneg (BitVec.ofNat 32 (F.pack (negative v z) (magnitude _ .nearest (negative v z) v.natAbs)))
    rw [negative_neg, Int.natAbs_neg, show magnitude F .nearest (!negative v z) v.natAbs =
      magnitude F .nearest (negative v z) v.natAbs from rfl]
    exact neg_pack ..

/-- For a NaN both sides are a NaN, but with different bits. -/
theorem neg_product {a b : W} (h : isNaN32 (fmul a b) = false) : fneg (fmul a b) = fnmul a b := by
  rw [fmul_eq] at h
  have e := write_neg h
  rw [← neg_mul', ← see32_neg, ← fmul_eq, ← fmul_eq] at e
  exact e.symm

/-- The parts of a pair have the form `-(a * b)`. As a rule for every product, `neg_product` would
work against the rules for the operands of a sum. -/
theorem neg_hi {a b l : W} (h : isNaN32 (fmul a b) = false) :
    DF.mk (fnmul a b) l = DF.mk (fneg (fmul a b)) l := by rw [neg_product h]
theorem neg_lo {a b l : W} (h : isNaN32 (fmul a b) = false) :
    DF.mk l (fnmul a b) = DF.mk l (fneg (fmul a b)) := by rw [neg_product h]

/-! ### `-(a * b)` as an operand of a sum

A sum with a NaN is the default NaN, so the sign of the NaN does not matter there. -/

theorem sum_nan {h : W} (n : isNaN32 h = true) (a : W) : fadd a h = 0x7fc00000#32 := by
  rw [fadd_eq, see32_nan n, add_nan]
  rfl
theorem less_nan {h : W} (n : isNaN32 h = true) (a : W) : fsub h a = 0x7fc00000#32 :=
  (fadd_comm (a := h) (b := fneg a)).trans (sum_nan n (fneg a))

theorem add_nan_hi {h h' : W} (n : isNaN32 h = true) (n' : isNaN32 h' = true) (a : DF) (l : W) :
    asif_df_add a ⟨h, l⟩ = asif_df_add a ⟨h', l⟩ := by
  unfold asif_df_add asif_df_2sum
  dsimp only
  rw [sum_nan n, sum_nan n', less_nan n, less_nan n']
theorem add_nan_lo {l l' : W} (n : isNaN32 l = true) (n' : isNaN32 l' = true) (a : DF) (h : W) :
    asif_df_add a ⟨h, l⟩ = asif_df_add a ⟨h, l'⟩ := by
  unfold asif_df_add asif_df_2sum
  dsimp only
  rw [sum_nan n, sum_nan n', less_nan n, less_nan n']

/-- The two forms of `-(a * b)` are the same word, or both a NaN. -/
theorem neg_forms (a b : W) : fnmul a b = fneg (fmul a b) ∨
    isNaN32 (fnmul a b) = true ∧ isNaN32 (fneg (fmul a b)) = true := by
  cases n : isNaN32 (fmul a b) with
  | false => exact .inl (neg_product n).symm
  | true =>
    refine .inr ⟨?_, nan_fneg _ n⟩
    cases m : isNaN32 (fnmul a b) with
    | true => rfl
    | false =>
      have e : fneg (fnmul a b) = fmul a b :=
        (neg_product (a := fneg a) m).trans (fnmul_fneg_left ..)
      rw [← e] at n
      have := nan_fneg _ n
      rw [fneg_fneg, m] at this
      exact this

theorem add_neg_hi (v : DF) (a b l : W) :
    asif_df_add v ⟨fnmul a b, l⟩ = asif_df_add v ⟨fneg (fmul a b), l⟩ := by
  rcases neg_forms a b with h | ⟨n, n'⟩
  · rw [h]
  · exact add_nan_hi n n' v l
theorem add_neg_lo (v : DF) (a b h : W) :
    asif_df_add v ⟨h, fnmul a b⟩ = asif_df_add v ⟨h, fneg (fmul a b)⟩ := by
  rcases neg_forms a b with e | ⟨n, n'⟩
  · rw [e]
  · exact add_nan_lo n n' v h

/-- `tanhf` has one word in its table, `0x3ac37de2`, and the compilers compare the two parts of the
hash with the constants that belong to it. It is split off before the paths, with both signs. -/
theorem tanh_word (x : W) : x = 0x3ac37de2#32 ∨ x = 0xbac37de2#32 ∨
    Span.Is x [(0, 0x3ac37de1), (0x3ac37de3, 0xbac37de1), (0xbac37de3, 0xffffffff)] := by
  have lt := x.isLt
  by_cases a : x.toNat = 0x3ac37de2
  · exact .inl (BitVec.eq_of_toNat_eq a)
  by_cases b : x.toNat = 0xbac37de2
  · exact .inr (.inl (BitVec.eq_of_toNat_eq b))
  refine .inr (.inr ?_)
  unfold Span.Is Span.mem Span.mem Span.mem Span.mem
  rw [Bool.or_false, Bool.or_eq_true, Bool.or_eq_true, Span.within_iff, Span.within_iff,
    Span.within_iff]
  omega

/-- `x - a/64`. The sum sees only the number of the product, so this holds for a NaN and a zero
too. -/
theorem less_64th (a x : W) : fsub x (fmul a 0x3c800000#32) = fadd (fmul a 0xbc800000#32) x := by
  rw [← fadd_product_1, fnmul_lit_right]; rfl

open Lean Meta Simproc in
/-- The quotient of two constants. The kernel computes it. -/
simproc_decl quotient (fdiv (BitVec.ofNat _ _) (BitVec.ofNat _ _)) := fun e => do
  let #[a, b] := e.getAppArgs | return .continue
  let some a := lit? a | return .continue
  let some b := lit? b | return .continue
  let r := toExpr (fdiv (BitVec.ofNat 32 a) (BitVec.ofNat 32 b))
  return .done { expr := r, proof? := ← mkDecideProof (← mkEq e r) }

end AsIf.Machine.Math32.Exps
