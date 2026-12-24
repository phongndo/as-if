import AsIf.Machine.InRange
import AsIf.Math64.Source.Round
import AsIf.Math64.Source.TrigTurn

/-!
Comparisons as comparisons of keys, and conversions to integers that the machine makes before the
test that guards them. The hardware result outside of the range differs between the machines and is
undefined in C, and the test drops it.
-/

namespace AsIf.Machine

open AsIf.Math64 Grid Range

set_option exponentiation.threshold 4000

variable {a b s y : W64}

namespace Range

/-! ### Comparisons -/

theorem order_key (h : isNaN64 a = false) :
    (Ordered.word Float64.F a.toNat : Int) = 0x7ff0000000000001 + key a := by
  have n : ¬ 0x7ff0000000000000 < a.toNat % 2^63 := of_decide_eq_false h
  have lt := a.isLt
  have e := Ordered.word_of_nonnan Float64.F (d := a.toNat) (by change a.toNat < 2 * 2^63; omega)
    (by change a.toNat % 2^63 ≤ 0x7ff0000000000000; omega)
  have k := key_eq a
  rw [e]
  unfold Ordered.signed Ordered.zero
  change (((if decide (2^63 ≤ a.toNat) = true then 0x7ff0000000000000 + 1 - a.toNat % 2^63
    else 0x7ff0000000000000 + 1 + a.toNat % 2^63 : Nat)) : Int) = _
  by_cases g : 2^63 ≤ a.toNat
  · rw [ite_eq_left (decide_eq_true g)]
    rw [ite_eq_left g] at k
    omega
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact g)]
    rw [ite_eq_right g] at k
    omega

theorem order_nan (h : isNaN64 a = true) : Ordered.word Float64.F a.toNat = 0 :=
  Ordered.word_nan (of_decide_eq_true h)

theorem order_pos (h : isNaN64 a = false) : 0 < Ordered.word Float64.F a.toNat := by
  have := order_key h
  have := (nan_iff.mp h).1
  change (-0x7ff0000000000000 : Int) ≤ _ at this
  omega

theorem not_nan (h : 0 < Ordered.word Float64.F a.toNat) : isNaN64 a = false := by
  cases e : isNaN64 a with
  | false => rfl
  | true => rw [order_nan e] at h; omega

theorem dlt_key : dlt a b = true ↔ isNaN64 a = false ∧ isNaN64 b = false ∧ key a < key b := by
  unfold dlt Ordered.ordLt
  rw [decide_eq_true_eq]
  change 0 < Ordered.word Float64.F a.toNat ∧
    Ordered.word Float64.F a.toNat < Ordered.word Float64.F b.toNat ↔ _
  constructor
  · intro ⟨p, l⟩
    have na := not_nan p
    have nb := not_nan (Nat.lt_trans p l)
    have := order_key na
    have := order_key nb
    exact ⟨na, nb, by omega⟩
  · intro ⟨na, nb, l⟩
    have := order_key na
    have := order_key nb
    exact ⟨order_pos na, by omega⟩

theorem dle_key : dle a b = true ↔ isNaN64 a = false ∧ isNaN64 b = false ∧ key a ≤ key b := by
  unfold dle Ordered.ordLe
  rw [decide_eq_true_eq]
  change 0 < Ordered.word Float64.F a.toNat ∧
    Ordered.word Float64.F a.toNat ≤ Ordered.word Float64.F b.toNat ↔ _
  constructor
  · intro ⟨p, l⟩
    have na := not_nan p
    have nb := not_nan (Nat.lt_of_lt_of_le p l)
    have := order_key na
    have := order_key nb
    exact ⟨na, nb, by omega⟩
  · intro ⟨na, nb, l⟩
    have := order_key na
    have := order_key nb
    exact ⟨order_pos na, by omega⟩

/-! ### Exact integers -/

/-- Every integer of at most 53 bits is a number. -/
theorem whole_code {n : Int} (h : n.natAbs ≤ 2^53) : ∃ k : Int, -top < k ∧ k < top ∧
    num k = n * 2^1074 := by
  have top : value Float64.F.n (Float64.F.inf-1) = (2^53-1)*2^2045 := by decide +kernel
  have p : 2^53 * 2^1074 ≤ value Float64.F.n (Float64.F.inf-1) := by rw [top]; decide +kernel
  have code (m s) (hm : m < 2^53) (e : m * 2^s = n.natAbs * 2^1074) :
      ∃ i < Float64.F.inf, value Float64.F.n i = n.natAbs * 2^1074 := by
    obtain ⟨i, hi, v⟩ := EFT.exists_code_of_mant Float64.F (m := m) (s := s) hm
      (by rw [e]; exact Nat.le_trans (Nat.mul_le_mul_right _ h) p)
    exact ⟨i, hi, v.trans e⟩
  have : ∃ i < Float64.F.inf, value Float64.F.n i = n.natAbs * 2^1074 := by
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact code _ _ h rfl
    · exact code (2^52) 1075 (by decide) (by rw [h])
  obtain ⟨i, hi, v⟩ := this
  change i < 0x7ff0000000000000 at hi
  rw [← mag_eq] at v
  have pc : ((2^1074 : Nat) : Int) = 2^1074 := by rw [Int.natCast_pow]; rfl
  refine ⟨if n < 0 then -(i : Int) else i, ?_, ?_, ?_⟩
  · change (-0x7ff0000000000000 : Int) < _; split <;> omega
  · change _ < (0x7ff0000000000000 : Int); split <;> omega
  · rw [← pc]
    split
    · rw [num_neg, num_nat, v, Int.natCast_mul, ← Int.neg_mul]
      congr 1; omega
    · rw [num_nat, v, Int.natCast_mul]
      congr 1; omega

theorem Rounds.exact {z k : Int} (h : Rounds z 1 a) (h0 : -top < k) (h1 : k < top)
    (e : num k = z) : key a = k := by
  have l := h.low (k := k) (by omega) (by rw [e]; omega)
  have u := h.high (k := k) (by omega) (by rw [e]; omega)
  omega

/-- `rint` of a number of at most `2^53` is an exact integer. -/
theorem drint_whole (h : Float64.finite y)
    (l : (nearestInt (Float64.val y) (2^1074)).natAbs ≤ 2^53) :
    Float64.finite (drint y) ∧
      Float64.val (drint y) = nearestInt (Float64.val y) (2^1074) * 2^1074 := by
  obtain ⟨k, h0, h1, e⟩ := whole_code l
  have r : Rounds (nearestInt (Float64.val y) (2^1074) * 2^1074) 1 (drint y) := dintegral_rounds h
  have g := r.exact h0 h1 e
  exact ⟨finite_iff.mpr (by omega), by rw [val_key, g, e]⟩

end Range

/-! ### The conversion in `to_fix` -/

theorem cuts_of_small (h : dlt (dabs s) 0x43e0000000000000#64 = true) : Cuts 64 s := by
  obtain ⟨-, -, l⟩ := dlt_key.mp h
  rw [show key 0x43e0000000000000#64 = 0x43e0000000000000 from rfl] at l
  have t := abs_toNat s
  have ka := key_eq (dabs s)
  have k := key_abs s
  have lt := s.isLt
  have : key (dabs s) = s.toNat % 2^63 := by
    rw [ite_eq_right (by omega), t] at ka
    omega
  have f : Float64.finite s := finite_iff.mpr (by
    change (-0x7ff0000000000000 : Int) < _ ∧ _ < (0x7ff0000000000000 : Int); omega)
  have m0 := dtrunc_mono (Range.num (-0x43dfffffffffffff)) (Float64.val s)
    (by rw [val_key, num_le]; omega)
  have m1 := dtrunc_mono (Float64.val s) (Range.num 0x43dfffffffffffff)
    (by rw [val_key, num_le]; omega)
  refine ⟨f, ?_, ?_⟩
  · refine Int.le_trans ?_ m0
    decide +kernel
  · refine Int.lt_of_le_of_lt m1 ?_
    decide +kernel

/-- `to_fix` with the conversion of x86, for every word `s`, also for an infinity or a NaN. -/
theorem to_fix_x (s : W64) : cond (dlt (dabs s) 0x43e0000000000000#64) ((Un.d2iX 64).eval s) 0#64 =
    cond (dlt (dabs s) 0x43e0000000000000#64) (d2i64 s) 0#64 := by
  cases h : dlt (dabs s) 0x43e0000000000000#64 with
  | false => rfl
  | true => exact (cuts_of_small h).i64.1

/-- `to_fix` with the conversion of AArch64, for every word `s`. -/
theorem to_fix_a (s : W64) : cond (dlt (dabs s) 0x43e0000000000000#64) ((Un.d2iA 64).eval s) 0#64 =
    cond (dlt (dabs s) 0x43e0000000000000#64) (d2i64 s) 0#64 := by
  cases h : dlt (dabs s) 0x43e0000000000000#64 with
  | false => rfl
  | true => exact (cuts_of_small h).i64.2

/-! ### The nearest integer in `half_turns` -/

/-- What `half_turns` computes for a finite `y >= 0` below `2^53`: `k` is an integer, its conversion
is defined, and the rest is at most 1/2. -/
theorem half_rest (h : Float64.finite y) (h0 : 0 ≤ key y)
    (l : dle 0x4340000000000000#64 y = false) :
    Cuts 64 (drint y) ∧ In (dsub y (drint y)) (.num (-0x3fe0000000000000) 0x3fe0000000000000) := by
  have ny : isNaN64 y = false := by
    have := finite_iff.mp h
    exact nan_iff.mpr (by omega)
  have l : key y < 0x4340000000000000 := by
    refine Int.not_le.mp fun g => ?_
    have t := (dle_key (a := 0x4340000000000000#64) (b := y)).mpr ⟨by decide +kernel, ny, g⟩
    rw [t] at l
    cases l
  have P : 0 < 2^1074 := Nat.pow_pos (by decide)
  have v0 : 0 ≤ Float64.val y := by
    rw [val_key, ← show Range.num 0 = 0 by decide +kernel]; exact num_le.mpr h0
  have v1 : Float64.val y ≤ 2^53 * 2^1074 := by
    rw [val_key, ← show Range.num 0x4340000000000000 = 2^53 * 2^1074 by decide +kernel]
    exact num_le.mpr (by omega)
  have n0 := drint_mono _ _ v0
  have n1 := drint_mono _ _ v1
  rw [show nearestInt 0 (2^1074) = 0 by decide +kernel] at n0
  rw [show nearestInt (2^53 * 2^1074) (2^1074) = 2^53 by decide +kernel] at n1
  obtain ⟨f, e⟩ := drint_whole h (by omega)
  have near := nearestInt_near (x := Float64.val y) P
  have pc : ((2^1074 : Nat) : Int) = 2^1074 := by rw [Int.natCast_pow]; rfl
  have half : (2^1074 : Int) = 2 * 2^1073 := by decide +kernel
  rw [pc, Int.mul_comm (2^1074)] at near
  constructor
  · refine ⟨f, ?_⟩
    unfold truncD
    rw [e, Int.mul_tdiv_cancel _ (Int.ne_of_gt two1074)]
    change (-2^63 : Int) ≤ _ ∧ _ < (2^63 : Int)
    omega
  · have r := dsub_rounds h f
    rw [e] at r
    generalize nearestInt (Float64.val y) (2^1074) * 2^1074 = u at *
    have q : Range.num 0x3fe0000000000000 = 2^1073 := by decide +kernel
    exact .of_key (nan_iff.mpr r.nan)
      (r.low (by decide) (by rw [num_neg, q]; omega)) (r.high (by decide) (by rw [q]; omega))

/-- x86 converts `k` before the test of `2^53`, and the test drops the result of a large `k`. -/
theorem half_turns_x (h : Float64.finite y) (h0 : 0 ≤ key y) :
    cond (dle 0x4340000000000000#64 y) 0#64 ((Un.d2iX 64).eval (drint y)) =
      cond (dle 0x4340000000000000#64 y) 0#64 (d2i64 (drint y)) := by
  cases l : dle 0x4340000000000000#64 y with
  | true => rfl
  | false => exact (half_rest h h0 l).1.i64.1

theorem half_turns_a (h : Float64.finite y) (h0 : 0 ≤ key y) :
    cond (dle 0x4340000000000000#64 y) 0#64 ((Un.d2iA 64).eval (drint y)) =
      cond (dle 0x4340000000000000#64 y) 0#64 (d2i64 (drint y)) := by
  cases l : dle 0x4340000000000000#64 y with
  | true => rfl
  | false => exact (half_rest h h0 l).1.i64.2

/-- The part of a turn that `half_turns` gives. -/
theorem half_turns (h : Float64.finite y) (h0 : 0 ≤ key y) :
    In (asif_m64_half_turns y).f (.num (-0x3fe0000000000000) 0x3fe0000000000000) := by
  unfold asif_m64_half_turns
  cases l : dle 0x4340000000000000#64 y with
  | true =>
    change In 0#64 _
    in_range
  | false => exact (half_rest h h0 l).2

end AsIf.Machine
