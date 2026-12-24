import AsIf.Machine.Math32.Rto
import AsIf.Machine.Math32.Cases

/-!
Rules for `as_if_rsqrtf_cr`. The argument is `arg x * 4^h`, where `h` is `half x` as a signed
number, and the program computes with `arg x`, which is in `[1, 4)`. The code finds `arg x` with a
subtraction from the word of the mantissa and the exponent. In the proof `arg x` is a name with an
interval.
-/

namespace AsIf.Machine.Rsqrt32

open AsIf.MathCore

/-! ### The definition with names for its two parts -/

def halfOf (e : W) : W :=
  cond (BitVec.sle 0#32 e) (e.sshiftRight 1) (-(((-e) + 1#32).sshiftRight 1))
def top (e : W) : W := (127#32 + (e - 2#32 * halfOf e)) <<< 23

def expo (x : W) : W :=
  cond (BitVec.ult x 0x800000#32) (-126#32 - (clz x - 8#32)) (x >>> 23 - 127#32)
def frac (x : W) : W :=
  cond (BitVec.ult x 0x800000#32) (x <<< (clz x - 8#32).toNat &&& 0x7fffff#32) (x &&& 0x7fffff#32)

def half (x : W) : W := halfOf (expo x)
def arg (x : W) : W := top (expo x) ||| frac x

/-- The mantissa of `y`, and its exponent less `k`. -/
def join (y k : W) : W := (y >>> 23 - k) <<< 23 ||| y &&& 0x7fffff#32

/-! ### The exponent, for each number of leading zeros and each exponent of the argument -/

abbrev One (t : W) : Prop := t = 0x3f800000#32 ∨ t = 0x40000000#32

/-- A subnormal number with `c` leading zeros. -/
abbrev Low (c : W) : Prop :=
  One (top (-126#32 - (c - 8#32))) ∧
  0#32 - c <<< 23 - (0#32 - (1#32 - (0xffffff8a#32 - c)) >>> 1 <<< 24) + 0x4800000#32 =
    top (-126#32 - (c - 8#32)) ∧
  0#32 - (1#32 - (0xffffff8a#32 - c)) >>> 1 <<< 23 = halfOf (-126#32 - (c - 8#32)) <<< 23 ∧
  -((1#32 - (0xffffff8a#32 - c)) >>> 1) = halfOf (-126#32 - (c - 8#32)) ∧
  -BitVec.sshiftRight (c + 119#32) 1 = halfOf (-126#32 - (c - 8#32)) ∧
  (394#32 - c - halfOf (-126#32 - (c - 8#32)) * 2#32) <<< 23 + 0x3f800000#32 =
    top (-126#32 - (c - 8#32)) ∧
  (0xc5000000#32 - c <<< 23) &&& 0x7fffff#32 = 0#32 ∧
  0xc5000000#32 - c <<< 23 - halfOf (-126#32 - (c - 8#32)) <<< 24 + 0x3f800000#32 =
    top (-126#32 - (c - 8#32))
/-- A number below 1 with the exponent `c`. -/
abbrev Mid (c : W) : Prop :=
  One (top (c - 127#32)) ∧
  c <<< 23 - (0#32 - (128#32 - c) >>> 1 <<< 24) = top (c - 127#32) ∧
  0#32 - (128#32 - c) >>> 1 <<< 23 = halfOf (c - 127#32) <<< 23 ∧
  -((128#32 - c) >>> 1) = halfOf (c - 127#32) ∧
  -(128#32 - c).sshiftRight 1 = halfOf (c - 127#32) ∧
  (c - halfOf (c - 127#32) * 2#32) <<< 23 = top (c - 127#32) ∧
  (c <<< 23 - 0x3f800000#32) &&& 0x7fffff#32 = 0#32 ∧
  c <<< 23 - 0x3f800000#32 - halfOf (c - 127#32) <<< 24 + 0x3f800000#32 = top (c - 127#32)
/-- A number from 1 on with the exponent `c`. -/
abbrev High (c : W) : Prop :=
  One (top (c - 127#32)) ∧
  c <<< 23 - halfOf (c - 127#32) <<< 24 = top (c - 127#32) ∧
  (c - 127#32) >>> 1 = halfOf (c - 127#32) ∧
  (c - 127#32).sshiftRight 1 = halfOf (c - 127#32) ∧
  (c - halfOf (c - 127#32) * 2#32) <<< 23 = top (c - 127#32) ∧
  (c <<< 23 - 0x3f800000#32) &&& 0x7fffff#32 = 0#32 ∧
  c <<< 23 - 0x3f800000#32 - halfOf (c - 127#32) <<< 24 + 0x3f800000#32 = top (c - 127#32)

theorem low_all : ∀ n : Fin 32, 9 ≤ n.val → Low (BitVec.ofNat 32 n.val) := by decide +kernel
theorem mid_all : ∀ n : Fin 127, 1 ≤ n.val → Mid (BitVec.ofNat 32 n.val) := by decide +kernel
theorem high_all : ∀ n : Fin 255, 127 ≤ n.val → High (BitVec.ofNat 32 n.val) := by decide +kernel

theorem back (a : W) : BitVec.ofNat 32 a.toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem frac_le (x : W) : (frac x).toNat ≤ 0x7fffff := by
  unfold frac
  cases BitVec.ult x 0x800000#32
  · exact (Word32.within_iff.mp (Word32.and_within _ (by decide))).2
  · exact (Word32.within_iff.mp (Word32.and_within _ (by decide))).2

/-- The two parts of a word have no bit in common. -/
theorem or_add {t m : W} (ht : One t) (hm : m.toNat ≤ 0x7fffff) :
    t ||| m = t + m ∧ Word32.Within 0x3f800000 0x407fffff (t ||| m) := by
  have o : (t ||| m).toNat = t.toNat + m.toNat := by
    rw [BitVec.toNat_or]
    rcases ht with rfl | rfl
    · exact (Nat.two_pow_add_eq_or_of_lt (i := 23) (by omega) 127).symm
    · exact (Nat.two_pow_add_eq_or_of_lt (i := 23) (by omega) 128).symm
  have s : t.toNat = 0x3f800000 ∨ t.toNat = 0x40000000 := by
    rcases ht with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨BitVec.eq_of_toNat_eq ?_, Word32.within_iff.mpr (by omega)⟩
  rw [o, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-! ### The words that the code computes, in three intervals of the argument -/

section
variable {x : W}

theorem shr_nat (x : W) : (x >>> 23).toNat = x.toNat / 2^23 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem low_facts (h : Span.Is x [(1, 0x7fffff)]) :
    Low (clz x) ∧ expo x = -126#32 - (clz x - 8#32) ∧
    frac x = x <<< (clz x - 8#32).toNat &&& 0x7fffff#32 := by
  have c := Word32.within_iff.mp (Word32.clz_within h (by decide))
  rw [show 31 - Nat.log2 0x7fffff = 9 by decide +kernel,
    show 31 - Nat.log2 1 = 31 by decide +kernel] at c
  have t : BitVec.ult x 0x800000#32 = true := by
    have := (Word32.within_iff.mp h).2
    refine decide_eq_true ?_
    change x.toNat < 0x800000
    omega
  refine ⟨back (clz x) ▸ low_all ⟨(clz x).toNat, by omega⟩ c.1, ?_, ?_⟩
  · unfold expo; rw [t]; rfl
  · unfold frac; rw [t]; rfl

theorem normal_facts {l u : Nat} (h : Span.Is x [(l, u)]) (s : 0x800000 ≤ l) :
    expo x = x >>> 23 - 127#32 ∧ frac x = x &&& 0x7fffff#32 := by
  have t : BitVec.ult x 0x800000#32 = false := by
    have := (Word32.within_iff.mp h).1
    refine decide_eq_false ?_
    change ¬ x.toNat < 0x800000
    omega
  unfold expo frac
  rw [t]; exact ⟨rfl, rfl⟩

theorem mid_facts (h : Span.Is x [(0x800000, 0x3f7fffff)]) : Mid (x >>> 23) := by
  have b := Word32.within_iff.mp h
  have n := shr_nat x
  exact back (x >>> 23) ▸ mid_all ⟨(x >>> 23).toNat, by omega⟩ (show 1 ≤ (x >>> 23).toNat by omega)

theorem high_facts (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) : High (x >>> 23) := by
  have b := Word32.within_iff.mp h
  have n := shr_nat x
  exact back (x >>> 23) ▸
    high_all ⟨(x >>> 23).toNat, by omega⟩ (show 127 ≤ (x >>> 23).toNat by omega)

theorem arg_low (h : Span.Is x [(1, 0x7fffff)]) :
    (x <<< (clz x - 8#32).toNat &&& 0x7fffff#32) - clz x <<< 23 -
    (0#32 - (1#32 - (0xffffff8a#32 - clz x)) >>> 1 <<< 24) + 0x4800000#32 = arg x := by
  obtain ⟨⟨t, e, -⟩, p, f⟩ := low_facts h
  have o := (or_add t (frac_le x)).1
  unfold arg
  rw [p, o, ← e, f]
  generalize x <<< (clz x - 8#32).toNat &&& 0x7fffff#32 = m
  generalize clz x <<< 23 = u
  generalize 0#32 - (1#32 - (0xffffff8a#32 - clz x)) >>> 1 <<< 24 = v
  bv_omega

theorem arg_mid (h : Span.Is x [(0x800000, 0x3f7fffff)]) : (x &&& 0x7fffff#32) + x >>> 23 <<< 23 -
    (0#32 - (128#32 - x >>> 23) >>> 1 <<< 24) = arg x := by
  obtain ⟨t, e, -⟩ := mid_facts h
  have ⟨p, f⟩ := normal_facts h (by decide)
  have o := (or_add t (frac_le x)).1
  unfold arg
  rw [p, o, ← e, f]
  generalize x &&& 0x7fffff#32 = m
  generalize x >>> 23 <<< 23 = u
  generalize 0#32 - (128#32 - x >>> 23) >>> 1 <<< 24 = v
  bv_omega

theorem arg_high (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    (x &&& 0x7fffff#32) + x >>> 23 <<< 23 - half x <<< 24 = arg x := by
  obtain ⟨t, e, -⟩ := high_facts h
  have ⟨p, f⟩ := normal_facts h (by decide)
  have o := (or_add t (frac_le x)).1
  unfold arg half
  rw [p, o, ← e, f]
  generalize x &&& 0x7fffff#32 = m
  generalize x >>> 23 <<< 23 = u
  generalize halfOf (x >>> 23 - 127#32) <<< 24 = v
  bv_omega

theorem half_low (h : Span.Is x [(1, 0x7fffff)]) :
    0#32 - (1#32 - (0xffffff8a#32 - clz x)) >>> 1 <<< 23 = half x <<< 23 := by
  obtain ⟨⟨-, -, e, -⟩, p, -⟩ := low_facts h
  unfold half; rw [p, e]

/-! The same words in other forms. The order of the operands is by a hash code, so both orders
come. -/

theorem or_low {z : W} (w : W) (h : z &&& 0x7fffff#32 = 0#32) :
    z ||| w &&& 0x7fffff#32 = z + (w &&& 0x7fffff#32) := by
  refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
  have e : z &&& (w &&& 0x7fffff#32) = z &&& 0x7fffff#32 &&& w := by ac_rfl
  rw [e, h, BitVec.zero_and]

theorem arg_mid' (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    x >>> 23 <<< 23 + (x &&& 0x7fffff#32) - (0#32 - (128#32 - x >>> 23) >>> 1 <<< 24) = arg x := by
  rw [BitVec.add_comm (x >>> 23 <<< 23), arg_mid h]
theorem arg_high' (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    x >>> 23 <<< 23 + (x &&& 0x7fffff#32) - half x <<< 24 = arg x := by
  rw [BitVec.add_comm (x >>> 23 <<< 23), arg_high h]
theorem def_low (h : Span.Is x [(1, 0x7fffff)]) :
    (394#32 - clz x - half x * 2#32) <<< 23 + 0x3f800000#32 |||
      x <<< (clz x - 8#32).toNat &&& 0x7fffff#32 = arg x := by
  obtain ⟨a, p, f⟩ := low_facts h
  unfold arg half
  rw [p, a.2.2.2.2.2.1, f]
theorem def_low' (h : Span.Is x [(1, 0x7fffff)]) :
    x <<< (clz x - 8#32).toNat &&& 0x7fffff#32 |||
      (394#32 - clz x - half x * 2#32) <<< 23 + 0x3f800000#32 = arg x := by
  rw [BitVec.or_comm, def_low h]
theorem def_mid (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    (x >>> 23 - half x * 2#32) <<< 23 + (x &&& 0x7fffff#32) = arg x := by
  have ⟨p, f⟩ := normal_facts h (by decide)
  have a := mid_facts h
  have o := (or_add a.1 (frac_le x)).1
  unfold arg half
  rw [p, a.2.2.2.2.2.1, o, f]
theorem def_mid' (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    (x &&& 0x7fffff#32) + (x >>> 23 - half x * 2#32) <<< 23 = arg x := by
  rw [BitVec.add_comm, def_mid h]
theorem def_high (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    (x >>> 23 - half x * 2#32) <<< 23 + (x &&& 0x7fffff#32) = arg x := by
  have ⟨p, f⟩ := normal_facts h (by decide)
  have a := high_facts h
  have o := (or_add a.1 (frac_le x)).1
  unfold arg half
  rw [p, a.2.2.2.2.1, o, f]
theorem def_high' (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    (x &&& 0x7fffff#32) + (x >>> 23 - half x * 2#32) <<< 23 = arg x := by
  rw [BitVec.add_comm, def_high h]

/-- `z ||| m` with the exponent in `z`, less twice the half, plus the exponent of 1. -/
theorem or_form {z t : W} (g : W) (w : W) (h : z &&& 0x7fffff#32 = 0#32) (ht : One t)
    (e : z - g + 0x3f800000#32 = t) :
    (z ||| w &&& 0x7fffff#32) - g + 0x3f800000#32 = t ||| w &&& 0x7fffff#32 := by
  have o := (or_add ht (Word32.within_iff.mp (Word32.and_within w (by decide))).2).1
  rw [or_low w h, o, ← e]
  generalize w &&& 0x7fffff#32 = m
  bv_omega

theorem arg_low_or (h : Span.Is x [(1, 0x7fffff)]) :
    (0xc5000000#32 - clz x <<< 23 ||| x <<< (clz x - 8#32).toNat &&& 0x7fffff#32) -
      half x <<< 24 + 0x3f800000#32 = arg x := by
  obtain ⟨a, p, f⟩ := low_facts h
  unfold arg half
  rw [p, f]
  exact or_form _ _ a.2.2.2.2.2.2.1 a.1 a.2.2.2.2.2.2.2
theorem arg_low_or' (h : Span.Is x [(1, 0x7fffff)]) :
    (x <<< (clz x - 8#32).toNat &&& 0x7fffff#32 ||| 0xc5000000#32 - clz x <<< 23) -
      half x <<< 24 + 0x3f800000#32 = arg x := by
  rw [BitVec.or_comm, arg_low_or h]
theorem arg_mid_or (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    (x >>> 23 <<< 23 - 0x3f800000#32 ||| x &&& 0x7fffff#32) - half x <<< 24 + 0x3f800000#32 =
      arg x := by
  have ⟨p, f⟩ := normal_facts h (by decide)
  have a := mid_facts h
  unfold arg half
  rw [p, f]
  exact or_form _ _ a.2.2.2.2.2.2.1 a.1 a.2.2.2.2.2.2.2
theorem arg_mid_or' (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    (x &&& 0x7fffff#32 ||| x >>> 23 <<< 23 - 0x3f800000#32) - half x <<< 24 + 0x3f800000#32 =
      arg x := by
  rw [BitVec.or_comm, arg_mid_or h]
theorem arg_high_or (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    (x >>> 23 <<< 23 - 0x3f800000#32 ||| x &&& 0x7fffff#32) - half x <<< 24 + 0x3f800000#32 =
      arg x := by
  have ⟨p, f⟩ := normal_facts h (by decide)
  have a := high_facts h
  unfold arg half
  rw [p, f]
  exact or_form _ _ a.2.2.2.2.2.1 a.1 a.2.2.2.2.2.2
theorem arg_high_or' (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    (x &&& 0x7fffff#32 ||| x >>> 23 <<< 23 - 0x3f800000#32) - half x <<< 24 + 0x3f800000#32 =
      arg x := by
  rw [BitVec.or_comm, arg_high_or h]
theorem half_def_low (h : Span.Is x [(1, 0x7fffff)]) :
    -BitVec.sshiftRight (clz x + 119#32) 1 = half x := by
  unfold half; rw [(low_facts h).2.1, (low_facts h).1.2.2.2.2.1]
theorem half_def_mid (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    -(128#32 - x >>> 23).sshiftRight 1 = half x := by
  unfold half; rw [(normal_facts h (by decide)).1, (mid_facts h).2.2.2.2.1]
theorem half_def_high (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    (x >>> 23 - 127#32).sshiftRight 1 = half x := by
  unfold half; rw [(normal_facts h (by decide)).1, (high_facts h).2.2.2.1]

theorem half_low' (h : Span.Is x [(1, 0x7fffff)]) :
    -((1#32 - (0xffffff8a#32 - clz x)) >>> 1) = half x := by
  obtain ⟨⟨-, -, -, e, -⟩, p, -⟩ := low_facts h
  unfold half; rw [p, e]
theorem half_def_low' (h : Span.Is x [(1, 0x7fffff)]) :
    -((clz x + 119#32) >>> 1) = half x := by
  rw [← half_low' h, show 1#32 - (0xffffff8a#32 - clz x) = clz x + 119#32 by bv_omega]
theorem half_mid (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    0#32 - (128#32 - x >>> 23) >>> 1 <<< 23 = half x <<< 23 := by
  unfold half; rw [(normal_facts h (by decide)).1, (mid_facts h).2.2.1]
theorem half_mid' (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    -((128#32 - x >>> 23) >>> 1) = half x := by
  unfold half; rw [(normal_facts h (by decide)).1, (mid_facts h).2.2.2.1]
theorem half_high (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    (x >>> 23 - 127#32) >>> 1 = half x := by
  unfold half; rw [(normal_facts h (by decide)).1, (high_facts h).2.2.1]

/-- The arguments with a special result in three parts, and the others in three parts. -/
theorem by_range (x : W) {P : Prop}
    (p : Span.Is x [(0, 0), (0x7f800000, 0x7f800000), (0x80000000, 0x80000000)] → P)
    (n : Span.Is x Span.nans → P)
    (m : Span.Is x [(0x80000001, 0xff800000)] → P)
    (a : Span.Is x [(1, 0x7fffff)] → Span.Is (arg x) [(0x3f800000, 0x407fffff)] → P)
    (b : Span.Is x [(0x800000, 0x3f7fffff)] → Span.Is (arg x) [(0x3f800000, 0x407fffff)] → P)
    (c : Span.Is x [(0x3f800000, 0x7f7fffff)] → Span.Is (arg x) [(0x3f800000, 0x407fffff)] → P) :
    P := by
  have one (l u : Nat) (g : l ≤ x.toNat ∧ x.toNat ≤ u) : Span.Is x [(l, u)] :=
    Word32.within_iff.mpr g
  by_cases h1 : 1 ≤ x.toNat ∧ x.toNat ≤ 0x7fffff
  · have r := one _ _ h1
    refine a r ?_
    unfold arg
    rw [(low_facts r).2.1]
    exact (or_add (low_facts r).1.1 (frac_le x)).2
  by_cases h2 : 0x800000 ≤ x.toNat ∧ x.toNat ≤ 0x3f7fffff
  · have r := one _ _ h2
    refine b r ?_
    unfold arg
    rw [(normal_facts r (by decide)).1]
    exact (or_add (mid_facts r).1 (frac_le x)).2
  by_cases h3 : 0x3f800000 ≤ x.toNat ∧ x.toNat ≤ 0x7f7fffff
  · have r := one _ _ h3
    refine c r ?_
    unfold arg
    rw [(normal_facts r (by decide)).1]
    exact (or_add (high_facts r).1 (frac_le x)).2
  by_cases h4 : 0x80000001 ≤ x.toNat ∧ x.toNat ≤ 0xff800000
  · exact m (one _ _ h4)
  have := x.isLt
  by_cases h5 : 0x7f800001 ≤ x.toNat ∧ x.toNat ≤ 0x7fffffff ∨
      0xff800001 ≤ x.toNat ∧ x.toNat ≤ 0xffffffff
  · refine n ?_
    unfold Span.nans Span.Is Span.mem Span.mem Span.mem
    rw [Bool.or_false, Bool.or_eq_true, Span.within_iff, Span.within_iff]
    exact h5
  refine p ?_
  unfold Span.Is Span.mem Span.mem Span.mem Span.mem
  rw [Bool.or_false, Bool.or_eq_true, Bool.or_eq_true, Span.within_iff, Span.within_iff,
    Span.within_iff]
  omega
end

/-! ### The end, and other forms of the code -/

/-- The exponent and the sign. -/
theorem exponent_place (a : W) : a &&& 0xff800000#32 = a >>> 23 <<< 23 := by
  have m : ∀ i < 32, (0xff800000#32).getLsbD i = decide (23 ≤ i) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, m i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    decide_eq_true hi]
  by_cases g : 23 ≤ i
  · rw [show 23 + (i - 23) = i by omega, decide_eq_true g, decide_eq_false (by omega : ¬ i < 23)]
    simp
  · rw [decide_eq_false g, decide_eq_true (by omega : i < 23)]; simp

theorem join_or (y h : W) :
    (y - h <<< 23) &&& 0xff800000#32 ||| y &&& 0x7fffff#32 = join y h := by
  unfold join
  have e : (y - h <<< 23) >>> 23 <<< 23 = (y >>> 23 - h) <<< 23 := by bv_omega
  rw [exponent_place, e]
theorem join_or' (y h : W) :
    y &&& 0x7fffff#32 ||| (y - h <<< 23) &&& 0xff800000#32 = join y h := by
  rw [BitVec.or_comm, join_or]

theorem join_add (y h : W) :
    ((y - h <<< 23) &&& 0xff800000#32) + (y &&& 0x7fffff#32) = join y h := by
  rw [← join_or, BitVec.add_eq_or_of_and_eq_zero]
  generalize y - h <<< 23 = z
  have e : z &&& 0xff800000#32 &&& (y &&& 0x7fffff#32) =
      z &&& y &&& (0xff800000#32 &&& 0x7fffff#32) := by ac_rfl
  rw [e]
  exact BitVec.and_zero
theorem join_add' (y h : W) :
    (y &&& 0x7fffff#32) + ((y - h <<< 23) &&& 0xff800000#32) = join y h := by
  rw [BitVec.add_comm, join_add]

theorem join_def (y h : W) : (y >>> 23 - h) <<< 23 + (y &&& 0x7fffff#32) = join y h := by
  rw [← join_add, exponent_place]
  have e : (y - h <<< 23) >>> 23 <<< 23 = (y >>> 23 - h) <<< 23 := by bv_omega
  rw [e]
theorem join_def' (y h : W) : (y &&& 0x7fffff#32) + (y >>> 23 - h) <<< 23 = join y h := by
  rw [BitVec.add_comm, join_def]

theorem join_less (y h : W) :
    (y - h <<< 23 - 1#32 &&& 0xff800000#32) + (y - 1#32 &&& 0x7fffff#32) = join (y - 1#32) h := by
  rw [← join_add, show y - h <<< 23 - 1#32 = y - 1#32 - h <<< 23 by
    generalize h <<< 23 = u; bv_omega]
theorem join_less' (y h : W) :
    (y - 1#32 &&& 0x7fffff#32) + (y - h <<< 23 - 1#32 &&& 0xff800000#32) = join (y - 1#32) h := by
  rw [BitVec.add_comm, join_less]
theorem join_more (y h : W) :
    (y - h <<< 23 + 1#32 &&& 0xff800000#32) + (y + 1#32 &&& 0x7fffff#32) = join (y + 1#32) h := by
  rw [← join_add, show y - h <<< 23 + 1#32 = y + 1#32 - h <<< 23 by
    generalize h <<< 23 = u; bv_omega]
theorem join_more' (y h : W) :
    (y + 1#32 &&& 0x7fffff#32) + (y - h <<< 23 + 1#32 &&& 0xff800000#32) = join (y + 1#32) h := by
  rw [BitVec.add_comm, join_more]

theorem def_join_mid {x : W} (h : Span.Is x [(0x800000, 0x3f7fffff)]) :
    join x (half x * 2#32) = arg x := by
  rw [← join_def, def_mid h]
theorem def_join_high {x : W} (h : Span.Is x [(0x3f800000, 0x7f7fffff)]) :
    join x (half x * 2#32) = arg x := by
  rw [← join_def, def_high h]

/-- The lowest bit of `x` is its sign bit. -/
theorem lowest (x : W) : BitVec.slt (x &&& 0#32 - x) 0#32 = (x == 0x80000000#32) := by
  have s : BitVec.slt (x &&& 0#32 - x) 0#32 = (x.msb && (0#32 - x).msb) := by
    rw [BitVec.slt_zero_eq_msb, BitVec.msb_and]
  rw [s, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, BitVec.msb_eq_decide, BitVec.msb_eq_decide,
    decide_eq_true_eq, decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega
theorem lowest' (x : W) : BitVec.slt (0#32 - x &&& x) 0#32 = (x == 0x80000000#32) := by
  rw [BitVec.and_comm, lowest]
/-- The code of x86-64 asks if an operand of a comparison with zero is a NaN. -/
theorem zero_number : isNaN32 0#32 = false := rfl

section
variable (a x y : W)
theorem minus_half : fmaf (fmul a 0xbf000000#32) x y = fnmaf (fmul a 0x3f000000#32) x y := by
  have h : see32 (fmul a 0xbf000000#32) = see32 (fneg (fmul a 0x3f000000#32)) := by
    rw [fmul_comm a, fmul_comm a]
    exact see32_fmul_fneg 0x3f000000#32 a
  exact (fmaf_see32 x y h).1
theorem minus_half' : fmaf x (fmul a 0xbf000000#32) y = fnmaf x (fmul a 0x3f000000#32) y := by
  rw [fmaf_comm, minus_half, fnmaf_comm]
end

/-! ### The steps of the computation

`y1`, `y2` and `y3` are the estimates of `1/sqrt (arg x)`. `res` is `arg x * y3^2 - 1`, rounded, and
`below` and `above` are the same for the numbers halfway to the next words. Each estimate stands
three times in the next one, so without names the terms grow fast. -/

/-- One step for `1/sqrt a`. -/
def step (a y : W) : W :=
  fmul y (fmaf (fneg (fmul 0x3f000000#32 a)) (fmul y y) 0x3fc00000#32)
/-- `a * (hi + lo)` as a rounded product and what is left. -/
def times (a hi lo : W) : DF :=
  { hi := fmul a hi, lo := fmaf a lo (fmaf a hi (fneg (fmul a hi))) }
/-- `a * (u + h)^2 - 1`, rounded. -/
def left (a u h : W) : W :=
  let s_hi : W := fmul u u
  let s_lo : W := fmaf u u (fneg s_hi)
  let c1 : W := fmul (fmul 0x40000000#32 u) h
  let t_hi : W := fadd s_hi c1
  let t_lo : W := fadd (fadd (fadd (fsub s_hi t_hi) c1) s_lo) (fmul h h)
  fadd (fsub (times a t_hi t_lo).hi 0x3f800000#32) (times a t_hi t_lo).lo

def y1 (x : W) : W := step (arg x) (0x5f375a86#32 - arg x >>> 1)
def y2 (x : W) : W := step (arg x) (y1 x)
def rest (x : W) : W :=
  let v := times (arg x) (fmul (y2 x) (y2 x)) (fmaf (y2 x) (y2 x) (fneg (fmul (y2 x) (y2 x))))
  fsub (fsub 0x3f800000#32 v.hi) v.lo
def y3 (x : W) : W := fmaf (fmul 0x3f000000#32 (y2 x)) (rest x) (y2 x)
def res (x : W) : W :=
  let v := times (arg x) (fmul (y3 x) (y3 x)) (fmaf (y3 x) (y3 x) (fneg (fmul (y3 x) (y3 x))))
  fadd (fsub v.hi 0x3f800000#32) v.lo
def below (x : W) : W :=
  left (arg x) (y3 x - 1#32) (fmul 0x3f000000#32 (fsub (y3 x) (y3 x - 1#32)))
def above (x : W) : W :=
  left (arg x) (y3 x) (fmul 0x3f000000#32 (fsub (y3 x + 1#32) (y3 x)))

open Lean Meta Elab Tactic in
/-- Prove `Span.Is e S` with the intervals of Bound.lean. The set of a word in `e` is cut into
parts. -/
elab "by_span" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (``Span.Is, #[e, S]) := t.getAppFnArgs | throwError "by_span: no set of values{indentExpr t}"
  let some h ← Cases.spanIn e (← Cases.setOf S) | throwError "by_span: not found{indentExpr t}"
  g.assign (← mkExpectedTypeHint h t)
  replaceMainGoal []

section
variable {x : W} (h : Span.Is (arg x) [(0x3f800000, 0x407fffff)])
include h
theorem y1_in : Span.Is (y1 x) [(0x3e800000, 0x3fc00000)] := by
  unfold y1 step
  by_span
theorem y2_in : Span.Is (y2 x) [(0x3e800000, 0x3fc00000)] := by
  unfold y2 y1 step
  by_span
theorem y3_in : Span.Is (y3 x) [(0x3e000000, 0x40000000)] := by
  unfold y3 rest times y2 y1 step
  dsimp only
  by_span
theorem rest_in : Span.Is (rest x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] := by
  have y := y2_in h
  unfold rest times
  dsimp only
  by_span
theorem res_in : Span.Is (res x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] := by
  have y := y3_in h
  unfold res times
  dsimp only
  by_span
theorem below_in : Span.Is (below x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] := by
  have y := y3_in h
  unfold below left times
  dsimp only
  by_span
theorem above_in : Span.Is (above x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] := by
  have y := y3_in h
  unfold above left times
  dsimp only
  by_span
theorem all_in : Span.Is (y1 x) [(0x3e800000, 0x3fc00000)] ∧
    Span.Is (y2 x) [(0x3e800000, 0x3fc00000)] ∧ Span.Is (y3 x) [(0x3e000000, 0x40000000)] ∧
    Span.Is (rest x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] ∧
    Span.Is (res x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] ∧
    Span.Is (below x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] ∧
    Span.Is (above x) [(0, 0x7f7fffff), (0x80000000, 0xff7fffff)] :=
  ⟨y1_in h, y2_in h, y3_in h, rest_in h, res_in h, below_in h, above_in h⟩
end

/-! ### The names in the program -/

section
variable (x : W)
theorem y1_is : fmul (fnmaf (fmul (arg x) 0x3f000000#32) (fmul (0x5f375a86#32 - arg x >>> 1)
    (0x5f375a86#32 - arg x >>> 1)) 0x3fc00000#32) (0x5f375a86#32 - arg x >>> 1) = y1 x := by
    word_cases [y1, step, times, left, minus_half, minus_half']
theorem y2_is : fmul (fnmaf (fmul (arg x) 0x3f000000#32) (fmul (y1 x) (y1 x)) 0x3fc00000#32) (y1
    x) = y2 x := by word_cases [y2, step, times, left, minus_half, minus_half']
theorem rest_is : fsub (fsub (0x3f800000#32) (fmul (fmul (y2 x) (y2 x)) (arg x))) (fmaf (arg x)
    (fmaf (y2 x) (y2 x) (fneg (fmul (y2 x) (y2 x)))) (fmaf (fmul (y2 x) (y2 x)) (arg x) (fneg
    (fmul (fmul (y2 x) (y2 x)) (arg x))))) = rest x := by word_cases [rest, step, times, left,
    minus_half, minus_half']
theorem y3_is : fmaf (rest x) (fmul (y2 x) 0x3f000000#32) (y2 x) = y3 x := by word_cases [y3,
    step, times, left, minus_half, minus_half']
theorem res_is : fadd (fadd (fmul (fmul (y3 x) (y3 x)) (arg x)) 0xbf800000#32) (fmaf (fmaf (y3 x)
    (y3 x) (fneg (fmul (y3 x) (y3 x)))) (arg x) (fmaf (fmul (y3 x) (y3 x)) (arg x) (fneg (fmul
    (fmul (y3 x) (y3 x)) (arg x))))) = res x := by word_cases [res, step, times, left, minus_half,
    minus_half']
theorem below_is : fadd (fadd (fmul (fadd (fmul (y3 x - 1#32) (y3 x - 1#32)) (fmul (fmul (fsub (y3
    x) (y3 x - 1#32)) 0x3f000000#32) (fmul (y3 x - 1#32) 0x40000000#32))) (arg x)) 0xbf800000#32)
    (fmaf (fadd (fmul (fmul (fsub (y3 x) (y3 x - 1#32)) 0x3f000000#32) (fmul (fsub (y3 x) (y3 x -
    1#32)) 0x3f000000#32)) (fadd (fadd (fsub (fmul (y3 x - 1#32) (y3 x - 1#32)) (fadd (fmul (y3 x
    - 1#32) (y3 x - 1#32)) (fmul (fmul (fsub (y3 x) (y3 x - 1#32)) 0x3f000000#32) (fmul (y3 x -
    1#32) 0x40000000#32)))) (fmul (fmul (fsub (y3 x) (y3 x - 1#32)) 0x3f000000#32) (fmul (y3 x -
    1#32) 0x40000000#32))) (fmaf (y3 x - 1#32) (y3 x - 1#32) (fneg (fmul (y3 x - 1#32) (y3 x -
    1#32)))))) (arg x) (fmaf (fadd (fmul (y3 x - 1#32) (y3 x - 1#32)) (fmul (fmul (fsub (y3 x) (y3
    x - 1#32)) 0x3f000000#32) (fmul (y3 x - 1#32) 0x40000000#32))) (arg x) (fneg (fmul (fadd (fmul
    (y3 x - 1#32) (y3 x - 1#32)) (fmul (fmul (fsub (y3 x) (y3 x - 1#32)) 0x3f000000#32) (fmul (y3
    x - 1#32) 0x40000000#32))) (arg x))))) = below x := by word_cases [below, step, times, left,
    minus_half, minus_half']
theorem above_is : fadd (fmaf (fadd (fadd (fadd (fsub (fmul (y3 x) (y3 x)) (fadd (fmul (fmul (fsub
    (y3 x + 1#32) (y3 x)) 0x3f000000#32) (fmul (y3 x) 0x40000000#32)) (fmul (y3 x) (y3 x)))) (fmul
    (fmul (fsub (y3 x + 1#32) (y3 x)) 0x3f000000#32) (fmul (y3 x) 0x40000000#32))) (fmaf (y3 x)
    (y3 x) (fneg (fmul (y3 x) (y3 x))))) (fmul (fmul (fsub (y3 x + 1#32) (y3 x)) 0x3f000000#32)
    (fmul (fsub (y3 x + 1#32) (y3 x)) 0x3f000000#32))) (arg x) (fmaf (fadd (fmul (fmul (fsub (y3 x
    + 1#32) (y3 x)) 0x3f000000#32) (fmul (y3 x) 0x40000000#32)) (fmul (y3 x) (y3 x))) (arg x)
    (fneg (fmul (fadd (fmul (fmul (fsub (y3 x + 1#32) (y3 x)) 0x3f000000#32) (fmul (y3 x)
    0x40000000#32)) (fmul (y3 x) (y3 x))) (arg x))))) (fadd (fmul (fadd (fmul (fmul (fsub (y3 x +
    1#32) (y3 x)) 0x3f000000#32) (fmul (y3 x) 0x40000000#32)) (fmul (y3 x) (y3 x))) (arg x))
    0xbf800000#32) = above x := by word_cases [above, step, times, left, minus_half, minus_half']
end

end AsIf.Machine.Rsqrt32
