import AsIf.Machine.Convert
import AsIf.Machine.Places
import AsIf.Math64.Source.Asinh
import AsIf.Math64.Source.Acosh
import AsIf.Math64.Source.Atanh
import AsIf.Math64.Source.Atan2
import AsIf.Math64.Source.Atan2f
import AsIf.Math64.Source.Sinh
import AsIf.Math64.Source.Cosh
import AsIf.Math64.Source.Tanh
import AsIf.Math64.Source.Expm1
import AsIf.Math64.Source.Tan

/-!
The functions with a division. Where the magnitudes show that the divisor is not 0, there is a
theorem here. The others need the error bounds of the formal proof in `real/`: `Places` lists these
facts, and `real/AsIfReal/Machine/Places.lean` proves it.
-/

namespace AsIf.Machine

open AsIf.Math64 Range

namespace Places

variable {x u v : W64} {a b : Int} {p q : Sdd}

/-- What `fabs(x) < c` says about `x`. -/
theorem of_dlt {c : W64} (h : dlt (dabs x) c = true)
    (hc : Nat.ble c.toNat 0x7ff0000000000000 = true) :
    In x (within (c.toNat - 1)) := by
  obtain ⟨-, -, l⟩ := dlt_key.mp h
  have hc := Nat.ble_eq.mp hc
  have e := key_eq c
  have t := abs_toNat x
  have ka := key_eq (dabs x)
  have lt := x.isLt
  rw [ite_eq_right (by omega)] at e ka
  exact In.of_abs (by omega) (Nat.ble_eq.mpr (by omega))

theorem Pair.mono {k l : Nat} (h : Pair k p) (e : Nat.ble k l = true) : Pair l p := by
  have := Nat.ble_eq.mp e
  exact ⟨⟨h.hi.has.1, by have := h.hi.has.2.1; omega, by have := h.hi.has.2.2; omega⟩,
    ⟨h.lo.has.1, by have := h.lo.has.2.1; omega, by have := h.lo.has.2.2; omega⟩⟩

/-! ### Exponentials -/

/-- `expm1_core` for the arguments of `expm1`, `sinh` and `tanh`. -/
theorem expm1_core_pair (h : In x (.num (-0x4043800000000000) 0x4054000000000000)) :
    Pair 0x5500000000000000 (asif_m64_expm1_core x) := by
  unfold asif_m64_expm1_core
  cases c : dlt (dabs x) 0x3fb0000000000000#64 with
  | true =>
    have := of_dlt c (by decide)
    constructor <;> num64_range [Bool.cond_true, asif_m64_expm1_ratio, asif_m64_dd_norm,
      asif_m64_dd_mul_d, asif_m64_two_prod, asif_m64_fast_two_sum]
  | false =>
    constructor <;> num64_range [Bool.cond_false, asif_m64_exp_parts, asif_m64_exp_core,
      asif_m64_two_sum, asif_m64_two_prod, asif_m64_fast_two_sum]

theorem exp_dd_pair (h : In x (.num 0 0x4044000000000000)) :
    Pair 0x5500000000000000 (asif_m64_exp_dd x) := by
  constructor <;> num64_range [asif_m64_exp_dd, asif_m64_exp_parts, asif_m64_exp_core,
      asif_m64_two_prod, asif_m64_fast_two_sum]

/-! ### Logarithms -/

/-- `log_dd` for a number between `2^-63` and `2^511`. -/
theorem log_dd {s : Sdd} (h : In s.hi (.num 0x3c00000000000000 0x5fe0000000000000))
    (g : In s.lo (within 0x5fe0000000000000)) : Pair 0x7fd0000000000000 (asif_m64_log_dd s) := by
  constructor <;> num64_range [asif_m64_log_dd, asif_m64_ln, asif_m64_ln_reduce, asif_m64_ln_tail,
    asif_m64_two_prod, asif_m64_fast_two_sum]

/-- `asinh_core` between `2^-26` and `2^40`: the pair for `log_dd`, and the result. -/
theorem asinh_core (h : In u (.num 0x3e50000000000000 0x4270000000000000)) :
    FiniteDD (asif_m64_asinh_core u) := by
  refine (log_dd ?_ ?_).finite (by decide) <;> num64_range [asif_m64_dd_add, asif_m64_dd_sqrt,
    asif_m64_two_sum, asif_m64_two_prod]

/-- `acosh_core` above 1. -/
theorem acosh_core (h : In u (.num 0x3ff0000000000001 0x4270000000000000)) :
    FiniteDD (asif_m64_acosh_core u) := by
  refine (log_dd ?_ ?_).finite (by decide) <;> num64_range [asif_m64_dd_add, asif_m64_dd_sqrt,
    asif_m64_dd_mul_d, asif_m64_two_sum, asif_m64_two_prod]

/-- `atanh_core` below 1. -/
theorem atanh_core (h : In u (.num 0 0x3fefffffffffffff)) : FiniteDD (asif_m64_atanh_core u) := by
  have : Pair 0x7fd0000000000000 (asif_m64_log_dd (asif_m64_dd_div
      (asif_m64_fast_two_sum 0x3ff0000000000000#64 u)
      (asif_m64_fast_two_sum 0x3ff0000000000000#64 (dneg u)))) := by
    refine log_dd ?_ ?_ <;> num64_range [asif_m64_dd_div, asif_m64_fast_two_sum]
  have hi := this.hi
  have lo := this.lo
  constructor <;> num64_range [asif_m64_atanh_core]

/-- `ln_twice`, the part of `asinh` and `acosh` for large arguments. -/
theorem ln_twice {n : Sscaled} (h0 : 2^52 ≤ n.m.toNat) (h1 : n.m.toNat < 2^53) :
    FiniteDD (asif_m64_dd_norm (asif_m64_dd_add (asif_m64_ln n)
      ⟨0x3fe62e42fefa3800#64, 0x3d2ef35793c76730#64⟩)) := by
  have := (ln h0 h1).hi
  have := (ln h0 h1).lo
  constructor <;> num64_range [asif_m64_dd_norm, asif_m64_dd_add, asif_m64_two_sum,
    asif_m64_fast_two_sum]

theorem split_at (h : In x (.num a b)) (c : Int) : In x (.num a c) ∨ In x (.num c b) := by
  obtain ⟨n, h0, h1⟩ := h.has
  rcases Int.le_total (key x) c with l | l
  · exact .inl ⟨n, h0, l⟩
  · exact .inr ⟨n, l, h1⟩

/-- `log1p_dd` for the arguments with `log_dd`: above -1 and up to `2^800`. -/
theorem log1p_dd (h : In x (.num (-0x3fefffffffffffff) 0x71f0000000000000)) :
    FiniteDD (asif_m64_log_dd (asif_m64_two_sum 0x3ff0000000000000#64 x)) := by
  rcases split_at h 0x51f0000000000000 with h | h
  · refine (log_dd ?_ ?_).finite (by decide) <;> num64_range [asif_m64_two_sum]
  rcases split_at h 0x61f0000000000000 with h | h <;>
    constructor <;> num64_range [asif_m64_log_dd, asif_m64_two_sum, asif_m64_ln, asif_m64_ln_reduce,
      asif_m64_ln_tail, asif_m64_two_prod, asif_m64_fast_two_sum]

theorem log1p_ratio (h : dlt (dabs x) 0x3f80000000000000#64 = true) :
    FiniteDD (asif_m64_dd_norm (asif_m64_dd_mul_d (asif_m64_log1p_ratio x) x)) := by
  have := of_dlt h (by decide)
  constructor <;> num64_range [asif_m64_dd_norm, asif_m64_dd_mul_d, asif_m64_log1p_ratio,
    asif_m64_ln_tail, asif_m64_two_prod, asif_m64_fast_two_sum]

/-! ### Arc tangent -/

/-- A quotient with a positive divisor, as `atan_core` and `atan_word` form it. -/
theorem dd_div (ha : In p.hi (within 0x4430000000000000)) (hb : In p.lo (within 0x4430000000000000))
    (hc : In q.hi (.num 0x3bc0000000000000 0x4430000000000000))
    (hd : In q.lo (within 0x4430000000000000)) :
    Pair 0x5500000000000000 (asif_m64_dd_div p q) := by
  constructor <;> num64_range [asif_m64_dd_div]

/-- The word that `atan_unit` takes its table index from. -/
theorem atan_index (h : FiniteDD q) :
    isNaN64 (dfma q.hi 0x4060000000000000#64 0x4338000000000000#64) = false := by
  have := In.of_finite h.hi
  num64_range

theorem atan_half_turns (h : Pair 0x4030000000000000 p) :
    FiniteDD (asif_m64_atan_half_turns p) := by
  have := h.hi
  have := h.lo
  constructor <;> num64_range [asif_m64_atan_half_turns, asif_m64_dd_mul, asif_m64_two_prod]

theorem atanpi_tiny {m : W64} (h : m.toNat < 2^53) : FiniteDD (asif_m64_dd_mul_d
    ⟨0x3fd45f306dc9c883#64, dneg 0x3c76b01ec5417056#64⟩ (i64d m)) := by
  have := In.of_nat (Nat.zero_le _) (Nat.le_sub_one_of_lt h)
  constructor <;> num64_range [asif_m64_dd_mul_d, asif_m64_two_prod]

/-! ### What needs the error bounds -/

/-- The quotient of the sine and the cosine in `tan_guess`. -/
def tanQuotient (x y : W64) (j : W) : Sdd :=
  asif_m64_dd_div (asif_m64_dd_norm (asif_m64_sine_core x y j))
    (asif_m64_dd_norm (asif_m64_sine_core (dneg x) (dneg y) (256#32 - j)))

theorem tan_guess_eq (x y : W64) (j : W) :
    asif_m64_tan_guess x y j = asif_m64_dd_near (tanQuotient x y j) 65#32 := rfl

/-- The arguments that `tanpi_guess` gives to `tan_guess`. -/
def tanpiQuotient (g : W64) : Sdd :=
  let n : W64 := drint (dmul g 0x4080000000000000#64)
  let d : W64 := dfma n (dneg 0x3f60000000000000#64) g
  let p : Sdd := asif_m64_two_prod d 0x400921fb54442d18#64
  tanQuotient p.hi (dfma d 0x3ca1a62633145c07#64 p.lo) (d2i32 n)

theorem tanpi_guess_eq (g : W64) :
    asif_m64_tanpi_guess g = asif_m64_dd_near (tanpiQuotient g) 65#32 := rfl

end Places

/-- Facts about the Lean sources that need more than magnitudes: these results are finite, for the
arguments for which the public functions compute them. `AsIfReal.Machine.places` proves it from the
error bounds of the formal proof. The bounds of the arguments are bounds of their codes. -/
structure Places : Prop where
  tan : ∀ u : W64, 0x3e40000000000000 ≤ u.toNat → u.toNat < 0x7ff0000000000000 →
    let t := asif_m64_quarter_turns 0#32 u
    Places.FiniteDD (Places.tanQuotient t.r.hi t.r.lo t.j)
  tanpi : ∀ g : W64, 0x3c30000000000000 ≤ g.toNat → g.toNat < 0x3fe0000000000000 →
    Places.FiniteDD (Places.tanpiQuotient g)
  sinh : ∀ a : W64, 0x3e50000000000000 ≤ a.toNat → a.toNat < 0x4044000000000000 →
    Places.FiniteDD (asif_m64_sinh_dd a)
  cosh : ∀ a : W64, 0x3e40000000000000 ≤ a.toNat → a.toNat < 0x4044000000000000 →
    Places.FiniteDD (asif_m64_cosh_dd a)
  tanh : ∀ a : W64, 0x3e40000000000000 ≤ a.toNat → a.toNat < 0x4034000000000000 →
    Places.FiniteDD (asif_m64_tanh_dd a)
  /-- The root in `atan_leg` is a divisor in `atan_core`. -/
  leg : ∀ v : W64, 0x3c80000000000000 ≤ v.toNat → v.toNat < 0x3ff0000000000000 →
    In (asif_m64_atan_leg v).hi (.num 0x3e30000000000000 0x4000000000000000) ∧
      In (asif_m64_atan_leg v).lo (Places.within 0x4000000000000000)
  asin : ∀ v : W64, 0x3db0000000000000 ≤ v.toNat → v.toNat < 0x3ff0000000000000 →
    Places.Pair 0x4030000000000000 (asif_m64_atan_core ⟨v, 0#64⟩ (asif_m64_atan_leg v) 0#32)
  acos : ∀ (v : W64) (left : W), 0x3c80000000000000 ≤ v.toNat → v.toNat < 0x3ff0000000000000 →
    left.toNat ≤ 1 →
    Places.Pair 0x4030000000000000 (asif_m64_atan_core (asif_m64_atan_leg v) ⟨v, 0#64⟩ left)
  atan : ∀ v : W64, 0x3db0000000000000 ≤ v.toNat → v.toNat < 0x4370000000000000 →
    Places.Pair 0x4030000000000000 (asif_m64_atan_word v)
  /-- `v` and `u` are the scaled operands of `atan2_angle`. -/
  atan2 : ∀ (v u : W64) (left : W), 0x3c10000000000000 ≤ v.toNat → v.toNat < 0x43d0000000000000 →
    0x3ff0000000000000 ≤ u.toNat → u.toNat < 0x4000000000000000 → left.toNat ≤ 1 →
    Places.Pair 0x4030000000000000 (asif_m64_atan_core ⟨v, 0#64⟩ ⟨u, 0#64⟩ left)
  /-- `b` and `a` are positive finite binary32 numbers. -/
  fast : ∀ b a left : W, 0 < b.toNat → b.toNat < 0x7f800000 → 0 < a.toNat →
    a.toNat < 0x7f800000 → left.toNat ≤ 1 →
    In (asif_m64_atan2_fast (f2d b) (f2d a) left) (Places.within 0x4030000000000000)

end AsIf.Machine
