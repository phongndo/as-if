import AsIf.Machine.InRange
import AsIf.Math64.Source.Cbrt
import AsIf.Math64.Source.Rsqrt
import AsIf.Math64.Source.Hypot
import AsIf.Math64.Source.Fmodf
import AsIf.Math64.Source.TrigTurn
import AsIf.Math64.Source.TrigReduce
import AsIf.Math64.Source.TanCore
import AsIf.Math64.Source.Tanpi
import AsIf.Math64.Source.Expm1Core
import AsIf.Math64.Source.PowerRound
import AsIf.Math64.Source.PowCore
import AsIf.Math64.Source.Powf
import AsIf.Math64.Source.Exp
import AsIf.Math64.Source.Exp2
import AsIf.Math64.Source.Exp10
import AsIf.Math64.Source.HyperNear
import AsIf.Math64.Source.Log1p

/-!
The places in `kernels/math64` where the bits of a computed number count, and why it is no NaN
there. Everything here follows from the magnitudes of the numbers alone. The conditions are those
that the callers can give. A theorem says what holds for the expression in the Lean source, with the
names of the source.

`Pair k p` says that both parts of `p` are numbers with a code of at most `k`, without the sign.
`finite k` turns it into what `dd_code`, `dd_near`, `sine_round` and `power_round` ask for.
-/

namespace AsIf.Machine.Places

open AsIf.Math64 Range

/-- The numbers with a code of at most `k` without the sign. -/
def within (k : Nat) : Abs := .num (-(k : Int)) k

structure Pair (k : Nat) (p : Sdd) : Prop where
  hi : In p.hi (within k)
  lo : In p.lo (within k)

structure FiniteDD (p : Sdd) : Prop where
  hi : Float64.finite p.hi
  lo : Float64.finite p.lo

variable {m n r d g x y t : W64} {p q : Sdd} {k : Nat}

theorem Pair.finite (h : Pair k p) (hk : Nat.blt k 0x7ff0000000000000 = true) : FiniteDD p := by
  have e : (Abs.inner (within k)).isSome = true := by
    have := Nat.blt_eq.mp hk
    unfold Abs.inner within Abs.nums
    dsimp only
    rw [leb_iff.mpr (by change (1 - 0x7ff0000000000000 : Int) ≤ _; omega),
      leb_iff.mpr (by change _ ≤ (0x7ff0000000000000 - 1 : Int); omega)]
    rfl
  exact ⟨@In.finite _ _ h.hi e, @In.finite _ _ h.lo e⟩

theorem FiniteDD.pair (h : FiniteDD p) : Pair 0x7fefffffffffffff p := by
  have (w : W64) (h : Float64.finite w) : In w (within 0x7fefffffffffffff) := by
    have := In.of_finite h
    in_range
  exact ⟨this _ h.hi, this _ h.lo⟩

/-- From a comparison of the number without its sign. -/
theorem In.of_abs (h : (dabs x).toNat ≤ k) (hk : Nat.ble k 0x7ff0000000000000 = true) :
    In x (within k) := by
  have := key_abs x
  rw [abs_toNat] at h
  have := Nat.ble_eq.mp hk
  refine .of_key (nan_iff.mpr ?_) ?_ ?_
  · change (-0x7ff0000000000000 : Int) ≤ _ ∧ _ ≤ (0x7ff0000000000000 : Int); omega
  · change -(k : Int) ≤ _; omega
  · change _ ≤ (k : Int); omega

/-! ### Roots -/

/-- The last fused product of `cbrt_guess`, before the exponent is taken off. -/
theorem cbrt_guess (h0 : 2^52 ≤ m.toNat) (h1 : m.toNat < 2^53) (hr : r.toNat ≤ 2) :
    isNaN64 (asif_m64_cbrt_guess m r + 0x3fe0000000000000#64) = false := by
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) hr
  unfold asif_m64_cbrt_guess
  rw [BitVec.sub_add_cancel]
  num64_range

theorem rsqrt_guess (h0 : 2^52 ≤ m.toNat) (h1 : m.toNat < 2^53) (hr : r.toNat ≤ 1) :
    isNaN64 (asif_m64_rsqrt_guess m r + 0x3fd0000000000000#64) = false := by
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) hr
  unfold asif_m64_rsqrt_guess
  rw [BitVec.sub_add_cancel]
  num64_range

/-- The corrected root of `hypot_guess`. -/
def hypotRoot (m n d : W64) : W64 :=
  let a : W64 := u64d m
  let b : W64 := dmul (u64d n) ((1023#64 - d) <<< 52)
  let h : W64 := dmul a a
  let l : W64 := dmul b b
  let s : W64 := dadd h l
  let e : W64 := dadd (dadd (dsub h s) l) (dadd (dfma a a (dneg h)) (dfma b b (dneg l)))
  let r : W64 := dsqrt s
  dadd r (dmul (dadd (dfma (dneg r) r s) e) (ddiv 0x3fe0000000000000#64 r))

theorem hypot_guess_eq (m n d g : W64) : asif_m64_hypot_guess m n d g =
    cond (dlt (hypotRoot m n d) 0x4330000000000000#64)
      (dadd (hypotRoot m n d) 0x4330000000000000#64 - 0x4330000000000000#64)
      (hypotRoot m n d - ((0x432#64 + g) <<< 52)) := rfl

/-- `hypot_guess` reads the bits of its root, or of the root plus `2^52`. For `m = n = 0` the root
is a NaN. -/
theorem hypot_guess (h0 : 1 ≤ m.toNat) (h1 : m.toNat < 2^53) (hn : n.toNat < 2^53)
    (hd : d.toNat ≤ 26) : isNaN64 (hypotRoot m n d) = false ∧
      isNaN64 (dadd (hypotRoot m n d) 0x4330000000000000#64) = false := by
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) (Nat.le_sub_one_of_lt hn)
  have := In.of_nat (Nat.zero_le _) hd
  unfold hypotRoot
  constructor <;> num64_range

/-- The remainder of `fmodf` before its conversion to binary32. -/
theorem fmodf_result {j : W} (h : m.toNat < 2^24) (hj : j.toNat ≤ 253) :
    isNaN32 (d2f (dmul (u64d m) ((BitVec.setWidth 64 (j + 874#32)) <<< 52))) = false := by
  have := In.of_nat (Nat.zero_le _) (Nat.le_sub_one_of_lt h)
  have := In.of_nat32 (Nat.zero_le _) hj
  num64_range

/-! ### Roundings of a pair -/

/-- `s.hi` in `dd_code`, `sine_hard`, `power_hard`. -/
theorem sum (h : FiniteDD p) : isNaN64 (asif_m64_fast_two_sum p.hi p.lo).hi = false := by
  have := In.of_finite h.hi
  have := In.of_finite h.lo
  num64_range [asif_m64_fast_two_sum]

/-- `u` and `d` in `sine_round`. -/
theorem sine_round (h : FiniteDD p) :
    let e := dmul p.hi 0x3bd0000000000000#64
    isNaN64 (dadd p.hi (dadd p.lo e)) = false ∧ isNaN64 (dadd p.hi (dsub p.lo e)) = false := by
  have := In.of_finite h.hi
  have := In.of_finite h.lo
  constructor <;> num64_range

/-- `u` and `d` in `dd_near`, where `bits` is at most 1023. -/
theorem dd_near {bits : W} (h : FiniteDD p) (hb : bits.toNat ≤ 1023) :
    let e := dmul p.hi (BitVec.setWidth 64 (1023#32 - bits) <<< 52)
    isNaN64 (dadd p.hi (dadd p.lo e)) = false ∧ isNaN64 (dadd p.hi (dsub p.lo e)) = false := by
  have := In.of_finite h.hi
  have := In.of_finite h.lo
  have := In.of_nat32 (Nat.zero_le _) hb
  constructor <;> num64_range

/-- `u` and `d` in `power_round`. -/
theorem power_round (h : FiniteDD p) :
    isNaN64 (dadd p.hi (dadd p.lo 0x3ba5000000000000#64)) = false ∧
      isNaN64 (dadd p.hi (dsub p.lo 0x3ba5000000000000#64)) = false := by
  have := In.of_finite h.hi
  have := In.of_finite h.lo
  constructor <;> num64_range

/-! ### Exponentials -/

/-- `exp_core` for every table index. -/
theorem exp_core {a b : W64} (j : W) (h : In a (within 0x40d0000000000000))
    (g : In b (within 0x40d0000000000000)) : Pair 0x4600000000000000 (asif_m64_exp_core a b j) := by
  constructor <;> num64_range [asif_m64_exp_core, asif_m64_two_prod, asif_m64_fast_two_sum]

/-- The number of steps `ln 2/128`, and the rest, in `exp_parts` and `exp`. -/
theorem exp_steps (h : In x (within 0x4087500000000000)) :
    let k := drint (dmul x 0x40671547652b82fe#64)
    Cuts 32 k ∧ Pair 0x40d0000000000000 (asif_m64_fast_two_sum
      (dsub x (dmul k 0x3f762e42fefa0000#64)) (dmul k (dneg 0x3d0cf79abc9e3b3a#64))) := by
  refine ⟨?_, ?_, ?_⟩ <;> num64_range [asif_m64_fast_two_sum]

theorem exp_parts (h : In x (within 0x4087500000000000)) :
    Pair 0x4600000000000000 (asif_m64_exp_parts x).p :=
  have h := (exp_steps h).2
  exp_core _ h.hi h.lo

theorem exp2_steps (h : In x (within 0x4090cc0000000000)) :
    let k := drint (dmul x 0x4060000000000000#64)
    let r := dsub x (dmul k 0x3f80000000000000#64)
    let rh := dmul r 0x3fe62e42fefa39ef#64
    Cuts 32 k ∧ Pair 0x40d0000000000000
      ⟨rh, dadd (dfma r 0x3fe62e42fefa39ef#64 (dneg rh)) (dmul r 0x3c7abc9e3b39803f#64)⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> num64_range

theorem exp10_steps (h : In x (within 0x4074400000000000)) :
    let k := drint (dmul x 0x407a934f0979a371#64)
    let d := dsub x (dmul k 0x3f63441350a00000#64)
    let a := asif_m64_two_prod d 0x40026bb1bbb55516#64
    let low := dfma k 0x3d2348e4c44056f6#64 (dfma d (dneg 0x3caf48ad494ea3e9#64) a.lo)
    Cuts 32 k ∧ Pair 0x40d0000000000000 (asif_m64_fast_two_sum a.hi low) := by
  refine ⟨?_, ?_, ?_⟩ <;> num64_range [asif_m64_fast_two_sum, asif_m64_two_prod]

/-- `pow_exp` for `|t.hi| <= 746`. -/
theorem pow_steps {t : Sdd} (h : In t.hi (within 0x4087500000000000))
    (g : In t.lo (within 0x4087500000000000)) :
    let k := drint (dmul t.hi 0x40671547652b82fe#64)
    Cuts 32 k ∧ Pair 0x40d0000000000000 (asif_m64_fast_two_sum
      (dsub t.hi (dmul k 0x3f762e42fefa0000#64)) (dfma k (dneg 0x3d0cf79abc9e3b3a#64) t.lo)) := by
  refine ⟨?_, ?_, ?_⟩ <;> num64_range [asif_m64_fast_two_sum]

/-- `exp_near`, the exponential of `powf`: the steps, and the result. -/
theorem exp_near (h : In t (within 0x405a000000000000)) :
    Cuts 32 (drint (dmul t 0x40671547652b82fe#64)) := by num64_range

theorem expm1_core (h : In x (within 0x4087500000000000)) :
    Pair 0x7f00000000000000 (asif_m64_expm1_ratio x) := by
  constructor <;> num64_range [asif_m64_expm1_ratio, asif_m64_two_prod, asif_m64_fast_two_sum]

/-! ### Trigonometric functions -/

/-- `sine_core` for every table index. -/
theorem sine_core {a b : W64} (j : W) (h : In a (within 0x40d0000000000000))
    (g : In b (within 0x40d0000000000000)) :
    Pair 0x4600000000000000 (asif_m64_sine_core a b j) := by
  constructor <;> num64_range [asif_m64_sine_core, asif_m64_two_prod, asif_m64_fast_two_sum]

/-- The rest that `quarter_turns` gives, for every argument. -/
theorem quarter_turns (cosine : W) (u : W64) :
    Pair 0x40d0000000000000 (asif_m64_quarter_turns cosine u).r := by
  constructor <;> num64_range [asif_m64_quarter_turns, asif_m64_two_prod, asif_m64_fast_two_sum]

/-- The conversion in `sinpi_guess` and `tanpi_guess`. -/
theorem turn_steps (h : In g (.num 0 0x3fe0000000000000)) :
    Cuts 32 (drint (dmul g 0x4080000000000000#64)) ∧
      In (up (d2i32 (drint (dmul g 0x4080000000000000#64)))) (.word 0 256) := by
  constructor <;> num64_range

theorem sinpi_core (cosine : W) (h : In g (.num 0 0x3fe0000000000000)) :
    let n := drint (dmul g 0x4080000000000000#64)
    let r := dfma n (dneg 0x3f60000000000000#64) g
    let d := cond (cosine != 0#32) (dneg r) r
    let p := asif_m64_two_prod d 0x400921fb54442d18#64
    Pair 0x40d0000000000000 ⟨p.hi, dfma d 0x3ca1a62633145c07#64 p.lo⟩ := by
  constructor <;> num64_range [asif_m64_two_prod]

theorem sinpi_tiny (h : In g (.num 0 0x3fe0000000000000)) :
    let t := dmul g 0x7e70000000000000#64
    let p := asif_m64_two_prod t 0x400921fb54442d18#64
    FiniteDD ⟨p.hi, dfma t 0x3ca1a62633145c07#64 p.lo⟩ := by
  constructor <;> num64_range [asif_m64_two_prod]

/-! ### Logarithms -/

/-- `ln` for a significand from `normalize` and every exponent. -/
theorem ln {n : Sscaled} (h0 : 2^52 ≤ n.m.toNat) (h1 : n.m.toNat < 2^53) :
    Pair 0x4600000000000000 (asif_m64_ln n) := by
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  constructor <;> num64_range [asif_m64_ln, asif_m64_ln_reduce, asif_m64_ln_tail, asif_m64_two_prod,
    asif_m64_fast_two_sum]

theorem pow_ln {n : Sscaled} (h0 : 2^52 ≤ n.m.toNat) (h1 : n.m.toNat < 2^53) :
    Pair 0x4600000000000000 (asif_m64_pow_ln n) := by
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  constructor <;> num64_range [asif_m64_pow_ln, asif_m64_ln_reduce, asif_m64_pow_tail,
    asif_m64_dd_mul, asif_m64_two_prod, asif_m64_fast_two_sum]

end AsIf.Machine.Places
