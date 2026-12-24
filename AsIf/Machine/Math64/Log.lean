import AsIf.Machine.Arith
import AsIf.Machine.Convert
import AsIf.Machine.Float
import AsIf.Machine.InRom
import AsIf.Machine.Places
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Shared
import AsIf.Math64.DefinedLogRound
import AsIf.Math64.Source.Log
import AsIf.Math64.Source.Log2
import AsIf.Math64.Source.Log10

/-!
The contracts of the functions behind the logarithms, for any registers, and what their proofs on
both machines share. The public functions have the contract `unary` of `Public.lean`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_ln(n)` for a significand of 53 bits and every exponent. -/
def ln (c : Call) : Callee where
  call := c
  pre
    | [m, _] => 2^52 ≤ m.toNat ∧ m.toNat < 2^53
    | _ => False
  f
    | 0, [m, e] => (asif_m64_ln ⟨m, e⟩).hi
    | 1, [m, e] => (asif_m64_ln ⟨m, e⟩).lo
    | _, _ => 0#64

/-- `asif_m64_log_dd(s)`. -/
def log_dd (c : Call) : Callee where
  call := c
  f
    | 0, [h, l] => (asif_m64_log_dd ⟨h, l⟩).hi
    | 1, [h, l] => (asif_m64_log_dd ⟨h, l⟩).lo
    | _, _ => 0#64

/-- `asif_m64_log_special(u)`. -/
def log_special (c : Call) : Callee where
  call := c
  f
    | 0, [u] => asif_m64_log_special u
    | _, _ => 0#64

/-- `asif_m64_log_exact(hi, lo, n, mb, eb)` for a significand `n` from `normalize`, and a mantissa
of the base with 58 bits or the zero that stands for e. These are the hypotheses of
`Defined.log_exact_defined`. -/
noncomputable def log_exact (c : Call) : Callee where
  call := c
  pre
    | [h, l, m, e, mb, eb] => (2^52 ≤ m.toNat ∧ m.toNat < 2^53) ∧ (mb = 0#64 ∨ Mantissa mb) ∧
      Ends fun n => asif_m64_log_exact n h l ⟨m, e⟩ mb (lo eb)
    | _ => False
  f
    | 0, [h, l, m, e, mb, eb] => limit fun n => asif_m64_log_exact n h l ⟨m, e⟩ mb (lo eb)
    | _, _ => 0#64

theorem i2d_64 (a : W64) : (Un.i2d 64).eval a = i64d a := by
  unfold Un.eval; dsimp only; rw [BitVec.setWidth_eq]; rfl

/-! ### `ln` -/

/-- The row of the table. -/
theorem ln_row {m : W64} (h0 : 2^52 ≤ m.toNat) (h1 : m.toNat < 2^53) :
    ((m - 0x10000000000000#64) >>> 45).toNat < 128 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
    show (0x10000000000000#64).toNat = 2^52 from rfl]
  omega

theorem ln_sum (m : W64) :
    (m - 0x10000000000000#64) + 0xa000000000000#64 = m - 0x6000000000000#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (m + ·) (by decide)

/-- The significand between 3/4 and 3/2, as a word. -/
theorem ln_word {m : W64} (h0 : 2^52 ≤ m.toNat) (h1 : m.toNat < 2^53) :
    ((1023#64 - ((m - 0x10000000000000#64) + 0xa000000000000#64) >>> 52) <<< 52) +
      (m - 0x10000000000000#64) =
    m - ((m - 0x6000000000000#64) &&& 0xfff0000000000000#64) + 0x3fe0000000000000#64 := by
  have q : ((m - 0x6000000000000#64) >>> 52).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
      show (0x6000000000000#64).toNat = 0x6000000000000 from rfl]
    omega
  rw [ln_sum, show (0xfff0000000000000#64) = BitVec.allOnes 64 <<< 52 by decide,
    ← BitVec.shiftLeft_ushiftRight]
  have key : ∀ k < 2, (1023#64 - BitVec.ofNat 64 k) <<< 52 + -0x10000000000000#64 =
      -(BitVec.ofNat 64 k <<< 52) + 0x3fe0000000000000#64 := by decide
  have := key _ q
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  generalize (m - 0x6000000000000#64) >>> 52 = k at *
  rw [BitVec.sub_eq_add_neg m, BitVec.sub_eq_add_neg m, BitVec.add_comm m (-_),
    ← BitVec.add_assoc, this, BitVec.add_comm _ m, BitVec.add_assoc]

/-- The words that `ln_reduce` computes, with the operations of both machines. -/
theorem ln_reduce {m e t0 t1 t2 : W64} (h0 : 2^52 ≤ m.toNat) (h1 : m.toNat < 2^53)
    (e0 : t0 = get (get ASIF_M64_LN_CELLS ((m - 0x10000000000000#64) >>> 45)) 0#32)
    (e1 : t1 = get (get ASIF_M64_LN_CELLS ((m - 0x10000000000000#64) >>> 45)) 1#32)
    (e2 : t2 = get (get ASIF_M64_LN_CELLS ((m - 0x10000000000000#64) >>> 45)) 2#32) :
    let k := (Un.i2d 64).eval (e + (m - 0x6000000000000#64) >>> 52 - 0x432#64)
    asif_m64_ln_reduce ⟨m, e⟩ = ⟨dfma k 0x3fe62e42fefa3800#64 t1, dfma k 0x3d2ef35793c76730#64 t2,
      dfma (m - ((m - 0x6000000000000#64) &&& 0xfff0000000000000#64) + 0x3fe0000000000000#64) t0
        0xbff0000000000000#64⟩ := by
  dsimp only
  rw [e0, e1, e2, i2d_64, ← ln_word h0 h1, dfma_comm ((1023#64 - _) <<< 52 + _), ← ln_sum]
  rfl

/-! A product with -1/2, where the source has the opposite of a product with 1/2. The two words can
differ in the sign of a NaN, and an operation does not see that. -/

theorem see_half (y : W64) :
    see (dmul y 0xbfe0000000000000#64) = see (dneg (dmul y 0x3fe0000000000000#64)) := by
  rw [dmul_comm y, dmul_comm y, ← see_dmul_dneg]
  rfl

theorem dadd_half (x y : W64) : dadd x (dneg (dmul y 0x3fe0000000000000#64)) =
    dadd x (dmul y 0xbfe0000000000000#64) := (dadd_see x (see_half y)).2.symm

theorem dsub_half (x y : W64) : dsub x (dmul y 0x3fe0000000000000#64) =
    dadd x (dmul y 0xbfe0000000000000#64) := dadd_half x y

theorem half_dsub (x y : W64) : dsub (dneg (dmul y 0x3fe0000000000000#64)) x =
    dsub (dmul y 0xbfe0000000000000#64) x := (dadd_see (dneg x) (see_half y)).1.symm

/-- The rest of `ln` after the table, with the operations of both machines. -/
theorem ln_form {n : Sscaled} {r w v : W64} (red : asif_m64_ln_reduce n = ⟨w, v, r⟩) :
    let p := dmul r r
    let h := dmul p 0xbfe0000000000000#64
    let s := dadd (dadd r w) h
    let t := dfma (dfma (dmul p p)
        (dfma p (dfma r 0xbfb999999999999a#64 0x3fbc71c71c71c71c#64)
          (dfma r 0xbfc0000000000000#64 0x3fc2492492492492#64))
        (dfma p (dfma r 0xbfc5555555555555#64 0x3fc999999999999a#64)
          (dfma r 0xbfd0000000000000#64 0x3fd5555555555555#64)))
      (dmul r p)
      (dadd (dadd v (dmul (dfma r r (dneg p)) 0xbfe0000000000000#64))
        (dadd (dsub r (dsub (dadd r w) w)) (dsub h (dsub s (dadd r w)))))
    asif_m64_ln n = ⟨dadd s t, dsub t (dsub (dadd s t) s)⟩ := by
  simp only [asif_m64_ln, red, asif_m64_ln_tail, asif_m64_two_prod, asif_m64_fast_two_sum,
    dadd_half, dsub_half, half_dsub]
  simp only [machine_float]

/-! ### `log_special` -/

/-- A word without its sign is 0. -/
theorem shl_one_zero (u : W64) : (u <<< 1 == 0#64) = (u &&& 0x7fffffffffffffff#64 == 0#64) := by
  have e : (u &&& 0x7fffffffffffffff#64).toNat = u.toNat % 2^63 := Range.abs_toNat u
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, e,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

end AsIf.Machine.Math64
