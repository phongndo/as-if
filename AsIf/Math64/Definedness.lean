import AsIf.Math64.Wide
import AsIf.Math64.Fmodf
import AsIf.Math64.Defined.Cbrt
import AsIf.Math64.Defined.Rsqrt
import AsIf.Math64.Defined.Fmaf
import AsIf.Math64.Defined.Hypotf
import AsIf.Math64.Defined.Fmodf

/-!
C defines every operation that `cbrt`, `rsqrt`, `fmaf`, `hypotf` and `fmodf` of `kernels/math64`
execute, for every argument.
`tests/oracle/lean_defined64.py` writes the conditions in `Defined`, from the same syntax tree as
the definitions in `Source`, and says which operations it knows. That its list is complete is not a
theorem. The program must round to nearest, as everywhere here.

The compiler must follow Annex F of C11 (IEC 60559). Without that annex C11 leaves undefined a
conversion of a `double` outside the range of `float`, a quotient by the floating-point number 0, and
results that are no number: 0/0, inf - inf, 0 * inf and operations on a NaN. The conditions do not
name these operations. `fmaf` and `hypotf` execute no others that need a condition, so theirs is
`true`.
-/

namespace AsIf.Math64

namespace Definedness

theorem blt_iff {a b : Nat} : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

/-- `asif_m64_normalize` needs a word other than 0, for `clzll` and for the shift. -/
theorem normalize {u : W64} (h0 : 0 < u.toNat) : asif_m64_normalize_defined u = true := by
  unfold asif_m64_normalize_defined
  dsimp only
  cases z : (u >>> 52 == 0#64)
  · rfl
  have small : u.toNat < 2^52 := by
    have e := congrArg BitVec.toNat (beq_iff_eq.mp z)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl] at e
    omega
  have l3 : u.toNat.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr small
  have c := clzll_eq u
  have i : (BitVec.signExtend 64 (clzll u)).toNat = 63 - u.toNat.log2 := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega), BitVec.toNat_setWidth, c]
    omega
  have s : (BitVec.signExtend 64 (clzll u) - 11#64).toNat < 64 := by
    rw [BitVec.toNat_sub, i]
    change (2^64 - 11 + (63 - u.toNat.log2)) % 2^64 < 64
    omega
  have n : (u != 0#64) = true := by
    rw [bne_iff_ne]
    intro e
    rw [e] at h0
    exact absurd h0 (by decide)
  rw [n, blt_iff.mpr s]
  rfl

/-- What passes the test for zeros, infinities and NaNs is not 0. -/
theorem positive {u : W64} (h : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64) = false) :
    0 < u.toNat := by
  have := mt (special_iff u).mpr (by rw [h]; decide)
  omega

theorem shift_mod {m n : W64} {s : W} (hs : s.toNat < 64) (hn : n.toNat ≠ 0) :
    asif_m64_shift_mod_defined m s n = true := by
  unfold asif_m64_shift_mod_defined
  rw [blt_iff.mpr hs, Bool.true_and, bne_iff_ne]
  intro e
  exact hn (by rw [e]; rfl)

/-- The significand that `fmodf` divides by is 0 only for a zero. -/
theorem significand {b : W} (h : b.toNat < 2^31) (h0 : b.toNat ≠ 0) :
    ∃ n : W64, ∃ j : W,
      (cond ((b >>> 23) != 0#32)
        ((BitVec.setWidth 64 (b &&& 0x7fffff#32)) + 0x800000#64, (b >>> 23) - 1#32)
        (BitVec.setWidth 64 (b &&& 0x7fffff#32), b >>> 23)) = (n, j) ∧ n.toNat ≠ 0 := by
  obtain ⟨n, j, e, hn, -⟩ := Fmodf.parts h
  refine ⟨n, j, e, ?_⟩
  rw [hn]
  unfold AsIf.Dyadic.mant
  rw [show Widen.S.n = 2^23 from rfl]
  split <;> omega

end Definedness
open Definedness

/-- **`as_if_cbrt_cr` executes no undefined operation**, for every word. -/
theorem as_if_cbrt_cr_is_defined (x : W64) : as_if_cbrt_cr_defined x = true := by
  unfold as_if_cbrt_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  cases c : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64)
  · generalize asif_m64_normalize u = n
    have r : (urem n.e 3#64).toNat < 3 := by
      rw [show (urem n.e 3#64).toNat = n.e.toNat % 3 from BitVec.toNat_umod]
      exact Nat.mod_lt _ (by decide)
    have g : asif_m64_cbrt_guess_defined n.m (urem n.e 3#64) = true := blt_iff.mpr r
    rw [normalize (positive c), blt_iff.mpr (Nat.lt_trans r (by decide)), g]
    rfl
  · rfl

/-- **`as_if_rsqrt_cr` executes no undefined operation**, for every word. -/
theorem as_if_rsqrt_cr_is_defined (x : W64) : as_if_rsqrt_cr_defined x = true := by
  unfold as_if_rsqrt_cr_defined
  dsimp only
  cases c : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64)
  · generalize asif_m64_normalize x = n
    have r : (urem n.e 2#64).toNat < 2 := by
      rw [show (urem n.e 2#64).toNat = n.e.toNat % 2 from BitVec.toNat_umod]
      exact Nat.mod_lt _ (by decide)
    rw [normalize (positive c), blt_iff.mpr (Nat.lt_trans r (by decide))]
    rfl
  · rfl

/-- **`as_if_fmodf_cr` executes no undefined operation**, for every pair of words. -/
theorem as_if_fmodf_cr_is_defined (x y : W) : as_if_fmodf_cr_defined x y = true := by
  unfold as_if_fmodf_cr_defined
  dsimp only
  have lb : (y &&& 0x7fffffff#32).toNat < 2^31 := by
    rw [Fmodf.and_low]
    exact Nat.mod_lt _ (by decide)
  generalize y &&& 0x7fffffff#32 = b at lb
  generalize x &&& 0x7fffffff#32 = a
  cases BitVec.ult a b && BitVec.ule b 0x7f800000#32
  · cases c : (BitVec.ule 0x7f800000#32 a || BitVec.ult 0x7f800000#32 b) || b == 0#32
    · have h0 : b.toNat ≠ 0 := by
        intro e
        rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at c
        exact c.2 (BitVec.eq_of_toNat_eq e)
      obtain ⟨n, j, e, hn⟩ := significand lb h0
      rw [e]
      generalize cond ((a >>> 23) != 0#32) _ _ = p
      obtain ⟨m, i⟩ := p
      have r : (urem (i - j) 40#32).toNat < 64 := by
        rw [show (urem (i - j) 40#32).toNat = (i - j).toNat % 40 from BitVec.toNat_umod]
        exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      simp only [Bool.cond_false, shift_mod r hn, shift_mod (s := 40#32) (by decide) hn,
        Bool.and_true]
      exact loopD_true (fun _ => True) trivial fun _ _ _ _ => ⟨rfl, trivial⟩
    · rfl
  · rfl

/-- **`as_if_fmaf_cr` executes no undefined operation**, for all words, under Annex F. -/
theorem as_if_fmaf_cr_is_defined (x y z : W) : as_if_fmaf_cr_defined x y z = true := rfl

/-- **`as_if_hypotf_cr` executes no undefined operation**, for all words, under Annex F. -/
theorem as_if_hypotf_cr_is_defined (x y : W) : as_if_hypotf_cr_defined x y = true := rfl

end AsIf.Math64
