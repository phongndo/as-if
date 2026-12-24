import AsIf.Math64.Fmod
import AsIf.Math64.Definedness
import AsIf.Math64.Defined.Fmod

/-!
C defines every operation that `fmod` of `kernels/math64/fmod.h` executes, for every pair of words.
No divisor is 0, no shift is too long, and `clzll` never gets a 0.
-/

namespace AsIf.Math64

namespace DefinedFmod
open Definedness AsIf.Dyadic

theorem wide_mod {m s n : W64} (hs : s.toNat < 128) (hn : 0 < n.toNat) :
    asif_m64_wide_mod_defined m s n = true := by
  have n0 : n ≠ 0#64 := by
    rintro rfl
    exact Nat.lt_irrefl _ hn
  have n1 : BitVec.setWidth 128 n ≠ 0#128 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [toNat_widen] at this
    exact Nat.ne_of_gt hn this
  unfold asif_m64_wide_mod_defined
  rw [show BitVec.ult s 12#64 = decide (s.toNat < 12) from BitVec.ult_eq_decide ..]
  by_cases c : s.toNat < 12
  · rw [decide_eq_true c, Bool.cond_true, blt_iff.mpr (by omega), bne_iff_ne.mpr n0]
    rfl
  · rw [decide_eq_false c, Bool.cond_false, blt_iff.mpr hs, bne_iff_ne.mpr n1]
    rfl

/-- The result of one step is below the divisor, for any arguments. -/
theorem wide_mod_lt {m s n : W64} (hn : 0 < n.toNat) :
    (asif_m64_wide_mod m s n).toNat < n.toNat := by
  unfold asif_m64_wide_mod urem
  cases BitVec.ult s 12#64
  · rw [Bool.cond_false, BitVec.toNat_setWidth, BitVec.toNat_umod, toNat_widen]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ hn)
  · rw [Bool.cond_true, BitVec.toNat_umod]
    exact Nat.mod_lt _ hn

theorem exact_code {m j : W64} (h0 : m ≠ 0#64) (hm : m.toNat < 2^53) :
    asif_m64_exact_code_defined m j = true := by
  have hz : (BitVec.signExtend 64 (clzll m) - 11#64).toNat = 52 - m.toNat.log2 := by
    have : m.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
    have : m.toNat.log2 < 53 := (Nat.log2_lt this).mpr hm
    rw [BitVec.toNat_sub, Parts.zeros_eq, show (11#64).toNat = 11 from rfl]
    omega
  unfold asif_m64_exact_code_defined
  dsimp only
  generalize BitVec.signExtend 64 (clzll m) - 11#64 = z at hz
  rw [bne_iff_ne.mpr h0, Bool.true_and, show BitVec.ult j z = decide (j.toNat < z.toNat) from
    BitVec.ult_eq_decide ..]
  by_cases c : j.toNat < z.toNat
  · rw [decide_eq_true c, Bool.cond_true, blt_iff]; omega
  · rw [decide_eq_false c, Bool.cond_false, blt_iff]; omega

end DefinedFmod
open DefinedFmod

/-- **`as_if_fmod_cr` executes no undefined operation**, for every pair of words. -/
theorem as_if_fmod_cr_is_defined (x y : W64) : as_if_fmod_cr_defined x y = true := by
  unfold as_if_fmod_cr_defined
  dsimp only
  generalize y &&& 0x7fffffffffffffff#64 = b
  generalize x &&& 0x7fffffffffffffff#64 = a
  cases BitVec.ult a b && BitVec.ule b 0x7ff0000000000000#64
  · cases c : (BitVec.ule 0x7ff0000000000000#64 a || BitVec.ult 0x7ff0000000000000#64 b) ||
      b == 0#64
    · -- The divisor is the significand of a finite number other than 0.
      obtain ⟨n, j, e, hn, -⟩ := Parts.parts b
      have hb : 0 < n.toNat ∧ n.toNat < 2^53 := by
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at c
        have b0 : b.toNat ≠ 0 := fun e => c.2 (BitVec.eq_of_toNat_eq e)
        have top := c.1.2
        rw [show BitVec.ult 0x7ff0000000000000#64 b = decide (0x7ff0000000000000 < b.toNat) from
          BitVec.ult_eq_decide .., decide_eq_false_iff_not] at top
        rw [hn]
        unfold AsIf.Dyadic.mant
        rw [show Widen.D.n = 2^52 from rfl]
        split <;> omega
      rw [e]
      generalize cond ((a >>> 52) != 0#64) _ _ = p
      obtain ⟨m, i⟩ := p
      have r : (urem (i - j) 64#64).toNat < 128 := by
        rw [show (urem (i - j) 64#64).toNat = (i - j).toNat % 64 from BitVec.toNat_umod]
        exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      simp only [Bool.cond_false, wide_mod r hb.1, wide_mod (s := 64#64) (by decide) hb.1,
        Bool.true_and]
      rw [loopD_true (fun _ => True) trivial fun _ _ _ _ => ⟨rfl, trivial⟩, Bool.true_and]
      generalize loop _ _ m = t
      have lt := wide_mod_lt (m := t) (s := urem (i - j) 64#64) hb.1
      generalize asif_m64_wide_mod t (urem (i - j) 64#64) n = u at lt
      cases z : (u == 0#64)
      · exact exact_code (beq_eq_false_iff_ne.mp z) (Nat.lt_trans lt hb.2)
      · rfl
    · rfl
  · rfl

end AsIf.Math64
