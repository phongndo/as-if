import AsIf.GPU.PTX64.Math64.Exp
import AsIf.GPU.PTX64.Math64.Log
import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.PowCore

/-! The logarithm and the exponential of `pow` in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_pow_ln

theorem pow_ln {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_pow_ln Specs.asif_m64_pow_ln := by
  ptx_start asif_m64_pow_ln [] [m, e]
  obtain ⟨h0, h1⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  obtain ⟨t0, t1, t2⟩ := ln_cells (Math64.ln_row h0 h1)
  extract_lets k i r w l g c d h t low hi
  refine ⟨by ptx_aligned, by num64_range, by ptx_aligned, by num64_range, by ptx_aligned,
    by num64_range, ?_⟩
  have red := Math64.ln_reduce (e := e) h0 h1 t0 t1 t2
  dsimp only at red
  rw [dfma_comm (_ + 0x3fe0000000000000#64)] at red
  replace red : asif_m64_ln_reduce ⟨m, e⟩ = ⟨w, _, r⟩ := red
  rw [Math64.pow_ln_form red]
  clear red t0 t1 t2 this h0 h1
  subst hi low t h d c g l
  generalize dfma k _ (_ : W64) = v
  clear_value r w
  simp only [machine_float, and_self]

/-- The test for an infinity on the whole word. -/
theorem below_infinity (c : W64) :
    BitVec.ult (c >>> 52) 0x7ff#64 = BitVec.ult c 0x7ff0000000000000#64 := by
  have := Math64.ule_infinity c
  rw [BitVec.ule_eq_not_ult] at this
  exact (Bool.not_inj this).symm

ptx_lift asif_m64_pow_exp

theorem pow_exp {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_pow_exp Specs.asif_m64_pow_exp := by
  ptx_start asif_m64_pow_exp [exp_core h, dd_code h, dd_near h] [a, b]
  obtain ⟨ha, hb⟩ := hp
  obtain ⟨cut, fin⟩ := Math64.pow_exp_steps ha hb
  have i := cvt32 cut
  dsimp only
  rw [AsIf.Machine.lo_and, i, Math64.pow_exp_form, show lo 127#64 = 127#32 from rfl,
    show lo 66#64 = 66#32 from rfl]
  have f := fin (d2i32 (drint (dmul a 0x40671547652b82fe#64)) &&& 127#32)
  have c0 : 0 < (66#32).toNat := by decide
  have c1 : (66#32).toNat < 128 := by decide
  refine ⟨Math64.and_127 _, fun h => ?_, fun h => ?_⟩
  · rw [h, Bool.cond_true]
    exact ⟨⟨f.hi, f.lo, c0, c1, Math64.sar_7 _⟩, rfl, rfl, word_lt _⟩
  · rw [h, Bool.cond_false, BitVec.add_comm (up _ <<< 52), below_infinity]
    refine ⟨⟨f.hi, f.lo, c0, c1⟩, ?_⟩
    clear f fin i cut
    generalize asif_m64_exp_core _ _ _ = p
    cases p
    generalize asif_m64_dd_near _ _ = g
    generalize up _ <<< 52 = k
    exact ⟨rfl, rfl, word_lt _⟩

end AsIf.GPU.PTX64.Machine64
