import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.Exp

/-! The functions behind the exponentials in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

ptx_lift asif_m64_exp_core

/-- The table of `exp_core` in the module. -/
theorem ExpCore.table {j : W} (h : j.toNat < 128) :
    Lib.ASIF_M64_EXP2.chunk.get 8 (up j * 16#64) = get (get ASIF_M64_EXP2 j) 0#32 ∧
      Lib.ASIF_M64_EXP2.chunk.get 8 (up j * 16#64 + 8#64) = get (get ASIF_M64_EXP2 j) 1#32 :=
  Math64.word_below (P := fun j =>
    Lib.ASIF_M64_EXP2.chunk.get 8 (up j * 16#64) = get (get ASIF_M64_EXP2 j) 0#32 ∧
      Lib.ASIF_M64_EXP2.chunk.get 8 (up j * 16#64 + 8#64) = get (get ASIF_M64_EXP2 j) 1#32)
    (by decide +kernel) h

theorem exp_core {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_exp_core Specs.asif_m64_exp_core := by
  ptx_start asif_m64_exp_core [] [a, b, j]
  have h : (lo j).toNat < 128 := hp
  have := In.of_nat32 (Nat.zero_le _) (Nat.le_sub_one_of_lt h)
  obtain ⟨t0, t1⟩ := ExpCore.table h
  refine ⟨by ptx_aligned, by num64_range, ?_⟩
  extract_lets
  refine ⟨by ptx_aligned, by num64_range, ?_⟩
  extract_lets
  simp +zetaDelta only [t0, t1, asif_m64_exp_core, asif_m64_two_prod, asif_m64_fast_two_sum]
  simp only [machine_simp, machine_float]

end AsIf.GPU.PTX64.Machine64
