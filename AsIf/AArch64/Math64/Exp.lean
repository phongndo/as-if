import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Exp

/-! The functions behind the exponentials in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

lift_program ExpCore (A64.cfg []) Calls64.asif_m64_exp_core 100

/-- The table of `exp_core` in the image. -/
theorem ExpCore.table {j : W} (h : j.toNat < 128) :
    A64.rodata.get 8 (up j <<< 4 + 0xb2d8#64) = get (get ASIF_M64_EXP2 j) 0#32 ∧
      A64.rodata.get 8 (up j <<< 4 + 0xb2e0#64) = get (get ASIF_M64_EXP2 j) 1#32 :=
  Math64.word_below (P := fun j =>
    A64.rodata.get 8 (up j <<< 4 + 0xb2d8#64) = get (get ASIF_M64_EXP2 j) 0#32 ∧
      A64.rodata.get 8 (up j <<< 4 + 0xb2e0#64) = get (get ASIF_M64_EXP2 j) 1#32)
    (by decide +kernel) h

theorem exp_core {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.exp_core Calls64.asif_m64_exp_core) := by
  refine A64.fn_of ExpCore.prog_eq ExpCore.checks nofun ?_
  machine_goal [a, b, j]
  have h : (lo j).toNat < 128 := hp
  have := In.of_nat32 (Nat.zero_le _) (Nat.le_sub_one_of_lt h)
  obtain ⟨t0, t1⟩ := ExpCore.table h
  extract_lets
  refine ⟨by num64_range, ?_⟩
  extract_lets
  refine ⟨by num64_range, ?_⟩
  extract_lets
  simp +zetaDelta only [t0, t1, asif_m64_exp_core, asif_m64_two_prod, asif_m64_fast_two_sum]
  simp only [machine_simp, machine_float]

end AsIf.AArch64.Machine64
