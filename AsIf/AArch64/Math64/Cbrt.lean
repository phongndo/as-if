import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Cbrt

/-! The functions behind the cube root in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

lift_program Normalize (A64.cfg []) Calls64.asif_m64_normalize 100

theorem normalize {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.normalize Calls64.asif_m64_normalize) := by
  refine A64.fn₀_of Normalize.prog_eq Normalize.checks nofun ?_
  machine_goal [u]
  obtain ⟨p, -⟩ : 0 < u.toNat ∧ u.toNat < 2^63 := hp
  simp only [asif_m64_normalize, machine_simp]
  cases h : BitVec.ult u 0x10000000000000#64
  · exact ⟨rfl, rfl⟩
  obtain ⟨e, r⟩ := Math64.clz64_subnormal p h
  rw [e, Math64.sub_mod_64 r]
  exact ⟨rfl, rfl⟩

lift_program Guess (A64.cfg []) Calls64.asif_m64_cbrt_guess 100

theorem guess_table {r : W64} (h : r.toNat ≤ 2) :
    A64.rodata.get 8 (r <<< 3 + 0xa208#64) = get ASIF_M64_CBRT_SCALE r :=
  by_index (P := fun r => A64.rodata.get 8 (r <<< 3 + 0xa208#64) = get ASIF_M64_CBRT_SCALE r)
    3 (by omega) (by decide +kernel)

theorem cbrtGuess {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.cbrtGuess Calls64.asif_m64_cbrt_guess) := by
  refine A64.fn₀_of Guess.prog_eq Guess.checks nofun ?_
  machine_goal [m, r]
  obtain ⟨h0, h1, h2⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ r.toNat ≤ 2 := hp
  have := In.of_nat h0 (Nat.le_sub_one_of_lt h1)
  have := In.of_nat (Nat.zero_le _) h2
  extract_lets
  refine ⟨by num64_range, ?_⟩
  extract_lets
  refine ⟨by num64_range, ?_⟩
  simp +zetaDelta only [guess_table h2, asif_m64_cbrt_guess]
  simp only [machine_simp, machine_float, machine_ac]

end AsIf.AArch64.Machine64
