import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Places

/-!
**The PTX text of `asif_m64_normalize` and `asif_m64_cbrt_guess` computes the Lean definitions**,
for the inputs in the contracts.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_normalize

theorem normalize {W : World} : Fulfils W Lib.asif_m64_normalize Specs.asif_m64_normalize := by
  ptx_start asif_m64_normalize [] [u]
  obtain ⟨p, -⟩ : 0 < u.toNat ∧ u.toNat < 2^63 := hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals simp only [asif_m64_normalize, h, machine_simp]
  · obtain ⟨c, r⟩ := Math64.clz64_subnormal p h
    rw [c, Math64.sub_mod_64 r, fits_sub (Nat.le_trans (by decide) r.1) (Nat.lt_succ_of_le r.2)]
    exact ⟨rfl, rfl⟩

ptx_lift asif_m64_cbrt_guess

/-- The table in the module. -/
theorem Guess.table {r : W64} (h : r.toNat ≤ 2) :
    Lib.ASIF_M64_CBRT_SCALE.chunk.Has 8 (r <<< 3) ∧
      Lib.ASIF_M64_CBRT_SCALE.chunk.get 8 (r <<< 3) = get ASIF_M64_CBRT_SCALE r :=
  ⟨by_index (P := fun r => 0 ≤ (r <<< 3).toNat ∧ (r <<< 3).toNat + 8 ≤ 0 + 24) 3 (by omega)
      (by decide +kernel),
    by_index (P := fun r => Lib.ASIF_M64_CBRT_SCALE.chunk.get 8 (r <<< 3) =
      get ASIF_M64_CBRT_SCALE r) 3 (by omega) (by decide +kernel)⟩

theorem cbrtGuess {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_cbrt_guess Specs.asif_m64_cbrt_guess := by
  ptx_start asif_m64_cbrt_guess [] [m, r]
  obtain ⟨h0, h1, h2⟩ : 2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ r.toNat ≤ 2 := hp
  obtain ⟨has, val⟩ := Guess.table h2
  extract_lets x1 x2 x3 x4 x5 x6 x7
  have key : x7 = asif_m64_cbrt_guess m r + 0x3fe0000000000000#64 := by
    unfold asif_m64_cbrt_guess
    rw [BitVec.sub_add_cancel]
    simp only [x7, x6, x5, x4, x3, x2, x1, val, machine_float, machine_ac]
  rw [key]
  refine ⟨by ptx_aligned, has, Places.cbrt_guess h0 h1 h2, ?_⟩
  rw [BitVec.add_sub_cancel]

end AsIf.GPU.PTX64.Machine64
