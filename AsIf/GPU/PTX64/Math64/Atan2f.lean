import AsIf.GPU.PTX64.Math64.Atan
import AsIf.Machine.Math64.Atan2f

/-! The functions behind `atan2f` in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

/-- The table of `atan2_fast` in the module. -/
theorem base_table {i : W} (h : i.toNat ≤ 19) :
    Lib.ASIF_M64_ATAN2_BASE.chunk.get 8 (up i * 8#64) = get ASIF_M64_ATAN2_BASE i :=
  index_cases (P := fun i =>
    Lib.ASIF_M64_ATAN2_BASE.chunk.get 8 (up i * 8#64) = get ASIF_M64_ATAN2_BASE i)
    19 h (by decide +kernel)

theorem base_has {i : W} (h : i.toNat ≤ 19) :
    Lib.ASIF_M64_ATAN2_BASE.chunk.Has 8 (up i * 8#64) := by
  have := In.of_nat32 (Nat.zero_le _) h
  num64_range

ptx_lift asif_m64_atan2_fast

theorem atan2_fast {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_atan2_fast Specs.asif_m64_atan2_fast := by
  ptx_start asif_m64_atan2_fast [] [b, a, left]
  intro x1 x2 w3 x4 x5 x6
  have src : asif_m64_atan2_fast b a (lo left) = fastSum x1 x2 (u32d (fastStep x1 x2))
      (get ASIF_M64_ATAN2_BASE (fastIndex (dlt a b) (lo left) (fastStep x1 x2)))
      (bit (dlt a b) == lo left) := atan2_fast_eq ..
  have e3 : w3 = fastStep x1 x2 := by
    unfold fastStep
    simp +zetaDelta only [machine_float]
  have e6 : x6 = up (fastIndex (dlt a b) (lo left) w3) * 8#64 := by rw [← fastIndex_ptx]
  have hi := fastStep_le x1 x2
  rw [← e3] at src hi
  have t := base_table (fastIndex_le (dlt a b) hp hi)
  have u := base_has (fastIndex_le (dlt a b) hp hi)
  clear_value x6 w3
  subst e6
  refine ⟨by ptx_aligned, u, ?_⟩
  rw [t, src]
  simp only [x5, x4, same_steep]
  generalize get ASIF_M64_ATAN2_BASE _ = e, u32d w3 = c, (bit (dlt a b) == lo left) = s
  clear_value x1 x2
  cases s <;> simp only [fastSum, asif_m64_atan_series, machine_simp, machine_float]

ptx_lift asif_m64_atan2_slow

theorem atan2_slow {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above) :
    Fulfils W Lib.asif_m64_atan2_slow Specs.asif_m64_atan2_slow := by
  ptx_start asif_m64_atan2_slow [] [b, a, left, c]
  have g := atan2_slow_goal hp
  simp only [topField_max, mid24_x86]
  exact ⟨fun h => ⟨(g.yes h).1, (BitVec.add_comm ..).trans (g.yes h).2, word_lt _⟩,
    fun h => ⟨g.no h, word_lt _⟩⟩

end AsIf.GPU.PTX64.Machine64
