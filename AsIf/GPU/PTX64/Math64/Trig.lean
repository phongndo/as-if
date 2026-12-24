import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.TrigReduce

/-! The sine at a point of the table in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

ptx_lift asif_m64_sine_core

/-- The four words of the table in the module that one call reads. -/
theorem Trig.sine_table (j : W) :
    let i := Math64.Trig.sineRow j
    (Lib.ASIF_M64_SINE.chunk.Has 8 (up i * 16#64) ∧
      Lib.ASIF_M64_SINE.chunk.Has 8 (up i * 16#64 + 8#64) ∧
      Lib.ASIF_M64_SINE.chunk.Has 8 (up (256#32 - i) * 16#64) ∧
      Lib.ASIF_M64_SINE.chunk.Has 8 (up (256#32 - i) * 16#64 + 8#64)) ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up i * 16#64) = get (get ASIF_M64_SINE i) 0#32 ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up i * 16#64 + 8#64) = get (get ASIF_M64_SINE i) 1#32 ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up (256#32 - i) * 16#64) =
      get (get ASIF_M64_SINE (256#32 - i)) 0#32 ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up (256#32 - i) * 16#64 + 8#64) =
      get (get ASIF_M64_SINE (256#32 - i)) 1#32 := by
  intro i
  refine Math64.Trig.row_below (n := 257) (P := fun i =>
    (Lib.ASIF_M64_SINE.chunk.Has 8 (up i * 16#64) ∧
      Lib.ASIF_M64_SINE.chunk.Has 8 (up i * 16#64 + 8#64) ∧
      Lib.ASIF_M64_SINE.chunk.Has 8 (up (256#32 - i) * 16#64) ∧
      Lib.ASIF_M64_SINE.chunk.Has 8 (up (256#32 - i) * 16#64 + 8#64)) ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up i * 16#64) = get (get ASIF_M64_SINE i) 0#32 ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up i * 16#64 + 8#64) = get (get ASIF_M64_SINE i) 1#32 ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up (256#32 - i) * 16#64) =
      get (get ASIF_M64_SINE (256#32 - i)) 0#32 ∧
    Lib.ASIF_M64_SINE.chunk.get 8 (up (256#32 - i) * 16#64 + 8#64) =
      get (get ASIF_M64_SINE (256#32 - i)) 1#32) ?_ (Math64.Trig.sineRow_lt j)
  unfold Chunk.Has
  decide +kernel

theorem sine_core {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_sine_core Specs.asif_m64_sine_core := by
  ptx_start asif_m64_sine_core [] [x, y, j]
  rw [Math64.Trig.sineRow_eq (lo j)]
  dsimp only
  generalize e : up (256#32 - Math64.Trig.sineRow (lo j)) = c
  -- The facts about the table come later: `ptx_aligned` would compare the goal with them.
  refine ⟨by ptx_aligned, ?_, by ptx_aligned, ?_, by ptx_aligned, ?_, by ptx_aligned, ?_, ?_⟩
  all_goals
    subst e
    obtain ⟨⟨h0, h1, h2, h3⟩, sh, sl, ch, cl⟩ := Trig.sine_table (lo j)
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  simp only [sh, sl, ch, cl]
  simp only [asif_m64_sine_core, asif_m64_two_prod, asif_m64_fast_two_sum]
  rw [show (cond (BitVec.ult 256#32 (lo j)) 256#32 (lo j)) = Math64.Trig.sineRow (lo j) from rfl]
  simp only [machine_simp, machine_float]

end AsIf.GPU.PTX64.Machine64
