import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Trig

/-! The functions behind the sine and the cosine in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64

namespace Trig

lift_program SineCore (X64.cfg []) Calls64.asif_m64_sine_core 100

/-- The rows `i` and `256 - i` of the table in the image. -/
structure SineTable (i : W) : Prop where
  has : (X64.rodata.Has 8 (up (i <<< 4) + 0xa970#64) ∧
      X64.rodata.Has 8 (up (i <<< 4) + 0xa978#64)) ∧
    X64.rodata.Has 8 (up (0x1000#32 - i <<< 4) + 0xa970#64) ∧
      X64.rodata.Has 8 (up (0x1000#32 - i <<< 4) + 0xa978#64)
  sh : X64.rodata.get 8 (up (i <<< 4) + 0xa970#64) = get (get ASIF_M64_SINE i) 0#32
  sl : X64.rodata.get 8 (up (i <<< 4) + 0xa978#64) = get (get ASIF_M64_SINE i) 1#32
  ch : X64.rodata.get 8 (up (0x1000#32 - i <<< 4) + 0xa970#64) =
    get (get ASIF_M64_SINE (256#32 - i)) 0#32
  cl : X64.rodata.get 8 (up (0x1000#32 - i <<< 4) + 0xa978#64) =
    get (get ASIF_M64_SINE (256#32 - i)) 1#32

theorem sine_table (j : W) : SineTable (Math64.Trig.sineRow j) :=
  Math64.Trig.row_below (n := 257) (P := SineTable)
    (fun i h => by
      have k : ∀ i < 257, (fun i : W => ((X64.rodata.Has 8 (up (i <<< 4) + 0xa970#64) ∧
          X64.rodata.Has 8 (up (i <<< 4) + 0xa978#64)) ∧
          X64.rodata.Has 8 (up (0x1000#32 - i <<< 4) + 0xa970#64) ∧
            X64.rodata.Has 8 (up (0x1000#32 - i <<< 4) + 0xa978#64)) ∧
          X64.rodata.get 8 (up (i <<< 4) + 0xa970#64) = get (get ASIF_M64_SINE i) 0#32 ∧
          X64.rodata.get 8 (up (i <<< 4) + 0xa978#64) = get (get ASIF_M64_SINE i) 1#32 ∧
          X64.rodata.get 8 (up (0x1000#32 - i <<< 4) + 0xa970#64) =
            get (get ASIF_M64_SINE (256#32 - i)) 0#32 ∧
          X64.rodata.get 8 (up (0x1000#32 - i <<< 4) + 0xa978#64) =
            get (get ASIF_M64_SINE (256#32 - i)) 1#32)
          (BitVec.ofNat 32 i) := by
        unfold Chunk.Has
        decide +kernel
      obtain ⟨h0, h1, h2, h3, h4⟩ := k i h
      exact ⟨h0, h1, h2, h3, h4⟩) (Math64.Trig.sineRow_lt j)

end Trig

theorem sine_core {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.sine_core Calls64.asif_m64_sine_core) := by
  refine X64.fn_of Trig.SineCore.prog_eq Trig.SineCore.checks nofun ?_
  machine_goal [x, y, j]
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, sh, sl, ch, cl⟩ := Trig.sine_table (lo j)
  simp only [Math64.Trig.sineRow_eq, h0, h1, h2, h3, sh, sl, ch, cl, true_and]
  simp only [asif_m64_sine_core, asif_m64_two_prod, asif_m64_fast_two_sum]
  rw [show (cond (BitVec.ult 256#32 (lo j)) 256#32 (lo j)) = Math64.Trig.sineRow (lo j) from rfl]
  simp only [machine_simp, machine_float]

end AsIf.X86.Machine64
