import AsIf.GPU.PTX64.Math64.Log1p
import AsIf.GPU.PTX64.Math64.PowerRound
import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.Log1pWays

/-!
**The PTX text of `as_if_log1p_cr` computes the Lean definition**, for every argument for which the
search of the definition ends. The search `asif_m64_hyper_above` is a hypothesis.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound

ptx_lift asif_m64_log1p_guess

theorem log1p_guess {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_log1p_guess Specs.asif_m64_log1p_guess := by
  ptx_start asif_m64_log1p_guess [log1p_dd h, dd_near h] [x]
  have num (p : Bool) : lo (cond p 64#64 69#64) = cond p 64#32 69#32 := by cases p <;> decide
  simp only [num]
  exact ⟨hp, AboveMinusOne.guess hp, rfl, rfl, word_lt _⟩

ptx_lift asif_m64_log1p_near

theorem log1p_near {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.asif_m64_log1p_near Specs.asif_m64_log1p_near := by
  ptx_start asif_m64_log1p_near [] [i, u, c]
  extract_lets x1 x2 x3 w4 x5 w6
  have mid : x2 = midM c := midM_ors c
  obtain ⟨y, z⟩ := mid_args c
  rw [← mid] at y z
  rw [lo_bit64]
  exact log1p_near_way ((mid_fits mid).trans y) z hp

theorem log1p_inside_test (x : W64) : (BitVec.ult x 0xbff0000000000000#64 &&
    BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64) = !log1pOut x := by
  rw [log1pOut, Bool.not_or, BitVec.ule_eq_not_ult, BitVec.ule_eq_not_ult, Bool.not_not,
    Bool.not_not, Bool.and_comm]

ptx_lift as_if_log1p_cr

theorem log1p {W : World} (h : HasMath64 W)
    (s : Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above) :
    Fulfils W Lib.as_if_log1p_cr Specs.as_if_log1p_cr := by
  ptx_start as_if_log1p_cr [log1p_guess h, log1p_near h s] [x]
  obtain ⟨-, small, rest⟩ := guess_ways (log1p_eq · x) (log1p_near_mono ..)
  rw [log1p_inside_test, lo_bit64]
  refine ⟨small, fun p => ⟨fun q => ?_, fun q => ?_⟩⟩
  · have q := (Bool.not_eq_true' _).mp q
    obtain ⟨sure, slow⟩ := (rest p).2 q
    refine ⟨log1p_inside q, fun r => ?_, fun r => ?_⟩
    · obtain ⟨e, v⟩ := slow (by rw [bne, r]; rfl) hp
      exact ⟨e, (BitVec.or_comm ..).trans v⟩
    · exact (BitVec.or_comm ..).trans (sure (by rw [bne, r]; rfl))
  · have out := (rest p).1 ((Bool.not_eq_false' _).mp q)
    unfold log1pEdge at out
    refine ⟨fun i => ?_, fun i => ⟨fun o => ?_, fun o => ?_⟩⟩
    · rw [i] at out; exact out
    · rw [i, o] at out; exact out
    · rw [i, o] at out; exact out

end AsIf.GPU.PTX64.Machine64
