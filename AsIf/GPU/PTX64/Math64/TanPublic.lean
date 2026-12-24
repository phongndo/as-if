import AsIf.GPU.PTX64.Math64.Round
import AsIf.GPU.PTX64.Math64.Trig
import AsIf.GPU.PTX64.Math64.TrigNear
import AsIf.GPU.PTX64.Math64.TrigPi
import AsIf.GPU.PTX64.Math64.TrigPublic
import AsIf.GPU.PTX64.Math64.TrigReduce
import AsIf.Machine.Math64.TanPublic

/-! `as_if_tan_cr` and `as_if_tanpi_cr` in the PTX module, over the searches of the slow path.
`Places` says that the quotient of the sine and the cosine is finite. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_tan_guess

theorem tan_guess {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_tan_guess Specs.asif_m64_tan_guess := by
  ptx_start asif_m64_tan_guess [sine_core h, dd_near h] [x, y, j]
  dsimp only
  rw [dadd_comm (dsub _ (dsub (dadd _ _) _)) (dfma _ _ _)]
  exact ⟨trivial, trivial, ⟨hp.1, hp.2, by decide, by decide⟩, rfl, rfl, word_lt _⟩

ptx_lift asif_m64_tanpi_guess

theorem tanpi_guess (pl : Places) {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_tanpi_guess Specs.asif_m64_tanpi_guess := by
  ptx_start asif_m64_tanpi_guess [tan_guess h] [g]
  have i := cvt32 (s := drint (dmul g 0x4080000000000000#64))
    (Math64.Trig.steps_cut (Nat.le_of_lt hp.2))
  have f := pl.tanpi g hp.1 hp.2
  dsimp only
  rw [i]
  exact ⟨⟨f.hi, f.lo⟩, rfl, rfl, word_lt _⟩

ptx_lift as_if_tan_cr

theorem Trig.tan_over (pl : Places) {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_tan_above Specs.asif_m64_tan_above) :
    Fulfils W Lib.as_if_tan_cr Specs.as_if_tan_cr := by
  ptx_start as_if_tan_cr [quarter_turns h, tan_guess h, tan_near h above] [x]
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · exact (Math64.Trig.tan_small (Trig.finite_of a) b).symm
  · have a := Trig.finite_of a
    obtain ⟨slow, fast⟩ := Math64.Trig.tan_ending a b hp
    have range := Math64.Trig.tan_range a b
    have fin := pl.tan _ range.1 range.2
    refine ⟨Math64.Trig.turns_range (by decide) a b, ?_⟩
    rw [BitVec.xor_comm _ (x &&& _), ← Math64.Trig.zero_word]
    refine ⟨⟨fin.hi, fin.lo⟩, fun c => ⟨(slow c).1, ?_⟩, fun c => (fast c).symm⟩
    rw [(slow c).2]
    exact BitVec.or_comm ..
  · exact (Math64.Trig.tan_special (Trig.special_of a)).symm

ptx_lift as_if_tanpi_cr

theorem Trig.tanpi_over (pl : Places) {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_tanpi_above Specs.asif_m64_tanpi_above) :
    Fulfils W Lib.as_if_tanpi_cr Specs.as_if_tanpi_cr := by
  ptx_start as_if_tanpi_cr [sinpi_tiny h, tanpi_guess pl h, tanpi_near h above] [x]
  intro w same
  rcases Trig.abs_cases same with ⟨a, s⟩ | e
  · rw [a]
    exact ⟨nofun, fun _ => (Math64.Trig.tanpi_special s).symm⟩
  subst e
  refine ⟨fun a => ?_, fun a => (Math64.Trig.tanpi_special (Trig.special_of a)).symm⟩
  have a := Trig.finite_of a
  have pn := Math64.Trig.part_num a
  cases b : dle 0x4340000000000000#64 (Math64.Trig.mag x) with
  | true =>
    simp only [Bool.cond_true]
    refine ⟨fun _ => ?_, fun z => absurd z (by decide +kernel)⟩
    rw [Math64.Trig.tanpi_big a b]
    exact BitVec.zero_xor
  | false =>
    simp only [Bool.cond_false]
    have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
    have i := cvt64 (s := drint (x &&& 0x7fffffffffffffff#64)) (Math64.Trig.part_in a b).1
    rw [i]
    refine ⟨fun z => ?_, fun z => ⟨pn, ?_⟩⟩
    · rw [Math64.Trig.tanpi_zero a b z]; exact BitVec.xor_comm ..
    rw [BitVec.xor_comm _ x]
    refine ⟨fun p => (Math64.Trig.tanpi_pole a b z p).symm, fun p => ?_⟩
    have half := Math64.Trig.part_half a b
    have key := Math64.Trig.tanpi_ending a b z p hp
    dsimp only at key
    refine ⟨fun c => ?_, fun c => ?_⟩
    · rw [Math64.Trig.guess_tiny c] at key
      obtain ⟨slow, fast⟩ := key
      refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
      · rw [(slow s).2]; exact BitVec.or_comm ..
      · rw [fast s]; exact BitVec.or_comm ..
    · rw [Math64.Trig.guess_other c] at key
      obtain ⟨slow, fast⟩ := key
      refine ⟨⟨Math64.Trig.not_tiny half c, Math64.Trig.below_half half p⟩,
          fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
      · rw [(slow s).2]; exact BitVec.or_comm ..
      · rw [fast s]; exact BitVec.or_comm ..

end AsIf.GPU.PTX64.Machine64
