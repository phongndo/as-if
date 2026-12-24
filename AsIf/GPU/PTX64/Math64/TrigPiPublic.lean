import AsIf.GPU.PTX64.Math64.TrigNear
import AsIf.GPU.PTX64.Math64.TrigPi
import AsIf.GPU.PTX64.Math64.TrigPublic
import AsIf.Machine.Math64.TrigPiPublic

/-! `as_if_sinpi_cr` and `as_if_cospi_cr` in the PTX module, over the search of the slow path. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift as_if_sinpi_cr

theorem Trig.sinpi_over {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above) :
    Fulfils W Lib.as_if_sinpi_cr Specs.as_if_sinpi_cr := by
  ptx_start as_if_sinpi_cr [sinpi_tiny h, sinpi_guess h, sinpi_near h above] [x]
  intro w same
  rcases Trig.abs_cases same with ⟨a, s⟩ | e
  · rw [a]
    exact ⟨nofun, fun _ => (Math64.Trig.sinpi_special s).symm⟩
  subst e
  refine ⟨fun a => ?_, fun a => (Math64.Trig.sinpi_special (Trig.special_of a)).symm⟩
  have a := Trig.finite_of a
  have pn := Math64.Trig.part_num a
  cases b : dle 0x4340000000000000#64 (Math64.Trig.mag x) with
  | true =>
    simp only [Bool.cond_true]
    refine ⟨fun _ => (Math64.Trig.sinpi_big a b).symm, fun z => absurd z (by decide +kernel)⟩
  | false =>
    simp only [Bool.cond_false]
    refine ⟨fun z => (Math64.Trig.sinpi_zero a b z).symm, fun z => ⟨pn, ?_⟩⟩
    have half := Math64.Trig.part_half a b
    have key := Math64.Trig.sinpi_ending a b z hp
    have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
    have i := cvt64 (s := drint (x &&& 0x7fffffffffffffff#64)) (Math64.Trig.part_in a b).1
    rw [i, BitVec.xor_comm (d2i64 _ <<< 63), Math64.Trig.xor_last]
    dsimp only at key
    refine ⟨fun c => ?_, fun c => ?_⟩
    · rw [show Math64.Trig.guessPi (dabs (Math64.Trig.part x)) = asif_m64_sinpi_tiny
        (dabs (Math64.Trig.part x)) by unfold Math64.Trig.guessPi; rw [c]; rfl] at key
      obtain ⟨slow, fast⟩ := key
      refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
      · rw [(slow s).2]; exact BitVec.or_comm ..
      · rw [fast s]; exact BitVec.or_comm ..
    · rw [show Math64.Trig.guessPi (dabs (Math64.Trig.part x)) = asif_m64_sinpi_guess 0#32
        (dabs (Math64.Trig.part x)) by unfold Math64.Trig.guessPi; rw [c]; rfl] at key
      obtain ⟨slow, fast⟩ := key
      refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
      · rw [(slow s).2]; exact BitVec.or_comm ..
      · rw [fast s]; exact BitVec.or_comm ..

ptx_lift as_if_cospi_cr

theorem Trig.cospi_over {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_sinpi_above Specs.asif_m64_sinpi_above) :
    Fulfils W Lib.as_if_cospi_cr Specs.as_if_cospi_cr := by
  ptx_start as_if_cospi_cr [sinpi_guess h, sinpi_near h above] [x]
  intro w same
  rcases Trig.abs_cases same with ⟨a, s⟩ | e
  · rw [a]
    exact ⟨nofun, fun _ => (Math64.Trig.cospi_special s).symm⟩
  subst e
  refine ⟨fun a => ?_, fun a => (Math64.Trig.cospi_special (Trig.special_of a)).symm⟩
  have a := Trig.finite_of a
  have pn := Math64.Trig.part_num a
  cases b : dle 0x4340000000000000#64 (Math64.Trig.mag x) with
  | true =>
    simp only [Bool.cond_true]
    refine ⟨fun _ => ?_, fun z => absurd z (by decide +kernel)⟩
    rw [Math64.Trig.cospi_big a b]
    exact BitVec.zero_or
  | false =>
    simp only [Bool.cond_false]
    have half := Math64.Trig.part_half a b
    have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
    have i := cvt64 (s := drint (x &&& 0x7fffffffffffffff#64)) (Math64.Trig.part_in a b).1
    rw [i]
    refine ⟨fun c => (Math64.Trig.cospi_small a b c).symm, fun c => ?_⟩
    obtain ⟨slow, fast⟩ := Math64.Trig.cospi_ending a b c hp
    refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
    · rw [(slow s).2]; exact BitVec.or_comm ..
    · rw [fast s]; exact BitVec.or_comm ..

end AsIf.GPU.PTX64.Machine64
