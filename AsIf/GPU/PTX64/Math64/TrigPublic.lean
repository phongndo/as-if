import AsIf.GPU.PTX64.Math64.Trig
import AsIf.GPU.PTX64.Math64.TrigNear
import AsIf.GPU.PTX64.Math64.TrigReduce
import AsIf.GPU.PTX64.Math64.TrigRound
import AsIf.Machine.Math64.TrigPublic

/-! `as_if_sin_cr` and `as_if_cos_cr` in the PTX module, over the search of the slow path. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The test for a finite argument, as the source has it. -/
theorem Trig.finite_of {x : W64}
    (h : BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64 = true) :
    BitVec.ule 0x7ff0000000000000#64 (Math64.Trig.mag x) = false :=
  decide_eq_false (Nat.not_le.mpr (of_decide_eq_true h))

theorem Trig.special_of {x : W64}
    (h : BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x7ff0000000000000#64 = false) :
    BitVec.ule 0x7ff0000000000000#64 (Math64.Trig.mag x) = true :=
  decide_eq_true (Nat.not_lt.mp (of_decide_eq_false h))

/-- `abs.f64` gives `|x|`. For a NaN it may give any NaN, and each is above all numbers. -/
theorem Trig.abs_cases {x w : W64} (h : Tag.d.Same w (x &&& 0x7fffffffffffffff#64)) :
    (BitVec.ult w 0x7ff0000000000000#64 = false ∧
      BitVec.ule 0x7ff0000000000000#64 (Math64.Trig.mag x) = true) ∨
      w = x &&& 0x7fffffffffffffff#64 :=
  h.symm.imp_left fun n => ⟨nan_ult n.1 (by decide), Trig.special_of (nan_ult n.2 (by decide))⟩

ptx_lift as_if_sin_cr

theorem Trig.sin_over {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above) :
    Fulfils W Lib.as_if_sin_cr Specs.as_if_sin_cr := by
  ptx_start as_if_sin_cr [quarter_turns h, sine_core h, sine_round h, trig_near h above] [x]
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · exact (Math64.Trig.sin_small (Trig.finite_of a) b).symm
  · have a := Trig.finite_of a
    obtain ⟨slow, fast⟩ := Math64.Trig.sin_ending a b hp
    have fin := Math64.Trig.core_finite 0#32 (Math64.Trig.mag x)
    refine ⟨Math64.Trig.turns_range (by decide) a b, ?_⟩
    rw [BitVec.xor_comm _ x]
    refine ⟨trivial, ⟨fin.hi, fin.lo⟩, fun c => ⟨(slow c).1, ?_⟩, fun c => (fast c).symm⟩
    rw [(slow c).2]
    exact BitVec.or_comm ..
  · exact (Math64.Trig.sin_special (Trig.special_of a)).symm

ptx_lift as_if_cos_cr

theorem Trig.cos_over {W : World} (h : HasMath64 W)
    (above : Fulfils W Lib.asif_m64_trig_above Specs.asif_m64_trig_above) :
    Fulfils W Lib.as_if_cos_cr Specs.as_if_cos_cr := by
  ptx_start as_if_cos_cr [quarter_turns h, sine_core h, sine_round h, trig_near h above] [x]
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · exact (Math64.Trig.cos_small (Trig.finite_of a) b).symm
  · have a := Trig.finite_of a
    obtain ⟨slow, fast⟩ := Math64.Trig.cos_ending a b hp
    have fin := Math64.Trig.core_finite 1#32 (Math64.Trig.mag x)
    refine ⟨Math64.Trig.turns_range (by decide) a b, ?_⟩
    refine ⟨trivial, ⟨fin.hi, fin.lo⟩, fun c => ⟨(slow c).1, ?_⟩, fun c => ?_⟩
    · rw [(slow c).2]
      exact BitVec.or_comm ..
    · rw [fast c]
      exact BitVec.or_comm ..
  · exact (Math64.Trig.cos_special (Trig.special_of a)).symm

end AsIf.GPU.PTX64.Machine64
