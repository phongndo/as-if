import AsIf.GPU.PTX64.Math64.Atan
import AsIf.GPU.PTX64.Math64.Atan2Tiny
import AsIf.Machine.Math64.Atan2Ways

/-! `atan2` in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

ptx_lift asif_m64_atan2_angle
theorem atan2_angle {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above) :
    Fulfils W Lib.asif_m64_atan2_angle Specs.asif_m64_atan2_angle := by
  ptx_start asif_m64_atan2_angle [atan2_tiny h, atan_core h, dd_near h, atan2_near h above]
    [m, d, k, left]
  obtain ⟨sig, hk, hl, e⟩ : Significands m d ∧ (-2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30) ∧
    (lo left).toNat ≤ 1 ∧
      AsIf.Machine.Ends fun n => asif_m64_atan2_angle n m d (lo k) (lo left) := hp
  simp only [big_shift]
  refine ⟨fun h1 => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun h1 =>
    (angle_big ((Bool.not_eq_false' _).mp h1)).symm⟩
  · have t := angle_tiny (m := m) (d := d) (left := lo left) ((Bool.not_eq_true' _).mp h1) h0
    exact ⟨fun z => ⟨⟨sig, hk⟩, by rw [t, z]; rfl⟩, fun z => by rw [t, z]; rfl⟩
  · have h1 := (Bool.not_eq_true' _).mp h1
    obtain ⟨g1, ⟨g2, g3⟩, g4⟩ := angle_goal P sig hl h1 h0 e
    rw [show up (lo k + 1022#32) <<< 52 + m = scaled m (lo k) from
      (BitVec.add_comm ..).trans (scaled_eq h0 h1).symm]
    exact ⟨g1, ⟨g2, g3, by decide, by decide⟩, g4⟩

/-- The test of both operands by a minimum. -/
theorem special64_min (b a : W64) :
    BitVec.ult (bif BitVec.ult (b - 0x7ff0000000000000#64) (a - 0x7ff0000000000000#64) then
      b - 0x7ff0000000000000#64 else a - 0x7ff0000000000000#64) 0x8010000000000001#64 =
      (special64 b || special64 a) := by
  have one (v : W64) : special64 v = decide ((v - 0x7ff0000000000000#64).toNat <
      0x8010000000000001) := by
    unfold special64
    rw [Bool.eq_iff_iff, ule_true, decide_eq_true_iff, BitVec.toNat_sub, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [one, one]
  generalize b - 0x7ff0000000000000#64 = u, a - 0x7ff0000000000000#64 = v
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, ult_true,
    show (0x8010000000000001#64).toNat = 0x8010000000000001 from rfl]
  cases h : BitVec.ult u v
  · rw [ult_false] at h; rw [Bool.cond_false]; omega
  · rw [ult_true] at h; rw [Bool.cond_true]; omega

/-- The test for a NaN by a maximum. -/
theorem nan64_max (b a : W64) :
    BitVec.ult (bif BitVec.ult b a then a else b) 0x7ff0000000000001#64 =
      !(BitVec.ult 0x7ff0000000000000#64 b || BitVec.ult 0x7ff0000000000000#64 a) := by
  rw [← above_inf64, ← above_inf64, Bool.not_or, Bool.not_not, Bool.not_not, Bool.eq_iff_iff,
    Bool.and_eq_true, ult_true, ult_true, ult_true]
  cases h : BitVec.ult b a
  · rw [ult_false] at h; rw [Bool.cond_false]; omega
  · rw [ult_true] at h; rw [Bool.cond_true]; omega

theorem cond_twice (p q : Bool) (u v : W64) :
    (bif p then u else bif q then u else v) = bif p || q then u else v := by cases p <;> rfl

ptx_lift as_if_atan2_cr

theorem atan2 {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above) :
    Fulfils W Lib.as_if_atan2_cr Specs.as_if_atan2_cr := by
  ptx_start as_if_atan2_cr [normalize, atan2_angle h P above] [y, x]
  obtain ⟨b, hb⟩ : ∃ b, y &&& 0x7fffffffffffffff#64 = b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, x &&& 0x7fffffffffffffff#64 = a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, BitVec.slt x 0#64 = s := ⟨_, rfl⟩
  simp only [hb, ha, hs, special64_min, nan64_max, cond_twice]
  refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun h => ?_⟩
  · have edge := atan2_edge hb ha hs h ((Bool.not_eq_true' _).mp g)
    refine ⟨fun c => ?_, fun c => ?_⟩
    · have c : (a == 0x7ff0000000000000#64 && b == 0x7ff0000000000000#64) = false := by
        rw [← Bool.not_eq_true', Bool.not_and, Bool.or_comm]; exact c
      cases z : b == 0#64 || a == 0x7ff0000000000000#64
      · rw [edge, limit_half s c z]; rfl
      · rw [edge, limit_axis s c z]; rfl
    · have c : (a == 0x7ff0000000000000#64 && b == 0x7ff0000000000000#64) = true := by
        rw [← Bool.not_eq_false', Bool.not_and, Bool.or_comm]; exact c
      rw [edge, limit_both s c]
  · exact (dadd_comm ..).trans (atan2_nan hb ha hs h ((Bool.not_eq_false' _).mp g)).symm
  · have p := Bool.or_eq_false_iff.mp h
    rw [show lo (bit64 s) = bit s by cases s <;> rfl]
    exact atan2_number hb ha hs p.1 p.2 hp

end AsIf.GPU.PTX64.Machine64
