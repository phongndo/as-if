import AsIf.GPU.PTX64.Math64.Atan2f
import AsIf.Machine.Math64.AsinWays

/-!
The public `atan2f` in the PTX module.

The module reads the bits of `abs.f32`, so a NaN may come with either sign. Its tests take the
minimum and the maximum of both operands, and send every NaN to the same result.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

/-- The test of both operands by a minimum. -/
theorem special32_min (b a : W) :
    BitVec.ult (bif BitVec.ult (b - 0x7f800000#32) (a - 0x7f800000#32) then
      b - 0x7f800000#32 else a - 0x7f800000#32) 0x80800001#32 = (special b || special a) := by
  rw [← special_x86, ← special_x86]
  generalize b - 0x7f800000#32 = u, a - 0x7f800000#32 = v
  rw [Bool.eq_iff_iff, Bool.or_eq_true, ult_true, ult_true, ult_true]
  cases h : BitVec.ult u v
  · rw [ult_false] at h; rw [Bool.cond_false]; omega
  · rw [ult_true] at h; rw [Bool.cond_true]; omega

/-- The test for a NaN by a maximum. -/
theorem nan32_max (b a : W) :
    BitVec.ult (bif BitVec.ult b a then a else b) 0x7f800001#32 =
      !(BitVec.ult 0x7f800000#32 b || BitVec.ult 0x7f800000#32 a) := by
  rw [← above_inf, ← above_inf, Bool.not_or, Bool.not_not, Bool.not_not, Bool.eq_iff_iff,
    Bool.and_eq_true, ult_true, ult_true, ult_true]
  cases h : BitVec.ult b a
  · rw [ult_false] at h; rw [Bool.cond_false]; omega
  · rw [ult_true] at h; rw [Bool.cond_true]; omega

theorem nan32_above {b : W} (h : isNaN32 b = true) : BitVec.ult 0x7f800000#32 b = true := by
  rw [← above_inf, nan_ult32 h (by decide)]; rfl

theorem special_above {b : W} (h : BitVec.ult 0x7f800000#32 b = true) : special b = true := by
  have h : 0x7f800000 < b.toNat := ult_true.mp h
  have l := b.isLt
  refine ule_true.mpr ?_
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The two words of the module are the operands without their signs, or there is a NaN in both
pairs. -/
theorem same_pair {u v : W64} {b a : W} (h : Tag.s.Same u (up b)) (g : Tag.s.Same v (up a)) :
    (lo u = b ∧ lo v = a) ∨
      (BitVec.ult 0x7f800000#32 (lo u) || BitVec.ult 0x7f800000#32 (lo v)) = true ∧
        (BitVec.ult 0x7f800000#32 b || BitVec.ult 0x7f800000#32 a) = true := by
  have h : lo u = lo (up b) ∨ isNaN32 (lo u) = true ∧ isNaN32 (lo (up b)) = true := h
  have g : lo v = lo (up a) ∨ isNaN32 (lo v) = true ∧ isNaN32 (lo (up a)) = true := g
  rw [AsIf.Machine.lo_up] at h g
  rcases h with h | h
  · rcases g with g | g
    · exact .inl ⟨h, g⟩
    · exact .inr ⟨by rw [nan32_above g.1, Bool.or_true], by rw [nan32_above g.2, Bool.or_true]⟩
  · exact .inr ⟨by rw [nan32_above h.1, Bool.true_or], by rw [nan32_above h.2, Bool.true_or]⟩

theorem special_pair {b a : W}
    (h : (BitVec.ult 0x7f800000#32 b || BitVec.ult 0x7f800000#32 a) = true) :
    (special b || special a) = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [special_above h, Bool.true_or]
  · rw [special_above h, Bool.or_true]

ptx_lift as_if_atan2f_cr

theorem atan2f {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above) :
    Fulfils W Lib.as_if_atan2f_cr Specs.as_if_atan2f_cr := by
  ptx_start as_if_atan2f_cr [atan2_fast h, atan2_slow h above] [y, x]
  intro v hv w hw
  rw [mag_up] at hv hw
  obtain ⟨b, hb⟩ : ∃ b, lo y &&& 0x7fffffff#32 = b := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, lo x &&& 0x7fffffff#32 = a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, BitVec.slt (lo x) 0#32 = s := ⟨_, rfl⟩
  rw [hb] at hv
  rw [ha] at hw
  simp only [hs, special32_min, nan32_max, AsIf.Machine.lo_bit64]
  rcases same_pair hv hw with ⟨e1, e2⟩ | ⟨n, n'⟩
  · rw [e1, e2]
    refine ⟨fun h => ⟨fun g => ?_, fun g => ?_⟩, fun h => ?_⟩
    · have edge := atan2f_edge hb ha hs h ((Bool.not_eq_true' _).mp g)
      refine ⟨fun c => ⟨?_, word_lt _⟩, fun c => ⟨?_, word_lt _⟩⟩
      · have c : (a == 0x7f800000#32 && b == 0x7f800000#32) = false := by
          rw [← Bool.not_eq_true', Bool.not_and, Bool.or_comm]; exact c
        cases z : b == 0#32 || a == 0x7f800000#32
        · rw [edge, edge_half s c z]
          rcases Bool.or_eq_false_iff.mp z with ⟨z1, z2⟩
          rw [z1, z2]; rfl
        · rw [edge, edge_axis s c z]
          cases z1 : b == 0#32
          · rw [z1, Bool.false_or] at z
            rw [z]; rfl
          · rfl
      · have c : (a == 0x7f800000#32 && b == 0x7f800000#32) = true := by
          rw [← Bool.not_eq_false', Bool.not_and, Bool.or_comm]; exact c
        rw [edge, edge_both s c]
    · exact ⟨(atan2f_nan hb ha hs h ((Bool.not_eq_false' _).mp g)).symm, word_lt _⟩
    · have p := Bool.or_eq_false_iff.mp h
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := atan2f_range P (special_false p.1) (special_false p.2) s
      refine ⟨bit_le s, n1, n2, fun g u hu => ⟨?_, word_lt _⟩, fun g => ⟨fun t => ?_, fun t => ?_⟩⟩
      · rw [same_s hu n1]
        exact (BitVec.or_comm ..).trans (atan2f_equal hb ha hs h g).symm
      · refine ⟨n5, fun u hu => ⟨?_, word_lt _⟩⟩
        rw [same_s hu n6]
        exact (BitVec.or_comm ..).trans (atan2f_tiny hb ha hs h g t).symm
      · obtain ⟨e, l⟩ := atan2f_near hb ha hs h g t hp
        exact ⟨n3, n4, e, l.symm, word_lt _⟩
  · rw [special_pair n, n]
    exact ⟨fun _ => ⟨nofun, fun _ =>
      ⟨(atan2f_nan hb ha hs (special_pair n') n').symm, word_lt _⟩⟩, nofun⟩

end AsIf.GPU.PTX64.Machine64
