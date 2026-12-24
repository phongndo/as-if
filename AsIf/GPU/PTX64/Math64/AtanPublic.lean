import AsIf.GPU.PTX64.Math64.Atan
import AsIf.Machine.Math64.AtanWays

/-!
The public arc tangents in the PTX module.

The module reads the bits of `abs.f64`, and any NaN may be the result of that for a NaN. So the word
`v` that it compares is `x` without its sign, or `x` and `v` are both NaNs.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64
open AsIf.Machine.Math64.Atan

theorem nan_above {u : W64} (h : isNaN64 (u &&& 0x7fffffffffffffff#64) = true) :
    0x7ff0000000000000 < (u &&& 0x7fffffffffffffff#64).toNat := by
  have := of_decide_eq_true h
  have := Nat.mod_le (u &&& 0x7fffffffffffffff#64).toNat (2^63)
  omega

/-- A compare with a power of two is a compare of the exponent field. -/
theorem ult_field {x u k c : W64} (hu : x &&& 0x7fffffffffffffff#64 = u)
    (h : c.toNat = k.toNat * 2^52) : BitVec.ult u c = BitVec.ult (x >>> 52 &&& 0x7ff#64) k :=
  Bool.eq_iff_iff.mpr (ult_true.trans (h ▸ (below_field hu k).symm))

theorem nan_ne {b : W64} (c : W64) (h : isNaN64 b = true) (l : isNaN64 c = false) :
    (b == c) = false := by
  rw [beq_eq_false_iff_ne]
  rintro rfl
  rw [l] at h
  cases h

/-- The number of bits that every caller gives to `dd_near` is in its range. -/
theorem bits_67 {p q : Prop} :
    (p ∧ q ∧ 0 < (lo 67#64).toNat ∧ (lo 67#64).toNat < 128) ↔ p ∧ q :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by decide, by decide⟩⟩

ptx_lift as_if_atan_cr

theorem atan {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above) :
    Fulfils W Lib.as_if_atan_cr Specs.as_if_atan_cr := by
  ptx_start as_if_atan_cr [atan_word h, dd_near h, atan2_near h above] [x]
  rintro v (rfl | ⟨n, n'⟩)
  · rw [mag_exponent]
    obtain ⟨u, hu⟩ : ∃ u, x &&& 0x7fffffffffffffff#64 = u := ⟨_, rfl⟩
    simp only [hu]
    refine ⟨fun h1 => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun h1 => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (atan_tiny_way hu (ult_true.mp h0)).symm
    · have h1 := ult_true.mp h1
      have h0 := ult_false.mp h0
      have fin := (P.atan u (Nat.le_trans (by decide) h0) h1).finite rfl
      refine ⟨h1, ⟨fin.hi, fin.lo, by decide, by decide⟩, fun s => ?_, fun s => ?_⟩
      · obtain ⟨e, l⟩ := atan_near_way hu h0 h1 s hp
        exact ⟨e, (BitVec.or_comm ..).trans l.symm⟩
      · exact (BitVec.or_comm ..).trans (atan_sure_way hu h0 h1 s).symm
    · exact (sign_x86 x _ (by decide)).trans
        (atan_big_way hu (ult_false.mp h1) (Nat.le_of_lt_succ (ult_true.mp h))).symm
    · exact (atan_nan_way hu (ult_false.mp h)).symm
  · rw [nan_ult n (by decide), nan_ult n (by decide), nan_ult n (by decide)]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ => (atan_nan_way rfl (nan_above n')).symm⟩⟩

ptx_lift as_if_atanpi_cr

theorem atanpi {W : World} (h : HasMath64 W) (P : Places)
    (above : Fulfils W Lib.asif_m64_atanpi_above Specs.asif_m64_atanpi_above) :
    Fulfils W Lib.as_if_atanpi_cr Specs.as_if_atanpi_cr := by
  ptx_start as_if_atanpi_cr [atanpi_tiny h, atan_word h, atan_half_turns, dd_near h,
    atanpi_near h above] [x]
  have g := atanpi_goal P rfl hp
  rw [← ult_field (c := 0x4370000000000000#64) rfl rfl,
    ← ult_field (c := 0x3db0000000000000#64) rfl rfl, ← sign_x86 x _ (by decide),
    ← sign_x86 x _ (by decide)] at g
  rintro v (rfl | ⟨n, n'⟩)
  · simp only [true_and, bits_67]
    exact g
  · rw [nan_ult (c := 0x4370000000000000#64) n (by decide),
      nan_ult (c := 0x7ff0000000000001#64) n (by decide)]
    exact ⟨nofun, fun _ => ⟨nofun, fun _ =>
      (g.no (nan_ult n' (by decide))).no (nan_ult n' (by decide))⟩⟩

end AsIf.GPU.PTX64.Machine64
