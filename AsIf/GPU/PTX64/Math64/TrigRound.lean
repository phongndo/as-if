import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.TrigRound

/-! The rounding of the last sum of a sine in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_sine_hard

theorem sine_hard {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_sine_hard Specs.asif_m64_sine_hard := by
  ptx_start asif_m64_sine_hard [nearest] [h, l, k]
  obtain ⟨fh, fl, k0, k1⟩ : Float64.finite h ∧ Float64.finite l ∧
    -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30 := hp
  refine ⟨Places.sum (p := ⟨h, l⟩) ⟨fh, fl⟩, ?_⟩
  intro x1 x2 x3 x4 x5 x6 x7 w8
  have t : x4 = Math64.Round.fixT (dadd h l) (dsub l (dsub (dadd h l) h)) :=
    num_of_small.trans (Math64.Round.fixT_a (dadd h l) (dsub l (dsub (dadd h l) h)))
  obtain ⟨p1, p2, p3, p4⟩ := Math64.Trig.sine_hard_of (x3 := x4 + x3) (x4 := x5) (k := lo k)
    (w := w8) k0 k1 (by rw [← t]) (by rw [← t]) rfl
  exact ⟨p1, p2, p3, p4, word_lt _⟩

ptx_lift asif_m64_sine_round

theorem sine_round {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_sine_round Specs.asif_m64_sine_round := by
  ptx_start asif_m64_sine_round [sine_hard h] [h, l]
  obtain ⟨fh, fl⟩ : Float64.finite h ∧ Float64.finite l := hp
  intro x1
  have n : isNaN64 x1 = false := (Math64.Trig.round_num fh fl).1
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have g := Math64.Trig.round_same (h := h) (l := l) e
    exact ⟨n, by rw [g]; rfl, by rw [g], word_lt _⟩
  · have g := Math64.Trig.round_other (h := h) (l := l) e
    exact ⟨⟨fh, fl, by decide, by decide⟩, by rw [g]; rfl, by rw [g]; rfl, word_lt _⟩

end AsIf.GPU.PTX64.Machine64
