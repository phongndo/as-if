import AsIf.Machine.Proof
import AsIf.AArch64.Math64.Round
import AsIf.Machine.Math64.TrigRound

/-! The rounding of the last sum of a sine in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Trig

abbrev hardCallees : Callees := [Math64.nearest Calls64.asif_m64_nearest]

lift_program SineHard (A64.cfg hardCallees) Calls64.asif_m64_sine_hard 200

end Trig

theorem sine_hard {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.sine_hard Calls64.asif_m64_sine_hard) := by
  refine A64.fn_of Trig.SineHard.prog_eq Trig.SineHard.checks
    (fun d m => by cases List.mem_singleton.1 m; exact nearest) ?_
  machine_goal [h, l, k]
  obtain ⟨fh, fl, k0, k1⟩ : Float64.finite h ∧ Float64.finite l ∧
    -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30 := hp
  refine ⟨Places.sum (p := ⟨h, l⟩) ⟨fh, fl⟩, ?_⟩
  intro x1 x2 x3 k' hk x5
  have t : x2 = Math64.Round.fixT (dadd h l) (dsub l (dsub (dadd h l) h)) :=
    Math64.Round.fixT_a (dadd h l) (dsub l (dsub (dadd h l) h))
  obtain ⟨p1, p2, p3, p4⟩ := Math64.Trig.sine_hard_of (x3 := x3) (x4 := x5) (k := lo k')
    (hk ▸ k0) (hk ▸ k1) (by rw [← t]) (by rw [← t]) rfl
  rw [← hk]
  exact ⟨p1, p2, p3, p4, BitVec.isLt _⟩

namespace Trig

abbrev roundCallees : Callees := [Math64.sine_hard Calls64.asif_m64_sine_hard]

lift_program SineRound (A64.cfg roundCallees) Calls64.asif_m64_sine_round 200

end Trig

theorem sine_round {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.sine_round Calls64.asif_m64_sine_round) := by
  refine A64.fn_of Trig.SineRound.prog_eq Trig.SineRound.checks
    (fun d m => by cases List.mem_singleton.1 m; exact sine_hard) ?_
  machine_goal [h, l]
  obtain ⟨fh, fl⟩ : Float64.finite h ∧ Float64.finite l := hp
  intro x1
  have n := Math64.Trig.round_num fh fl
  have r := BitVec.isLt (asif_m64_sine_round ⟨h, l⟩).sure
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have g := Math64.Trig.round_same (h := h) (l := l) e
    exact ⟨n.1, by rw [g]; rfl, by rw [g], r⟩
  · have g := Math64.Trig.round_other (h := h) (l := l) e
    exact ⟨⟨fh, fl⟩, by rw [g], by rw [g], r⟩

end AsIf.AArch64.Machine64
