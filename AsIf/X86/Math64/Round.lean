import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Round

/-! The rounding of a pair of doubles in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program Round.Nearest (X64.cfg []) Calls64.asif_m64_nearest 100

theorem nearest {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.nearest Calls64.asif_m64_nearest) := by
  refine X64.fn_of Round.Nearest.prog_eq Round.Nearest.checks nofun ?_
  machine_goal [l, h, e]
  obtain ⟨n, he⟩ : h ≠ 0#64 ∧ (lo e).toInt + 1149 < 2^31 := hp
  simp only [machine_simp]
  exact Math64.Round.nearest_code l n he

abbrev Round.ddCallees : Callees := [Math64.nearest Calls64.asif_m64_nearest]

lift_program Round.DdCode (X64.cfg Round.ddCallees) Calls64.asif_m64_dd_code 200

theorem dd_code {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.dd_code Calls64.asif_m64_dd_code) := by
  refine X64.fn_of Round.DdCode.prog_eq Round.DdCode.checks
    (fun d m => by cases List.mem_singleton.1 m; exact nearest) ?_
  machine_goal [h, l, k, b]
  obtain ⟨fh, fl, b0, b1, k0, k1⟩ : Float64.finite h ∧ Float64.finite l ∧ 0 < (lo b).toNat ∧
    (lo b).toNat < 128 ∧ -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30 := hp
  refine ⟨Places.sum (p := ⟨h, l⟩) ⟨fh, fl⟩, ?_⟩
  intro x1 x2 b3 x4 x5
  have t : x4 = Math64.Round.fixT (dadd h l) (dsub l (dsub (dadd h l) h)) :=
    Math64.Round.fixT_x (dadd h l) (dsub l (dsub (dadd h l) h))
  obtain ⟨p1, p2, p3, p4⟩ := Math64.Round.dd_code_of (x3 := x4 + x2) (x4 := x5) b0 b1 k0 k1
    (by rw [t]) (by rw [← t]) (by rw [Math64.Round.lo_mod_128]) (by rw [Math64.Round.lo_mod_128])
    rfl
  exact ⟨p1, p2, p3, p4, BitVec.isLt _⟩

abbrev Round.nearCallees : Callees := [Math64.dd_code Calls64.asif_m64_dd_code]

/-- `asif_m64_dd_near` with a result `c` that is equal or another NaN: on the short path it comes
from a double. -/
abbrev ddNearCall : Call := { Calls64.asif_m64_dd_near with res := [(0, .d, 64), (2, .half, 32)] }

lift_program Round.DdNear (X64.cfg Round.nearCallees) ddNearCall 200

theorem dd_near {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.dd_near ddNearCall) := by
  refine X64.fn_of Round.DdNear.prog_eq Round.DdNear.checks
    (fun d m => by cases List.mem_singleton.1 m; exact dd_code) ?_
  machine_goal [h, l, b]
  obtain ⟨fh, fl, b0, b1⟩ : Float64.finite h ∧ Float64.finite l ∧ 0 < (lo b).toNat ∧
    (lo b).toNat < 128 := hp
  intro x1 x2 x3
  have n := Math64.Round.near_num fh fl b1
  have r := BitVec.isLt (asif_m64_dd_near ⟨h, l⟩ (lo b)).sure
  have m : (isNaN64 x2 || isNaN64 x3) = false := Bool.or_eq_false_iff.mpr n
  have f : deq x2 x3 = !(dlt x2 x3 || dlt x3 x2) := Math64.Round.deq_flags m
  refine ⟨fun e => ?_, fun e => ⟨fun q => ?_, fun _ => ?_⟩⟩
  · have g := Math64.Round.dd_near_other (b := lo b) (f.trans (by rw [e]; rfl))
    exact ⟨⟨fh, fl, b0, b1⟩, by rw [g], by rw [g], r⟩
  · exact absurd (m.symm.trans q) (by decide)
  · have g := Math64.Round.dd_near_same (b := lo b) (f.trans (by rw [e]; rfl))
    exact ⟨by rw [g]; rfl, by rw [g], r⟩

end AsIf.X86.Machine64
