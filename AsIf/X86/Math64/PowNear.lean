import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.PowNear

/-! The slow paths of `powf` and `pow` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

noncomputable abbrev powfNearCallees : Callees :=
  [Math64.powf_tie Calls64.asif_m64_powf_tie, Math64.ln_side Calls64.asif_m64_ln_side]
lift_program PowfNear (X64.cfg [Math64.regs Calls64.asif_m64_powf_tie,
  Math64.regs Calls64.asif_m64_ln_side]) Calls64.asif_m64_powf_near 300

theorem powf_near {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powfNearCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.powf_near Calls64.asif_m64_powf_near) := by
  refine X64.fn_of PowfNear.prog_eq PowfNear.checks (l := powfNearCallees) h ?_
  clear h
  machine_goal [c, u, y]
  obtain ⟨hu, hy, en⟩ := hp
  rw [Math64.sig32, Math64.sig32]
  extract_lets xm xe b ym ye ze zm t lm le nm ne m s
  have way := Math64.powf_near_way hu hy en (X := ⟨xm, xe⟩) (Y := ⟨ym, ye⟩) (Z := ⟨up zm, ze⟩)
    (Math64.split32_x u) (Math64.split32_y y) (by
      rw [Math64.split32_x c]
      exact congr (congrArg Sbinary.mk (Math64.double32 c _))
        (Math64.below _ _ _ _ _ (by decide) (by decide) _))
  obtain ⟨w0, w1⟩ := way
  refine ⟨fun h => ?_, fun h => ⟨w0 h, BitVec.isLt _⟩⟩
  obtain ⟨args, w2, w3⟩ := w1 h
  refine ⟨args, fun h => ?_, fun h => ⟨w2 h, BitVec.isLt _⟩⟩
  obtain ⟨⟨e0, e1, e⟩, v⟩ := w3 h
  have r : s = cond (BitVec.slt ye 0#32) (0#32 - ye) 0#32 := Math64.zero_sub_cond _ _
  rw [r]
  exact ⟨⟨e0, e1, e⟩, v, BitVec.isLt _⟩

noncomputable abbrev powNearCallees : Callees :=
  [Math64.pow_tie Calls64.asif_m64_pow_tie, Math64.ln_side Calls64.asif_m64_ln_side]
lift_program PowNear (X64.cfg [Math64.regs Calls64.asif_m64_pow_tie,
  Math64.regs Calls64.asif_m64_ln_side]) Calls64.asif_m64_pow_near 300

theorem pow_near {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powNearCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.pow_near Calls64.asif_m64_pow_near) := by
  refine X64.fn_of PowNear.prog_eq PowNear.checks (l := powNearCallees) h ?_
  clear h
  machine_goal [c, u, y]
  obtain ⟨hu, hy, hl, en⟩ := hp
  rw [Math64.fraction_double c]
  extract_lets xm xe b ym ye z zm ze t lm le k nm ne m s
  have way := Math64.pow_near_way hu hy hl en (X := ⟨xm, xe⟩) (Y := ⟨ym, ye⟩) (Z := ⟨zm + 1#64, ze⟩)
    (Math64.split64_x u) (Math64.split64_y y) (by
      rw [Math64.split64_x c]
      exact congr (congrArg Sbinary.mk (Math64.double64 c _))
        (Math64.below _ _ _ _ _ (by decide) (by decide) _))
  obtain ⟨args, w2, w3⟩ := way
  refine ⟨args, fun h => ?_, fun h => (BitVec.add_comm ..).trans (w2 h)⟩
  obtain ⟨⟨e0, e1, e⟩, v⟩ := w3 h
  have r : s = cond (BitVec.slt ye 0#32) (0#32 - ye) 0#32 := Math64.zero_sub_cond _ _
  rw [r]
  exact ⟨⟨e0, e1, e⟩, (BitVec.add_comm ..).trans v⟩

end AsIf.X86.Machine64
