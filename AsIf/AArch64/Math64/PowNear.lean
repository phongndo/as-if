import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.PowNear

/-! The slow paths of `powf` and `pow` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

noncomputable abbrev powfNearCallees : Callees :=
  [Math64.powf_tie Calls64.asif_m64_powf_tie, Math64.ln_side Calls64.asif_m64_ln_side]
lift_program PowfNear (A64.cfg [Math64.regs Calls64.asif_m64_powf_tie,
  Math64.regs Calls64.asif_m64_ln_side]) Calls64.asif_m64_powf_near 300

theorem powf_near {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powfNearCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.powf_near Calls64.asif_m64_powf_near) := by
  refine A64.fn_of PowfNear.prog_eq PowfNear.checks (l := powfNearCallees) h ?_
  clear h
  machine_goal [c, u, y]
  obtain ⟨hu, hy, en⟩ := hp
  extract_lets b ym ye xm xe ze zm lm nm m s le ne
  have way := Math64.powf_near_way hu hy en (X := ⟨xm, xe⟩) (Y := ⟨ym, ye⟩)
    (Z := ⟨zm, ze - 1#32⟩) (Math64.split32_x u) (Math64.split32_y y) (by
      rw [Math64.split32_x c]
      exact congr (congrArg Sbinary.mk (Math64.double32_arm c _)) rfl)
  obtain ⟨w0, w1⟩ := way
  refine ⟨fun h => ?_, fun h => ⟨w0 h, BitVec.isLt _⟩⟩
  obtain ⟨args, w2, w3⟩ := w1 h
  refine ⟨args, fun h => ?_, fun h => ⟨(BitVec.add_comm ..).trans (w2 h), BitVec.isLt _⟩⟩
  obtain ⟨⟨e0, e1, e⟩, v⟩ := w3 h
  have r : nm = zm <<< ((clz64 zm - 6#64).toNat % 64) := by
    refine congrArg (zm <<< ·) ?_
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have q : ne = ze - 1#32 - lo (clz64 zm) + 63#32 := by
    change ze - lo (clz64 zm) + 62#32 = _
    generalize lo (clz64 zm) = k
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [r, q]
  exact ⟨⟨e0, e1, e⟩, (BitVec.add_comm ..).trans v, BitVec.isLt _⟩

noncomputable abbrev powNearCallees : Callees :=
  [Math64.pow_tie Calls64.asif_m64_pow_tie, Math64.ln_side Calls64.asif_m64_ln_side]
lift_program PowNear (A64.cfg [Math64.regs Calls64.asif_m64_pow_tie,
  Math64.regs Calls64.asif_m64_ln_side]) Calls64.asif_m64_pow_near 300

theorem pow_near {E : Env} {Ab : State → Prop} (h : ∀ d ∈ powNearCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.pow_near Calls64.asif_m64_pow_near) := by
  refine A64.fn_of PowNear.prog_eq PowNear.checks (l := powNearCallees) h ?_
  clear h
  machine_goal [c, u, y]
  obtain ⟨hu, hy, hl, en⟩ := hp
  extract_lets xm xe b ym ye zm ze lm nm m s le ne
  have way := Math64.pow_near_way hu hy hl en (X := ⟨xm, lo xe⟩) (Y := ⟨ym, ye⟩)
    (Z := ⟨zm, lo ze⟩) (by
      rw [Math64.split64_x u]
      exact congrArg (Sbinary.mk _)
        (Math64.lo_exponent _ _ _ _ _ (by decide) (by decide) _).symm) (by
      rw [Math64.split64_y y, Machine.lo_and]
      rfl) (by
      rw [Math64.split64_x c]
      exact congr (congrArg Sbinary.mk ((Math64.double64 c _).trans (Math64.double64_arm c _)))
        ((Math64.below _ _ 0xfffffbcd#32 _ 0x434#32 (by decide) (by decide) _).trans
          (Math64.lo_exponent _ _ _ _ _ (by decide) (by decide) _).symm))
  obtain ⟨args, w2, w3⟩ := way
  refine ⟨args, fun h => ?_, fun h => (BitVec.add_comm ..).trans (w2 h)⟩
  obtain ⟨⟨e0, e1, e⟩, v⟩ := w3 h
  have r : m = ym <<< ((cond (BitVec.slt ye 0#32) 0#32 ye).toNat % 64) := by
    rw [← Math64.max_zero]
  rw [r]
  exact ⟨⟨e0, e1, e⟩, (BitVec.add_comm ..).trans v⟩

end AsIf.AArch64.Machine64
