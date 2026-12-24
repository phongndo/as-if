import AsIf.GPU.PTX64.HeapCall
import AsIf.Machine.Math64.TrigSide

/-!
The PTX text of `asif_m64_trig_side` and `asif_m64_sinpi_side`. They give back all memory that they
take.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

/-- `setp.ne` and `selp.b32`: an odd number of quarter turns exchanges sine and cosine. -/
theorem ptx_other (q : W) (c : W64) : lo (Bi.xor.eval (Bi.and.eval ((Un.zext 32).eval (up q)) 1#64)
    (Tr.sel.eval (Bi.xor.eval (Bi.eq.eval ((Un.zext 32).eval c) 0#64) 1#64) 1#64 0#64)) =
      (q &&& 1#32) ^^^ bit (lo c != 0#32) := by
  rw [← TrigSide.arm_other q c]
  refine congrArg (fun x => lo (Bi.xor.eval (Bi.and.eval ((Un.zext 32).eval (up q)) 1#64) x)) ?_
  generalize (Un.zext 32).eval c = v
  show cond ((cond (v == 0#64) 1#64 0#64 ^^^ 1#64 : W64) == 0#64) 0#64 1#64 =
    cond ((cond (v == 0#64) 1#64 0#64 : W64) == 0#64) 1#64 0#64
  cases v == 0#64 <;> rfl

ptx_hlift asif_m64_trig_side

/-- The text of `asif_m64_trig_side` keeps its contract, if the functions that it calls do. -/
theorem TrigSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (quarter : HFulfils W Lib.asif_m64_quarter HSpecs.asif_m64_quarter)
    (angle_side : HFulfils W Lib.asif_m64_angle_side HSpecs.asif_m64_angle_side)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_trig_side HSpecs.asif_m64_trig_side := by
  ptx_hstart asif_m64_trig_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [c, m, u, d, ym, yk, n], _ => ?_
  obtain ⟨⟨n0, n1⟩, -⟩ := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_trig_side.prog
  dsimp only [HSpecs.asif_m64_trig_side, HSpec.on, Calls64.asif_m64_trig_side, Spec.of]
  repeat wp_step
  heap_call e [⟨a0, a8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e [⟨q, v⟩] := Quarter.on v 0 rfl (by limbs_len) n0 n1
  blocks_list v
  ptx_call e [⟨r, rfl⟩] := AngleSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 (Nat.lt_trans n1 (by decide))
  ptx_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) (TrigSide.result (ptx_other _ _))

ptx_hlift asif_m64_sinpi_side

/-- The text of `asif_m64_sinpi_side` keeps its contract, if the functions that it calls do. -/
theorem SinpiSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (pi : HFulfils W Lib.asif_m64_pi HSpecs.asif_m64_pi)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (angle_side : HFulfils W Lib.asif_m64_angle_side HSpecs.asif_m64_angle_side)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_sinpi_side HSpecs.asif_m64_sinpi_side := by
  ptx_hstart asif_m64_sinpi_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [c, m, k, ym, yk, n], _ => ?_
  obtain ⟨⟨n0, n1⟩, -⟩ := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_sinpi_side.prog
  dsimp only [HSpecs.asif_m64_sinpi_side, HSpec.on, Calls64.asif_m64_sinpi_side, Spec.of]
  repeat wp_step
  heap_call e [⟨a0, a8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e v := Pi.on v 0 rfl (by limbs_len) n0 n1
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by limbs_len)
  ptx_call e v := Shr.on v 0 rfl (by limbs_len)
  ptx_call e [⟨r, rfl⟩] := AngleSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 n1
  ptx_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) SinpiSide.result

end AsIf.GPU.PTX64.Machine64
