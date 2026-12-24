import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.Math64.Add
import AsIf.GPU.PTX64.Math64.Copy
import AsIf.GPU.PTX64.Math64.CosRest
import AsIf.GPU.PTX64.Math64.Shr
import AsIf.GPU.PTX64.Math64.SinRest
import AsIf.Machine.Math64.SeriesBlocks
import AsIf.Machine.Math64.TanSide

/-!
The PTX text of `asif_m64_angle_side`. It compares the sine or the cosine of an angle with a number
of 53 bits, and gives back all memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

ptx_hlift asif_m64_angle_side

/-- The text of `asif_m64_angle_side` keeps its contract, if the functions that it calls do. -/
theorem AngleSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (cos_rest : HFulfils W Lib.asif_m64_cos_rest HSpecs.asif_m64_cos_rest)
    (copy : HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy)
    (sin_rest : HFulfils W Lib.asif_m64_sin_rest HSpecs.asif_m64_sin_rest)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_angle_side HSpecs.asif_m64_angle_side := by
  ptx_hstart asif_m64_angle_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [c, t, ym, yk, n], _ => ?_
  obtain ⟨⟨ta, n0, n1⟩, t8, -⟩ := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_angle_side.prog
  dsimp only [HSpecs.asif_m64_angle_side, HSpec.on, Calls64.asif_m64_angle_side, Spec.of]
  repeat wp_step
  heap_call e [⟨a0, a8, v⟩] := limbs_on v n0
  heap_call e [⟨b0, b8, v⟩] := limbs_on v n0
  heap_call e [⟨y0, y8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e v := Whole.on v 2 rfl (by limbs_len) n0
  ptx_call e v := Shr.on v 2 rfl (by limbs_len)
  wp_branch
  all_goals
    rename_i z
    wp_vals
    rw [TanSide.test] at z
  case' refine_1 =>
    ptx_call e v := Copy.on v 0 rfl (by limbs_len) (v.mine ta n0 rfl)
    ptx_call e v := SinRest.on v 1 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
  case' refine_2 =>
    ptx_call e v := Whole.on v 0 rfl (by limbs_len) n0
    ptx_call e v := CosRest.on v 1 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
  all_goals
    ptx_call e [⟨-, v⟩] := Add.on v 1 rfl (by limbs_len) (v.source 2 rfl (by decide) (by limbs_len))
    blocks_list v
    ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
      (v.source (i := 0) 1 rfl (by decide) (by limbs_len)) n0
    ptx_call e v := Free.on v 0 rfl a0
    ptx_call e v := Free.on v 0 rfl b0
    ptx_call e v := Free.on v 0 rfl y0
    unfold Prog.wpH
    subst hQ
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
    · wp_vals
      rw [TanSide.clear_up]
      exact Sym.up_lt _
    · wp_vals
      rw [TanSide.clear_up, TanSide.lo_clear]
      refine congrArg (fun x => [up x]) ?_
      unfold asif_m64_angle_side
      rw [z]
      rfl

@[inherit_doc AngleSide.right]
theorem angle_side {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_angle_side HSpecs.asif_m64_angle_side :=
  AngleSide.right h limbs whole shr (cos_rest h limbs free) copy
    (sin_rest h limbs free) add order free

end AsIf.GPU.PTX64.Machine64
