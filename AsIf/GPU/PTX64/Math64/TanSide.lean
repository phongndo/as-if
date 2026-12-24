import AsIf.GPU.PTX64.HeapCall
import AsIf.Machine.Math64.SeriesBlocks
import AsIf.Machine.Math64.TanSide

/-!
The PTX text of `asif_m64_ratio_side`, `asif_m64_tan_side` and `asif_m64_tanpi_side`. They give back
all memory that they take.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

ptx_hlift asif_m64_ratio_side

/-- The text of `asif_m64_ratio_side` keeps its contract, if the functions that it calls do. -/
theorem RatioSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (cos_rest : HFulfils W Lib.asif_m64_cos_rest HSpecs.asif_m64_cos_rest)
    (copy : HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy)
    (sin_rest : HFulfils W Lib.asif_m64_sin_rest HSpecs.asif_m64_sin_rest)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_ratio_side HSpecs.asif_m64_ratio_side := by
  ptx_hstart asif_m64_ratio_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [i, t, ym, k, n], _ => ?_
  obtain ⟨⟨ta, n0, n1⟩, t8, -⟩ := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_ratio_side.prog
  dsimp only [HSpecs.asif_m64_ratio_side, HSpec.on, Calls64.asif_m64_ratio_side, Spec.of]
  repeat wp_step
  heap_call e [⟨a0, a8, v⟩] := limbs_on v n0
  heap_call e [⟨b0, b8, v⟩] := limbs_on v n0
  heap_call e [⟨c0, c8, v⟩] := limbs_on v n0
  heap_call e [⟨d0, d8, v⟩] := limbs_on v n0
  blocks_list v
  wp_branch
  all_goals rename_i z
  · ptx_call e v := Copy.on v 0 rfl (by limbs_len) (v.mine ta n0 rfl)
    ptx_call e v := SinRest.on v 1 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    ptx_call e v := Whole.on v 2 rfl (by limbs_len) n0
    ptx_call e v := CosRest.on v 3 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    ptx_call e v := Shr.on v 0 rfl (by limbs_len)
    ptx_call e v := Shr.on v 1 rfl (by limbs_len)
    ptx_call e [⟨-, v⟩] := MulLimb.on v 2 rfl (by limbs_len)
    ptx_call e v := Shr.on v 2 rfl (by limbs_len)
    ptx_call e [⟨-, v⟩] := MulLimb.on v 3 rfl (by limbs_len)
    ptx_call e v := Shr.on v 3 rfl (by limbs_len)
    ptx_call e [⟨-, v⟩] := Add.on v 0 rfl (by limbs_len) (v.source 3 rfl (by decide)
      (by limbs_len))
    ptx_call e [⟨-, v⟩] := Add.on v 1 rfl (by limbs_len) (v.source 2 rfl (by decide)
      (by limbs_len))
    blocks_list v
    ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
      (v.source (i := 0) 1 rfl (by decide) (by limbs_len)) n0
    ptx_call e v := Free.on v 0 rfl a0
    ptx_call e v := Free.on v 0 rfl b0
    ptx_call e v := Free.on v 0 rfl c0
    ptx_call e v := Free.on v 0 rfl d0
    unfold Prog.wpH
    subst hQ
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
    · wp_vals
      rw [TanSide.clear_up]
      exact Sym.up_lt _
    · wp_vals
      rw [TanSide.clear_up, TanSide.lo_clear]
      exact congrArg (fun x => [up x]) (RatioSide.plain z)
  · ptx_call e v := Whole.on v 0 rfl (by limbs_len) n0
    ptx_call e v := CosRest.on v 1 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    ptx_call e v := Copy.on v 2 rfl (by limbs_len) (v.mine ta n0 rfl)
    ptx_call e v := SinRest.on v 3 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    ptx_call e v := Shr.on v 0 rfl (by limbs_len)
    ptx_call e v := Shr.on v 1 rfl (by limbs_len)
    ptx_call e [⟨-, v⟩] := MulLimb.on v 2 rfl (by limbs_len)
    ptx_call e v := Shr.on v 2 rfl (by limbs_len)
    ptx_call e [⟨-, v⟩] := MulLimb.on v 3 rfl (by limbs_len)
    ptx_call e v := Shr.on v 3 rfl (by limbs_len)
    ptx_call e [⟨-, v⟩] := Add.on v 0 rfl (by limbs_len) (v.source 3 rfl (by decide)
      (by limbs_len))
    ptx_call e [⟨-, v⟩] := Add.on v 1 rfl (by limbs_len) (v.source 2 rfl (by decide)
      (by limbs_len))
    blocks_list v
    ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
      (v.source (i := 0) 1 rfl (by decide) (by limbs_len)) n0
    ptx_call e v := Free.on v 0 rfl a0
    ptx_call e v := Free.on v 0 rfl b0
    ptx_call e v := Free.on v 0 rfl c0
    ptx_call e v := Free.on v 0 rfl d0
    unfold Prog.wpH
    subst hQ
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
    · wp_vals
      rw [TanSide.clear_up]
      exact Sym.up_lt _
    · wp_vals
      rw [TanSide.clear_up, TanSide.lo_clear]
      exact congrArg (fun x => [up x]) (RatioSide.flipped z)

ptx_hlift asif_m64_tan_side

/-- The text of `asif_m64_tan_side` keeps its contract, if the functions that it calls do. -/
theorem TanSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (quarter : HFulfils W Lib.asif_m64_quarter HSpecs.asif_m64_quarter)
    (ratio_side : HFulfils W Lib.asif_m64_ratio_side HSpecs.asif_m64_ratio_side)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_tan_side HSpecs.asif_m64_tan_side := by
  ptx_hstart asif_m64_tan_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [m, u, d, ym, k, n], _ => ?_
  obtain ⟨⟨n0, n1⟩, -⟩ := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_tan_side.prog
  dsimp only [HSpecs.asif_m64_tan_side, HSpec.on, Calls64.asif_m64_tan_side, Spec.of]
  repeat wp_step
  heap_call e [⟨a0, a8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e [⟨q, v⟩] := Quarter.on v 0 rfl (by limbs_len) n0 n1
  blocks_list v
  ptx_call e [⟨r, rfl⟩] := RatioSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 (Nat.lt_trans n1 (by decide))
  ptx_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) TanSide.result

ptx_hlift asif_m64_tanpi_side

/-- The text of `asif_m64_tanpi_side` keeps its contract, if the functions that it calls do. -/
theorem TanpiSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (pi : HFulfils W Lib.asif_m64_pi HSpecs.asif_m64_pi)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (ratio_side : HFulfils W Lib.asif_m64_ratio_side HSpecs.asif_m64_ratio_side)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_tanpi_side HSpecs.asif_m64_tanpi_side := by
  ptx_hstart asif_m64_tanpi_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [m, s, ym, k, n], _ => ?_
  obtain ⟨⟨n0, n1⟩, -⟩ := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_tanpi_side.prog
  dsimp only [HSpecs.asif_m64_tanpi_side, HSpec.on, Calls64.asif_m64_tanpi_side, Spec.of]
  repeat wp_step
  heap_call e [⟨a0, a8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e v := Pi.on v 0 rfl (by limbs_len) n0 n1
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by limbs_len)
  ptx_call e v := Shr.on v 0 rfl (by limbs_len)
  ptx_call e [⟨r, rfl⟩] := RatioSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 n1
  ptx_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) TanpiSide.result

end AsIf.GPU.PTX64.Machine64
