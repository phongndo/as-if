import AsIf.AArch64.Calls64
import AsIf.AArch64.Math64.Add
import AsIf.AArch64.Math64.Copy
import AsIf.AArch64.Math64.CosRest
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.MulLimb
import AsIf.AArch64.Math64.Order
import AsIf.AArch64.Math64.Pi
import AsIf.AArch64.Math64.Quarter
import AsIf.AArch64.Math64.Shr
import AsIf.AArch64.Math64.SinRest
import AsIf.AArch64.Math64.Whole
import AsIf.Machine.Math64.SeriesBlocks
import AsIf.Machine.Math64.TanSide

/-!
The bytes of the functions of `kernels/math64/tan_side.h` in the AArch64 image: `ratio_side`,
`tan_side` and `tanpi_side` do what the Lean definitions do, if the functions that they call do.
They give back all memory that they take.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace RatioSide

abbrev spec : HCallee := RatioSide.callee Calls64.asif_m64_ratio_side

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Whole.callee Calls64.asif_m64_whole,
  Copy.callee Calls64.asif_m64_copy, CosRest.callee Calls64.asif_m64_cos_rest,
  SinRest.callee Calls64.asif_m64_sin_rest, Shr.callee Calls64.asif_m64_shr,
  MulLimb.callee Calls64.asif_m64_mul_limb, Add.callee Calls64.asif_m64_add,
  Order.callee Calls64.asif_m64_order]

machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 200

end RatioSide

/-- The bytes of `asif_m64_ratio_side` keep its contract, if the functions that they call do. -/
theorem RatioSide.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ RatioSide.callees, A64.HFn E Ab d) : A64.HFn E Ab RatioSide.spec := by
  refine A64.hfn_line RatioSide.prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret _ e hl hp
  match args, hl with
  | [i, t, ym, k, n], _ => ?_
  obtain ⟨ta, n0, n1⟩ : RatioSide.pre [i, t, ym, k, n] K := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold RatioSide.prog
  dsimp only [RatioSide.spec, RatioSide.callee, Calls64.asif_m64_ratio_side, A64.call]
  repeat wp_step
  heap_call e [⟨a0, v⟩] := Limbs.on v rfl n0
  heap_call e [⟨b0, v⟩] := Limbs.on v rfl n0
  heap_call e [⟨c0, v⟩] := Limbs.on v rfl n0
  heap_call e [⟨d0, v⟩] := Limbs.on v rfl n0
  blocks_list v
  wp_branch
  all_goals rename_i z
  · heap_call e v := Copy.on v 0 rfl (by limbs_len) (v.mine ta n0 rfl)
    heap_call e v := SinRest.on v 1 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    heap_call e v := Whole.on v 2 rfl (by limbs_len) n0
    heap_call e v := CosRest.on v 3 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    heap_call e v := Shr.on v 0 rfl (by limbs_len)
    heap_call e v := Shr.on v 1 rfl (by limbs_len)
    heap_call e [⟨-, v⟩] := MulLimb.on v 2 rfl (by limbs_len)
    heap_call e v := Shr.on v 2 rfl (by limbs_len)
    heap_call e [⟨-, v⟩] := MulLimb.on v 3 rfl (by limbs_len)
    heap_call e v := Shr.on v 3 rfl (by limbs_len)
    heap_call e [⟨-, v⟩] := Add.on v 0 rfl (by limbs_len) (v.source 3 rfl (by decide)
      (by limbs_len))
    heap_call e [⟨-, v⟩] := Add.on v 1 rfl (by limbs_len) (v.source 2 rfl (by decide)
      (by limbs_len))
    blocks_list v
    heap_call e [⟨r, rfl⟩] := Order.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
      (v.source (i := 0) 1 rfl (by decide) (by limbs_len)) n0
    heap_call e v := Free.on v 0 rfl a0
    heap_call e v := Free.on v 0 rfl b0
    heap_call e v := Free.on v 0 rfl c0
    heap_call e v := Free.on v 0 rfl d0
    unfold Prog.wpH
    subst hQ
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
    · wp_vals
      rw [TanSide.clear_up]
      exact Sym.up_lt _
    · wp_vals
      rw [TanSide.clear_up, TanSide.lo_clear]
      exact congrArg (fun x => [up x]) (RatioSide.plain z)
  · heap_call e v := Whole.on v 0 rfl (by limbs_len) n0
    heap_call e v := CosRest.on v 1 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    heap_call e v := Copy.on v 2 rfl (by limbs_len) (v.mine ta n0 rfl)
    heap_call e v := SinRest.on v 3 rfl (by limbs_len) (v.mine ta n0 rfl) n0 n1
    heap_call e v := Shr.on v 0 rfl (by limbs_len)
    heap_call e v := Shr.on v 1 rfl (by limbs_len)
    heap_call e [⟨-, v⟩] := MulLimb.on v 2 rfl (by limbs_len)
    heap_call e v := Shr.on v 2 rfl (by limbs_len)
    heap_call e [⟨-, v⟩] := MulLimb.on v 3 rfl (by limbs_len)
    heap_call e v := Shr.on v 3 rfl (by limbs_len)
    heap_call e [⟨-, v⟩] := Add.on v 0 rfl (by limbs_len) (v.source 3 rfl (by decide)
      (by limbs_len))
    heap_call e [⟨-, v⟩] := Add.on v 1 rfl (by limbs_len) (v.source 2 rfl (by decide)
      (by limbs_len))
    blocks_list v
    heap_call e [⟨r, rfl⟩] := Order.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
      (v.source (i := 0) 1 rfl (by decide) (by limbs_len)) n0
    heap_call e v := Free.on v 0 rfl a0
    heap_call e v := Free.on v 0 rfl b0
    heap_call e v := Free.on v 0 rfl c0
    heap_call e v := Free.on v 0 rfl d0
    unfold Prog.wpH
    subst hQ
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
    · wp_vals
      rw [TanSide.clear_up]
      exact Sym.up_lt _
    · wp_vals
      rw [TanSide.clear_up, TanSide.lo_clear]
      exact congrArg (fun x => [up x]) (RatioSide.flipped z)

/-- **The machine code of `asif_m64_ratio_side` is right**, for all arguments. This assumes what
`Library` says about the C library. -/
theorem ratio_side {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (RatioSide.callee Calls64.asif_m64_ratio_side) :=
  RatioSide.right fun d hd => by
    simp only [RatioSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact whole E Ab
    · exact copy E Ab
    · exact cos_rest
    · exact sin_rest
    · exact shr E Ab
    · exact mul_limb E Ab
    · exact A64.HFn₀.fn (Add.transforms E Ab)
    · exact order

namespace TanSide

abbrev spec : HCallee := TanSide.callee Calls64.asif_m64_tan_side

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Quarter.callee Calls64.asif_m64_quarter,
  RatioSide.callee Calls64.asif_m64_ratio_side]

machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 100

end TanSide

/-- The bytes of `asif_m64_tan_side` keep its contract, if the functions that they call do. -/
theorem TanSide.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ TanSide.callees, A64.HFn E Ab d) : A64.HFn E Ab TanSide.spec := by
  refine A64.hfn_line TanSide.prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret _ e hl hp
  match args, hl with
  | [m, u, d, ym, k, n], _ => ?_
  obtain ⟨n0, n1⟩ : TanSide.pre [m, u, d, ym, k, n] K := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold TanSide.prog
  dsimp only [TanSide.spec, TanSide.callee, Calls64.asif_m64_tan_side, A64.call]
  repeat wp_step
  heap_call e [⟨a0, v⟩] := Limbs.on v rfl n0
  blocks_list v
  heap_call e [⟨q, v⟩] := Quarter.on v 0 rfl (by limbs_len) n0 n1
  blocks_list v
  heap_call e [⟨r, rfl⟩] := RatioSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 (Nat.lt_trans n1 (by decide))
  heap_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) TanSide.result

/-- **The machine code of `asif_m64_tan_side` is right**, for all arguments. This assumes what
`Library` says about the C library. -/
theorem tan_side {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (TanSide.callee Calls64.asif_m64_tan_side) :=
  TanSide.right fun d hd => by
    simp only [TanSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact quarter
    · exact ratio_side

namespace TanpiSide

abbrev spec : HCallee := TanpiSide.callee Calls64.asif_m64_tanpi_side

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Pi.callee Calls64.asif_m64_pi,
  MulLimb.callee Calls64.asif_m64_mul_limb, Shr.callee Calls64.asif_m64_shr,
  RatioSide.callee Calls64.asif_m64_ratio_side]

machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 100

end TanpiSide

/-- The bytes of `asif_m64_tanpi_side` keep its contract, if the functions that they call do. -/
theorem TanpiSide.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ TanpiSide.callees, A64.HFn E Ab d) : A64.HFn E Ab TanpiSide.spec := by
  refine A64.hfn_line TanpiSide.prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret _ e hl hp
  match args, hl with
  | [m, s, ym, k, n], _ => ?_
  obtain ⟨n0, n1⟩ : TanpiSide.pre [m, s, ym, k, n] K := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold TanpiSide.prog
  dsimp only [TanpiSide.spec, TanpiSide.callee, Calls64.asif_m64_tanpi_side, A64.call]
  repeat wp_step
  heap_call e [⟨a0, v⟩] := Limbs.on v rfl n0
  blocks_list v
  heap_call e v := Pi.on v 0 rfl (by limbs_len) n0 n1
  heap_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by limbs_len)
  heap_call e v := Shr.on v 0 rfl (by limbs_len)
  heap_call e [⟨r, rfl⟩] := RatioSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 n1
  heap_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) TanpiSide.result

/-- **The machine code of `asif_m64_tanpi_side` is right**, for all arguments. This assumes what
`Library` says about the C library. -/
theorem tanpi_side {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (TanpiSide.callee Calls64.asif_m64_tanpi_side) :=
  TanpiSide.right fun d hd => by
    simp only [TanpiSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact pi
    · exact mul_limb E Ab
    · exact shr E Ab
    · exact ratio_side

end AsIf.AArch64.Machine64
