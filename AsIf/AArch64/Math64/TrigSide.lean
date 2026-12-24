import AsIf.AArch64.Calls64
import AsIf.AArch64.Math64.AngleSide
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.MulLimb
import AsIf.AArch64.Math64.Pi
import AsIf.AArch64.Math64.Quarter
import AsIf.AArch64.Math64.Shr
import AsIf.Machine.Math64.TrigSide

/-!
The bytes of `asif_m64_trig_side` and `asif_m64_sinpi_side` in the AArch64 image do what the Lean
definitions do, if the functions that they call do. They give back all memory that they take.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace TrigSide

abbrev spec : HCallee := TrigSide.callee Calls64.asif_m64_trig_side

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Quarter.callee Calls64.asif_m64_quarter,
  AngleSide.callee Calls64.asif_m64_angle_side]

machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 100

end TrigSide

/-- The bytes of `asif_m64_trig_side` keep its contract, if the functions that they call do. -/
theorem TrigSide.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ TrigSide.callees, A64.HFn E Ab d) : A64.HFn E Ab TrigSide.spec := by
  refine A64.hfn_line TrigSide.prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret _ e hl hp
  match args, hl with
  | [c, m, u, d, ym, yk, n], _ => ?_
  obtain ⟨n0, n1⟩ : TrigSide.pre [c, m, u, d, ym, yk, n] K := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold TrigSide.prog
  dsimp only [TrigSide.spec, TrigSide.callee, Calls64.asif_m64_trig_side, A64.call]
  repeat wp_step
  heap_call e [⟨a0, v⟩] := Limbs.on v rfl n0
  blocks_list v
  heap_call e [⟨q, v⟩] := Quarter.on v 0 rfl (by limbs_len) n0 n1
  blocks_list v
  heap_call e [⟨r, rfl⟩] := AngleSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 (Nat.lt_trans n1 (by decide))
  heap_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) (TrigSide.result (TrigSide.arm_other _ _))

/-- **The machine code of `asif_m64_trig_side` is right**, for all arguments. This assumes what
`Library` says about the C library. -/
theorem trig_side {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (TrigSide.callee Calls64.asif_m64_trig_side) :=
  TrigSide.right fun d hd => by
    simp only [TrigSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact quarter
    · exact angle_side

namespace SinpiSide

abbrev spec : HCallee := SinpiSide.callee Calls64.asif_m64_sinpi_side

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Pi.callee Calls64.asif_m64_pi,
  MulLimb.callee Calls64.asif_m64_mul_limb, Shr.callee Calls64.asif_m64_shr,
  AngleSide.callee Calls64.asif_m64_angle_side]

machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 100

end SinpiSide

/-- The bytes of `asif_m64_sinpi_side` keep its contract, if the functions that they call do. -/
theorem SinpiSide.right {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ SinpiSide.callees, A64.HFn E Ab d) : A64.HFn E Ab SinpiSide.spec := by
  refine A64.hfn_line SinpiSide.prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret _ e hl hp
  match args, hl with
  | [c, m, k, ym, yk, n], _ => ?_
  obtain ⟨n0, n1⟩ : SinpiSide.pre [c, m, k, ym, yk, n] K := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold SinpiSide.prog
  dsimp only [SinpiSide.spec, SinpiSide.callee, Calls64.asif_m64_sinpi_side, A64.call]
  repeat wp_step
  heap_call e [⟨a0, v⟩] := Limbs.on v rfl n0
  blocks_list v
  heap_call e v := Pi.on v 0 rfl (by limbs_len) n0 n1
  heap_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by limbs_len)
  heap_call e v := Shr.on v 0 rfl (by limbs_len)
  heap_call e [⟨r, rfl⟩] := AngleSide.on (v.source (i := 1) 0 rfl (by decide) (by limbs_len))
    n0 n1
  heap_call e v := Free.on v 0 rfl a0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    exact congrArg (fun x => [x]) SinpiSide.result

/-- **The machine code of `asif_m64_sinpi_side` is right**, for all arguments. This assumes what
`Library` says about the C library. -/
theorem sinpi_side {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (SinpiSide.callee Calls64.asif_m64_sinpi_side) :=
  SinpiSide.right fun d hd => by
    simp only [SinpiSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact free
    · exact pi
    · exact mul_limb E Ab
    · exact shr E Ab
    · exact angle_side

end AsIf.AArch64.Machine64
