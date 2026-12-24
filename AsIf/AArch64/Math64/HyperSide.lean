import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.HyperPaths

/-!
The bytes of `asif_m64_hyper_side` in the AArch64 image do what the Lean definition does, if the
functions that it calls do. It gives back all memory that it takes.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace HyperSide

abbrev spec : HCallee := HyperSide.callee Calls64.asif_m64_hyper_side

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free,
  Whole.callee Calls64.asif_m64_whole,
  Shr.callee Calls64.asif_m64_shr,
  MulLimb.callee Calls64.asif_m64_mul_limb,
  LnSplit.callee Calls64.asif_m64_ln_split,
  ExpLimbs.callee Calls64.asif_m64_exp_limbs,
  Mul.callee Calls64.asif_m64_mul,
  Part.callee Calls64.asif_m64_part,
  Add.callee Calls64.asif_m64_add,
  Order.callee Calls64.asif_m64_order]

machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 400

end HyperSide

/-- **The machine code of `asif_m64_hyper_side` is right**, for all arguments and sizes from 1 to
`2^57 - 1` limbs. -/
theorem hyper_side {E : Env} {Ab : State → Prop} (h : ∀ d ∈ HyperSide.callees, A64.HFn E Ab d) :
    A64.HFn E Ab (HyperSide.callee Calls64.asif_m64_hyper_side) := by
  refine A64.hfn_line HyperSide.prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret _ e hl hp
  match args, hl with
  | [kind, m, s, zm, ze, n], _ => ?_
  obtain ⟨n0, n1⟩ : HyperSize n := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold HyperSide.prog
  dsimp only [HyperSide.spec, HyperSide.callee, Calls64.asif_m64_hyper_side, A64.call]
  repeat wp_step
  heap_call e [⟨r0, v⟩] := Limbs.on v rfl n0
  heap_call e [⟨x0, v⟩] := Limbs.on v rfl n0
  heap_call e [⟨y0, v⟩] := Limbs.on v rfl n0
  heap_call e [⟨z0, v⟩] := Limbs.on v rfl n0
  heap_call e [⟨p0, v⟩] := Limbs.on v rfl n0
  rename_i w hw
  heap_call e [⟨v0, v⟩] := Limbs.on (n := w) v (hw ▸ Machine.HyperSide.two_shl n1)
    (Nat.mul_pos (by decide) n0)
  blocks_list v
  heap_call e v := Whole.on v 0 rfl (by hyper_len) n0
  heap_call e v := Shr.on v 0 rfl (by hyper_len)
  wp_branch
  all_goals rename_i z1
  · heap_call e [⟨k0, v⟩] := LnSplit.on v 0 rfl (by hyper_len) n0 n1
    blocks_list v
    wp_branch
    all_goals rename_i z2
    · heap_call e v := ExpLimbs.on v 1 rfl (by hyper_len)
        (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
      heap_call e v := Whole.on v 2 rfl (by hyper_len) n0
      heap_call e v := Shr.on v 2 rfl (by hyper_len)
      heap_call e v := Whole.on v 3 rfl (by hyper_len) n0
      heap_call e v := Shr.on v 3 rfl (by hyper_len)
      heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
        (v.source 2 rfl (by decide) (by hyper_len))
      blocks_list v
      heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
        (v.source 4 rfl (by decide) (by hyper_len))
      blocks_list v
      heap_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
          (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
      heap_call e v := Free.on v 0 rfl r0
      heap_call e v := Free.on v 0 rfl x0
      heap_call e v := Free.on v 0 rfl y0
      heap_call e v := Free.on v 0 rfl z0
      heap_call e v := Free.on v 0 rfl p0
      heap_call e v := Free.on v 0 rfl v0
      unfold Prog.wpH
      subst hQ
      refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
      · wp_vals
        rw [TanSide.clear_up]
        exact Sym.up_lt _
      · wp_vals
        kind_tests at z1 z2
        simp only [TanSide.lo_clear, TanSide.clear_up, Machine.lo_up,
          Machine.HyperSide.arm_level]
        exact congrArg (fun x => [up x])
          (Machine.HyperSide.path_expm1 _ _ _ _ _ _ z2 z1).symm
    · repeat wp_step
      wp_branch
      all_goals rename_i z3
      · heap_call e v := Whole.on v 1 rfl (by hyper_len) n0
        heap_call e v := ExpLimbs.on v 2 rfl (by hyper_len)
          (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
        heap_call e v := Shr.on v 2 rfl (by hyper_len)
        heap_call e v := Whole.on v 3 rfl (by hyper_len) n0
        heap_call e v := Shr.on v 3 rfl (by hyper_len)
        wp_branch
        all_goals rename_i z4
        · heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 2 rfl (by decide) (by hyper_len))
          blocks_list v
          heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 4 rfl (by decide) (by hyper_len))
          blocks_list v
          heap_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
              (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
          heap_call e v := Free.on v 0 rfl r0
          heap_call e v := Free.on v 0 rfl x0
          heap_call e v := Free.on v 0 rfl y0
          heap_call e v := Free.on v 0 rfl z0
          heap_call e v := Free.on v 0 rfl p0
          heap_call e v := Free.on v 0 rfl v0
          unfold Prog.wpH
          subst hQ
          refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
          · wp_vals
            rw [TanSide.clear_up]
            exact Sym.up_lt _
          · wp_vals
            kind_tests at z1 z2 z3
            simp only [TanSide.lo_clear, TanSide.clear_up, Machine.lo_up,
              Machine.HyperSide.arm_level_zero]
            exact congrArg (fun x => [up x])
              (Machine.HyperSide.path_exp1m _ _ _ _ _ _ z1 z2 z3).symm
        · exfalso
          clear v
          wp_prune
          wp_inline
          kind_tests at z1 z4
          exact Bool.noConfusion (z1.symm.trans z4)
      · heap_call e v := ExpLimbs.on v 1 rfl (by hyper_len)
          (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
        heap_call e v := Shr.on v 1 rfl (by hyper_len)
        heap_call e v := ExpLimbs.on v 2 rfl (by hyper_len)
          (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
        heap_call e v := Shr.on v 2 rfl (by hyper_len)
        heap_call e v := Whole.on v 3 rfl (by hyper_len) n0
        heap_call e v := Shr.on v 3 rfl (by hyper_len)
        wp_branch
        all_goals rename_i z4
        · heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 2 rfl (by decide) (by hyper_len))
          blocks_list v
          heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 4 rfl (by decide) (by hyper_len))
          blocks_list v
          heap_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
              (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
          heap_call e v := Free.on v 0 rfl r0
          heap_call e v := Free.on v 0 rfl x0
          heap_call e v := Free.on v 0 rfl y0
          heap_call e v := Free.on v 0 rfl z0
          heap_call e v := Free.on v 0 rfl p0
          heap_call e v := Free.on v 0 rfl v0
          unfold Prog.wpH
          subst hQ
          refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
          · wp_vals
            rw [TanSide.clear_up]
            exact Sym.up_lt _
          · wp_vals
            kind_tests at z3 z4
            simp only [TanSide.lo_clear, TanSide.clear_up, Machine.HyperSide.arm_level,
              Machine.HyperSide.arm_double]
            exact congrArg (fun x => [up x])
              (Machine.HyperSide.path_sinh _ _ _ _ _ _ z3 z4).symm
        · heap_call e [⟨-, v⟩] := Add.on v 1 rfl (by hyper_len)
            (v.source 2 rfl (by decide) (by hyper_len))
          blocks_list v
          heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 4 rfl (by decide) (by hyper_len))
          blocks_list v
          heap_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
              (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
          heap_call e v := Free.on v 0 rfl r0
          heap_call e v := Free.on v 0 rfl x0
          heap_call e v := Free.on v 0 rfl y0
          heap_call e v := Free.on v 0 rfl z0
          heap_call e v := Free.on v 0 rfl p0
          heap_call e v := Free.on v 0 rfl v0
          unfold Prog.wpH
          subst hQ
          refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
          · wp_vals
            rw [TanSide.clear_up]
            exact Sym.up_lt _
          · wp_vals
            kind_tests at z4
            simp only [TanSide.lo_clear, TanSide.clear_up, Machine.HyperSide.arm_level,
              Machine.HyperSide.arm_double]
            exact congrArg (fun x => [up x])
              (Machine.HyperSide.path_cosh _ _ _ _ _ _ z4).symm
  · heap_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by hyper_len)
    heap_call e [⟨k0, v⟩] := LnSplit.on v 0 rfl (by hyper_len) n0 n1
    blocks_list v
    wp_branch
    all_goals rename_i z3
    · heap_call e v := Whole.on v 1 rfl (by hyper_len) n0
      heap_call e v := ExpLimbs.on v 2 rfl (by hyper_len)
        (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
      heap_call e v := Shr.on v 2 rfl (by hyper_len)
      heap_call e v := Whole.on v 3 rfl (by hyper_len) n0
      heap_call e v := Shr.on v 3 rfl (by hyper_len)
      wp_branch
      all_goals rename_i z4
      · exfalso
        clear v
        wp_prune
        wp_inline
        kind_tests at z1 z4
        exact Bool.noConfusion (z1.symm.trans z4)
      · heap_call e v := Mul.on v 5 rfl (by hyper_len)
            (v.source 3 rfl (by decide) (by hyper_len)) (v.source 2 rfl (by decide) (by hyper_len))
        heap_call e v := Part.on (lw := n.toNat - 1) v 4 rfl (by hyper_len)
            (v.source 5 rfl (by decide) (by hyper_len)) (Machine.HyperSide.less_one n0) (by omega)
        heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
          (v.source 2 rfl (by decide) (by hyper_len))
        blocks_list v
        heap_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
          (v.source 4 rfl (by decide) (by hyper_len))
        blocks_list v
        heap_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
            (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
        heap_call e v := Free.on v 0 rfl r0
        heap_call e v := Free.on v 0 rfl x0
        heap_call e v := Free.on v 0 rfl y0
        heap_call e v := Free.on v 0 rfl z0
        heap_call e v := Free.on v 0 rfl p0
        heap_call e v := Free.on v 0 rfl v0
        unfold Prog.wpH
        subst hQ
        refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
        · wp_vals
          rw [TanSide.clear_up]
          exact Sym.up_lt _
        · wp_vals
          kind_tests at z1 z3
          simp only [TanSide.lo_clear, TanSide.clear_up, Machine.lo_up,
            Machine.HyperSide.arm_level_zero]
          exact congrArg (fun x => [up x])
            (Machine.HyperSide.path_tanh _ _ _ _ _ _ z1 z3).symm
    · exfalso
      clear v
      wp_prune
      wp_inline
      kind_tests at z1 z3
      exact Machine.HyperSide.apart z1 z3

end AsIf.AArch64.Machine64
