import AsIf.GPU.PTX64.HeapCall
import AsIf.Machine.Math64.HyperPaths

/-!
The PTX text of `asif_m64_hyper_side`. It gives back all memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

/-- The array for a product. It is aligned too. -/
theorem HyperSide.limbs_two {h K : Heap} {bs : List Block} {n w : W64} (v : Blocks h bs K)
    (e : w.toNat = 2*n.toNat) (n0 : 0 < n.toNat) :
    HSpecs.asif_m64_limbs.pre [w] K ∧ ∀ u K', HSpecs.asif_m64_limbs.post [w] K [u] K' →
      u ≠ 0#64 ∧ u.toNat % 8 = 0 ∧ Blocks h (bs ++ [⟨u.toNat, limbs (2*n.toNat), true⟩]) K' :=
  e ▸ limbs_on v (e ▸ Nat.mul_pos (by decide) n0)

theorem HyperSide.pick_first {q c a b : W64} (h : q = Tr.sel.eval c a b) (e : c = bit64 true) :
    q = a := by rw [h, e]; rfl

theorem HyperSide.pick_second {q c a b : W64} (h : q = Tr.sel.eval c a b) (e : c = bit64 false) :
    q = b := by rw [h, e]; rfl

/-- `setp.gt.s32` and `selp.b32`, for a `k` in a register. -/
theorem HyperSide.ptx_level (k : W) (ze : W64) : lo (Tr.sel.eval
    (Bi.slt.eval ((Un.sext 32).eval ((Un.zext 32).eval (up k + 0xfffffffe#64)))
      ((Un.sext 32).eval ((Un.zext 32).eval ze)))
    2#64 ((Un.zext 32).eval (Bi.sub.eval (up k) ((Un.zext 32).eval ze)))) =
      Machine.HyperSide.level k (lo ze) := by
  have e : (Un.sext 32).eval ((Un.zext 32).eval (up k + 0xfffffffe#64)) =
      (k - 2#32).signExtend 64 := by
    show (lo (up (lo (up k + 0xfffffffe#64)))).signExtend 64 = _
    rw [Machine.lo_up, lo_add, Machine.lo_up, BitVec.sub_eq_add_neg]
    rfl
  have f : (Un.sext 32).eval ((Un.zext 32).eval ze) = (lo ze).signExtend 64 := by
    show (lo (up (lo ze))).signExtend 64 = _
    rw [Machine.lo_up]
  rw [e, f, Machine.HyperSide.zext_eq ze, Machine.HyperSide.diff]
  show lo (Tr.sel.eval (bit64 (BitVec.slt _ _)) _ _) = _
  rw [slt_sx32, Machine.HyperSide.sel_flag]
  unfold Machine.HyperSide.level
  cases BitVec.slt (k - 2#32) (lo ze)
  · exact Machine.lo_up _
  · rfl

/-- The same for `k = 0`, where the compiler knows `k - 2`. -/
theorem HyperSide.ptx_level_zero (ze : W64) : lo (Tr.sel.eval
    (Bi.slt.eval ((Un.sext 32).eval 0xfffffffe#64) ((Un.sext 32).eval ((Un.zext 32).eval ze)))
    2#64 ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze)))) =
      Machine.HyperSide.level 0#32 (lo ze) :=
  HyperSide.ptx_level 0#32 ze

/-- `shl` and `or`: `2*k + 1`. -/
theorem HyperSide.ptx_double (k : W) :
    lo (Bi.or.eval ((Un.zext 32).eval (Bi.shl.eval (up k) 1#64)) 1#64) = 2#32 * k + 1#32 :=
  (congrArg lo (BitVec.or_comm ..)).trans (Machine.HyperSide.arm_double k)

ptx_hlift asif_m64_hyper_side

/-- The text of `asif_m64_hyper_side` keeps its contract, if the functions that it calls do. -/
theorem HyperSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (ln_split : HFulfils W Lib.asif_m64_ln_split HSpecs.asif_m64_ln_split)
    (exp_limbs : HFulfils W Lib.asif_m64_exp_limbs HSpecs.asif_m64_exp_limbs)
    (mul : HFulfils W Lib.asif_m64_mul HSpecs.asif_m64_mul)
    (part : HFulfils W Lib.asif_m64_part HSpecs.asif_m64_part)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order) :
    HFulfils W Lib.asif_m64_hyper_side HSpecs.asif_m64_hyper_side := by
  ptx_hstart asif_m64_hyper_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [kind, m, s, zm, ze, n], _ => ?_
  obtain ⟨⟨n0, n1⟩, -⟩ := hp
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_hyper_side.prog
  dsimp only [HSpecs.asif_m64_hyper_side, HSpec.on, Calls64.asif_m64_hyper_side, Spec.of]
  repeat wp_step
  heap_call e [⟨r0, r8, v⟩] := limbs_on v n0
  heap_call e [⟨x0, x8, v⟩] := limbs_on v n0
  heap_call e [⟨y0, y8, v⟩] := limbs_on v n0
  heap_call e [⟨z0, z8, v⟩] := limbs_on v n0
  heap_call e [⟨p0, p8, v⟩] := limbs_on v n0
  rename_i w hw
  heap_call e [⟨v0, v8, v⟩] := HyperSide.limbs_two v (hw ▸ Machine.HyperSide.two_shl n1) n0
  blocks_list v
  ptx_call e v := Whole.on v 0 rfl (by hyper_len) n0
  ptx_call e v := Shr.on v 0 rfl (by hyper_len)
  wp_branch
  all_goals rename_i z1
  · ptx_call e [⟨k0, v⟩] := LnSplit.on v 0 rfl (by hyper_len) n0 n1
    blocks_list v
    wp_branch
    all_goals rename_i z2
    · repeat wp_step
      wp_branch
      all_goals rename_i z3
      · ptx_call e v := Whole.on v 1 rfl (by hyper_len) n0
        ptx_call e v := ExpLimbs.on v 2 rfl (by hyper_len)
          (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
        ptx_call e v := Shr.on v 2 rfl (by hyper_len)
        ptx_call e v := Whole.on v 3 rfl (by hyper_len) n0
        ptx_call e v := Shr.on v 3 rfl (by hyper_len)
        wp_branch
        all_goals rename_i z4
        · repeat wp_step
          rename_i c hc q hq
          have t := HyperSide.pick_second hq (by
            clear v
            wp_inline
            kind_tests at z3
            rw [Machine.HyperSide.is_cosh, (Bool.or_eq_false_iff.mp z3).2])
          clear hq
          subst t
          ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 2 rfl (by decide) (by hyper_len))
          blocks_list v
          ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 4 rfl (by decide) (by hyper_len))
          blocks_list v
          ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
              (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
          ptx_call e v := Free.on v 0 rfl r0
          ptx_call e v := Free.on v 0 rfl x0
          ptx_call e v := Free.on v 0 rfl y0
          ptx_call e v := Free.on v 0 rfl z0
          ptx_call e v := Free.on v 0 rfl p0
          ptx_call e v := Free.on v 0 rfl v0
          unfold Prog.wpH
          subst hQ
          refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
          · wp_vals
            rw [TanSide.clear_up]
            exact Sym.up_lt _
          · wp_vals
            kind_tests at z1 z2 z3
            simp only [TanSide.lo_clear, TanSide.clear_up, Machine.lo_up]
            rw [HyperSide.ptx_level_zero]
            exact congrArg (fun x => [up x])
              (Machine.HyperSide.path_exp1m _ _ _ _ _ _ z1 z2 z3).symm
        · exfalso
          clear v
          wp_prune
          wp_inline
          kind_tests at z1 z4
          exact Bool.noConfusion (z1.symm.trans z4)
      · ptx_call e v := ExpLimbs.on v 1 rfl (by hyper_len)
          (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
        ptx_call e v := Shr.on v 1 rfl (by hyper_len)
        ptx_call e v := ExpLimbs.on v 2 rfl (by hyper_len)
          (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
        ptx_call e v := Shr.on v 2 rfl (by hyper_len)
        ptx_call e v := Whole.on v 3 rfl (by hyper_len) n0
        ptx_call e v := Shr.on v 3 rfl (by hyper_len)
        cases z5 : lo kind == 3#32
        · wp_branch
          all_goals rename_i z4
          · repeat wp_step
            rename_i c hc q hq
            have t := HyperSide.pick_second hq (by
              clear v
              wp_inline
              kind_tests at z3
              rw [Machine.HyperSide.is_cosh, z5])
            clear hq
            subst t
            ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
              (v.source 2 rfl (by decide) (by hyper_len))
            blocks_list v
            ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
              (v.source 4 rfl (by decide) (by hyper_len))
            blocks_list v
            ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
                (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
            ptx_call e v := Free.on v 0 rfl r0
            ptx_call e v := Free.on v 0 rfl x0
            ptx_call e v := Free.on v 0 rfl y0
            ptx_call e v := Free.on v 0 rfl z0
            ptx_call e v := Free.on v 0 rfl p0
            ptx_call e v := Free.on v 0 rfl v0
            unfold Prog.wpH
            subst hQ
            refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
            · wp_vals
              rw [TanSide.clear_up]
              exact Sym.up_lt _
            · wp_vals
              kind_tests at z3
              simp only [TanSide.lo_clear, TanSide.clear_up, HyperSide.ptx_double]
              rw [HyperSide.ptx_level]
              exact congrArg (fun x => [up x])
                (Machine.HyperSide.path_sinh _ _ _ _ _ _ z3 z5).symm
          · exfalso
            clear v
            wp_prune
            wp_inline
            kind_tests at z1 z4
            exact Bool.noConfusion (z1.symm.trans z4)
        · wp_branch
          all_goals rename_i z4
          · repeat wp_step
            rename_i c hc q hq
            have t := HyperSide.pick_first hq (by
              clear v
              wp_inline
              kind_tests at z3
              rw [Machine.HyperSide.is_cosh, z5])
            clear hq
            subst t
            ptx_call e [⟨-, v⟩] := Add.on v 1 rfl (by hyper_len)
              (v.source 2 rfl (by decide) (by hyper_len))
            blocks_list v
            ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
              (v.source 4 rfl (by decide) (by hyper_len))
            blocks_list v
            ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
                (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
            ptx_call e v := Free.on v 0 rfl r0
            ptx_call e v := Free.on v 0 rfl x0
            ptx_call e v := Free.on v 0 rfl y0
            ptx_call e v := Free.on v 0 rfl z0
            ptx_call e v := Free.on v 0 rfl p0
            ptx_call e v := Free.on v 0 rfl v0
            unfold Prog.wpH
            subst hQ
            refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
            · wp_vals
              rw [TanSide.clear_up]
              exact Sym.up_lt _
            · wp_vals
              simp only [TanSide.lo_clear, TanSide.clear_up, HyperSide.ptx_double]
              rw [HyperSide.ptx_level]
              exact congrArg (fun x => [up x])
                (Machine.HyperSide.path_cosh _ _ _ _ _ _ z5).symm
          · exfalso
            clear v
            wp_prune
            wp_inline
            kind_tests at z1 z4
            exact Bool.noConfusion (z1.symm.trans z4)
    · ptx_call e v := ExpLimbs.on v 1 rfl (by hyper_len)
        (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
      ptx_call e v := Whole.on v 2 rfl (by hyper_len) n0
      ptx_call e v := Shr.on v 2 rfl (by hyper_len)
      ptx_call e v := Whole.on v 3 rfl (by hyper_len) n0
      ptx_call e v := Shr.on v 3 rfl (by hyper_len)
      wp_branch
      all_goals rename_i z4
      · repeat wp_step
        rename_i c hc q hq
        have t := HyperSide.pick_second hq (by
          clear v
          wp_inline
          kind_tests at z2
          rw [Machine.HyperSide.is_cosh, Machine.HyperSide.zero_three z2])
        clear hq
        subst t
        ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
          (v.source 2 rfl (by decide) (by hyper_len))
        blocks_list v
        ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
          (v.source 4 rfl (by decide) (by hyper_len))
        blocks_list v
        ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
            (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
        ptx_call e v := Free.on v 0 rfl r0
        ptx_call e v := Free.on v 0 rfl x0
        ptx_call e v := Free.on v 0 rfl y0
        ptx_call e v := Free.on v 0 rfl z0
        ptx_call e v := Free.on v 0 rfl p0
        ptx_call e v := Free.on v 0 rfl v0
        unfold Prog.wpH
        subst hQ
        refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
        · wp_vals
          rw [TanSide.clear_up]
          exact Sym.up_lt _
        · wp_vals
          kind_tests at z1 z2
          simp only [TanSide.lo_clear, TanSide.clear_up, Machine.lo_up]
          rw [HyperSide.ptx_level]
          exact congrArg (fun x => [up x])
            (Machine.HyperSide.path_expm1 _ _ _ _ _ _ z2 z1).symm
      · exfalso
        clear v
        wp_prune
        wp_inline
        kind_tests at z1 z4
        exact Bool.noConfusion (z1.symm.trans z4)
  · ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by hyper_len)
    ptx_call e [⟨k0, v⟩] := LnSplit.on v 0 rfl (by hyper_len) n0 n1
    blocks_list v
    wp_branch
    all_goals rename_i z2
    · repeat wp_step
      wp_branch
      all_goals rename_i z3
      · ptx_call e v := Whole.on v 1 rfl (by hyper_len) n0
        ptx_call e v := ExpLimbs.on v 2 rfl (by hyper_len)
          (v.source 0 rfl (by decide) (by hyper_len)) n0 n1
        ptx_call e v := Shr.on v 2 rfl (by hyper_len)
        ptx_call e v := Whole.on v 3 rfl (by hyper_len) n0
        ptx_call e v := Shr.on v 3 rfl (by hyper_len)
        wp_branch
        all_goals rename_i z4
        · exfalso
          clear v
          wp_prune
          wp_inline
          kind_tests at z1 z4
          exact Bool.noConfusion (z1.symm.trans z4)
        · ptx_call e v := Mul.on v 5 rfl (by hyper_len)
              (v.source 3 rfl (by decide) (by hyper_len))
            (v.source 2 rfl (by decide) (by hyper_len))
          ptx_call e v := Part.on (lw := n.toNat - 1) v 4 rfl (by hyper_len)
              (v.source 5 rfl (by decide) (by hyper_len)) (Machine.HyperSide.less_one n0) (by omega)
          repeat wp_step
          rename_i c hc q hq
          have t := HyperSide.pick_second hq (by
            clear v
            wp_inline
            kind_tests at z3
            rw [Machine.HyperSide.is_cosh, (Bool.or_eq_false_iff.mp z3).2])
          clear hq
          subst t
          ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 2 rfl (by decide) (by hyper_len))
          blocks_list v
          ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by hyper_len)
            (v.source 4 rfl (by decide) (by hyper_len))
          blocks_list v
          ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 1 rfl (by decide) (by hyper_len))
              (v.source (i := 0) 3 rfl (by decide) (by hyper_len)) n0
          ptx_call e v := Free.on v 0 rfl r0
          ptx_call e v := Free.on v 0 rfl x0
          ptx_call e v := Free.on v 0 rfl y0
          ptx_call e v := Free.on v 0 rfl z0
          ptx_call e v := Free.on v 0 rfl p0
          ptx_call e v := Free.on v 0 rfl v0
          unfold Prog.wpH
          subst hQ
          refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
          · wp_vals
            rw [TanSide.clear_up]
            exact Sym.up_lt _
          · wp_vals
            kind_tests at z1 z3
            simp only [TanSide.lo_clear, TanSide.clear_up, Machine.lo_up]
            rw [HyperSide.ptx_level_zero]
            exact congrArg (fun x => [up x])
              (Machine.HyperSide.path_tanh _ _ _ _ _ _ z1 z3).symm
      · exfalso
        clear v
        wp_prune
        wp_inline
        kind_tests at z1 z3
        exact Machine.HyperSide.apart z1 z3
    · exfalso
      clear v
      wp_prune
      wp_inline
      kind_tests at z1 z2
      exact Machine.HyperSide.zero_apart z1 z2

end AsIf.GPU.PTX64.Machine64
