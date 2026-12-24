import AsIf.GPU.PTX64.Math64.HyperSide
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Loop
import AsIf.Machine.Math64.HyperAbove
import AsIf.Machine.Math64.LimbSteps

/-!
The PTX text of `asif_m64_hyper_above`. It returns the result of the Lean definition for enough
steps, or the thread stops: without memory, or from `2^54` limbs on.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace HyperAbove

abbrev callees : List HCallee := [Lib.asif_m64_hyper_side.hcallee HSpecs.asif_m64_hyper_side,
  Lib.asif_m64_more.hcallee HSpecs.asif_m64_more]

/-- The registers at the loop: the arguments and the number of limbs. -/
def head : Head where
  vars := [(133, .word, 64), (137, .word, 64), (141, .word, 64), (140, .word, 64)]
  regs := [(132, .node 8), (136, .node 24), (localEnd, .node localEnd), (goBack, .node back)]

def heads : Heads := [(13, head)]
def cfg : Cfg := Lib.asif_m64_hyper_above.hcfg [] callees Lib.asif_m64_hyper_above.keep noTable
  heads.cut 10 (Lib.asif_m64_hyper_above.call (Calls64.asif_m64_hyper_above Math64.regs))

machine_literal first := cfg.prog (Calls64.asif_m64_hyper_above Math64.regs).args 100
machine_literal body := run cfg 100 13 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match vs with
  | [kind, s, ze, n] => Machine.HyperAbove.Loop args [kind, s, ze, n, kind, s, ze] ∧ K = h
  | _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

/-- `setp.lt.s32`, `neg`, `max.u32`, `selp.b32`, `shr`, `add`: the first number of limbs. -/
theorem ptx_start (s ze : W64) : ((Un.zext 32).eval (Bi.shr.eval
    (Tr.sel.eval (Bi.slt.eval ((Un.sext 32).eval ((Un.zext 32).eval ze)) ((Un.sext 32).eval 0#64))
      (Tr.sel.eval
        (Bi.ult.eval ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze)))
          ((Un.zext 32).eval s))
        ((Un.zext 32).eval s) ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze))))
      ((Un.zext 32).eval s)) 6#64 + 4#64)).toNat =
    (Machine.HyperAbove.low (lo s) (lo ze)).toNat/64 + 4 := by
  apply Machine.HyperAbove.size_eq
  have zs : (Un.zext 32).eval s = up (lo s) := rfl
  have zz : (Un.zext 32).eval ze = up (lo ze) := rfl
  have t : Bi.slt.eval ((Un.sext 32).eval (up (lo ze))) ((Un.sext 32).eval 0#64) =
      bit64 (BitVec.slt (lo ze) 0#32) := by
    show bit64 (BitVec.slt ((lo (up (lo ze))).signExtend 64) ((0#32 : W).signExtend 64)) = _
    rw [slt_sx32, Machine.lo_up]
  rw [zs, zz, t, Machine.HyperAbove.neg_word, Machine.HyperAbove.ult_flag,
    Machine.HyperAbove.sel_flag, Machine.HyperAbove.sel_flag, Machine.HyperAbove.low_of _ _ _ rfl]
  cases BitVec.slt (lo ze) 0#32
  · rfl
  · dsimp only [Bool.cond_true]
    by_cases e : 0#32 - lo ze = lo s
    · rw [e, Bool.cond_self, Bool.cond_self]
    · rw [beq_false_of_ne e, Bool.or_false]
      cases BitVec.ult (0#32 - lo ze) (lo s) <;> rfl

/-- The text keeps the contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (hyper_side : HFulfils W Lib.asif_m64_hyper_side HSpecs.asif_m64_hyper_side)
    (more : HFulfils W Lib.asif_m64_more HSpecs.asif_m64_more) :
    Fulfils W Lib.asif_m64_hyper_above Specs.asif_m64_hyper_above := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := callees) (H := heads) (q := fun _ => body)
    Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel) ?_ (by decide +kernel) .nil
    (.cons (h.find _ Lib.asif_m64_hyper_side.mem) hyper_side
      (.cons (h.find _ Lib.asif_m64_more.mem) more .nil)) rfl ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [kind, m, s, zm, ze], _ => ?_
    unfold first
    dsimp only [Specs.asif_m64_hyper_above, Spec.heap, Calls64.asif_m64_hyper_above, Spec.of]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have w (x : W64) : lo ((Un.zext 32).eval x) = lo x := Machine.lo_up (lo x)
    have t := Machine.HyperAbove.going p (ptx_start s ze)
    exact ⟨⟨⟨w _, w _, w _⟩, ⟨w _, w _, w _⟩, t⟩, rfl⟩
  · intro X K₀ K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [kind, m, s, zm, ze], _, [kind1, s1, ze1, n], _ => ?_
    obtain ⟨⟨a, -, g⟩, rfl⟩ := inv
    unfold body
    dsimp only [Specs.asif_m64_hyper_above, Spec.heap, Calls64.asif_m64_hyper_above, Spec.of]
    repeat wp_step
    ptx_call e [⟨r, rfl⟩] := HyperSide.on g.1 g.2.1 a
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [again32] at z
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [Machine.HyperAbove.stop g z]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) (Machine.HyperAbove.stop g z)
    · ptx_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨⟨a, a, t.1⟩, rfl⟩, t.2⟩

end HyperAbove

end AsIf.GPU.PTX64.Machine64
