import AsIf.AArch64.Calls64
import AsIf.AArch64.Math64.Div128
import AsIf.Machine.Math64.DivLimb

/-!
The bytes of `asif_m64_div_limb` in the AArch64 image do what `asif_m64_div_limb` does, for every
array and every divisor that is not zero, in every state that `Ready` describes. The function always
returns, if `__udivti3` does (`udivti3` in `Div128.lean` says so).
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls AsIf.Machine.DivLimb

namespace DivLimb

set_option maxRecDepth 100000

abbrev spec : HCallee := DivLimb.callee Calls64.asif_m64_div_limb
abbrev callees : Callees := [Math64.udivti3 Calls64.__udivti3]

/-- The registers at the loop: the remainder in `x1` and the number of steps to do in `x20`. The
address below the array is in `x22`. -/
def head : Head where
  vars := [(1, .word, 64), (20, .word, 64)]
  regs := [(19, .node 2), (22, .plus 0 (2^64-8)), (31, .plus 31 (2^64-48))] ++
    [23, 24, 25, 26, 27, 28, 29, 48, 50, 52, 54, 56, 58, 60, 62].map fun r => (r, .node r)
  saved := [(2^64-48, .node 22), (2^64-40, .node 21), (2^64-32, .node 20), (2^64-24, .node 19),
    (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x236c, head)]

machine_literal first := (A64.hcfg callees [] spec.call heads.cut).prog spec.call.args 50
machine_literal body := run (A64.hcfg callees [] spec.call heads.cut) 50 0x236c
  (head.state (A64.hcfg callees [] spec.call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, d], [c, m] => Going h r n d c m K
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

/-- The test after a step. -/
theorem more {m : W64} :
    (Bi.eq.eval (Bi.eq.eval m 1#64) 0#64 == 0#64) = false ↔ m - 1#64 ≠ 0#64 := by
  have := Limb.arm_more (n := m) (i := 0#64)
  rw [BitVec.sub_zero, BitVec.zero_add] at this
  rw [this, ne_eq, ne_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

theorem last {m : W64} :
    (Bi.eq.eval (Bi.eq.eval m 1#64) 0#64 == 0#64) = true ↔ m - 1#64 = 0#64 := by
  rw [← Bool.not_eq_false, more, Decidable.not_not]

theorem first_wp (X : HCtx) (h : Heap) (r n d ret : W64) (regs : Defs) :
    first.wpH X (MeetsH (A64.hcfg callees [] spec.call heads.cut) heads X.base spec.call
      (spec.post [r, n, d] h) (Inv [r, n, d] h)) h
      (Defs.start regs ret spec.call.args [r, n, d]) := by
  unfold first
  dsimp only [spec, DivLimb.callee, A64.call]
  repeat wp_step
  wp_branch
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    have e : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
    refine MeetsH.back rfl ⟨[0], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    exact (At.start h r 0#64 d).done
  · rename_i z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact Going.start h r d (Limb.zero_not.1 z)

theorem body_wp (X : HCtx) (h K : Heap) (r n d ret c m : W64) (regs : Defs)
    (e : X.specs = specs callees []) (p : spec.pre [r, n, d] h) (g : Going h r n d c m K) :
    body.wpH X (MeetsH (A64.hcfg callees [] spec.call heads.cut) heads X.base spec.call
      (spec.post [r, n, d] h) fun off us K' => Inv [r, n, d] h off us K' ∧
        left [r, n, d] h off us K' < left [r, n, d] h 0x236c [c, m] K) K
      ((Defs.start regs ret spec.call.args [r, n, d]).loop 128 [c, m]) := by
  have ⟨wr, rd⟩ := g.room p
  have e1 : X.pre 35524 = Div128.Small := congrFun (congrArg Specs.pre e) 35524
  have e2 : X.fn 35524 = Div128.quotient := congrFun (congrArg Specs.fn e) 35524
  unfold body
  dsimp only [spec, DivLimb.callee, A64.call]
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*(m.toNat-1)) ?_ rd fun x hx => ?_
  · wp_vals
    exact limb_arm g p
  -- the call of `__udivti3`
  refine ⟨(congrFun e1 [x, c, d, 0#64]).mpr (small p), ?_⟩
  refine Prog.bind_allH fun q hq => ?_
  replace hq : q = Div128.quotient 0 [x, c, d, 0#64] := hq.trans (congrFun (congrFun e2 0) _)
  refine Prog.bind_allH fun _ _ => ?_
  have t := g.step p hx hq
  clear hx hq
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*(m.toNat-1)) q ?_ rfl wr ?_
  · wp_vals
    exact limb_arm g p
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rw [pred]
    exact g.more t (more.1 z)
  · repeat wp_step
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact g.last t (last.1 z)

end DivLimb

/-- **The machine code of `asif_m64_div_limb` is right.** -/
theorem div_limb {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (DivLimb.callee Calls64.asif_m64_div_limb) := by
  refine A64.hfn_cut (H := DivLimb.heads) (q := fun _ => DivLimb.body) (hs := [])
    Nat.lt_wfRel.wf DivLimb.Inv DivLimb.left DivLimb.first.eq (by decide +kernel) ?_ rfl
    (fun d m => List.mem_singleton.1 m ▸ udivti3.fn) (fun _ m => nomatch m) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨DivLimb.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl _
    match args, hl with
    | [r, n, d], _ => exact DivLimb.first_wp X K r n d ret regs
  · intro X h K args regs ret _ e hl p d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, n, d], _, [c, m], _ => exact DivLimb.body_wp X h K r n d ret c m regs e p i

end AsIf.AArch64.Machine64
