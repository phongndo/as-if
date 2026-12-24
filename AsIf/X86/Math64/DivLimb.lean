import AsIf.X86.Calls64
import AsIf.X86.Math64.Div128
import AsIf.Machine.Math64.DivLimb

/-!
The bytes of `asif_m64_div_limb` in the x86-64 image do what `asif_m64_div_limb` does, for every
array and every divisor that is not zero, in every state that `Ready` describes. The function always
returns, if `__udivti3` does (`udivti3` in `Div128.lean` says so).
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls AsIf.Machine.DivLimb

namespace DivLimb

set_option maxRecDepth 100000

abbrev spec : HCallee := DivLimb.callee Calls64.asif_m64_div_limb
abbrev callees : Callees := [Math64.udivti3 Calls64.__udivti3]

/-- The registers at the loop: the remainder in `rsi` and the number of steps to do in `r14`. -/
def head : Head where
  vars := [(6, .word, 64), (14, .word, 64)]
  regs := [(3, .node 2), (4, .plus 4 (2^64-40)), (5, .node 5), (13, .node 13), (15, .node 7)]
  saved := [(0, .node 127), (2^64-8, .node 15), (2^64-16, .node 14), (2^64-24, .node 12),
    (2^64-32, .node 3)]

def heads : Heads := [(0x15c8, head)]

machine_literal first := (X64.hcfg callees [] spec.call heads.cut).prog spec.call.args 50
machine_literal body := run (X64.hcfg callees [] spec.call heads.cut) 50 0x15c8
  (head.state (X64.hcfg callees [] spec.call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, d], [c, m] => Going h r n d c m K
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (r n d ret : W64) (regs : Defs) :
    first.wpH X (MeetsH (X64.hcfg callees [] spec.call heads.cut) heads X.base spec.call
      (spec.post [r, n, d] h) (Inv [r, n, d] h)) h
      (Defs.start regs ret spec.call.args [r, n, d]) := by
  unfold first
  dsimp only [spec, DivLimb.callee, X64.call]
  repeat wp_step
  wp_branch
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[0], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    have e : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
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
    body.wpH X (MeetsH (X64.hcfg callees [] spec.call heads.cut) heads X.base spec.call
      (spec.post [r, n, d] h) fun off us K' => Inv [r, n, d] h off us K' ∧
        left [r, n, d] h off us K' < left [r, n, d] h 0x15c8 [c, m] K) K
      ((Defs.start regs ret spec.call.args [r, n, d]).loop 128 [c, m]) := by
  have ⟨wr, rd⟩ := g.room p
  have e1 : X.pre 33008 = Div128.Small := congrFun (congrArg Specs.pre e) 33008
  have e2 : X.fn 33008 = Div128.quotient := congrFun (congrArg Specs.fn e) 33008
  unfold body
  dsimp only [spec, DivLimb.callee, X64.call]
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*(m.toNat-1)) ?_ rd fun x hx => ?_
  · wp_vals
    exact limb_x86 g p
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
    exact limb_x86 g p
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rw [pred] at z ⊢
    exact g.more t (Limb.x86_more.1 z)
  · repeat wp_step
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    rw [pred] at z
    exact g.last t (Limb.x86_last.1 z)

end DivLimb

/-- **The machine code of `asif_m64_div_limb` is right.** -/
theorem div_limb {E : Env} {Ab : State → Prop} :
    X64.HFn E Ab (DivLimb.callee Calls64.asif_m64_div_limb) := by
  refine X64.hfn_cut (H := DivLimb.heads) (q := fun _ => DivLimb.body) (hs := [])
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

end AsIf.X86.Machine64
