import AsIf.Machine.Step
import AsIf.Machine.Math64.Order
import AsIf.AArch64.Math64.Copy
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.Sub

/-!
The bytes of `asif_m64_order` in the AArch64 image compare two arrays, with the contracts of
`asif_m64_limbs`, `asif_m64_copy`, `asif_m64_sub` and `asif_m64_free`.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Order

open AsIf.Machine.Order

set_option maxRecDepth 100000

def contract : HCallee := Machine.Order.callee Calls64.asif_m64_order

/-- `contract` is about the code with this name. -/
theorem call_id : contract.call.id = Image64.asif_m64_order.offset := rfl

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs, Copy.callee Calls64.asif_m64_copy,
  Sub.callee Calls64.asif_m64_sub, Free.callee Calls64.asif_m64_free]

/-- The registers at the loop: the array in `x20`, the borrow in `x21`, the index in `x8`, and the
limbs so far in `x22`. The size is in `x19`, and eight registers are on the stack. -/
def head : Head where
  vars := [(20, .word, 64), (21, .word, 64), (8, .word, 64), (22, .word, 64)]
  regs := (31, .plus 31 (2^64-64)) :: (19, .node 2) ::
    (A64.keep.drop 5).map fun r => (r, .node r)
  saved := [(2^64-64, .node 24), (2^64-56, .node 23), (2^64-48, .node 22), (2^64-40, .node 21),
    (2^64-32, .node 20), (2^64-24, .node 19), (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x25b0, head)]
def cfg : Cfg := A64.hcfg [] callees contract.call heads.cut

machine_literal first := cfg.prog contract.call.args 70
machine_literal body := run cfg 70 0x25b0 (head.state cfg)

example : (cfg.shape contract.call && first.all (Exit.goes cfg heads contract.call)) = true := by
  decide +kernel
example : body.all (Exit.goes cfg heads contract.call) = true := by decide +kernel

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [a, b, n], [d, c, i, f] => At h a b n d c i f K
  | _, _ => False

/-- The number of steps to do. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 2 0).toNat - (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (K : Heap) (a b n ret : W64) (regs : Defs)
    (e : X.specs = HeapCalls.specs [] callees) (p : Order.pre [a, b, n] K) :
    first.wpH X (MeetsH cfg heads X.base contract.call (Order.post [a, b, n] K) (Inv [a, b, n] K)) K
      (Defs.start regs ret contract.call.args [a, b, n]) := by
  obtain ⟨pa, pb, pos⟩ := p
  unfold first
  refine Prog.heap1 e rfl [n] rfl trivial fun d K1 post => ?_
  obtain ⟨_, ne, hv, room, fresh, rfl⟩ := post
  cases hv
  have o := Own.start pos room fresh
  refine Prog.heap0 e rfl [d, a, n] rfl (o.ready pa) fun K2 post => ?_
  have o := o.copy pa post
  refine Prog.heap1 e rfl [d, b, n] rfl (o.ready pb) fun c K3 post => ?_
  have ⟨hc, o⟩ := o.sub pb post
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · -- the first difference is not negative
    replace z : c = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    have o := Own.first hc z o
    repeat wp_step
    wp_branch
    · rename_i z2
      refine Prog.heap0 e rfl [d] rfl (o.free_pre ne) fun K6 post => ?_
      cases o.free_post post
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
      rw [result_one pos ?_]
      wp_vals
      exact Limb.arm_lt.1 z2
    · rename_i z2
      have s := At.start ne o hc
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact s (Limb.arm_le.1 z2)
  · replace z : c ≠ 0#64 := by
      wp_vals
      exact Limb.zero_ne.1 z
    refine Prog.heap0 e rfl [d, b, n] rfl (o.ready pb) fun K4 post => ?_
    have o := o.copy pb post
    refine Prog.heap1 e rfl [d, a, n] rfl (o.ready pa) fun w K5 post => ?_
    have ⟨_, o⟩ := o.sub pa post
    have o := Own.second hc z o
    repeat wp_step
    wp_branch
    · rename_i z2
      refine Prog.heap0 e rfl [d] rfl (o.free_pre ne) fun K6 post => ?_
      cases o.free_post post
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
      rw [result_one pos ?_]
      wp_vals
      exact Limb.arm_lt.1 z2
    · rename_i z2
      have s := At.start ne o hc
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact s (Limb.arm_le.1 z2)

theorem body_wp (X : HCtx) (h K : Heap) (a b n ret d c i f : W64) (regs : Defs)
    (e : X.specs = HeapCalls.specs [] callees) (inv : Inv [a, b, n] h 0x25b0 [d, c, i, f] K) :
    body.wpH X (MeetsH cfg heads X.base contract.call (Order.post [a, b, n] h) fun off us K' =>
        Inv [a, b, n] h off us K' ∧
          left [a, b, n] h off us K' < left [a, b, n] h 0x25b0 [d, c, i, f] K) K
      ((Defs.start regs ret contract.call.args [a, b, n]).loop 128 [d, c, i, f]) := by
  have t : At h a b n d c i f K := inv
  unfold body
  repeat wp_step
  refine Prog.peek_at (d.toNat + 8*i.toNat) ?_ t.rd fun x hx => ?_
  · wp_vals
    exact Limb.shl_at t.limit
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    have s := t.more hx (Limb.arm_ne.1 (by wp_vals; exact z))
    rw [BitVec.or_comm] at s
    clear hx z
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨s, Nat.sub_lt_sub_left t.lt (Limb.succ t.lt ▸ Nat.lt_succ_self _)⟩
  · have s := t.last hx (Limb.arm_eq.1 (by wp_vals; exact z))
    rw [BitVec.or_comm] at s
    clear hx z
    repeat wp_step
    refine Prog.heap0 e rfl [d] rfl (t.own.free_pre t.ne) fun K6 post => ?_
    cases t.own.free_post post
    repeat wp_step
    wp_branch
    all_goals rename_i z
    all_goals repeat wp_step
    all_goals unfold Prog.wpH
    all_goals refine MeetsH.back rfl ⟨[up _], rfl, ⟨⟨?_, up_small _⟩, trivial⟩, rfl, rfl⟩
    all_goals rw [s]
    · have w : (x ||| f == 0#64) = false := by wp_vals; exact z
      rw [w]
      wp_prune
      refine congrArg (BitVec.setWidth 32) (?_ : _ = _)
      wp_vals
      exact arm_one_two c
    · have w : (x ||| f == 0#64) = true := by wp_vals; exact z
      rw [w]
      rfl

/-- **The machine code of `asif_m64_order` is right**, if its four callees are. -/
theorem fn {E : Env} {Ab : State → Prop} (callee : ∀ d ∈ callees, A64.HFn E Ab d) :
    A64.HFn E Ab contract := by
  refine A64.hfn_cut (l := []) (H := heads) (q := fun _ => body) Nat.lt_wfRel.wf Inv left first.eq
    (by decide +kernel) ?_ rfl (fun _ h => nomatch h) callee ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ hs hl p
    match args, hl with
    | [a, b, n], _ => exact first_wp X K a b n ret regs hs p
  · intro X K₀ K args regs ret _ hs hl _ d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [a, b, n], _, [d, c, i, f], _ => exact body_wp X K₀ K a b n ret d c i f regs hs ‹_›

end Order

/-- `asif_m64_order` compares two arrays of `n` limbs, for `0 < n`, or ends in `abort`. This assumes
what `Library` says about the C library. -/
theorem order {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (Machine.Order.callee Calls64.asif_m64_order) :=
  Order.fn fun d hd => by
    simp only [Order.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact limbs
    · exact copy E Ab
    · exact sub E Ab
    · exact free

end AsIf.AArch64.Machine64
