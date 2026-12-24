import AsIf.GPU.PTX64.HeapLoop
import AsIf.GPU.PTX64.Math64.Copy
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.Sub
import AsIf.Machine.Math64.Order

/-!
**The PTX text of `asif_m64_order` keeps the contract `Order`**: it compares two arrays of `n` limbs,
for `0 < n`, or ends the thread through `asif_ptx_abort`. It has an array of its own, for a
difference, and gives it back.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

-- `c = 0` for the first borrow `c`, the array, the address of the next limb, the number of steps to
-- do and the limbs so far.
ptx_heap_lift asif_m64_order [(0x32, {
    vars := [(134, .word, 1), (144, .word, 64), (156, .word, 64), (160, .word, 64),
      (164, .word, 64)]
    regs := [(64, .node 64), (475, .node 65)] })]

namespace Order

open Machine.Order Progs.asif_m64_order

abbrev spec : HSpec := HSpecs.asif_m64_order
abbrev call : Call := Lib.asif_m64_order.hcall spec

/-- The functions that `asif_m64_order` calls. -/
abbrev specs : Specs := HeapCalls.specs (PTX64.callees Lib.asif_m64_order.keep 0 [])
  (PTX64.hcallees Lib.asif_m64_order.keep 0 [Lib.asif_m64_limbs.hcallee HSpecs.asif_m64_limbs,
    Lib.asif_m64_copy.hcallee HSpecs.asif_m64_copy, Lib.asif_m64_sub.hcallee HSpecs.asif_m64_sub,
    Lib.asif_m64_free.hcallee HSpecs.asif_m64_free])

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [a, b, n], [u, d, q, m, f] => ∃ c i : W64, u = Bi.eq.eval c 0#64 ∧ q = d + 8#64 * i ∧
      m = n - i ∧ d.toNat % 8 = 0 ∧ AsIf.Machine.Order.At h a b n d c i f K
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 3 0).toNat

theorem less_one (n : W64) : n + 18446744073709551615#64 = n - 1#64 := by
  rw [BitVec.sub_eq_add_neg, show -(1#64) = (18446744073709551615#64 : W64) from by decide]

/-- `selp` with a condition. -/
theorem select (p : Bool) (a b : W64) : Tr.sel.eval (bit64 p) a b = cond p a b := by
  cases p <;> rfl

theorem first_wp (X : HCtx) (K : Heap) (a b n ret : W64) (regs : Defs)
    (e : X.specs = specs) (p : spec.pre [a, b, n] K) :
    first.wpH X (MeetsH cfg heads X.base call (Order.post [a, b, n] K) (Inv [a, b, n] K)) K
      (Defs.start regs ret spec.args [a, b, n]) := by
  obtain ⟨⟨pa, pb, pos⟩, a8, b8, -⟩ := p
  unfold first
  refine Prog.heap1 e rfl [n] rfl ⟨trivial, trivial⟩ fun d K1 post => ?_
  obtain ⟨⟨_, ne, hv, room, fresh, rfl⟩, d8, -⟩ := post
  cases hv
  have o := Own.start pos room fresh
  refine Prog.heap0 e rfl [d, a, n] rfl ⟨o.ready pa, d8, a8, trivial⟩ fun K2 post => ?_
  have o := o.copy pa post
  refine Prog.heap1 e rfl [d, b, n] rfl ⟨o.ready pb, d8, b8, trivial⟩ fun c K3 post => ?_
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
      refine Prog.heap0 e rfl [d] rfl ⟨o.free_pre ne, trivial⟩ fun K6 post => ?_
      cases o.free_post post
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
      rw [result_one pos ?_]
      wp_vals
      exact Limb.lt_iff.1 z2
    · rename_i z2
      have s := At.start ne o hc
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      exact ⟨_, 1#64, rfl, rfl, less_one n, d8, s (Nat.le_of_not_lt (LimbLoops.above.1 z2))⟩
  · replace z : c ≠ 0#64 := by
      wp_vals
      exact Limb.zero_ne.1 z
    refine Prog.heap0 e rfl [d, b, n] rfl ⟨o.ready pb, d8, b8, trivial⟩ fun K4 post => ?_
    have o := o.copy pb post
    refine Prog.heap1 e rfl [d, a, n] rfl ⟨o.ready pa, d8, a8, trivial⟩ fun w K5 post => ?_
    have ⟨_, o⟩ := o.sub pa post
    have o := Own.second hc z o
    repeat wp_step
    wp_branch
    · rename_i z2
      refine Prog.heap0 e rfl [d] rfl ⟨o.free_pre ne, trivial⟩ fun K6 post => ?_
      cases o.free_post post
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, ?_, rfl⟩
      rw [result_one pos ?_]
      wp_vals
      exact Limb.lt_iff.1 z2
    · rename_i z2
      have s := At.start ne o hc
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      exact ⟨_, 1#64, rfl, rfl, less_one n, d8, s (Nat.le_of_not_lt (LimbLoops.above.1 z2))⟩

theorem body_wp (X : HCtx) (h K : Heap) (a b n ret u d q m f : W64) (regs : Defs)
    (e : X.specs = specs) (inv : Inv [a, b, n] h 0x32 [u, d, q, m, f] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Order.post [a, b, n] h) fun off us K' =>
        Inv [a, b, n] h off us K' ∧
          left [a, b, n] h off us K' < left [a, b, n] h 0x32 [u, d, q, m, f] K) K
      ((Defs.start regs ret spec.args [a, b, n]).loop 128 [u, d, q, m, f]) := by
  obtain ⟨c, i, rfl, rfl, rfl, d8, t⟩ := inv
  unfold body1
  ptx_gate (at_limb d8 i)
  refine Prog.peek_at (d.toNat + 8*i.toNat) ?_ t.rd fun x hx => ?_
  · wp_vals
    exact Limb.mul_at t.limit
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · have s := t.last hx (LimbLoops.x86_end.1 (by wp_vals; exact z))
    rw [BitVec.or_comm] at s
    clear hx z
    repeat wp_step
    refine Prog.heap0 e rfl [d] rfl ⟨t.own.free_pre t.ne, trivial⟩ fun K6 post => ?_
    cases t.own.free_post post
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[up _], rfl, ⟨⟨?_, up_small _⟩, trivial⟩, rfl, rfl⟩
    rw [s]
    refine congrArg (BitVec.setWidth 32) (?_ : _ = _)
    wp_vals
    exact (select _ _ _).trans (congrArg (cond _ _) (select _ _ _))
  · have s := t.more hx (LimbLoops.x86_on.1 (by wp_vals; exact z))
    rw [BitVec.or_comm] at s
    clear hx z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨c, i + 1#64, rfl, Limb.mul_next d i, Limb.sub_next n i, d8, s⟩,
      LimbLoops.left_down t.lt⟩

end Order

/-- **The PTX text of `asif_m64_order` is right**, if `malloc` and `free` of the system keep their
contracts. -/
theorem order {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order := by
  ptx_heap_start asif_m64_order [limbs h y, copy, sub, free h y] Order.Inv Order.left
  · intro X K args regs ret _ _ e hl p
    match args, hl with
    | [a, b, n], _ => exact Order.first_wp X K a b n ret regs e p
  · intro X h K args regs ret _ _ e hl _ d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [a, b, n], _, [u, d, q, m, f], _ => exact Order.body_wp X h K a b n ret u d q m f regs e inv

end AsIf.GPU.PTX64.Machine64
