import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.Add
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_add` keeps the contract `Add`**: for two arrays that do not meet or are
the same, it adds one to the other, returns the carry, and changes nothing else.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

-- The two addresses, the number of steps to do and the carry.
ptx_heap_lift asif_m64_add [(0x9, {
    vars := [(156, .word, 64), (160, .word, 64), (164, .word, 64), (168, .word, 64)]
    regs := [(64, .node 64), (132, .const 0), (475, .node 65)] })]

namespace Add

open Machine.Add Progs.asif_m64_add

abbrev spec : HSpec := HSpecs.asif_m64_add
abbrev call : Call := Lib.asif_m64_add.hcall spec

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, a, n], [p, q, m, c] => ∃ i : W64, i.toNat < n.toNat ∧ p = r + 8#64 * i ∧
      q = a + 8#64 * i ∧ m = n - i ∧ AsIf.Machine.Add.At h r a n i.toNat c K
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

/-- The carry of a step, from `add.cc` and `addc`. -/
theorem carry (x y c : W64) :
    (Bi.add.eval (Tr.carry.eval x c 0#64) (Tr.carry.eval (Bi.add.eval x c) y 0#64)).toNat
      = (c.toNat + x.toNat) / 2^64 + ((c + x).toNat + y.toNat) / 2^64 := by
  rw [← carries, show Bi.add.eval x c = Bi.add.eval c x from BitVec.add_comm x c,
    show Tr.carry.eval x c 0#64 = Tr.carry.eval c x 0#64 from
      congrArg (fun k => BitVec.ofNat 64 ((k + 0) / 2^64)) (Nat.add_comm ..)]

theorem first_wp (X : HCtx) (h : Heap) (r a n ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (post [r, a, n] h) (Inv [r, a, n] h)) h
      (Defs.start regs ret spec.args [r, a, n]) := by
  unfold first
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.back rfl ⟨[0], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    have e : n = 0#64 := by
      wp_vals
      exact zero_iff.1 z
    subst e
    exact (AsIf.Machine.Add.At.start h r a 0#64).done
  · refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, zero_not.1 z, (BitVec.add_zero r).symm, (BitVec.add_zero a).symm,
      (BitVec.sub_zero n).symm, AsIf.Machine.Add.At.start h r a n⟩

theorem body_wp (X : HCtx) (h K : Heap) (r a n ret q s m c : W64) (regs : Defs)
    (p : spec.pre [r, a, n] h) (inv : Inv [r, a, n] h 9 [q, s, m, c] K) :
    body1.wpH X (MeetsH cfg heads X.base call (post [r, a, n] h) fun off us K' =>
        Inv [r, a, n] h off us K' ∧
          left [r, a, n] h off us K' < left [r, a, n] h 9 [q, s, m, c] K) K
      ((Defs.start regs ret spec.args [r, a, n]).loop 128 [q, s, m, c]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, t⟩ := inv
  obtain ⟨p, r8, a8, -⟩ := p
  have ⟨wr, rd, ra⟩ := t.room p lt
  have ⟨lr, la⟩ := limits p lt
  unfold body1
  ptx_gate (at_limb r8 i)
  refine Prog.peek_at (r.toNat + 8*i.toNat) ?_ rd fun x hx => ?_
  · wp_vals
    exact step_at lr
  ptx_gate (at_limb a8 i)
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ ra fun y hy => ?_
  · wp_vals
    exact step_at la
  have next := t.step p lt hx hy (carry x y c)
  clear hx hy
  ptx_gate (at_limb r8 i)
  refine Prog.put_at (r.toNat + 8*i.toNat) (c + x + y) ?_ ?_ wr ?_
  · wp_vals
    exact step_at lr
  · wp_vals
    exact congrArg (· + y) (BitVec.add_comm x c)
  repeat wp_step
  wp_branch
  all_goals
    unfold Prog.wpH
    rename_i z
  · refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact next.last (LimbLoops.x86_end.1 z)
  · refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    have ⟨lt', next⟩ := next.more (LimbLoops.x86_on.1 z)
    exact ⟨⟨i + 1#64, lt', Limb.mul_next r i, Limb.mul_next a i, Limb.sub_next n i, next⟩,
      LimbLoops.left_down lt⟩

end Add

/-- **The PTX text of `asif_m64_add` is right.** -/
theorem add {W : World} : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add := by
  ptx_heap_start asif_m64_add [] Add.Inv Add.left
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, a, n], _ => exact Add.first_wp X K r a n ret regs
  · intro X h K args regs ret _ _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, a, n], _, [q, s, m, c], _ => exact Add.body_wp X h K r a n ret q s m c regs p inv

end AsIf.GPU.PTX64.Machine64
