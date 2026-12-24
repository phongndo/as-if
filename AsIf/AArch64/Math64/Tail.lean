import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.Tail
import AsIf.AArch64.Math64.DivLimb
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.Mul
import AsIf.AArch64.Math64.Part
import AsIf.AArch64.Math64.Sub
import AsIf.AArch64.Math64.Whole

/-!
The bytes of `asif_m64_tail` in the AArch64 image keep the contract `Tail`: the code sums the series
of the source into the array `w`, and gives the heap back otherwise.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

variable {E : Env} {Ab : State → Prop}

namespace Tail

open Machine.Tail

set_option maxRecDepth 100000

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs, Whole.callee Calls64.asif_m64_whole,
  Mul.callee Calls64.asif_m64_mul, Part.callee Calls64.asif_m64_part,
  DivLimb.callee Calls64.asif_m64_div_limb, Sub.callee Calls64.asif_m64_sub,
  Free.callee Calls64.asif_m64_free]

def self : HCallee := Machine.Tail.callee Calls64.asif_m64_tail

/-- The registers at the loop: `t` in `x22`, `v` in `x23`, the divisor in `x24`, and the number of
terms in `x25`. `n` is in `x19`, `q` in `x20`, and `w` in `x21`. -/
def head : Head where
  vars := [(22, .word, 64), (23, .word, 64), (24, .word, 64), (25, .word, 64)]
  regs := [(19, .node 3), (20, .node 1), (21, .node 0), (31, .plus 31 (2^64-80))] ++
    (A64.keep.filter (Nat.blt 26)).filterMap fun r => cond (Nat.beq r 29) none (some (r, .node r))
  saved := [(2^64-80, .node 26), (2^64-72, .node 25), (2^64-64, .node 24), (2^64-56, .node 23),
    (2^64-48, .node 22), (2^64-40, .node 21), (2^64-32, .node 20), (2^64-24, .node 19),
    (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x27d8, head)]
def cfg : Cfg := A64.hcfg [] callees self.call heads.cut

machine_literal first := cfg.prog self.call.args 100
machine_literal body := run cfg 100 0x27d8 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [w, q, e, n], [t, v, d, c] => At h w q e n t v d c K
  | _, _ => False

/-- The number of terms to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat := (vs.getD 3 0).toNat

theorem body_wp (X : HCtx) (h K : Heap) (w q e n ret t v d c : W64) (regs : Defs)
    (es : X.specs = HeapCalls.specs [] callees) (p : Machine.Tail.pre [w, q, e, n] h)
    (inv : Inv [w, q, e, n] h 0x27d8 [t, v, d, c] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (Machine.Tail.post [w, q, e, n] h)
      fun off us K' => Inv [w, q, e, n] h off us K' ∧
        left [w, q, e, n] h off us K' < left [w, q, e, n] h 0x27d8 [t, v, d, c] K) K
      ((Defs.start regs ret self.call.args [w, q, e, n]).loop 128 [t, v, d, c]) := by
  obtain ⟨-, aq, ap, n0, n1, e1⟩ := p
  have s : At h w q e n t v d c K := inv
  have lw := below n0
  have ⟨⟨t0, v0⟩, c0, cl, dv, b⟩ := s
  have ⟨z1, z2, z3⟩ := sizes (w := h.words 8 w.toNat n.toNat) (q := h.words 8 q.toNat n.toNat)
    (n := n.toNat) (by simp) e.toNat (12*n.toNat - c.toNat)
  have nx := next (q := h.words 8 q.toNat n.toNat) (w := h.words 8 w.toNat n.toNat) (n := n.toNat)
    (i := 12*n.toNat - c.toNat) (e := e.toNat) (d := d) (by simp)
    (by omega) (by omega) (by omega) rfl
  generalize terms (h.words 8 w.toNat n.toNat) (h.words 8 q.toNat n.toNat) e.toNat n.toNat
    (12*n.toNat - c.toNat) = st at b z1 z2 z3 nx
  have go {K' : Heap} {s u : List W64 × List W64 × List W64} (e : u = s)
      (b : Blocks h (arrays w t v s) K') : Blocks h (arrays w t v u) K' := e ▸ b
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body
  unfold arrays at b
  dsimp only [self, Machine.Tail.callee, Calls64.asif_m64_tail, A64.call]
  repeat wp_step
  wp_call0 es (Mul.on b 2 (n := n) rfl z2 (b.source 0 rfl (by decide) z3)
    (b.kept aq n0 (by simpa [Block.size, z3] using ap))) => b
  wp_call0 es (Part.on b 1 (s := n + 0xffffffffffffffff#64) (n := n) rfl z1
    (b.source 2 rfl (by decide) (by simp; exact z2)) lw (by omega)) => b
  wp_call1 es (DivLimb.on b 1 (d := d + 0xffffffffffffffff#64) (n := n) rfl (by simp [z1])
    s.divs.1) => o ⟨-, b⟩
  wp_call1 es (DivLimb.on b 1 (d := d) (n := n) rfl (by simp [z1])
    s.divs.2) => o ⟨-, b⟩
  wp_call0 es (Whole.on b 0 (c := 1#64) (n := n) rfl (by simp [z3]) n0) => b
  -- No `wp_call1` here: `rcases` would reduce the goal, and with it the test of `c - 1`.
  have sb := Sub.on b 0 (n := n) rfl (by simp [z3]) (b.source 1 rfl (by decide) (by simp [z1]))
  refine Sym.Prog.on1 es rfl ⟨sb.1, fun u K' p => go nx (sb.2 u K' p).2⟩ ?_ fun o _ b => ?_
  · wp_args
  clear sb
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · replace z : c + 0xffffffffffffffff#64 ≠ 0#64 := by
      wp_vals
      exact beq_eq_false_iff_ne.1 z
    have r := s.more n1 b z
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    refine ⟨r, ?_⟩
    show (c + 0xffffffffffffffff#64).toNat < c.toNat
    rw [below c0]
    omega
  · replace z : c + 0xffffffffffffffff#64 = 0#64 := by
      wp_vals
      exact beq_iff_eq.1 z
    have b := s.last b z
    unfold arrays at b
    wp_call0 es (Free.on b 1 rfl t0) => b
    wp_call0 es (Free.on b 1 rfl v0) => b
    subst hQ
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [b.back]
    rfl

theorem first_wp (X : HCtx) (h : Heap) (w q e n ret : W64) (regs : Defs)
    (es : X.specs = HeapCalls.specs [] callees) (p : Machine.Tail.pre [w, q, e, n] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (Machine.Tail.post [w, q, e, n] h)
      (Inv [w, q, e, n] h)) h (Defs.start regs ret self.call.args [w, q, e, n]) := by
  obtain ⟨aw, aq, ap, n0, n1, e1⟩ := p
  have b := (Blocks.start h).borrow aw n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  dsimp only [self, Machine.Tail.callee, Calls64.asif_m64_tail, A64.call]
  repeat wp_step
  wp_call1 es (Limbs.on b (n := n) rfl n0) => t ⟨t0, b⟩
  wp_call1 es (Limbs.on b (n := n + n) (twice n1) (by omega)) => v ⟨v0, b⟩
  · wp_args
    exact shl_one n
  wp_call0 es (Whole.on b 0 (c := 1#64) (n := n) rfl (by simp) n0) => b
  have start (d c : W64) (hc : c.toNat = 12*n.toNat) (hd : d.toNat = e.toNat + 2*c.toNat) {K : Heap}
      (b : Blocks h (arrays w t v (terms (h.words 8 w.toNat n.toNat) (h.words 8 q.toNat n.toNat)
        e.toNat n.toNat 0)) K) : At h w q e n t v d c K :=
    ⟨⟨t0, v0⟩, by omega, by omega, hd, by
      rw [show 12*n.toNat - c.toNat = 0 by omega]; exact b⟩
  wp_branch
  · rename_i z
    exfalso
    wp_vals
    have z := congrArg BitVec.toNat (Limb.zero_iff.1 z)
    rw [arm_count n1] at z
    change _ = 0 at z
    omega
  · rename_i z
    clear z
    repeat wp_step
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    refine start _ _ ?_ ?_ b
    · exact arm_count n1
    · rw [arm_count n1, arm_first n1 e1]
      omega

/-- **The machine code of `asif_m64_tail` is right**, if that of its callees is. -/
theorem right (hs : ∀ d ∈ callees, A64.HFn E Ab d) : A64.HFn E Ab self := by
  refine A64.hfn_cut (l := []) (H := heads) (q := fun _ => body) Nat.lt_wfRel.wf Inv left first.eq
    (by decide +kernel) ?_ rfl (fun _ m => nomatch m) hs ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ es hl p
    match args, hl with
    | [w, q, e, n], _ => exact first_wp X K w q e n ret regs es p
  · intro X h K args regs ret _ es hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [w, q, e, n], _, [t, v, d, c], _ => exact body_wp X h K w q e n ret t v d c regs es p inv

end Tail

@[inherit_doc Tail.right]
theorem tail : A64.HFn E Ab (Machine.Tail.callee Calls64.asif_m64_tail) :=
  Tail.right fun d hd => by
    simp only [Tail.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact whole E Ab
    · exact mul
    · exact part E Ab
    · exact div_limb
    · exact sub E Ab
    · exact free

end AsIf.AArch64.Machine64
