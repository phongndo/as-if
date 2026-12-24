import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.HeapLoop
import AsIf.GPU.PTX64.Math64.DivLimb
import AsIf.GPU.PTX64.Math64.Mul
import AsIf.GPU.PTX64.Math64.Part
import AsIf.GPU.PTX64.Math64.Sub
import AsIf.GPU.PTX64.Math64.Whole
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.Tail

/-!
The PTX text of `asif_m64_tail`: it sums the series of the source into the array `w`, and gives back
all memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

-- The arrays `t` and `v`, the divisor and the number of terms to do.
ptx_heap_lift asif_m64_tail [(0x1c, {
    vars := [(152, .word, 64), (160, .word, 64), (168, .word, 64), (172, .word, 64)]
    regs := [(64, .node 64), (132, .plus 24 (2^64-1)), (136, .node 0), (140, .node 8),
      (148, .node 24), (475, .node 65)] })]

namespace Tail

open Progs.asif_m64_tail AsIf.Machine.Tail

abbrev spec : HSpec := HSpecs.asif_m64_tail
abbrev call : Call := Lib.asif_m64_tail.hcall spec

/-- What the calls do. -/
abbrev Calls (X : HCtx) : Prop := X.specs = HeapCalls.specs (callees Lib.asif_m64_tail.keep 0 [])
  (hcallees Lib.asif_m64_tail.keep 0 [Lib.asif_m64_limbs.hcallee HSpecs.asif_m64_limbs,
    Lib.asif_m64_whole.hcallee HSpecs.asif_m64_whole,
    Lib.asif_m64_mul.hcallee HSpecs.asif_m64_mul,
    Lib.asif_m64_part.hcallee HSpecs.asif_m64_part,
    Lib.asif_m64_div_limb.hcallee HSpecs.asif_m64_div_limb,
    Lib.asif_m64_sub.hcallee HSpecs.asif_m64_sub,
    Lib.asif_m64_free.hcallee HSpecs.asif_m64_free])

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [w, q, e, n], [t, v, d, c] => (t.toNat % 8 = 0 ∧ v.toNat % 8 = 0) ∧ Tail.At h w q e n t v d c K
  | _, _ => False

/-- The number of terms to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 3 0).toNat

/-- `mul.lo` of the number of terms. -/
theorem count {n : W64} (lt : n.toNat < 2^57) : (Bi.mul.eval n 12#64).toNat = 12*n.toNat := by
  show (n * 12#64).toNat = _
  rw [BitVec.toNat_mul]
  show n.toNat * 12 % 2^64 = _
  omega

/-- `mad.lo`: the first divisor. -/
theorem divisor {n e : W64} (lt : n.toNat < 2^57) (le : e.toNat < 2^60) :
    (Bi.add.eval (Bi.mul.eval n 24#64) e).toNat = e.toNat + 24*n.toNat := by
  show (n * 24#64 + e).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_mul]
  show (n.toNat * 24 % 2^64 + e.toNat) % 2^64 = _
  omega

theorem first_wp (X : HCtx) (es : Calls X) (h : Heap) (w q e n ret : W64) (regs : Defs)
    (p : spec.pre [w, q, e, n] h) :
    first.wpH X (MeetsH cfg heads X.base call (Tail.post [w, q, e, n] h) (Inv [w, q, e, n] h)) h
      (Defs.start regs ret spec.args [w, q, e, n]) := by
  obtain ⟨⟨aw, aq, ap, n0, n1, e1⟩, w8, q8, -⟩ := p
  have w2 : (Bi.shl.eval n 1#64).toNat = 2*n.toNat := by rw [shl_one, twice n1]
  have b := (Blocks.start h).borrow aw n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  repeat wp_step
  heap_call es [⟨t0, t8, b⟩] := limbs_on b n0
  rename_i m hm
  subst hm
  heap_call es [⟨v0, v8, b⟩] := limbs_on b (n := Bi.shl.eval n 1#64) (by rw [w2]; omega)
  rw [w2] at b
  clear w2
  blocks_list b
  ptx_call es b := Whole.on b 0 (c := 1#64) (n := n) rfl (by simp) n0
  have start (d c : W64) (hc : c.toNat = 12*n.toNat) (hd : d.toNat = e.toNat + 24*n.toNat)
      {K : Heap} (b : Blocks h (arrays w _ _ (terms (h.words 8 w.toNat n.toNat)
        (h.words 8 q.toNat n.toNat) e.toNat n.toNat 0)) K) : Tail.At h w q e n _ _ d c K :=
    ⟨⟨t0, v0⟩, by omega, by omega, by omega, by
      rw [show 12*n.toNat - c.toNat = 0 by omega]; exact b⟩
  wp_branch
  all_goals rename_i z
  · exfalso
    wp_vals
    have z : (Bi.mul.eval n 12#64).toNat = 0 := congrArg BitVec.toNat (Limb.zero_iff.1 z)
    rw [count n1] at z
    omega
  · clear z
    repeat wp_step
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨t8, v8⟩, start _ _ (count n1) (divisor n1 e1) b⟩

theorem body_wp (X : HCtx) (es : Calls X) (h K : Heap) (w q e n ret t v d c : W64) (regs : Defs)
    (p : spec.pre [w, q, e, n] h) (inv : Inv [w, q, e, n] h 0x1c [t, v, d, c] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Tail.post [w, q, e, n] h)
      fun off us K' => Inv [w, q, e, n] h off us K' ∧
        left [w, q, e, n] h off us K' < left [w, q, e, n] h 0x1c [t, v, d, c] K) K
      ((Defs.start regs ret spec.args [w, q, e, n]).loop 128 [t, v, d, c]) := by
  obtain ⟨⟨-, aq, ap, n0, n1, e1⟩, w8, q8, -⟩ := p
  obtain ⟨⟨t8, v8⟩, s⟩ := inv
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
  unfold body1
  unfold arrays at b
  repeat wp_step
  ptx_call es b := Mul.on b 2 (n := n) rfl z2 (b.source 0 rfl (by decide) z3)
    (b.kept aq n0 (by simpa [Block.size, z3] using ap))
  ptx_call es b := Part.on b 1 (s := n + 0xffffffffffffffff#64) (n := n) rfl z1
    (b.source 2 rfl (by decide) (by simp; exact z2)) (below n0) (by omega)
  ptx_call es [⟨-, b⟩] := DivLimb.on b 1 (d := d + 0xffffffffffffffff#64) (n := n) rfl
    (by simp [z1]) s.divs.1
  ptx_call es [⟨-, b⟩] := DivLimb.on b 1 (d := d) (n := n) rfl (by simp [z1]) s.divs.2
  ptx_call es b := Whole.on b 0 (c := 1#64) (n := n) rfl (by simp [z3]) n0
  -- No `ptx_call` here: `obtain` would reduce the goal, and with it the test of `c - 1`.
  have sb := Sub.on b 0 (n := n) rfl (by simp [z3]) (b.source 1 rfl (by decide) (by simp [z1]))
  refine call1 es rfl [w, t, n] ?_ ?_ ⟨sb.1, fun u K' p => go nx (sb.2 u K' p).2⟩ ?_
  · simp only [List.map_cons, List.map_nil]
    wp_defs
    exact rfl
  · eights
  clear sb b
  intro o K' b
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · replace z : c + 0xffffffffffffffff#64 = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    have b := s.last b z
    unfold arrays at b
    ptx_call es b := Free.on b 1 rfl t0
    ptx_call es b := Free.on b 1 rfl v0
    subst hQ
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [b.back]
    rfl
  · replace z : c + 0xffffffffffffffff#64 ≠ 0#64 := by
      wp_vals
      exact Limb.zero_ne.1 z
    have r := s.more n1 b z
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨⟨t8, v8⟩, r⟩, ?_⟩
    show (c + 0xffffffffffffffff#64).toNat < c.toNat
    rw [below c0]
    omega

end Tail

/-- **The PTX text of `asif_m64_tail` keeps its contract**, if the functions that it calls do. -/
theorem Tail.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (mul : HFulfils W Lib.asif_m64_mul HSpecs.asif_m64_mul)
    (part : HFulfils W Lib.asif_m64_part HSpecs.asif_m64_part)
    (div_limb : HFulfils W Lib.asif_m64_div_limb HSpecs.asif_m64_div_limb)
    (sub : HFulfils W Lib.asif_m64_sub HSpecs.asif_m64_sub)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_tail HSpecs.asif_m64_tail := by
  ptx_heap_start asif_m64_tail [] Tail.Inv Tail.left
  · intro X K args regs ret _ _ es hl p
    match args, hl with
    | [w, q, e, n], _ => exact Tail.first_wp X es K w q e n ret regs p
  · intro X h K args regs ret _ _ es hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [w, q, e, n], _, [t, v, d, c], _ =>
      exact Tail.body_wp X es h K w q e n ret t v d c regs p inv

@[inherit_doc Tail.right]
theorem tail {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_tail HSpecs.asif_m64_tail :=
  Tail.right h limbs whole mul part div_limb sub free

end AsIf.GPU.PTX64.Machine64
