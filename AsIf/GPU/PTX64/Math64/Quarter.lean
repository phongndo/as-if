import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.HeapLoop
import AsIf.GPU.PTX64.Math64.Add
import AsIf.GPU.PTX64.Math64.Pi
import AsIf.GPU.PTX64.Math64.Shr
import AsIf.GPU.PTX64.Math64.Tail
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.Quarter

/-!
The PTX text of `asif_m64_quarter`: it reduces an angle to a quarter turn, writes the remainder into
the array `t` of the caller, and gives back all memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

-- The guard, the size of the arrays, `h`, `r`, the quarter turns, `d` and the number of doublings.
ptx_heap_lift asif_m64_quarter [(0x3e, {
    vars := [(132, .word, 32), (136, .word, 64), (152, .word, 64), (156, .word, 64),
      (157, .word, 64), (160, .word, 64), (168, .word, 64)]
    regs := [(64, .node 64), (140, .node 0), (144, .node 32), (475, .node 65)] })]

namespace Quarter

open Progs.asif_m64_quarter AsIf.Machine.Quarter

abbrev spec : HSpec := HSpecs.asif_m64_quarter
abbrev call : Call := Lib.asif_m64_quarter.hcall spec

/-- What the calls do. -/
abbrev Calls (X : HCtx) : Prop := X.specs = HeapCalls.specs (callees Lib.asif_m64_quarter.keep 0 [])
  (hcallees Lib.asif_m64_quarter.keep 0 [Lib.asif_m64_limbs.hcallee HSpecs.asif_m64_limbs,
    Lib.asif_m64_pi.hcallee HSpecs.asif_m64_pi,
    Lib.asif_m64_shr.hcallee HSpecs.asif_m64_shr,
    Lib.asif_m64_whole.hcallee HSpecs.asif_m64_whole,
    Lib.asif_m64_copy.hcallee HSpecs.asif_m64_copy,
    Lib.asif_m64_add.hcallee HSpecs.asif_m64_add,
    Lib.asif_m64_sub.hcallee HSpecs.asif_m64_sub,
    Lib.asif_m64_part.hcallee HSpecs.asif_m64_part,
    Lib.asif_m64_free.hcallee HSpecs.asif_m64_free])

def Inv (args : List W64) (K₀ : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [t, m, u, dn, n], [g, l, h, r, q, d, c] =>
    (h.toNat % 8 = 0 ∧ r.toNat % 8 = 0 ∧ d.toNat % 8 = 0) ∧
      Quarter.At K₀ t m u dn n h r d q c l g K
  | _, _ => False

/-- The number of doublings to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 6 0).toNat

/-- `shl.b32` does not need the upper half of the register. -/
theorem shl_low (q : W64) : (Un.zext 32).eval (Bi.shl.eval q 1#64) =
    (Un.zext 32).eval (Bi.shl.eval ((Un.zext 32).eval q) 1#64) := by
  refine congrArg up ?_
  show BitVec.setWidth 32 (q <<< 1) = BitVec.setWidth 32 (up (lo q) <<< 1)
  apply BitVec.eq_of_toNat_eq
  simp only [up, lo, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  omega

theorem first_wp (X : HCtx) (es : Calls X) (K₀ : Heap) (t m u dn n ret : W64) (regs : Defs)
    (p : spec.pre [t, m, u, dn, n] K₀) :
    first.wpH X (MeetsH cfg heads X.base call (Quarter.post [t, m, u, dn, n] K₀)
      (Inv [t, m, u, dn, n] K₀)) K₀ (Defs.start regs ret spec.args [t, m, u, dn, n]) := by
  obtain ⟨⟨at', n0, n1⟩, t8, -⟩ := p
  have b := (Blocks.start K₀).borrow at' n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  repeat wp_step
  rename_i a1 h1 a2 h2 g h3 a4 h4 l h5
  subst h1 h2 h4
  have hg : g.toNat = guard (lo u) := h3 ▸ arm_guard u
  have hl : l.toNat = n.toNat + guard (lo u) := h5 ▸ arm_size n1 hg
  have gl := guard_le (lo u)
  clear h3 h5
  have l0 : 0 < l.toNat := by omega
  have l1 : l.toNat < 2^57 := by omega
  heap_call es [⟨h0, h8, b⟩] := limbs_on b l0
  heap_call es [⟨r0, r8, b⟩] := limbs_on b l0
  heap_call es [⟨d0, d8, b⟩] := limbs_on b l0
  blocks_list b
  ptx_call es b := Pi.on b 1 (n := l) rfl (by simp) l0 l1
  ptx_call es b := Shr.on b 1 (s := 1#64) (n := l) rfl (by simp)
  rename_i s hs
  subst hs
  ptx_call es b := Whole.on b 2 (c := m) (n := l) rfl (by simp) l0
  ptx_call es b := Shr.on b 2 (s := (Un.zext 32).eval ((Un.zext 32).eval dn + 53#64)) (n := l) rfl
    (by simp)
  rw [down_add] at b
  replace b : Blocks K₀ (arrays t _ _ _ (K₀.words 8 t.toNat n.toNat) l.toNat
    (turns m (lo dn) l.toNat 0)) _ := b
  wp_branch
  all_goals
    rename_i z
    wp_vals
    replace z := (TanSide.test u).symm.trans z
  · have u0 : lo u = 0#32 := by simpa using z
    unfold arrays at b
    have z4 := (sizes m (lo dn) l.toNat 0).2
    repeat wp_step
    ptx_call es b := Part.on b 0 (s := g) (n := n) rfl (by simp) (b.source 2 rfl (by decide) z4)
      rfl (by omega)
    ptx_call es b := Free.on b 1 rfl h0
    ptx_call es b := Free.on b 1 rfl r0
    ptx_call es b := Free.on b 1 rfl d0
    subst hQ
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, none u0 hl hg b⟩
  · have u0 : lo u ≠ 0#32 := by simpa using z
    repeat wp_step
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact ⟨⟨h8, r8, d8⟩, At.start ⟨h0, r0, d0⟩ u0 hl hg b⟩

theorem body_wp (X : HCtx) (es : Calls X) (K₀ K : Heap) (t m u dn n ret g l h r q d c : W64)
    (regs : Defs) (p : spec.pre [t, m, u, dn, n] K₀)
    (inv : Inv [t, m, u, dn, n] K₀ 0x3e [g, l, h, r, q, d, c] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Quarter.post [t, m, u, dn, n] K₀)
      fun off us K' => Inv [t, m, u, dn, n] K₀ off us K' ∧ left [t, m, u, dn, n] K₀ off us K' <
        left [t, m, u, dn, n] K₀ 0x3e [g, l, h, r, q, d, c] K) K
      ((Defs.start regs ret spec.args [t, m, u, dn, n]).loop 128 [g, l, h, r, q, d, c]) := by
  obtain ⟨⟨-, n0, n1⟩, t8, -⟩ := p
  obtain ⟨⟨h8, r8, d8⟩, s⟩ := inv
  have ⟨⟨h0, r0, d0⟩, c0, cl, hg, hl, hq, b⟩ := s
  have ⟨l0, l1⟩ := s.lengths n1
  have ⟨z1, z2⟩ := sizes m (lo dn) l.toNat ((lo u).toNat - c.toNat)
  have z3 := half_length l.toNat
  have nx := next m (lo dn) l.toNat ((lo u).toNat - c.toNat) rfl rfl rfl
  generalize turns m (lo dn) l.toNat ((lo u).toNat - c.toNat) = st at b hq z1 z2 nx
  have go {K' : Heap} {T : List W64} {s u : Turns} (e : u = s)
      (b : Blocks K₀ (arrays t h r d T l.toNat s) K') : Blocks K₀ (arrays t h r d T l.toNat u) K' :=
    e ▸ b
  have z4 := (sizes m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body1
  unfold arrays at b
  repeat wp_step
  ptx_call es b := Copy.on b 3 (n := l) rfl z1 (b.source 2 rfl (by decide) z2)
  ptx_call es [⟨-, b⟩] := Add.on b 2 (n := l) rfl z2 (b.source 3 rfl (by decide) (by simp [z1]))
  ptx_call es b := Copy.on b 3 (n := l) rfl (by simp [z1])
    (b.source 2 rfl (by decide) (by simp [z2]))
  -- No `ptx_call` here: `obtain` would reduce the goal, and with it the test of `c - 1`.
  have sb := Sub.on b 3 (n := l) rfl (by simp [z1]) (b.source 1 rfl (by decide) z3)
  refine call1 es rfl [d, h, l] ?_ ?_ sb ?_
  · simp only [List.map_cons, List.map_nil]
    wp_defs
  · eights
  clear sb b
  intro x K' p
  have hx := p.1
  have b := p.2
  clear p
  rw [← hx] at nx
  clear hx
  repeat wp_step
  rename_i y1 e1 q' e2 y3 e3 y4 e4
  subst e1 e3 e4
  wp_branch
  all_goals rename_i z
  · -- the difference is negative
    replace z : x ≠ 0#64 := Limb.x86_more.1 z
    rw [beq_false_of_ne z] at nx
    replace b := go nx b
    have e : lo q' = (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2 := by
      rw [nx, e2, shl_low, arm_double, hq]
      rfl
    clear e2 nx z
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · replace z' : c + 0xffffffffffffffff#64 = 0#64 := by
        wp_vals
        exact Limb.zero_iff.1 z'
      unfold arrays at b
      repeat wp_step
      ptx_call es b := Part.on b 0 (s := g) (n := n) rfl (by simp) (b.source 2 rfl (by decide) z4)
        rfl (by omega)
      ptx_call es b := Free.on b 1 rfl h0
      ptx_call es b := Free.on b 1 rfl r0
      ptx_call es b := Free.on b 1 rfl d0
      subst hQ
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[Bi.and.eval q' 3#64], rfl, ⟨⟨?_, ?_⟩, trivial⟩, s.done z' e b⟩
      · refine congrArg lo (?_ : (Val.node _).eval _ _ = _)
        wp_vals
        rfl
      · rw [low_bits]
        exact Half.small _
    · replace z' : c + 0xffffffffffffffff#64 ≠ 0#64 := by
        wp_vals
        exact Limb.zero_ne.1 z'
      subst hQ
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨⟨h8, r8, d8⟩, s.more e b z'⟩, ?_⟩
      show (c + 0xffffffffffffffff#64).toNat < c.toNat
      rw [below c0]
      omega
  · -- the difference is the new remainder
    replace z : x = 0#64 := Limb.x86_last.1 z
    rw [z] at nx
    clear z
    repeat wp_step
    rename_i q1 e1
    ptx_call es b := Copy.on b 2 (n := l) rfl (by simp [z2])
      (b.source 3 rfl (by decide) (by simp [z1]))
    replace b := go nx b
    have e : lo q1 = (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2 := by
      rw [nx, e1, e2, shl_low, arm_one, hq]
      rfl
    clear e1 e2 nx
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · replace z' : c + 0xffffffffffffffff#64 = 0#64 := by
        wp_vals
        exact Limb.zero_iff.1 z'
      unfold arrays at b
      repeat wp_step
      ptx_call es b := Part.on b 0 (s := g) (n := n) rfl (by simp) (b.source 2 rfl (by decide) z4)
        rfl (by omega)
      ptx_call es b := Free.on b 1 rfl h0
      ptx_call es b := Free.on b 1 rfl r0
      ptx_call es b := Free.on b 1 rfl d0
      subst hQ
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[Bi.and.eval q1 3#64], rfl, ⟨⟨?_, ?_⟩, trivial⟩, s.done z' e b⟩
      · refine congrArg lo (?_ : (Val.node _).eval _ _ = _)
        wp_vals
        rfl
      · rw [low_bits]
        exact Half.small _
    · replace z' : c + 0xffffffffffffffff#64 ≠ 0#64 := by
        wp_vals
        exact Limb.zero_ne.1 z'
      subst hQ
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨⟨h8, r8, d8⟩, s.more e b z'⟩, ?_⟩
      show (c + 0xffffffffffffffff#64).toNat < c.toNat
      rw [below c0]
      omega

end Quarter

/-- **The PTX text of `asif_m64_quarter` keeps its contract**, if the functions that it calls do. -/
theorem Quarter.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (pi : HFulfils W Lib.asif_m64_pi HSpecs.asif_m64_pi)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (copy : HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (sub : HFulfils W Lib.asif_m64_sub HSpecs.asif_m64_sub)
    (part : HFulfils W Lib.asif_m64_part HSpecs.asif_m64_part)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_quarter HSpecs.asif_m64_quarter := by
  ptx_heap_start asif_m64_quarter [] Quarter.Inv Quarter.left
  · intro X K args regs ret _ _ es hl p
    match args, hl with
    | [t, m, u, dn, n], _ => exact Quarter.first_wp X es K t m u dn n ret regs p
  · intro X K₀ K args regs ret _ _ es hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [t, m, u, dn, n], _, [g, l, h, r, q, d, c], _ =>
      exact Quarter.body_wp X es K₀ K t m u dn n ret g l h r q d c regs p inv

@[inherit_doc Quarter.right]
theorem quarter {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_quarter HSpecs.asif_m64_quarter :=
  Quarter.right h limbs (pi h limbs free) shr whole copy add sub part free

end AsIf.GPU.PTX64.Machine64
