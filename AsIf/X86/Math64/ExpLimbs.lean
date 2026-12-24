import AsIf.X86.Math64.LnTwo
import AsIf.X86.Math64.Mul
import AsIf.X86.Math64.Shr

/-!
The bytes of `asif_m64_exp_limbs` in the x86-64 image do what `asif_m64_exp_limbs` does, for every
size that C defines it for.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls

set_option maxRecDepth 100000

namespace ExpLimbs

open AsIf.Machine.ExpLimbs

abbrev spec : HCallee := ExpLimbs.callee Calls64.asif_m64_exp_limbs

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Copy.callee Calls64.asif_m64_copy,
  Shr.callee Calls64.asif_m64_shr, Whole.callee Calls64.asif_m64_whole,
  Mul.callee Calls64.asif_m64_mul, Part.callee Calls64.asif_m64_part,
  DivLimb.callee Calls64.asif_m64_div_limb, Add.callee Calls64.asif_m64_add,
  Sub.callee Calls64.asif_m64_sub]

/-- What the loops do not change: the size in `rbx`, the array of the caller in `r14`, and the index
of the limb where `part` starts in `r15`. -/
def fixed : List (Nat × Val) :=
  [(3, .node 1), (4, .plus 4 (2^64-72)), (14, .node 7), (15, .plus 1 (2^64-1))]

def saved : List (Nat × Val) := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15),
  (2^64-24, .node 14), (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

/-- The registers at the first loop: the own arrays in `r12` and `r13`, and the number of steps to
do in `rbp`. The third array and `minus` are on the stack. -/
def adding : Head where
  vars := [(12, .word, 64), (13, .word, 64), (5, .word, 64)]
  slots := [(2^64-56, .word, 64), (2^64-60, .word, 32)]
  regs := fixed
  saved := saved

/-- The same at the second loop, for the number of squares to do. -/
def squaring : Head where
  vars := [(12, .word, 64), (13, .word, 64), (5, .word, 64)]
  slots := [(2^64-56, .word, 64)]
  regs := fixed
  saved := saved

def heads : Heads := [(0x2657, adding), (0x25e6, squaring)]

machine_literal first := (X64.hcfg [] callees spec.call heads.cut).prog spec.call.args 200
machine_literal body1 := run (X64.hcfg [] callees spec.call heads.cut) 200 0x2657
  (adding.state (X64.hcfg [] callees spec.call heads.cut))
machine_literal body2 := run (X64.hcfg [] callees spec.call heads.cut) 200 0x25e6
  (squaring.state (X64.hcfg [] callees spec.call heads.cut))

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [w, r, minus, n], [t, v, c, x, z] =>
    off = 0x2657 ∧ z = (Un.zext 32).eval minus ∧ Adding h w r minus n x t v c K
  | [w, r, minus, n], [t, v, c, x] => off = 0x25e6 ∧ Squaring h w r minus n x t v c K
  | _, _ => False

/-- The number of steps to do: all squares come after the first loop. -/
def left (_ : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat + cond (Nat.beq off 0x2657) 9 0

/-- What is to prove at each end. -/
abbrev Ends (X : HCtx) (h : Heap) (w r minus n : W64) (I : Nat → List W64 → Heap → Prop) : Post :=
  MeetsH (X64.hcfg [] callees spec.call heads.cut) heads X.base spec.call
    (spec.post [w, r, minus, n] h) I

/-- `2 n` as the code computes it. -/
theorem twice {n : W64} (hn : HyperSize n) : (Bi.add.eval n n).toNat = 2*n.toNat := by
  have := hn.2
  show (n + n).toNat = _
  rw [BitVec.toNat_add]
  omega

/-- `6 n` as the code computes it. -/
theorem steps {n : W64} (hn : HyperSize n) :
    (Bi.add.eval (Bi.add.eval n n) (Bi.shl.eval (Bi.add.eval n n) 1#64)).toNat = 6*n.toNat := by
  have := hn.2
  rw [Limb.shl_one]
  show (n + n + (n + n + (n + n))).toNat = _
  simp only [BitVec.toNat_add]
  omega

theorem first_wp (X : HCtx) (h : Heap) (w r minus n ret : W64) (regs : Defs)
    (e : X.specs = specs [] callees) (hp : spec.pre [w, r, minus, n] h) :
    first.wpH X (Ends X h w r minus n (Inv [w, r, minus, n] h)) h
      (Defs.start regs ret spec.call.args [w, r, minus, n]) := by
  obtain ⟨wa, ra, o, hn⟩ : ExpLimbs.pre [w, r, minus, n] h := hp
  have len : (h.words 8 w.toNat n.toNat).length = n.toNat := Heap.words_length ..
  have v := (Blocks.start h).borrow wa hn.1 fun _ m => nomatch m
  generalize hQ : Ends _ _ _ _ _ _ _ = Q
  unfold first
  dsimp only [spec, ExpLimbs.callee, Calls64.asif_m64_exp_limbs, X64.call]
  repeat wp_step
  heap_call e [⟨x0, v⟩] := Limbs.on v rfl hn.1
  blocks_list v
  heap_call e [⟨t0, v⟩] := Limbs.on v rfl hn.1
  blocks_list v
  rename_i q hq
  heap_call e [⟨v0, v⟩] := Limbs.on (n := q) v (hq ▸ twice hn) (Nat.mul_pos (by decide) hn.1)
  blocks_list v
  heap_call e v := Copy.on v 1 rfl (by own_len len) (kept v rfl ra hn.1 (by rw [len]; exact o))
  heap_call e v := Shr.on (s := 8#64) v 1 rfl (by own_len len)
  heap_call e v := Whole.on v 0 rfl len hn.1
  wp_branch
  all_goals rename_i z
  · unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    unfold adding
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, rfl, .start hn ⟨x0, t0, v0⟩ (steps hn) v⟩
  · have z : (0#64 : W64).toNat = 6*n.toNat := by
      wp_vals
      rw [← steps hn, Limb.x86_last.1 z]
    exact absurd z (by have := hn.1; rw [show (0#64 : W64).toNat = 0 from rfl]; omega)

theorem body1_wp (X : HCtx) (h K : Heap) (w r minus n ret t v c x z : W64) (regs : Defs)
    (e : X.specs = specs [] callees) (hp : spec.pre [w, r, minus, n] h)
    (g : Inv [w, r, minus, n] h 0x2657 [t, v, c, x, z] K) :
    body1.wpH X (Ends X h w r minus n fun off us K' => Inv [w, r, minus, n] h off us K' ∧
        left [w, r, minus, n] h off us K' < left [w, r, minus, n] h 0x2657 [t, v, c, x, z] K) K
      ((Defs.start regs ret spec.call.args [w, r, minus, n]).loop 128 [t, v, c, x, z]) := by
  obtain ⟨-, -, -, hn⟩ : ExpLimbs.pre [w, r, minus, n] h := hp
  obtain ⟨-, rfl, g⟩ := g
  obtain ⟨k, a, b, d, lt, rfl, c0, ne, len, s, v⟩ := g.found hn
  generalize hQ : Ends _ _ _ _ _ _ _ = Q
  unfold body1
  dsimp only [spec, ExpLimbs.callee, Calls64.asif_m64_exp_limbs, X64.call]
  repeat wp_step
  heap_call e v := Mul.on v 3 rfl (by own_len len) (v.source 0 rfl (by decide) (by own_len len))
    (v.source 1 rfl (by decide) (by own_len len))
  heap_call e v := Part.on (lw := n.toNat - 1) v 2 rfl (by own_len len)
    (v.source 3 rfl (by decide) (Defined.mul_length .. |>.trans len.2.1)) (low hn.1)
    (by have := hn.1; omega)
  carry_call e v := DivLimb.on v 2 rfl (by own_len len) c0
  heap_call e v := Whole.on v 0 rfl (by own_len len) hn.1
  wp_branch
  all_goals rename_i f
  · have f' : lo minus = 0#32 := by
      wp_vals
      exact zext_zero.1 (Limb.zero_iff.1 f)
    replace s := series_succ s (term_add f')
    clear f
    carry_call e v := Add.on v 0 rfl (by own_len len) (v.source 2 rfl (by decide)
      (by own_len len))
    wp_branch
    all_goals rename_i y
    all_goals
      unfold Prog.wpH
      subst hQ
      refine MeetsH.head rfl rfl ?_
    · unfold squaring
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨rfl, Adding.last ne v hn lt (Limb.zero_iff.1 (DivLimb.pred _ ▸ y)) s⟩, less_last _⟩
    · unfold adding
      wp_ends
      wp_prune
      wp_inline
      rw [DivLimb.pred]
      exact ⟨⟨rfl, rfl, Adding.next ne v hn lt (Limb.zero_ne.1 (DivLimb.pred _ ▸ y)) s⟩,
        less_count lt (by have := hn.2; omega) 9⟩
  · have f' : lo minus ≠ 0#32 := by
      wp_vals
      exact fun g => Limb.zero_ne.1 f (zext_zero.2 g)
    replace s := series_succ s (term_sub f')
    clear f
    carry_call e v := Sub.on v 0 rfl (by own_len len) (v.source 2 rfl (by decide)
      (by own_len len))
    wp_branch
    all_goals rename_i y
    all_goals
      unfold Prog.wpH
      subst hQ
      refine MeetsH.head rfl rfl ?_
    · unfold squaring
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨rfl, Adding.last ne v hn lt (Limb.zero_iff.1 (DivLimb.pred _ ▸ y)) s⟩, less_last _⟩
    · unfold adding
      wp_ends
      wp_prune
      wp_inline
      rw [DivLimb.pred]
      exact ⟨⟨rfl, rfl, Adding.next ne v hn lt (Limb.zero_ne.1 (DivLimb.pred _ ▸ y)) s⟩,
        less_count lt (by have := hn.2; omega) 9⟩

theorem body2_wp (X : HCtx) (h K : Heap) (w r minus n ret t v c x : W64) (regs : Defs)
    (e : X.specs = specs [] callees) (hp : spec.pre [w, r, minus, n] h)
    (g : Inv [w, r, minus, n] h 0x25e6 [t, v, c, x] K) :
    body2.wpH X (Ends X h w r minus n fun off us K' => Inv [w, r, minus, n] h off us K' ∧
        left [w, r, minus, n] h off us K' < left [w, r, minus, n] h 0x25e6 [t, v, c, x] K) K
      ((Defs.start regs ret spec.call.args [w, r, minus, n]).loop 128 [t, v, c, x]) := by
  obtain ⟨-, -, -, hn⟩ : ExpLimbs.pre [w, r, minus, n] h := hp
  obtain ⟨-, g⟩ := g
  obtain ⟨k, a, b, d, lt, rfl, ne, len, s, v⟩ := g.found hn
  replace s := powers_succ s rfl
  generalize hQ : Ends _ _ _ _ _ _ _ = Q
  unfold body2
  dsimp only [spec, ExpLimbs.callee, Calls64.asif_m64_exp_limbs, X64.call]
  repeat wp_step
  heap_call e v := Copy.on v 2 rfl (by own_len len) (v.source 0 rfl (by decide) (by own_len len))
  heap_call e v := Mul.on v 3 rfl (by own_len len) (v.source 2 rfl (by decide) (by own_len len))
    (v.source 2 rfl (by decide) (by own_len len))
  heap_call e v := Part.on (lw := n.toNat - 1) v 0 rfl (by own_len len)
    (v.source 3 rfl (by decide) (Defined.mul_length .. |>.trans len.2.1)) (low hn.1)
    (by have := hn.1; omega)
  wp_branch
  all_goals rename_i y
  · unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    unfold squaring
    wp_ends
    wp_prune
    wp_inline
    rw [DivLimb.pred]
    have y := Limb.x86_more.1 (DivLimb.pred _ ▸ y)
    exact ⟨⟨rfl, Squaring.next ne v lt y s⟩, less_count lt (by decide) 0⟩
  · have y : BitVec.ofNat 64 (8 - k) - 1#64 = 0#64 := by
      wp_vals
      exact Limb.x86_last.1 (DivLimb.pred _ ▸ y)
    heap_call e v := Free.on v 1 rfl ne.1
    heap_call e v := Free.on v 1 rfl ne.2.1
    heap_call e v := Free.on v 1 rfl ne.2.2
    unfold Prog.wpH
    subst hQ
    exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, Squaring.done hn lt y s v⟩

end ExpLimbs

/-- **The machine code of `asif_m64_exp_limbs` is right.** -/
theorem exp_limbs {E : Env} {Ab : State → Prop} :
    X64.HFn E Ab (ExpLimbs.callee Calls64.asif_m64_exp_limbs) := by
  refine X64.hfn_cut (l := []) (hs := ExpLimbs.callees) (H := ExpLimbs.heads)
    (q := fun off => cond (Nat.beq off 0x2657) ExpLimbs.body1 ExpLimbs.body2)
    Nat.lt_wfRel.wf ExpLimbs.Inv ExpLimbs.left ExpLimbs.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) (List.forall_mem_cons.2 ⟨limbs, List.forall_mem_cons.2 ⟨free,
      List.forall_mem_cons.2 ⟨copy E Ab, List.forall_mem_cons.2 ⟨shr E Ab,
      List.forall_mem_cons.2 ⟨whole E Ab, List.forall_mem_cons.2 ⟨mul,
      List.forall_mem_cons.2 ⟨part E Ab, List.forall_mem_cons.2 ⟨div_limb,
      List.forall_mem_cons.2 ⟨LnTwoSum.add, List.forall_mem_cons.2 ⟨sub E Ab,
        fun _ m => nomatch m⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) ?_ ?_
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨ExpLimbs.body1.eq, by decide +kernel⟩
    · cases List.mem_singleton.1 hd
      exact ⟨ExpLimbs.body2.eq, by decide +kernel⟩
  · intro X K args regs ret _ e hl hp
    match args, hl with
    | [w, r, minus, n], _ => exact ExpLimbs.first_wp X K w r minus n ret regs e hp
  · intro X h K args regs ret _ e hl hp d hd vs hv i
    rcases List.mem_cons.1 hd with rfl | hd
    · match args, hl, vs, hv with
      | [w, r, minus, n], _, [t, v, c, x, z], _ =>
        exact ExpLimbs.body1_wp X h K w r minus n ret t v c x z regs e hp i
    · cases List.mem_singleton.1 hd
      match args, hl, vs, hv with
      | [w, r, minus, n], _, [t, v, c, x], _ =>
        exact ExpLimbs.body2_wp X h K w r minus n ret t v c x regs e hp i

end AsIf.X86.Machine64
