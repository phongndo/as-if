import AsIf.Machine.Lines.Uniform
import AsIf.X86.Lines.Image

/-!
The bytes of `as_if_uniform_line` in the x86-64 image keep the contract `UniformLine`: the array
`oline` holds the line that `LineBatch.uniformLine` makes, and nothing else has changed.
-/

namespace AsIf.X86.Lines

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.UniformLine

namespace UniformLine

set_option maxRecDepth 100000

def self : HCallee := Machine.Lines.UniformLine.callee
  (X64.call ImageLoop.as_if_uniform_line.offset [(7, .word), (6, .word), (2, .word), (1, .word)] [])

/-- The first loop: the place of the next number in `rax`, and the sum in `xmm0`. -/
def head1 : Head where
  vars := [(0, .word, 64), (16, .d, 64)]
  regs := [(7, .node 7), (6, .node 6), (2, .node 2), (1, .node 1), (4, .node 4)] ++
    X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

/-- The second loop: the numbers to add at `rax`, the number of results to do in `rdx`, the place of
the next one in `rcx`, the sum in `xmm0` and the size in `xmm1`. -/
def head2 : Head where
  vars := [(0, .word, 64), (2, .word, 64), (1, .word, 64), (16, .d, 64), (20, .d, 64)]
  regs := [(7, .node 7), (6, .node 6), (4, .node 4)] ++ X64.keep.map fun r => (r, .node r)
  saved := [(0, .node 127)]

def heads : Heads := [(0x1e8b, head1), (0x1eb4, head2)]
abbrev cfg : Cfg := Lines.cfg self.call heads [(0x1ea1, 24), (0x1ec6, 24)]

machine_literal first := cfg.prog self.call.args 50
machine_literal body1 := run cfg 50 0x1e8b (head1.state cfg)
machine_literal body2 := run cfg 50 0x1eb4 (head2.state cfg)

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [i, _, _, size], [a, s] => off = 0x1e8b ∧ K = h ∧ a.toNat < size.toNat ∧
      s = sum (view h i.toNat) a.toNat
  | [i, o, length, size], [a, c, b, s, q] => off = 0x1eb4 ∧ a.toNat = i.toNat + 8*size.toNat ∧
      c.toNat + 1 = length.toNat ∧ Run h i o length size b.toNat s q K
  | _, _ => False

/-- The numbers of the first loop count more than those of the second one. -/
def left (args : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  cond (Nat.beq off 0x1e8b)
    ((args.getD 3 0).toNat - (vs.getD 0 0).toNat + (args.getD 2 0).toNat)
    ((args.getD 2 0).toNat - (vs.getD 2 0).toNat)

theorem first_wp (X : HCtx) (h : Heap) (i o length size ret : W64) (regs : Defs)
    (p : UniformLine.pre [i, o, length, size] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (UniformLine.post [i, o, length, size] h)
      (Inv [i, o, length, size] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)]
        [i, o, length, size]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  have ri := ai.room
  have ro := ao.room
  unfold first
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_false_iff_not] at z
    have s0 : size = 0#64 := BitVec.eq_of_toNat_eq (by simpa using z)
    wp_go
    subst s0
    refine store_at .start ao 0 (w := ddiv (sum (view h i.toNat) 0) ((Un.i2d 64).eval 0#64)) rfl l0
      (by wp_vals; assumption) fun _ pt => ?_
    rw [i2d64_eq] at pt
    wp_go
    wp_branch
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_false_iff_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := 0) (by omega) pt⟩
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_true_eq] at z
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      exact ⟨rfl, indexed rfl (by omega), by rw [down (by omega)]; omega, z, rfl, i2d64_eq _, pt⟩
  · rename_i z
    wp_vals
    rw [x86_pos (by omega), decide_eq_true_eq] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, rfl, z, rfl⟩

theorem body2_wp (X : HCtx) (h K : Heap) (i o length size ret a c b s q : W64) (regs : Defs)
    (p : UniformLine.pre [i, o, length, size] h)
    (inv : Inv [i, o, length, size] h 0x1eb4 [a, c, b, s, q] K) :
    body2.wpH X (MeetsH cfg heads X.base self.call (UniformLine.post [i, o, length, size] h)
      fun off us K' => Inv [i, o, length, size] h off us K' ∧
        left [i, o, length, size] h off us K' < left [i, o, length, size] h 0x1eb4
          [a, c, b, s, q] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)]
        [i, o, length, size]).loop 128 [a, c, b, s, q]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  obtain ⟨-, ha, hc, lt, rfl, rfl, out⟩ := inv
  have ri := ai.room
  have ro := ao.room
  have a1 := indexed (i := b) ha (by omega)
  have a2 := indexed (a := i) (i := b) rfl (by omega)
  have a3 := indexed (a := o) (i := b) rfl (by omega)
  unfold body2
  wp_go
  refine load_at out ai ap i.toNat (size.toNat + b.toNat) (by wp_vals; omega) (by omega)
    fun _ e => ?_
  subst e
  wp_go
  refine load_at out ai ap i.toNat b.toNat (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  wp_go
  refine store_at out ao (b.toNat + 1) (w := ddiv (run (view h i.toNat) (view h o.toNat) size
    (b.toNat + 1)).1 (i64d size)) (by wp_addr a3) lt (by wp_vals; assumption) fun _ pt => ?_
  have b' := up1 (a := b) (by omega)
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head2
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨rfl, ha, hc, by omega, ?_, rfl, ?_⟩, ?_⟩
    · rw [b']; rfl
    · rw [b']; exact pt
    · show length.toNat - (b + 1#64).toNat < length.toNat - b.toNat
      omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last, ← BitVec.toNat_inj] at z
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := b.toNat + 1) (by omega) pt⟩

theorem body1_wp (X : HCtx) (h K : Heap) (i o length size ret a s : W64) (regs : Defs)
    (p : UniformLine.pre [i, o, length, size] h)
    (inv : Inv [i, o, length, size] h 0x1e8b [a, s] K) :
    body1.wpH X (MeetsH cfg heads X.base self.call (UniformLine.post [i, o, length, size] h)
      fun off us K' => Inv [i, o, length, size] h off us K' ∧
        left [i, o, length, size] h off us K' < left [i, o, length, size] h 0x1e8b [a, s] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)]
        [i, o, length, size]).loop 128 [a, s]) := by
  obtain ⟨l0, ai, ao, ap⟩ := p
  obtain ⟨-, rfl, lt, rfl⟩ := inv
  have ri := ai.room
  have ro := ao.room
  have a1 := indexed (a := i) (i := a) rfl (by omega)
  unfold body1
  wp_go
  refine load_at .start ai ap i.toNat a.toNat (by wp_vals; omega) (by omega) fun _ e => ?_
  subst e
  have a' := up1 (a := a) (by omega)
  wp_go
  wp_branch
  · rename_i z
    wp_vals
    rw [Limb.x86_more, ne_eq, ← BitVec.toNat_inj] at z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head1
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨rfl, rfl, by omega, ?_⟩, ?_⟩
    · rw [a']; rfl
    · show size.toNat - (a + 1#64).toNat + length.toNat < size.toNat - a.toNat + length.toNat
      omega
  · rename_i z
    wp_vals
    rw [Limb.x86_last, ← BitVec.toNat_inj] at z
    have e1 : a.toNat + 1 = size.toNat := by omega
    wp_go
    refine store_at .start ao 0 (w := ddiv (sum (view K i.toNat) (a.toNat + 1))
      ((Un.i2d 64).eval size)) rfl l0 (by wp_vals; assumption) fun _ pt => ?_
    rw [i2d64_eq, e1] at pt
    wp_go
    wp_branch
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_false_iff_not] at z
      unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, Run.done (n := 0) (by omega) pt⟩
    · rename_i z
      wp_vals
      rw [x86_two (by omega), decide_eq_true_eq] at z
      wp_go
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head2
      wp_ends
      wp_prune
      wp_inline
      rw [less_one]
      refine ⟨⟨rfl, indexed rfl (by omega), by rw [down (by omega)]; omega, z, ?_,
        i2d64_eq _, pt⟩, ?_⟩
      · show _ = (run _ _ size 0).1
        rw [run_zero, ← e1]; rfl
      · show length.toNat - (0#64).toNat < size.toNat - a.toNat + length.toNat
        omega

/-- **The machine code of `as_if_uniform_line` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_cut (H := heads) (nans := [(0x1ea1, 24), (0x1ec6, 24)])
    (q := fun o => cond (Nat.beq o 0x1e8b) body1 body2) Inv left first.eq (by decide +kernel)
      ?_ ?_ ?_
  · intro d hd
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨body1.eq, by decide +kernel⟩
    · exact ⟨body2.eq, by decide +kernel⟩
  · intro X K args regs ret hl p
    match args, hl with
    | [i, o, length, size], _ => exact first_wp X K i o length size ret regs p
  · intro X h K args regs ret hl p d hd vs hv inv
    simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hd
    match args, hl with
    | [i, o, length, size], _ =>
      rcases hd with rfl | rfl
      · match vs, hv with
        | [a, s], _ => exact body1_wp X h K i o length size ret a s regs p inv
      · match vs, hv with
        | [a, c, b, s, q], _ => exact body2_wp X h K i o length size ret a c b s q regs p inv

end UniformLine

end AsIf.X86.Lines
