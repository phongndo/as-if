import AsIf.X86.Calls64
import AsIf.Machine.Math64.MulLoops

/-!
The bytes of `asif_m64_mul` in the x86-64 image do what `asif_m64_mul` does, for all arrays `a` and
`b` that do not meet `r`, in every state that `Ready` describes. The function always returns.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls AsIf.Machine.MulLoops

namespace Mul

set_option maxRecDepth 100000

abbrev spec : HCallee := Mul.callee Calls64.asif_m64_mul

/-- The first loop: `2n` in `rdx` and the index in `r8`. -/
def clearing : Head where
  vars := [(2, .word, 64), (8, .word, 64)]
  regs := [(0, .node 2), (1, .node 1), (3, .node 3), (4, .node 4), (5, .node 5), (6, .node 6),
    (7, .node 7), (12, .node 12), (13, .node 13), (14, .node 14), (15, .node 15)]
  saved := [(0, .node 127)]

/-- The inner loop: the addresses of the limbs `i` and `n` of `r` in `rdi` and `r8`, the indices `i`
in `r9` and `j` in `r10`, and the carry in `r11`. -/
def adding : Head where
  vars := [(7, .word, 64), (8, .word, 64), (9, .word, 64), (10, .word, 64), (11, .word, 64)]
  regs := [(0, .node 2), (1, .node 1), (4, .plus 4 (2^64-16)), (5, .node 5), (6, .node 6),
    (12, .node 12), (13, .node 13), (15, .node 15)]
  saved := [(0, .node 127), (2^64-8, .node 14), (2^64-16, .node 3)]

def heads : Heads := [(0x16ce, clearing), (0x16f3, adding)]

machine_literal first := (X64.hcfg [] [] spec.call heads.cut).prog spec.call.args 60
machine_literal body1 := run (X64.hcfg [] [] spec.call heads.cut) 60 0x16ce
  (clearing.state (X64.hcfg [] [] spec.call heads.cut))
machine_literal body2 := run (X64.hcfg [] [] spec.call heads.cut) 60 0x16f3
  (adding.state (X64.hcfg [] [] spec.call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, _, _, n], [m, k] => m = n + n ∧ Clear h r n k K
  | [r, a, b, n], [p, q, i, j, c] => Inner h r a b n p q i j c K
  | _, _ => False

/-- The steps that are left. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  match args, vs with
  | [_, _, _, n], [_, k] => (n.toNat+1) * (n.toNat+1) + (2*n.toNat - k.toNat)
  | [_, _, _, n], [_, _, i, j, _] => rest n.toNat i.toNat j.toNat
  | _, _ => 0

theorem double {r a b n : W64} {h : Heap} (P : Mul.pre [r, a, b, n] h) :
    (n + n).toNat = 2*n.toNat := by
  have := twice P
  rw [BitVec.toNat_add]; omega

/-- The new carry as the code computes it. -/
theorem x86_carries (x y z c : W64) :
    Bi.add.eval (Bi.add.eval (Tr.carry.eval c z 0#64) (Bi.mulhu.eval y x))
      (Tr.carry.eval (Bi.add.eval c z) (Bi.mul.eval y x) 0#64) =
        BitVec.setWidth 64 (term x y z c >>> 64) := by
  have e : Tr.carry.eval c z 0#64 = Tr.carry.eval z c 0#64 := by
    show BitVec.ofNat 64 ((c.toNat + z.toNat + 0) / 2^64) =
      BitVec.ofNat 64 ((z.toNat + c.toNat + 0) / 2^64)
    rw [Nat.add_comm c.toNat]
  rw [e, show Bi.add.eval c z = z + c from BitVec.add_comm c z]
  exact carries x y z c

abbrev Ends (X : HCtx) (h : Heap) (r a b n : W64) (Q : Nat → List W64 → Heap → Prop) : Post :=
  MeetsH (X64.hcfg [] [] spec.call heads.cut) heads X.base spec.call (spec.post [r, a, b, n] h) Q

theorem first_wp (X : HCtx) (h : Heap) (r a b n ret : W64) (regs : Defs)
    (P : spec.pre [r, a, b, n] h) :
    first.wpH X (Ends X h r a b n (Inv [r, a, b, n] h)) h
      (Defs.start regs ret spec.call.args [r, a, b, n]) := by
  have d := double P
  unfold first
  dsimp only [spec, Mul.callee, X64.call]
  repeat wp_step
  wp_branch
  · rename_i z
    have e : n = 0#64 := by
      wp_vals
      have e := congrArg BitVec.toNat (Limb.zero_iff.1 z)
      exact BitVec.eq_of_toNat_eq (by change (n + n).toNat = 0 at e; show n.toNat = 0; omega)
    subst e
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · unfold Prog.wpH
      exact MeetsH.back rfl ⟨[], rfl, trivial, nothing h r a b⟩
    · exfalso
      wp_vals
      exact Nat.lt_irrefl 0 (Limb.zero_not.1 z')
  · rename_i z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold clearing
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, Clear.start h r (d ▸ Limb.zero_not.1 z)⟩

theorem clear_wp (X : HCtx) (h K : Heap) (r a b n ret m k : W64) (regs : Defs)
    (P : spec.pre [r, a, b, n] h) (inv : Inv [r, a, b, n] h 0x16ce [m, k] K) :
    body1.wpH X (Ends X h r a b n fun off us K' => Inv [r, a, b, n] h off us K' ∧
        left [r, a, b, n] h off us K' < left [r, a, b, n] h 0x16ce [m, k] K) K
      ((Defs.start regs ret spec.call.args [r, a, b, n]).loop 128 [m, k]) := by
  obtain ⟨rfl, g⟩ := inv
  have d := double P
  have s := g.succ P
  have lt := g.1
  unfold body1
  dsimp only [spec, Mul.callee, X64.call]
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*k.toNat) 0#64 ?_ rfl (g.room P) ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit P.1 lt)
  repeat wp_step
  wp_branch
  · rename_i z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold clearing
    wp_ends
    wp_prune
    wp_inline
    have ne : k.toNat + 1 ≠ 2*n.toNat := fun e =>
      Limb.x86_more.1 z (BitVec.eq_of_toNat_eq (by rw [d, s, e]))
    refine ⟨⟨rfl, g.more P ne⟩, ?_⟩
    show _ + (_ - (k + 1#64).toNat) < _ + (_ - k.toNat)
    rw [s]
    omega
  · rename_i z
    have e : k.toNat + 1 = 2*n.toNat := by
      wp_vals
      rw [← s, ← d]
      exact (congrArg _ (Limb.x86_last.1 z)).symm
    clear z
    repeat wp_step
    wp_branch
    all_goals rename_i z
    · exfalso
      wp_vals
      have := congrArg BitVec.toNat (Limb.zero_iff.1 z)
      change n.toNat = 0 at this
      omega
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold adding
      wp_ends
      wp_prune
      wp_inline
      exact ⟨g.last e, Nat.lt_of_lt_of_le (rest_first n.toNat) (Nat.le_add_right _ _)⟩

theorem add_wp (X : HCtx) (h K : Heap) (r a b n ret p q i j c : W64) (regs : Defs)
    (P : spec.pre [r, a, b, n] h) (g : Inner h r a b n p q i j c K) :
    body2.wpH X (Ends X h r a b n fun off us K' => Inv [r, a, b, n] h off us K' ∧
        left [r, a, b, n] h off us K' < left [r, a, b, n] h 0x16f3 [p, q, i, j, c] K) K
      ((Defs.start regs ret spec.call.args [r, a, b, n]).loop 128 [p, q, i, j, c]) := by
  have ⟨ra, rb, rr, wr, wn⟩ := g.room P
  unfold body2
  dsimp only [spec, Mul.callee, X64.call]
  repeat wp_step
  refine Prog.peek_at (b.toNat + 8*j.toNat) ?_ rb fun y hy => ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit P.2.2.1 g.2.2.2.1)
  repeat wp_step
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ ra fun x hx => ?_
  · wp_vals
    exact Limb.shl_at (Limb.limit P.2.1 g.2.2.1)
  repeat wp_step
  refine Prog.peek_at (r.toNat + 8*(i.toNat+j.toNat)) ?_ rr fun z hz => ?_
  · wp_vals
    exact g.at_step P
  have t := g.step P hx hy hz
  clear hx hy hz
  repeat wp_step
  refine Prog.put_at (r.toNat + 8*(i.toNat+j.toNat)) (z + c + y * x) ?_ ?_ wr ?_
  · wp_vals
    exact g.at_step P
  · wp_vals
    exact congrArg (· + y * x) (BitVec.add_comm c z)
  repeat wp_step
  wp_branch
  · rename_i o
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold adding
    wp_ends
    wp_prune
    wp_inline
    rw [x86_carries]
    exact g.more t (Limb.x86_more.1 o)
  · rename_i o
    have e : n = j + 1#64 := by
      wp_vals
      exact Limb.x86_last.1 o
    clear o
    repeat wp_step
    refine Prog.put_at (r.toNat + 8*(i.toNat+n.toNat)) (BitVec.setWidth 64 (term x y z c >>> 64))
      ?_ ?_ wn ?_
    · wp_vals
      exact g.at_row P
    · wp_vals
      exact x86_carries x y z c
    rw [g.row t e]
    repeat wp_step
    wp_branch
    all_goals rename_i o
    · unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold adding
      wp_ends
      wp_prune
      wp_inline
      exact g.next (Limb.x86_more.1 o)
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.back rfl ⟨[], rfl, trivial, ?_⟩
      wp_vals
      exact g.done (Limb.x86_last.1 o)

end Mul

/-- **The machine code of `asif_m64_mul` is right.** -/
theorem mul {E : Env} {Ab : State → Prop} : X64.HFn E Ab (Mul.callee Calls64.asif_m64_mul) := by
  refine X64.hfn_cut (l := []) (hs := []) (H := Mul.heads)
    (q := fun off => cond (Nat.beq off 0x16ce) Mul.body1 Mul.body2) Nat.lt_wfRel.wf Mul.Inv Mul.left
    Mul.first.eq (by decide +kernel) ?_ rfl (fun _ m => nomatch m) (fun _ m => nomatch m) ?_ ?_
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨Mul.body1.eq, by decide +kernel⟩
    · cases List.mem_singleton.1 hd
      exact ⟨Mul.body2.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ hl P
    match args, hl with
    | [r, a, b, n], _ => exact Mul.first_wp X K r a b n ret regs P
  · intro X h K args regs ret _ _ hl P d hd vs hv inv
    rcases List.mem_cons.1 hd with rfl | hd
    · match args, hl, vs, hv with
      | [r, a, b, n], _, [m, k], _ => exact Mul.clear_wp X h K r a b n ret m k regs P inv
    · cases List.mem_singleton.1 hd
      match args, hl, vs, hv with
      | [r, a, b, n], _, [p, q, i, j, c], _ =>
        exact Mul.add_wp X h K r a b n ret p q i j c regs P inv

end AsIf.X86.Machine64
