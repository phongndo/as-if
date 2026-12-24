import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LimbLoops
import AsIf.Machine.Math64.MulLoops

/-!
**The PTX text of `asif_m64_mul` keeps the contract `Mul`**: it writes the product of two arrays of
`n` limbs to `2n` limbs that do not meet them, and changes nothing else.

The first loop clears the product. The two others have one head here, that of the inner loop. The
measure is that of the CPU proofs.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.MulLoops

set_option maxRecDepth 100000

-- First loop: the address and the number of steps to do. Inner loop: the addresses of the limbs `n`
-- and `i` of the product, `i`, the address of `a[i]`, `8i`, a number that nothing reads, the
-- addresses of the limb `i + j` of the product and of `b[j]`, the number of steps to do, the carry.
ptx_heap_lift asif_m64_mul [(0x7, {
    vars := [(212, .word, 64), (216, .word, 64)]
    regs := [(8, .node 8), (16, .node 16), (64, .node 64), (136, .node 0), (156, .node 24),
      (475, .node 65)] }),
  (0x1d, {
    vars := [(132, .word, 64), (136, .word, 64), (140, .word, 64), (144, .word, 64),
      (168, .word, 64), (216, .word, 64), (220, .word, 64), (224, .word, 64), (228, .word, 64),
      (232, .word, 64)]
    regs := [(8, .node 8), (16, .node 16), (64, .node 64), (148, .node 8), (152, .node 16),
      (156, .node 24), (164, .const 0), (475, .node 65)] })]

namespace Mul

open Progs.asif_m64_mul

abbrev spec : HSpec := HSpecs.asif_m64_mul
abbrev call : Call := Lib.asif_m64_mul.hcall spec

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, _, _, n], [p, m] => ∃ k : W64, p = r + 8#64 * k ∧ m = n <<< 1 - k ∧ MulLoops.Clear h r n k K
  | [r, a, b, n], [q, p, i, s, o, _, e, f, m, c] => ∃ j : W64, s = a + 8#64 * i ∧ o = 8#64 * i ∧
      e = p + 8#64 * j ∧ f = b + 8#64 * j ∧ m = n - j ∧ Inner h r a b n p q i j c K
  | _, _ => False

/-- The steps that are left. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  match args, vs with
  | [_, _, _, n], [_, m] => (n.toNat+1) * (n.toNat+1) + m.toNat
  | [_, _, _, n], [_, _, i, _, _, _, _, _, m, _] => rest n.toNat i.toNat (n - m).toNat
  | _, _ => 0

theorem double {r a b n : W64} {h : Heap} (P : Mul.pre [r, a, b, n] h) :
    (n <<< 1).toNat = 2*n.toNat := by
  have := twice P
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem sub_back (n j : W64) : n - (n - j) = j := by
  apply BitVec.eq_of_toNat_eq
  have := n.isLt
  have := j.isLt
  simp only [BitVec.toNat_sub]
  omega

theorem same {n m : W64} : (Bi.eq.eval n m == 0#64) = false ↔ n = m := by
  show (bit64 _ == _) = _ ↔ _
  rw [LimbLoops.bit_false, beq_iff_eq]

theorem differ {n m : W64} : (Bi.eq.eval n m == 0#64) = true ↔ n ≠ m := by
  rw [← Bool.not_eq_false, same]

theorem step_at {h K : Heap} {r a b n p q i j c : W64} (g : Inner h r a b n p q i j c K)
    (P : Mul.pre [r, a, b, n] h) : (p + 8#64 * j).toNat = r.toNat + 8*(i.toNat+j.toNat) := by
  rw [← LimbLoops.shl_three]; exact g.at_step P

theorem row_at {h K : Heap} {r a b n p q i j c : W64} (g : Inner h r a b n p q i j c K)
    (P : Mul.pre [r, a, b, n] h) :
    (Bi.add.eval q (8#64 * i)).toNat = r.toNat + 8*(i.toNat+n.toNat) := by
  rw [← LimbLoops.shl_three]; exact g.at_row P

/-- The registers at the start of a row. -/
theorem row {h K : Heap} {r a b n p q i u : W64}
    (g : Inner h r a b n p q i 0#64 0#64 K) (off : Nat) :
    Inv [r, a, b, n] h off [q, p, i, Bi.add.eval a (Bi.shl.eval i 3#64), Bi.shl.eval i 3#64, u, p,
      b, n, 0#64] K :=
  ⟨0#64, by rw [LimbLoops.shl_three]; rfl, LimbLoops.shl_three i, (BitVec.add_zero p).symm,
    (BitVec.add_zero b).symm, (BitVec.sub_zero n).symm, g⟩

theorem first_row {h K : Heap} {r a b n u : W64} (off : Nat)
    (g : Inner h r a b n r (r + n <<< 3) 0#64 0#64 0#64 K) :
    Inv [r, a, b, n] h off [Bi.add.eval r (Bi.shl.eval n 3#64), r, 0#64, a, 0#64, u, r, b, n,
      0#64] K :=
  ⟨0#64, (BitVec.add_zero a).symm, rfl, (BitVec.add_zero r).symm, (BitVec.add_zero b).symm,
    (BitVec.sub_zero n).symm, g⟩

theorem first_wp (X : HCtx) (h : Heap) (r a b n ret : W64) (regs : Defs)
    (P : spec.pre [r, a, b, n] h) :
    first.wpH X (MeetsH cfg heads X.base call (Mul.post [r, a, b, n] h) (Inv [r, a, b, n] h)) h
      (Defs.start regs ret spec.args [r, a, b, n]) := by
  have d := double P.1
  unfold first
  repeat wp_step
  wp_branch
  · rename_i z
    have e : n = 0#64 := by
      wp_vals
      have e := congrArg BitVec.toNat (Limb.zero_iff.1 z)
      exact BitVec.eq_of_toNat_eq (by change (n <<< 1).toNat = 0 at e; show n.toNat = 0; omega)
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
    wp_ends
    wp_prune
    wp_inline
    exact ⟨0#64, (BitVec.add_zero r).symm, (BitVec.sub_zero _).symm,
      MulLoops.Clear.start h r (d ▸ Limb.zero_not.1 z)⟩

theorem clear_wp (X : HCtx) (h K : Heap) (r a b n ret p m : W64) (regs : Defs)
    (P : spec.pre [r, a, b, n] h) (inv : Inv [r, a, b, n] h 0x7 [p, m] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Mul.post [r, a, b, n] h) fun off us K' =>
        Inv [r, a, b, n] h off us K' ∧
          left [r, a, b, n] h off us K' < left [r, a, b, n] h 0x7 [p, m] K) K
      ((Defs.start regs ret spec.args [r, a, b, n]).loop 128 [p, m]) := by
  obtain ⟨k, rfl, rfl, g⟩ := inv
  obtain ⟨P, r8, -⟩ := P
  have d := double P
  have s := g.succ P
  have lt := g.1
  unfold body1
  ptx_gate (at_limb r8 k)
  refine Prog.put_at (r.toNat + 8*k.toNat) 0#64 ?_ rfl (g.room P) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit P.1 lt)
  repeat wp_step
  wp_branch
  · rename_i z
    have e : k.toNat + 1 = 2*n.toNat := by
      wp_vals
      rw [← s, ← d]
      exact (congrArg _ (LimbLoops.x86_end.1 z)).symm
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
      wp_ends
      wp_prune
      wp_inline
      refine ⟨first_row 0x1d (g.last e), ?_⟩
      show rest n.toNat 0 (n - n).toNat < _
      rw [BitVec.sub_self]
      exact Nat.lt_of_lt_of_le (rest_first n.toNat) (Nat.le_add_right _ _)
  · rename_i z
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    have ne : k.toNat + 1 ≠ 2*n.toNat := fun e =>
      LimbLoops.x86_on.1 z (BitVec.eq_of_toNat_eq (by rw [d, s, e]))
    refine ⟨⟨k + 1#64, Limb.mul_next r k, Limb.sub_next _ k, g.more P ne⟩, ?_⟩
    show _ + (n <<< 1 - k + _).toNat < _ + (n <<< 1 - k).toNat
    rw [Limb.sub_next, BitVec.toNat_sub_of_le (show (k + 1#64).toNat ≤ (n <<< 1).toNat by omega),
      BitVec.toNat_sub_of_le (show k.toNat ≤ (n <<< 1).toNat by omega)]
    omega

theorem add_wp (X : HCtx) (h K : Heap) (r a b n ret q p i s o u e f m c : W64) (regs : Defs)
    (P : spec.pre [r, a, b, n] h)
    (inv : Inv [r, a, b, n] h 0x1d [q, p, i, s, o, u, e, f, m, c] K) :
    body2.wpH X (MeetsH cfg heads X.base call (Mul.post [r, a, b, n] h) fun off us K' =>
        Inv [r, a, b, n] h off us K' ∧ left [r, a, b, n] h off us K' <
          left [r, a, b, n] h 0x1d [q, p, i, s, o, u, e, f, m, c] K) K
      ((Defs.start regs ret spec.args [r, a, b, n]).loop 128 [q, p, i, s, o, u, e, f, m, c]) := by
  obtain ⟨j, rfl, rfl, rfl, rfl, rfl, g⟩ := inv
  obtain ⟨P, r8, a8, b8, -⟩ := P
  have ⟨ra, rb, rr, wr, wn⟩ := g.room P
  have es := step_at g P
  have er := row_at g P
  unfold body2
  ptx_gate (at_limb a8 i)
  refine Prog.peek_at (a.toNat + 8*i.toNat) ?_ ra fun x hx => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit P.2.1 g.2.2.1)
  ptx_gate (at_limb b8 j)
  refine Prog.peek_at (b.toNat + 8*j.toNat) ?_ rb fun y hy => ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit P.2.2.1 g.2.2.2.1)
  ptx_gate (at8 r8 es)
  refine Prog.peek_at (r.toNat + 8*(i.toNat+j.toNat)) ?_ rr fun z hz => ?_
  · wp_vals
    exact es
  have t := g.step P hx hy hz
  clear hx hy hz
  ptx_gate (at8 r8 es)
  refine Prog.put_at (r.toNat + 8*(i.toNat+j.toNat)) (z + c + y * x) ?_ ?_ wr ?_
  · wp_vals
    exact es
  · wp_vals
    rfl
  repeat wp_step
  wp_branch
  · rename_i v
    have e : n = j + 1#64 := by
      wp_vals
      exact LimbLoops.x86_end.1 v
    have next := g.row t e
    clear v e
    ptx_gate (at8 r8 er)
    refine Prog.put_at (r.toNat + 8*(i.toNat+n.toNat)) (BitVec.setWidth 64 (term x y z c >>> 64))
      ?_ ?_ wn ?_
    · wp_vals
      exact er
    · wp_vals
      exact carries x y z c
    rw [next]
    repeat wp_step
    wp_branch
    all_goals rename_i v
    · unfold Prog.wpH
      refine MeetsH.back rfl ⟨[], rfl, trivial, ?_⟩
      wp_vals
      exact g.done (same.1 v)
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      have ⟨g', lt⟩ := g.next (differ.1 v)
      refine ⟨row g' 0x1d, ?_⟩
      show rest n.toNat (i + 1#64).toNat (n - n).toNat < rest n.toNat i.toNat (n - (n - j)).toNat
      rw [BitVec.sub_self, sub_back]
      exact lt
  · rename_i v
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    have ⟨g', lt⟩ := g.more ⟨(carries x y z c).trans t.1, t.2⟩ (LimbLoops.x86_on.1 v)
    refine ⟨⟨j + 1#64, rfl, rfl, Limb.mul_next p j, Limb.mul_next b j, Limb.sub_next n j, g'⟩, ?_⟩
    show rest n.toNat i.toNat (n - (n - j + _)).toNat < rest n.toNat i.toNat (n - (n - j)).toNat
    rw [Limb.sub_next, sub_back, sub_back]
    exact lt

end Mul

/-- **The PTX text of `asif_m64_mul` is right.** -/
theorem mul {W : World} : HFulfils W Lib.asif_m64_mul HSpecs.asif_m64_mul := by
  ptx_heap_start asif_m64_mul [] Mul.Inv Mul.left
  · intro X K args regs ret _ _ _ hl P
    match args, hl with
    | [r, a, b, n], _ => exact Mul.first_wp X K r a b n ret regs P
  · intro X h K args regs ret _ _ _ hl P d hd vs hv inv
    rcases List.mem_cons.1 hd with rfl | hd
    · match args, hl, vs, hv with
      | [r, a, b, n], _, [p, m], _ => exact Mul.clear_wp X h K r a b n ret p m regs P inv
    · cases List.mem_singleton.1 hd
      match args, hl, vs, hv with
      | [r, a, b, n], _, [q, p, i, s, o, u, e, f, m, c], _ =>
        exact Mul.add_wp X h K r a b n ret q p i s o u e f m c regs P inv

end AsIf.GPU.PTX64.Machine64
