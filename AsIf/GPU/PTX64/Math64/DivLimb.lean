import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.DivLimb
import AsIf.Machine.Math64.DivideWords
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_div_limb` keeps the contract `DivLimb`**: it divides the number of an
array by one limb, returns the remainder, and changes nothing else.

The CPU code asks `__udivti3` for a quotient of 128 bits. The PTX text has a loop over the bits in
its place (DivideWords.lean), so there are two loops, one inside the other.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

-- Outer loop: the end of the array, the remainder, `d = 0`, the leading zeros of `d`, the number of
-- limbs that are done. Inner loop: the end of the array, `d = 0`, the address of the limb, the high
-- word of `d - 1`, the limb, the leading zeros of `d`, the number of limbs that are done, the last
-- bit of the quotient, and in two words each the number of bits to do, the remainder and the
-- dividend.
ptx_heap_lift asif_m64_div_limb [(0x10, {
    vars := [(132, .word, 64), (136, .word, 64), (138, .word, 1), (192, .word, 64),
      (308, .word, 64)]
    regs := [(64, .node 64), (156, .node 8), (160, .node 16), (164, .const 0), (475, .node 65)] }),
  (0x4c, {
    vars := [(132, .word, 64), (138, .word, 1), (140, .word, 64), (148, .word, 64),
      (180, .word, 64), (192, .word, 64), (308, .word, 64), (312, .word, 64), (320, .word, 64),
      (324, .word, 64), (328, .word, 64), (332, .word, 64), (336, .word, 64), (340, .word, 64)]
    regs := [(64, .node 64), (144, .plus 16 (2^64 - 1)), (156, .node 8), (160, .node 16),
      (164, .const 0), (316, .const 0), (475, .node 65)] })]

namespace DivLimb

open Progs.asif_m64_div_limb DivideWords

abbrev spec : HSpec := HSpecs.asif_m64_div_limb
abbrev call : Call := Lib.asif_m64_div_limb.hcall spec

/-- What holds before the division of a limb, with the remainder `c`, after `i` limbs. -/
structure Outer (h : Heap) (r n d c e z l i : W64) (K : Heap) : Prop where
  lt : i.toNat < n.toNat
  top : e = Bi.add.eval r (Bi.shl.eval n 3#64)
  zero : z = Bi.eq.eval d 0#64
  bits : l = zerosD d
  going : AsIf.Machine.DivLimb.Going h r n d c (n - i) K

/-- What holds after the division of the limb `x`, with the quotient in its place. -/
def Done (h : Heap) (r n d c i x : W64) (K : Heap) : Prop :=
  AsIf.Machine.DivLimb.At h r n d (n.toNat - (n - i).toNat + 1)
    (x - Div128.quotient 0 [x, c, d, 0#64] * d)
    (K.store (r.toNat + 8*((n - i).toNat - 1)) 8 (Div128.quotient 0 [x, c, d, 0#64]).toNat)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, d], [e, c, z, l, i] => Outer h r n d c e z l i K
  | [r, n, d], [e, z, s, t, x, l, i, b, m, m1, r0, r1, x0, x1] => ∃ c : W64,
      Outer h r n d c e z l i K ∧ s.toNat = r.toNat + 8*((n - i).toNat - 1) ∧ t = 0#64 ∧
      m1 = 0#64 ∧ Done h r n d c i x K ∧ 0 < m.toNat ∧ m.toNat ≤ 127 ∧
      Divide.Going (c.toNat * 2^64 + x.toNat) d.toNat (x1.toNat * 2^64 + x0.toNat) b.toNat
        (r1.toNat * 2^64 + r0.toNat) m.toNat
  | _, _ => False

/-- The limbs that are left, and then the bits. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  match args, vs with
  | [_, n, _], [_, _, _, _, i] => (n - i).toNat * 256 + 255
  | [_, n, _], [_, _, _, _, _, _, i, _, m, _, _, _, _, _] => (n - i).toNat * 256 + m.toNat
  | _, _ => 0

/-- The address of a limb, from the end of the array and the complement of `i`. -/
theorem limb_at {r n i : W64} (room : r.toNat + 8*n.toNat ≤ 2^64) (lt : i.toNat < n.toNat) :
    (Bi.add.eval (Bi.add.eval r (Bi.shl.eval n 3#64))
      (Bi.shl.eval (Bi.xor.eval i 18446744073709551615#64) 3#64)).toNat =
        r.toNat + 8*((n - i).toNat - 1) := by
  have e : (Bi.xor.eval i 18446744073709551615#64).toNat = 2^64 - 1 - i.toNat := by
    show (i ^^^ BitVec.allOnes 64).toNat = _
    rw [BitVec.xor_allOnes, BitVec.toNat_not]
  rw [LimbLoops.shl_three, LimbLoops.shl_three]
  show (r + 8#64 * n + 8#64 * _).toNat = _
  rw [BitVec.toNat_sub_of_le (Nat.le_of_lt lt)]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, e, BitVec.toNat_ofNat]
  omega

variable {h K : Heap} {r n d c e z l i x c' : W64}

/-- The remainder is below the divisor. -/
theorem rest_small {m : W64} (g : AsIf.Machine.DivLimb.Going h r n d c m K) (hd : d ≠ 0#64) :
    c.toNat < d.toNat := by
  have pos : 0 < d.toNat := Nat.pos_of_ne_zero fun z => hd (BitVec.eq_of_toNat_eq z)
  rw [g.2.2.rest]
  match n.toNat - m.toNat with
  | 0 => exact pos
  | k+1 =>
    show (BitVec.setWidth 64 (urem _ (BitVec.setWidth 128 d))).toNat < _
    rw [BitVec.toNat_setWidth, urem, BitVec.toNat_umod, AsIf.Machine.DivLimb.low_append,
      Div128.wide_small]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ pos)

theorem next_sub (n i : W64) : n - i - 1#64 = n - (i + 1#64) :=
  (AsIf.Machine.DivLimb.pred _).symm.trans (Limb.sub_next n i)

/-- After a limb that is not the last one. -/
theorem Outer.next (o : Outer h r n d c e z l i K) (t : Done h r n d c i x K)
    (hc : c' = x - Div128.quotient 0 [x, c, d, 0#64] * d) (off k : Nat)
    (v : (Bi.eq.eval (i + 1#64) n == 0#64) = true) :
    Inv [r, n, d] h off [e, c', z, l, i + 1#64]
        (K.store (r.toNat + 8*((n - i).toNat - 1)) 8 (Div128.quotient 0 [x, c, d, 0#64]).toNat) ∧
      (n - (i + 1#64)).toNat * 256 + 255 < (n - i).toNat * 256 + k := by
  subst hc
  have ne : i + 1#64 ≠ n := by
    change (bit64 _ == 0#64) = true at v
    rw [zero_bit, Bool.not_eq_true', beq_eq_false_iff_ne] at v
    exact v
  have ⟨g, lt⟩ := o.going.more t fun q => ne (by
    rw [next_sub] at q
    rw [← BitVec.sub_add_cancel n (i + 1#64), q, BitVec.zero_add])
  rw [next_sub] at g lt
  exact ⟨⟨LimbLoops.more o.lt ne.symm, o.top, o.zero, o.bits, g⟩, by omega⟩

/-- After the last limb. -/
theorem Outer.last (o : Outer h r n d c e z l i K) (t : Done h r n d c i x K)
    (hc : c' = x - Div128.quotient 0 [x, c, d, 0#64] * d)
    (v : (Bi.eq.eval (i + 1#64) n == 0#64) = false) :
    Machine.DivLimb.post [r, n, d] h [c']
      (K.store (r.toNat + 8*((n - i).toNat - 1)) 8
        (Div128.quotient 0 [x, c, d, 0#64]).toNat) := by
  subst hc
  refine o.going.last t ?_
  change (bit64 _ == 0#64) = false at v
  rw [zero_bit, Bool.not_eq_false', beq_iff_eq] at v
  rw [next_sub, v, BitVec.sub_self]

/-- The store of the quotient and the remainder after it, for all ways to the end of a step. The
terms are the address of the limb, that it is a multiple of 8 and which one it is, what holds before
and after the store, and the quotient. -/
local macro "div_end " a:term:max s8:term:max sa:term:max o:term:max wr:term:max t:term:max
    q:term:max hq:term:max : tactic => `(tactic| (
  ptx_gate $s8
  refine Prog.put_at $a $q ?_ ?_ $wr ?_
  · wp_vals
    exact $sa
  · wp_vals
    exact $hq
  repeat wp_step
  wp_branch
  · unfold Prog.wpH
    rename_i v
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    wp_vals
    exact Outer.last $o $t (congrArg (fun q => _ - q * _) $hq) v
  · unfold Prog.wpH
    rename_i v
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    exact Outer.next $o $t (congrArg (fun q => _ - q * _) $hq) _ _ v))

theorem first_wp (X : HCtx) (h : Heap) (r n d ret : W64) (regs : Defs) :
    first.wpH X (MeetsH cfg heads X.base call (Machine.DivLimb.post [r, n, d] h)
      (Inv [r, n, d] h)) h (Defs.start regs ret spec.args [r, n, d]) := by
  unfold first
  repeat wp_step
  wp_branch
  · unfold Prog.wpH
    rename_i z
    have e : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
    refine MeetsH.back rfl ⟨[0], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
    exact (AsIf.Machine.DivLimb.At.start h r 0#64 d).done
  · rename_i z
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    have lt := Limb.zero_not.1 z
    exact ⟨lt, rfl, rfl, rfl, by
      rw [BitVec.sub_zero]; exact AsIf.Machine.DivLimb.Going.start h r d lt⟩

theorem limb_wp (X : HCtx) (h K : Heap) (r n d ret e c z l i : W64) (regs : Defs)
    (p : spec.pre [r, n, d] h) (o : Outer h r n d c e z l i K) :
    body1.wpH X (MeetsH cfg heads X.base call (Machine.DivLimb.post [r, n, d] h) fun off us K' =>
        Inv [r, n, d] h off us K' ∧
          left [r, n, d] h off us K' < left [r, n, d] h 0x10 [e, c, z, l, i] K) K
      ((Defs.start regs ret spec.args [r, n, d]).loop 128 [e, c, z, l, i]) := by
  obtain ⟨p, r8, -⟩ := p
  have ⟨wr, rd⟩ := o.going.room p
  have sa := limb_at p.1.room o.lt
  have hd : d ≠ 0#64 := p.2
  have small := rest_small o.going hd
  obtain ⟨rfl, rfl, rfl⟩ := And.intro o.top (And.intro o.zero o.bits)
  unfold body1
  ptx_gate (at8 r8 sa)
  refine Prog.peek_at (r.toNat + 8*((n - i).toNat - 1)) ?_ rd fun x hx => ?_
  · wp_vals
    exact sa
  have t : Done h r n d c i x K := o.going.step p hx rfl
  clear hx
  repeat wp_step
  wp_branch
  · rename_i y
    have hq := early (x := x) hd small (by wp_vals; exact y)
    clear y
    div_end (r.toNat + 8*((n - i).toNat - 1)) (at8 r8 sa) sa o wr t
      (Div128.quotient 0 [x, c, d, 0#64]) hq
  · rename_i y
    have ⟨e1, le, q⟩ := late (x := x) hd small (by wp_vals; exact y)
    clear y
    have hi := count0 e1 le
    repeat wp_step
    wp_branch
    · rename_i y
      exfalso
      have y : (!(steps0 x c d + 1#64 == 0#64)) = false := by
        wp_vals
        exact (two_words hi).symm.trans y
      rw [Bool.not_eq_false', beq_iff_eq] at y
      have y := congrArg BitVec.toNat y
      rw [BitVec.toNat_add, show (1#64 : W64).toNat = 1 from rfl,
        show (0#64 : W64).toNat = 0 from rfl] at y
      omega
    · repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      have e : (steps0 x c d + 1#64).toNat = (steps0 x c d).toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : W64).toNat = 1 from rfl]; omega
      have pos : 0 < (steps0 x c d + 1#64).toNat := by omega
      have most : (steps0 x c d + 1#64).toNat ≤ 127 := by omega
      refine ⟨⟨c, o, sa, above_pred hd, hi, t, pos, most, start le q⟩, ?_⟩
      show _ * 256 + (steps0 x c d + 1#64).toNat < _ * 256 + 255
      omega

theorem bit_wp (X : HCtx) (h K : Heap) (r n d ret e z s t x l i b m m1 r0 r1 x0 x1 : W64)
    (regs : Defs) (p : spec.pre [r, n, d] h)
    (inv : Inv [r, n, d] h 0x4c [e, z, s, t, x, l, i, b, m, m1, r0, r1, x0, x1] K) :
    body2.wpH X (MeetsH cfg heads X.base call (Machine.DivLimb.post [r, n, d] h) fun off us K' =>
        Inv [r, n, d] h off us K' ∧ left [r, n, d] h off us K' <
          left [r, n, d] h 0x4c [e, z, s, t, x, l, i, b, m, m1, r0, r1, x0, x1] K) K
      ((Defs.start regs ret spec.args [r, n, d]).loop 128
        [e, z, s, t, x, l, i, b, m, m1, r0, r1, x0, x1]) := by
  obtain ⟨c, o, sa, rfl, rfl, t, m0, m127, g⟩ := inv
  obtain ⟨p, r8, -⟩ := p
  obtain ⟨wr, -⟩ := o.going.room p
  have g := step g m0 m127
  have hm := two_words (a := m + 18446744073709551615#64) (count1 m0)
  have low := AsIf.Machine.DivLimb.pred_toNat m0
  rw [← AsIf.Machine.DivLimb.pred] at low
  unfold body2
  repeat wp_step
  wp_branch
  · rename_i y
    have y : (!(m + 18446744073709551615#64 == 0#64)) = false := by
      wp_vals
      exact hm.symm.trans y
    rw [Bool.not_eq_false', beq_iff_eq] at y
    have hq := last y g
    clear y hm g low
    div_end (r.toNat + 8*((n - i).toNat - 1)) (at8 r8 sa) sa o wr t
      (Div128.quotient 0 [x, c, d, 0#64]) hq
  · unfold Prog.wpH
    rename_i y
    have y : (!(m + 18446744073709551615#64 == 0#64)) = true := by
      wp_vals
      exact hm.symm.trans y
    rw [Bool.not_eq_true', beq_eq_false_iff_ne] at y
    have y : (m + 18446744073709551615#64).toNat ≠ 0 := fun z => y (BitVec.eq_of_toNat_eq z)
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    refine ⟨⟨c, o, sa, rfl, count1 m0, t, by omega, by omega, g⟩, ?_⟩
    show _ * 256 + (m + 18446744073709551615#64).toNat < _ * 256 + m.toNat
    omega

end DivLimb

/-- **The PTX text of `asif_m64_div_limb` is right.** -/
theorem div_limb {W : World} : HFulfils W Lib.asif_m64_div_limb HSpecs.asif_m64_div_limb := by
  ptx_heap_start asif_m64_div_limb [] DivLimb.Inv DivLimb.left
  · intro X K args regs ret _ _ _ hl _
    match args, hl with
    | [r, n, d], _ => exact DivLimb.first_wp X K r n d ret regs
  · intro X h K args regs ret _ _ _ hl p o hd vs hv inv
    rcases List.mem_cons.1 hd with rfl | hd
    · match args, hl, vs, hv with
      | [r, n, d], _, [e, c, z, l, i], _ =>
        exact DivLimb.limb_wp X h K r n d ret e c z l i regs p inv
    · cases List.mem_singleton.1 hd
      match args, hl, vs, hv with
      | [r, n, d], _, [e, z, s, t, x, l, i, b, m, m1, r0, r1, x0, x1], _ =>
        exact DivLimb.bit_wp X h K r n d ret e z s t x l i b m m1 r0 r1 x0 x1 regs p inv

end AsIf.GPU.PTX64.Machine64
