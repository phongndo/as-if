import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbCalls
import AsIf.Machine.Math64.Div128

/-!
What `asif_m64_div_limb` does to memory: `r` becomes `r / d`, from the highest limb down, and the
result is the remainder.

After `k` steps the heap is the first one with the limbs that the loop of the source has then
(`At`). The code has the number `m = n - k` of the steps that are left. It asks `__udivti3` for the
quotient of two words, and makes the remainder from it with a product (`rest_eq`). Both
architectures have the same invariant.
-/

namespace AsIf.Machine.DivLimb

open AsIf.Math64

/-- The number of 128 bits that a step divides. -/
def wide (c x : W64) : W128 := BitVec.setWidth 128 c <<< 64 ||| BitVec.setWidth 128 x

/-- One step of the source, for limb `n-1-i` below the remainder. -/
def one (n : Nat) (d : W64) (i : Nat) (s : List W64 × W64) : List W64 × W64 :=
  (setNth s.1 (n-1-i)
    (BitVec.setWidth 64 (udiv (wide s.2 (nth s.1 (n-1-i))) (BitVec.setWidth 128 d))),
    BitVec.setWidth 64 (urem (wide s.2 (nth s.1 (n-1-i))) (BitVec.setWidth 128 d)))

def steps (l : List W64) (n : Nat) (d : W64) (k : Nat) : List W64 × W64 :=
  loop (one n d) k (l, 0#64)

theorem div_eq (l : List W64) (n : Nat) (d : W64) :
    asif_m64_div_limb l n d = ((steps l n d n).2, (steps l n d n).1) := rfl

theorem steps_length (l : List W64) (n : Nat) (d : W64) :
    ∀ k, (steps l n d k).1.length = l.length
  | 0 => rfl
  | k+1 => List.length_set.trans (steps_length l n d k)

/-! ## The arithmetic of a step -/

theorem wide_append (c x : W64) : wide c x = c ++ x := by
  apply BitVec.eq_of_toNat_eq
  have hc := c.isLt
  have hx := x.isLt
  rw [Div128.wide_toNat, wide, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : c.toNat < 2^128),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2^128), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : c.toNat * 2^64 < 2^128), Nat.mul_comm,
    Nat.two_pow_add_eq_or_of_lt hx]

theorem low_append (d : W64) : BitVec.setWidth 128 d = 0#64 ++ d := by
  apply BitVec.eq_of_toNat_eq
  have hd := d.isLt
  rw [Div128.wide_small, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

/-- The quotient is what `__udivti3` returns in its low word. -/
theorem quot_eq (x c d : W64) :
    BitVec.setWidth 64 (udiv (wide c x) (BitVec.setWidth 128 d)) =
      Div128.quotient 0 [x, c, d, 0#64] := by
  rw [wide_append, low_append]; rfl

/-- The remainder, from the low words of the dividend, the quotient and the divisor. -/
theorem rest_eq (x c d : W64) :
    BitVec.setWidth 64 (urem (wide c x) (BitVec.setWidth 128 d)) =
      x - Div128.quotient 0 [x, c, d, 0#64] * d := by
  rw [← quot_eq]
  apply BitVec.eq_of_toNat_eq
  have e : (wide c x).toNat = c.toNat * 2^64 + x.toNat := by rw [wide_append, Div128.wide_toNat]
  have ed : (BitVec.setWidth 128 d).toNat = d.toNat := by rw [low_append, Div128.wide_small]
  have hx := x.isLt
  have m := Nat.div_add_mod' (c.toNat * 2^64 + x.toNat) d.toNat
  have q : (BitVec.setWidth 64 (udiv (wide c x) (BitVec.setWidth 128 d)) * d).toNat =
      (c.toNat * 2^64 + x.toNat) / d.toNat * d.toNat % 2^64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, udiv, BitVec.toNat_udiv, e, ed]
    exact Nat.mod_mul_mod _ _ _
  rw [BitVec.toNat_sub, q, BitVec.toNat_setWidth, urem, BitVec.toNat_umod, e, ed]
  generalize (c.toNat * 2^64 + x.toNat) / d.toNat * d.toNat = u at *
  generalize (c.toNat * 2^64 + x.toNat) % d.toNat = v at *
  omega

/-! ## The heap after some steps -/

variable {h K : Heap} {r n d c m : W64} {k : Nat}

/-- The remainder and the heap after `k` steps. -/
structure At (h : Heap) (r n d : W64) (k : Nat) (c : W64) (K : Heap) : Prop where
  rest : c = (steps (h.words 8 r.toNat n.toNat) n.toNat d k).2
  heap : K = h.fill 8 r.toNat (steps (h.words 8 r.toNat n.toNat) n.toNat d k).1

theorem At.start (h : Heap) (r n d : W64) : At h r n d 0 0#64 h :=
  ⟨rfl, (Heap.fill_words (Nat.le_refl 8)).symm⟩

theorem At.done (t : At h r n d n.toNat c K) : post [r, n, d] h [c] K := by
  show [c] = [(steps (h.words 8 r.toNat n.toNat) n.toNat d n.toNat).2] ∧
    K = h.fill 8 r.toNat (steps (h.words 8 r.toNat n.toNat) n.toNat d n.toNat).1
  exact ⟨congrArg (fun x => [x]) t.rest, t.heap⟩

/-- What holds with `m` steps to do. -/
def Going (h : Heap) (r n d c m : W64) (K : Heap) : Prop :=
  0 < m.toNat ∧ m.toNat ≤ n.toNat ∧ At h r n d (n.toNat - m.toNat) c K

theorem Going.start (h : Heap) (r d : W64) (lt : 0 < n.toNat) : Going h r n d 0#64 n h :=
  ⟨lt, Nat.le_refl _, by rw [Nat.sub_self]; exact At.start h r n d⟩

theorem Going.room (g : Going h r n d c m K) (p : pre [r, n, d] h) :
    allowed K.wr (r.toNat + 8*(m.toNat-1)) 8 = true ∧
      allowed K.rd (r.toNat + 8*(m.toNat-1)) 8 = true := by
  have ⟨lt, le, t⟩ := g
  rw [t.heap]
  exact ⟨p.1.get (by omega), p.1.read.get (by omega)⟩

/-- **One step.** The code reads the limb `x`, stores the quotient `q`, and has the remainder. -/
theorem Going.step (g : Going h r n d c m K) (p : pre [r, n, d] h) {x q : W64}
    (hx : x = BitVec.ofNat 64 (K.mem.read (r.toNat + 8*(m.toNat-1)) 8))
    (hq : q = Div128.quotient 0 [x, c, d, 0#64]) :
    At h r n d (n.toNat - m.toNat + 1) (x - q * d)
      (K.store (r.toNat + 8*(m.toNat-1)) 8 q.toNat) := by
  have ⟨lt, le, t⟩ := g
  have i : n.toNat - 1 - (n.toNat - m.toNat) = m.toNat - 1 := by omega
  have len := (steps_length (h.words 8 r.toNat n.toNat) n.toNat d (n.toNat - m.toNat)).trans
    Heap.words_length
  rw [t.heap, Limb.read_same p.1 len (by omega)] at hx
  have e : steps (h.words 8 r.toNat n.toNat) n.toNat d (n.toNat - m.toNat + 1) =
      (setNth (steps (h.words 8 r.toNat n.toNat) n.toNat d (n.toNat - m.toNat)).1 (m.toNat-1) q,
        x - q * d) := by
    show one n.toNat d _ (steps _ _ _ _) = _
    unfold one
    rw [i, ← t.rest, ← hx, quot_eq, rest_eq, ← hq]
  refine ⟨by rw [e], ?_⟩
  rw [e, t.heap]
  exact Limb.store_same len (by omega) q

/-! The number of steps as a word -/

theorem pred (m : W64) : m + 18446744073709551615#64 = m - 1#64 := by
  rw [BitVec.sub_eq_add_neg, show -(1#64) = (18446744073709551615#64 : W64) from by decide]

theorem back (p : W64) : p + 18446744073709551608#64 = p - 8#64 := by
  rw [BitVec.sub_eq_add_neg, show -(8#64) = (18446744073709551608#64 : W64) from by decide]

theorem pred_toNat (lt : 0 < m.toNat) : (m - 1#64).toNat = m.toNat - 1 :=
  BitVec.toNat_sub_of_le (show 1 ≤ m.toNat from lt)

/-- After a step that is not the last one. -/
theorem Going.more (g : Going h r n d c m K) {c' : W64} {K' : Heap}
    (t : At h r n d (n.toNat - m.toNat + 1) c' K') (ne : m - 1#64 ≠ 0#64) :
    Going h r n d c' (m - 1#64) K' ∧ (m - 1#64).toNat < m.toNat := by
  have ⟨lt, le, _⟩ := g
  have e := pred_toNat lt
  have z : (m - 1#64).toNat ≠ 0 := fun z => ne (BitVec.eq_of_toNat_eq z)
  refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
  rw [e, show n.toNat - (m.toNat - 1) = n.toNat - m.toNat + 1 by omega]
  exact t

/-- After the last step. -/
theorem Going.last (g : Going h r n d c m K) {c' : W64} {K' : Heap}
    (t : At h r n d (n.toNat - m.toNat + 1) c' K') (e : m - 1#64 = 0#64) :
    post [r, n, d] h [c'] K' := by
  have ⟨lt, le, _⟩ := g
  have z : (m - 1#64).toNat = 0 := by rw [e]; rfl
  rw [pred_toNat lt] at z
  refine At.done ?_
  rw [show n.toNat - m.toNat + 1 = n.toNat by omega] at t
  exact t

/-- The address `r + 8m - 8` of the limb of a step, for both ways to compute it. -/
theorem limb_x86 (g : Going h r n d c m K) (p : pre [r, n, d] h) :
    (r + m <<< 3 + 18446744073709551608#64).toNat = r.toNat + 8*(m.toNat-1) := by
  have ⟨lt, le, _⟩ := g
  have := p.1.room
  have s : (r + m <<< 3).toNat = (r.toNat + 8*m.toNat) % 2^64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [back, BitVec.toNat_sub, s]
  simp only [BitVec.toNat_ofNat]
  omega

theorem limb_arm (g : Going h r n d c m K) (p : pre [r, n, d] h) :
    (r + 18446744073709551608#64 + m <<< 3).toNat = r.toNat + 8*(m.toNat-1) := by
  rw [← limb_x86 g p, BitVec.add_assoc, BitVec.add_comm _ (m <<< 3), ← BitVec.add_assoc]

/-- The condition of `__udivti3`. -/
theorem small {x : W64} (p : pre [r, n, d] h) : Div128.Small [x, c, d, 0#64] := ⟨rfl, p.2⟩

end AsIf.Machine.DivLimb
