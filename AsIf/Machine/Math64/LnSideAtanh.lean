import AsIf.Machine.Math64.LnSide
import AsIf.Math64.LnSide

/-!
The loops of `asif_m64_two_atanh`, for both architectures.

The function has the array `r` of its caller and four own ones: the power `t`, the square `w`, the
term `u` and the product `p`. After `j` terms they hold `series j`, the state of the loop of the
source (`Outer`). A term copies the high half of the product to `t`, limb by limb, and `Inner` is
the state after `i` of these limbs.
-/

namespace AsIf.Machine.TwoAtanh

open AsIf.Math64 Sym

section
open Lean Meta Simp

/-- What a slot has at the end of a piece. The addresses are numbers, so this is a calculation. -/
dsimproc_decl readSlot (slotAt _ _ _ _) := fun e => do
  if e.hasFVar then return .continue
  return .done (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e))

/-- `wp_ends` for a head with slots. -/
macro "slot_ends" : tactic => `(tactic| (
  simp only [Head.vals, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
    List.nil_append, readSlot, Tag.size, look, valOf, Step.beqNumbers, Bool.cond_true,
    Bool.cond_false, Exit.at]
  wp_defs))

end

/-- The first power, `2*a/b`. -/
def power (a b : W64) (n : Nat) : List W64 :=
  (asif_m64_div_limb (setNth (limbs n) (n-2) (2#64*a)) n b).2

/-- `(a/b)^2`. -/
def square (a b : W64) (n : Nat) : List W64 :=
  (asif_m64_div_limb (asif_m64_mul_limb (asif_m64_div_limb (setNth (limbs n) (n-2) a) n b).2
    n a).2 n b).2

/-- The arrays `u`, `r`, `p` and `t` after `j` terms. -/
def series (l : List W64) (a b : W64) (n j : Nat) :
    List W64 × List W64 × List W64 × List W64 :=
  loop (lnStep (square a b n) n) j (limbs n, l, limbs (2*(n-2)), power a b n)

variable {l : List W64} {a b : W64} {m j i : Nat}

theorem result (terms : Nat) : asif_m64_two_atanh l a b terms m = (series l a b m terms).2.1 :=
  two_atanh_eq ..

theorem power_length : (power a b m).length = m := by
  unfold power
  rw [Defined.div_limb_length, Defined.setNth_length, Blocks.limbs_len]

theorem square_length : (square a b m).length = m := by
  unfold square
  rw [Defined.div_limb_length, Defined.mul_limb_length, Defined.div_limb_length,
    Defined.setNth_length, Blocks.limbs_len]

/-- The array `t` after `i` limbs of the copy. -/
def copied (p t : List W64) (f i : Nat) : List W64 :=
  loop (fun i t => setNth t i (nth p (i+f))) i t

theorem copied_length (p t : List W64) (f i : Nat) : (copied p t f i).length = t.length := by
  unfold copied
  exact Defined.loop_length fun _ _ => Defined.setNth_length ..

theorem lengths (e : l.length = m) (j : Nat) : (series l a b m j).1.length = m ∧
    (series l a b m j).2.1.length = m ∧ (series l a b m j).2.2.1.length = 2*(m-2) ∧
      (series l a b m j).2.2.2.length = m := by
  induction j with
  | zero => exact ⟨Blocks.limbs_len, e, Blocks.limbs_len, power_length⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (Defined.divSize_length _ ?_).trans ((Defined.copy_length ..).trans h1)
      rw [Defined.copy_length]
      exact Nat.le_of_eq h1.symm
    · exact (Defined.add_length ..).trans h2
    · exact (Defined.mul_length ..).trans h3
    · exact (copied_length _ _ (m-2) (m-2)).trans h4

/-- `mul` reads the first `n` limbs of its factors only. -/
theorem mul_take {r x y : List W64} {n : Nat} (hr : r.length = 2*n) (hx : n ≤ x.length)
    (hy : n ≤ y.length) : asif_m64_mul r (x.take n) (y.take n) n = asif_m64_mul r x y n := by
  have p := mul_on hr hx hy
  have q := mul_on (a := x.take n) (b := y.take n) hr (by rw [List.length_take]; omega)
    (by rw [List.length_take]; omega)
  rw [List.take_take, List.take_take, Nat.min_self] at q
  exact big_inj (q.1.trans p.1.symm) (q.2.trans p.2.symm)

/-! ## The states of the loops -/

/-- The arrays: `r`, `t`, `w`, `u` and `p`. -/
def arrays (r t w u p : W64) (R T W U P : List W64) : List Block :=
  [⟨r.toNat, R, false⟩, ⟨t.toNat, T, true⟩, ⟨w.toNat, W, true⟩, ⟨u.toNat, U, true⟩,
    ⟨p.toNat, P, true⟩]

/-- The own arrays do not have the address 0. -/
def Some (t w u p : W64) : Prop := t ≠ 0#64 ∧ w ≠ 0#64 ∧ u ≠ 0#64 ∧ p ≠ 0#64

/-- After `j` terms. -/
def Outer (h : Heap) (r a b n t w u p : W64) (j : Nat) (K : Heap) : Prop :=
  let s := series (h.words 8 r.toNat n.toNat) a b n.toNat j
  Blocks h (arrays r t w u p s.2.1 s.2.2.2 (square a b n.toNat) s.1 s.2.2.1) K

/-- After `i` limbs of the copy in the term `j`. -/
def Inner (h : Heap) (r a b n t w u p : W64) (j i : Nat) (K : Heap) : Prop :=
  let s := series (h.words 8 r.toNat n.toNat) a b n.toNat
  Blocks h (arrays r t w u p (s (j+1)).2.1 (copied (s (j+1)).2.2.1 (s j).2.2.2 (n.toNat-2) i)
    (square a b n.toNat) (s (j+1)).1 (s (j+1)).2.2.1) K

variable {h K : Heap} {r n t w u p d f terms : W64}

/-- The high half of the product is copied: the next term. -/
theorem Inner.last (v : Inner h r a b n t w u p j (n.toNat-2) K) :
    Outer h r a b n t w u p (j+1) K := v

/-- One limb: what the code reads, and the heap after it stores this. -/
theorem Inner.step (v : Inner h r a b n t w u p j i K) (lt : i < n.toNat-2) :
    ∃ x, (allowed K.rd (p.toNat + 8*(i + (n.toNat-2))) 8 = true ∧
        BitVec.ofNat 64 (K.mem.read (p.toNat + 8*(i + (n.toNat-2))) 8) = x) ∧
      allowed K.wr (t.toNat + 8*i) 8 = true ∧
        Inner h r a b n t w u p j (i+1) (K.store (t.toNat + 8*i) 8 x.toNat) := by
  have ⟨_, _, l3, _⟩ := lengths (a := a) (b := b)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat)) (j+1)
  have ⟨_, _, _, l4⟩ := lengths (a := a) (b := b)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat)) j
  have rd := Blocks.read v 4 rfl (j := i + (n.toNat-2)) (by
    show _ < List.length _
    rw [l3]; omega)
  have wr := Blocks.store v 1 rfl (j := i) (by
    show _ < List.length _
    rw [copied_length, l4]; omega)
  exact ⟨_, rd, wr _⟩

/-- The start of an array, for a callee that reads it. -/
theorem _root_.AsIf.Machine.Blocks.front {bs : List Block} {c : Block} {m : Nat}
    (v : Blocks h bs K) (j : Nat) (g : bs[j]? = .some c) {i : Nat} (ne : i ≠ j)
    (le : m ≤ c.val.length) : Source K bs i c.pos m (c.val.take m) where
  array := v.part j g le false
  words := v.part_words j g le
  off := fun _ g' => v.off i j g' g ne (Nat.le_refl _) le

/-- The divisor of the term `j`. -/
def odd (j : Nat) : W64 := BitVec.ofNat 64 (2*j+1)

theorem odd_ne (_ : j < 2^62) : odd j ≠ 0#64 := fun e => by
  have e := congrArg BitVec.toNat e
  unfold odd at e
  rw [BitVec.toNat_ofNat] at e
  have : (0#64 : W64).toNat = 0 := rfl
  omega

/-- The heap after the four calls of a term, in the form that the lemmas for them give. -/
theorem Outer.inner (_ : j < 2^62) (h3 : 3 ≤ n.toNat) (hf : f.toNat = n.toNat - 2)
    (v : let s := series (h.words 8 r.toNat n.toNat) a b n.toNat j
      let U := (asif_m64_div_limb (asif_m64_copy s.1 s.2.2.2 n.toNat) n.toNat (odd j)).2
      Blocks h (arrays r t w u p (asif_m64_add s.2.1 U n.toNat).2 s.2.2.2 (square a b n.toNat) U
        (asif_m64_mul s.2.2.1 (s.2.2.2.take f.toNat) ((square a b n.toNat).take f.toNat)
          f.toNat)) K) : Inner h r a b n t w u p j 0 K := by
  have ⟨l1, _, l3, l4⟩ := lengths (a := a) (b := b)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat)) j
  dsimp only at v
  rw [hf, mul_take l3 (by omega) (by rw [square_length]; omega)] at v
  unfold odd at v
  rw [← divSize_eq_div_limb (by omega) (by omega)
    (by rw [Defined.copy_length]; exact Nat.le_of_eq l1.symm)] at v
  exact v

/-- The arrays end before 2^64. -/
theorem room {R T W U P : List W64} (v : Blocks h (arrays r t w u p R T W U P) K) :
    t.toNat + 8*T.length ≤ 2^64 ∧ w.toNat + 8*W.length ≤ 2^64 ∧ p.toNat + 8*P.length ≤ 2^64 := by
  exact ⟨(v.array ⟨t.toNat, T, true⟩ (List.mem_of_getElem? (i := 1) rfl)).room,
    (v.array ⟨w.toNat, W, true⟩ (List.mem_of_getElem? (i := 2) rfl)).room,
    (v.array ⟨p.toNat, P, true⟩ (List.mem_of_getElem? (i := 4) rfl)).room⟩

theorem Inner.room (v : Inner h r a b n t w u p j i K) : t.toNat + 8*n.toNat ≤ 2^64 ∧
    p.toNat + 8*(2*(n.toNat-2)) ≤ 2^64 := by
  have ⟨_, _, l3, _⟩ := lengths (a := a) (b := b)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat)) (j+1)
  have ⟨_, _, _, l4⟩ := lengths (a := a) (b := b)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat)) j
  have ⟨r1, _, r3⟩ := TwoAtanh.room v
  rw [copied_length, l4] at r1
  rw [l3] at r3
  exact ⟨r1, r3⟩

/-- The end, after the own arrays are free. -/
theorem done {K' : Heap} (e : j = terms.toNat)
    (v : Blocks h [⟨r.toNat, (series (h.words 8 r.toNat n.toNat) a b n.toNat j).2.1, false⟩] K') :
    TwoAtanh.post [r, a, b, terms, n] h [] K' := by
  subst e
  exact ⟨rfl, by rw [v.back, result]⟩

/-- `n - 2`, as both machines compute it. -/
theorem minus_two (h : 2 ≤ n.toNat) : (n + 0xfffffffffffffffe#64).toNat = n.toNat - 2 := by
  have := n.isLt
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

/-- `2*j + 1`, with a shift. -/
theorem odd_shl (j : W64) : Bi.shl.eval j 1#64 + 1#64 = odd j.toNat := by
  apply BitVec.eq_of_toNat_eq
  unfold odd
  rw [Limb.shl_one]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The same with `orr`. -/
theorem odd_or (j : W64) : Bi.or.eval 1#64 (Bi.shl.eval j 1#64) = odd j.toNat := by
  rw [← odd_shl, show Bi.or.eval 1#64 (Bi.shl.eval j 1#64) = 1#64 ||| j <<< 1 from rfl,
    BitVec.or_comm]
  refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases i <;> simp

/-- The size of the product. -/
theorem size_p (h : 3 ≤ n.toNat) (lt : n.toNat < 2^60) :
    (Bi.shl.eval n 1#64 + 0xfffffffffffffffc#64).toNat = 2*(n.toNat-2) := by
  have c : (0xfffffffffffffffc#64 : W64).toNat = 2^64 - 4 := by decide
  rw [Limb.shl_one, BitVec.toNat_add, BitVec.toNat_add, c]
  omega

end AsIf.Machine.TwoAtanh
