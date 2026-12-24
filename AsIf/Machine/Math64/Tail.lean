import AsIf.Machine.Math64.Series
import AsIf.Math64.Limbs

/-!
The loop of `asif_m64_tail`, for both machines.

The code keeps two numbers in the place of the index `i`: the number `c` of the terms that are left,
which is `12*n - i`, and the larger divisor `d` of the term, which is `e + 2*c`. `At` is what holds
at the head of the loop.
-/

namespace AsIf.Machine.Tail

open AsIf.Math64 AsIf.Machine.Sym

/-- One term. -/
def step (q : List W64) (e n i : Nat) :
    List W64 × List W64 × List W64 → List W64 × List W64 × List W64 := fun (t, v, w) =>
  let j : Nat := 2*((12*n - 1) - i) + e
  let (t, v) := asif_m64_fixed_mul t v w q n
  let t := divSize t n (j+1)
  let t := divSize t n (j+2)
  let w := asif_m64_whole w 1#64 n
  let (_, w) := asif_m64_sub w t n
  (t, v, w)

/-- The arrays `t`, `v` and `w` after `i` terms. -/
def terms (w q : List W64) (e n i : Nat) : List W64 × List W64 × List W64 :=
  loop (step q e n) i (limbs n, limbs (2*n), asif_m64_whole w 1#64 n)

theorem result (w q : List W64) (e n : Nat) :
    asif_m64_tail w q e n = (terms w q e n (12*n)).2.2 := rfl

variable {w q : List W64} {n i : Nat}

/-- The sizes of the arrays. -/
theorem sizes (hw : w.length = n) (e i : Nat) : (terms w q e n i).1.length = n ∧
    (terms w q e n i).2.1.length = 2*n ∧ (terms w q e n i).2.2.length = n := by
  induction i with
  | zero => exact ⟨by simp [terms, loop], by simp [terms, loop], by simp [terms, loop, hw]⟩
  | succ i ih =>
    obtain ⟨a, b, c⟩ := ih
    change (step q e n i (terms w q e n i)).1.length = _ ∧
      (step q e n i (terms w q e n i)).2.1.length = _ ∧
      (step q e n i (terms w q e n i)).2.2.length = _
    refine ⟨?_, ?_, ?_⟩
    · simp [step, a]
    · simp [step, b]
    · simp [step, c]

/-- The divisions of a term, with the divisors in registers. -/
theorem next {e : Nat} {d : W64} (hw : w.length = n) (lt : i < 12*n)
    (hd : d.toNat = e + 2*(12*n - i)) (e0 : 0 < d.toNat - 1) {t : List W64}
    (ht : t = (asif_m64_fixed_mul (terms w q e n i).1 (terms w q e n i).2.1 (terms w q e n i).2.2
      q n).1) : terms w q e n (i+1) =
    ((asif_m64_div_limb (asif_m64_div_limb t n (d + 0xffffffffffffffff#64)).2 n d).2,
      (asif_m64_fixed_mul (terms w q e n i).1 (terms w q e n i).2.1 (terms w q e n i).2.2 q n).2,
      (asif_m64_sub (asif_m64_whole (terms w q e n i).2.2 1#64 n)
        (asif_m64_div_limb (asif_m64_div_limb t n (d + 0xffffffffffffffff#64)).2 n d).2 n).2) := by
  have lt64 := d.isLt
  have len : t.length = n := by rw [ht]; simp [(sizes (q := q) hw e i).1]
  have d1 : BitVec.ofNat 64 (2*((12*n - 1) - i) + e + 1) = d + 0xffffffffffffffff#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add]
    show _ = (d.toNat + 0xffffffffffffffff) % 2^64
    omega
  have d2 : BitVec.ofNat 64 (2*((12*n - 1) - i) + e + 2) = d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    omega
  show step q e n i (terms w q e n i) = _
  unfold step
  dsimp only
  rw [← ht, divSize_eq_div_limb (by omega) (by omega) (Nat.le_of_eq len.symm), d1,
    divSize_eq_div_limb (by omega) (by omega) (by simp [len]), d2]

/-! The first values of `c` and `d`, as the compilers compute them. -/

theorem x86_count {n : W64} (lt : n.toNat < 2^57) : (Bi.add.eval (Bi.shl.eval n 2#64)
    (Bi.shl.eval (Bi.shl.eval n 2#64) 1#64)).toNat = 12*n.toNat := by
  show (n <<< 2 + n <<< 2 <<< 1).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem x86_first {n e : W64} (lt : n.toNat < 2^57) (le : e.toNat < 2^60) : (Bi.add.eval e
    (Bi.shl.eval (Bi.add.eval n (Bi.shl.eval n 1#64)) 3#64)).toNat = e.toNat + 24*n.toNat := by
  show (e + (n + n <<< 1) <<< 3).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem arm_count {n : W64} (lt : n.toNat < 2^57) :
    (Bi.shl.eval (Bi.add.eval (Bi.shl.eval n 1#64) n) 2#64).toNat = 12*n.toNat := by
  show ((n <<< 1 + n) <<< 2).toNat = _
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem arm_first {n e : W64} (lt : n.toNat < 2^57) (le : e.toNat < 2^60) :
    (Bi.add.eval e (Bi.mul.eval n 24#64)).toNat = e.toNat + 24*n.toNat := by
  show (e + n * 24#64).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_mul]
  show (e.toNat + n.toNat * 24 % 2^64) % 2^64 = _
  omega

/-- The three arrays after `i` terms. -/
def arrays (w t v : W64) (s : List W64 × List W64 × List W64) : List Block :=
  [⟨w.toNat, s.2.2, false⟩, ⟨t.toNat, s.1, true⟩, ⟨v.toNat, s.2.1, true⟩]

/-- The state before a term: `c` terms are left, and `d` is the larger divisor of this one. -/
structure At (h : Heap) (w q e n t v d c : W64) (K : Heap) : Prop where
  ne : t ≠ 0#64 ∧ v ≠ 0#64
  some : 0 < c.toNat
  le : c.toNat ≤ 12*n.toNat
  div : d.toNat = e.toNat + 2*c.toNat
  has : Blocks h (arrays w t v (terms (h.words 8 w.toNat n.toNat) (h.words 8 q.toNat n.toNat)
    e.toNat n.toNat (12*n.toNat - c.toNat))) K

variable {h K : Heap} {a q e n t v d c : W64}

/-- The two divisors of a term are not 0. -/
theorem At.divs (s : At h a q e n t v d c K) :
    d + 0xffffffffffffffff#64 ≠ 0#64 ∧ d ≠ 0#64 := by
  have h1 := s.some
  have h2 := s.div
  have h3 := d.isLt
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have z := congrArg BitVec.toNat z
    rw [BitVec.toNat_add] at z
    change (d.toNat + 0xffffffffffffffff) % 2^64 = 0 at z
    omega
  · have z := congrArg BitVec.toNat z
    change d.toNat = 0 at z
    omega

/-- The state after a term with more to do. -/
theorem At.more (s : At h a q e n t v d c K) (lt : n.toNat < 2^57) {K' : Heap}
    (b : Blocks h (arrays a t v (terms (h.words 8 a.toNat n.toNat) (h.words 8 q.toNat n.toNat)
      e.toNat n.toNat (12*n.toNat - c.toNat + 1))) K') (ne : c + 0xffffffffffffffff#64 ≠ 0#64) :
    At h a q e n t v (d + 0xfffffffffffffffe#64) (c + 0xffffffffffffffff#64) K' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := s
  have hd := d.isLt
  have c' : (c + 0xffffffffffffffff#64).toNat = c.toNat - 1 := by
    rw [BitVec.toNat_add]; show (c.toNat + 0xffffffffffffffff) % 2^64 = _; omega
  have d' : (d + 0xfffffffffffffffe#64).toNat = d.toNat - 2 := by
    rw [BitVec.toNat_add]; show (d.toNat + 0xfffffffffffffffe) % 2^64 = _; omega
  have : (c + 0xffffffffffffffff#64).toNat ≠ 0 := fun z => ne (BitVec.eq_of_toNat_eq z)
  refine ⟨h1, by omega, by omega, by omega, ?_⟩
  rw [c', show 12*n.toNat - (c.toNat - 1) = 12*n.toNat - c.toNat + 1 by omega]
  exact b

/-- After the last term. -/
theorem At.last (s : At h a q e n t v d c K) {K' : Heap}
    (b : Blocks h (arrays a t v (terms (h.words 8 a.toNat n.toNat) (h.words 8 q.toNat n.toNat)
      e.toNat n.toNat (12*n.toNat - c.toNat + 1))) K') (z : c + 0xffffffffffffffff#64 = 0#64) :
    Blocks h (arrays a t v (terms (h.words 8 a.toNat n.toNat) (h.words 8 q.toNat n.toNat)
      e.toNat n.toNat (12*n.toNat))) K' := by
  have z := congrArg BitVec.toNat z
  rw [BitVec.toNat_add] at z
  change (c.toNat + 0xffffffffffffffff) % 2^64 = 0 at z
  have := s.some
  have := s.le
  have := c.isLt
  rwa [show 12*n.toNat - c.toNat + 1 = 12*n.toNat by omega] at b

end AsIf.Machine.Tail
