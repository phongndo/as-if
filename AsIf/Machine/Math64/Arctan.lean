import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.SeriesBlocks

/-!
The loop of `asif_m64_arctan`, without an architecture.

Both codes call the same functions in the same order as the C source. So the two arrays at the head
of the loop are what the loop of the source makes in the same number of steps (`Heaps`). The code
has no function `div_size`: it calls `div_limb`, which does the same for a divisor below 2^64. It
counts the terms that are left, and the divisor goes down by 2 (`Going`).
-/

namespace AsIf.Machine.Arctan

open AsIf.Math64

variable {l : List W64} {q2 : W64} {n k N : Nat}

/-- One term of the series: the array of the term and the sum. `N` is the number of terms. -/
def step (q2 : W64) (N n k : Nat) (s : List W64 × List W64) : List W64 × List W64 :=
  let t := (asif_m64_div_limb (asif_m64_whole s.1 1#64 n) n (BitVec.ofNat 64 (2*(N-1-k) + 1))).2
  let p := (asif_m64_div_limb s.2 n q2).2
  let t := (asif_m64_sub t p n).2
  (t, asif_m64_copy p t n)

/-- The two arrays after `k` terms. -/
def sums (l : List W64) (q2 : W64) (N n k : Nat) : List W64 × List W64 :=
  loop (step q2 N n) k (limbs n, asif_m64_whole l 0#64 n)

theorem sums_length (e : l.length = n) :
    ∀ k, (sums l q2 N n k).1.length = n ∧ (sums l q2 N n k).2.length = n
  | 0 => ⟨Blocks.limbs_len, by unfold sums loop; rw [Defined.whole_length, e]⟩
  | k+1 => by
    obtain ⟨lt, lp⟩ := sums_length e k
    unfold sums at lt lp ⊢
    unfold loop step
    simp only [Defined.sub_length, Defined.copy_length, Defined.div_limb_length,
      Defined.whole_length]
    exact ⟨lt, lp⟩

/-- The function is this loop. -/
theorem result (e : l.length = n) (lt : N < 2^62) :
    asif_m64_arctan l q2 N n = (sums l q2 N n N).2 := by
  have go : ∀ m, m ≤ N → loop (fun k (t, s) =>
      let t := asif_m64_whole t 1#64 n
      let t := divSize t n (2 * (N - 1 - k) + 1)
      let s := (asif_m64_div_limb s n q2).2
      let t := (asif_m64_sub t s n).2
      let s := asif_m64_copy s t n
      (t, s)) m (limbs n, asif_m64_whole l 0#64 n) = sums l q2 N n m := by
    intro m le
    induction m with
    | zero => rfl
    | succ m ih =>
      have len := (sums_length (q2 := q2) (N := N) e m).1
      unfold loop
      rw [ih (Nat.le_of_succ_le le)]
      show _ = step q2 N n m (sums l q2 N n m)
      unfold step
      dsimp only
      rw [divSize_eq_div_limb (by omega) (by omega)
        (Nat.le_of_eq (by rw [Defined.whole_length, len]))]
  exact congrArg Prod.snd (go N (Nat.le_refl _))

/-- The heap after `k` terms: the array of the caller at `s`, and the own one at `t`. -/
def Heaps (h : Heap) (s q2 : W64) (N : Nat) (n t : W64) (k : Nat) (K : Heap) : Prop :=
  t ≠ 0#64 ∧ Blocks h [⟨s.toNat, (sums (h.words 8 s.toNat n.toNat) q2 N n.toNat k).2, false⟩,
    ⟨t.toNat, (sums (h.words 8 s.toNat n.toNat) q2 N n.toNat k).1, true⟩] K

/-- What holds at the loop: `c` terms are left, and `d` is the next divisor. -/
def Going (h : Heap) (s q2 terms n t c d : W64) (K : Heap) : Prop :=
  ∃ k, k < terms.toNat ∧ c.toNat = terms.toNat - k ∧
    d = BitVec.ofNat 64 (2*(terms.toNat - 1 - k) + 1) ∧ Heaps h s q2 terms.toNat n t k K

variable {h K : Heap} {s terms m t c : W64}

/-- The first term. -/
theorem Going.first (ne : terms ≠ 0#64)
    (w : Heaps h s q2 terms.toNat m t 0 K) :
    Going h s q2 terms m t terms (terms <<< 1 - 1#64) K := by
  have pos : terms.toNat ≠ 0 := fun g => ne (BitVec.eq_of_toNat_eq g)
  refine ⟨0, by omega, rfl, ?_, w⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The divisor is not 0. -/
theorem odd {a : Nat} : BitVec.ofNat 64 (2*a + 1) ≠ 0#64 := fun g => by
  have e := congrArg BitVec.toNat g
  rw [BitVec.toNat_ofNat, show (0#64 : W64).toNat = 0 from rfl] at e
  omega

theorem down (z : c.toNat ≠ 0) : (c - 1#64).toNat = c.toNat - 1 := by
  rw [BitVec.toNat_sub, show (1#64 : W64).toNat = 1 from rfl]
  omega

/-- After the last term. -/
theorem last (lt : k < terms.toNat) (hc : c.toNat = terms.toNat - k) (z : c - 1#64 = 0#64) :
    k + 1 = terms.toNat := by
  have e := down (c := c) (by omega)
  rw [z, show (0#64 : W64).toNat = 0 from rfl] at e
  omega

/-- After a term that is not the last one. -/
theorem Going.next (lt : k < terms.toNat)
    (hc : c.toNat = terms.toNat - k) (z : c - 1#64 ≠ 0#64)
    (w : Heaps h s q2 terms.toNat m t (k+1) K) :
    Going h s q2 terms m t (c - 1#64) (BitVec.ofNat 64 (2*(terms.toNat - 1 - k) + 1) - 2#64) K ∧
      (c - 1#64).toNat < c.toNat := by
  have e := down (c := c) (by omega)
  have ne : (c - 1#64).toNat ≠ 0 := fun g => z (BitVec.eq_of_toNat_eq g)
  refine ⟨⟨k+1, by omega, by omega, ?_, w⟩, by omega⟩
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! Both codes subtract with an addition. -/

theorem less_one (x : W64) : x + 18446744073709551615#64 = x - 1#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem less_two (x : W64) : x + 18446744073709551614#64 = x - 2#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

/-! `jne` after `dec`. -/

theorem x86_on {x : W64} :
    (Bi.xor.eval (Bi.eq.eval x 0#64) 1#64 == 0#64) = false ↔ x ≠ 0#64 := by
  show ((cond (x == 0#64) 1#64 0#64 : W64) ^^^ 1#64 == 0#64) = false ↔ _
  rw [ne_eq, ← beq_iff_eq (a := x)]
  cases x == 0#64 <;> decide

theorem x86_off {x : W64} :
    (Bi.xor.eval (Bi.eq.eval x 0#64) 1#64 == 0#64) = true ↔ x = 0#64 := by
  rw [← Bool.not_eq_false, x86_on, Decidable.not_not]

end AsIf.Machine.Arctan
