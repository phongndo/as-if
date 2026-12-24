import AsIf.Machine.Math64.Blocks
import AsIf.Machine.Math64.LimbCalls

/-!
Calls of the functions on limbs in a heap with several arrays.

The heap `K` of a caller has the arrays `bs` (`Blocks h bs K`). For a call that writes the array at
the place `i` of `bs`, the lemma `NAME.on` gives the precondition, and from the postcondition the
new `Blocks`, in which only the contents at `i` are different. An array that the function reads is
a `Source` for `i`: another array of `bs` (`Blocks.source`), or an array of the first heap `h` that
does not meet the ones that `bs` has from `h` (`Blocks.kept`).
-/

namespace AsIf.Machine

open AsIf.Math64

/-- `n` limbs `l` at `q`, which do not meet the array at the place `i`. -/
structure Source (K : Heap) (bs : List Block) (i q n : Nat) (l : List W64) : Prop where
  array : K.Array 8 q n false
  words : K.words 8 q n = l
  off : ∀ b, bs[i]? = .some b → Apart b.pos b.size q (8*n)

namespace Blocks

variable {h K : Heap} {bs : List Block} {b c : Block} {q n : Nat}

theorem source (v : Blocks h bs K) (j : Nat) (g : bs[j]? = .some c) {i : Nat} (ne : i ≠ j)
    (e : c.val.length = n) : Source K bs i c.pos n c.val where
  array := v.part j g (Nat.le_of_eq e.symm) false
  words := v.all_words j g e
  off := fun _ g' => v.off i j g' g ne (Nat.le_refl _) (Nat.le_of_eq e.symm)

/-- An array of the caller that only is read. -/
theorem kept (v : Blocks h bs K) (a : h.Array 8 q n false) (n0 : 0 < n)
    (o : ∀ b ∈ bs, b.own = false → Apart b.pos b.size q (8*n)) {i : Nat} :
    Source K bs i q n (h.words 8 q n) := by
  have off (b : Block) (m : b ∈ bs) : Apart b.pos b.size q (8*n) := by
    cases w : b.own with
    | false => exact o b m w
    | true => exact (v.fresh b m w).apart a (v.some b m) (by omega)
  refine ⟨⟨a.room, fun x s => ?_⟩, Heap.words_congr fun x s => ?_, fun b g => off b (mem_at g)⟩
  · exact ((v.perms x fun b m _ => (off b m).symm.not s).1).trans (a.ok x s)
  · exact v.mem x fun b m => (off b m).symm.not s

end Blocks

variable {h K K' : Heap} {bs : List Block} {l m m' : List W64} {o : Bool} {r a b n c d s p : W64}

/-- The block at the place `i` after a call that writes it. -/
theorem Blocks.wrote (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    {l' : List W64} (e : l'.length = l.length) (k : K' = K.fill 8 r.toNat l') :
    Blocks h (bs.set i ⟨r.toNat, l', o⟩) K' := k ▸ v.fill i g e

theorem Blocks.dest (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩) {n : Nat}
    (e : l.length = n) : K.Array 8 r.toNat n true ∧ K.words 8 r.toNat n = l := by
  have w := v.part i g (Nat.le_of_eq e.symm) true
  have x := v.all_words i g e
  exact ⟨w, x⟩

theorem Source.apart (t : Source K bs i q k m) (g : bs[i]? = .some ⟨r.toNat, l, o⟩) {n : Nat}
    (e : l.length = n) : Apart r.toNat (8*n) q (8*k) := e ▸ t.off _ g

theorem Copy.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (t : Source K bs i a.toNat n.toNat m) : Copy.pre [r, a, n] K ∧
      ∀ K', Copy.post [r, a, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_copy l m n.toNat, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, t.array, t.apart g e⟩, fun K' k => ?_⟩
  have k := k.2
  rw [x, t.words] at k
  exact v.wrote i g (Defined.copy_length ..) k

theorem MulLimb.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) : MulLimb.pre [r, n, c] K ∧
      ∀ u K', MulLimb.post [r, n, c] K [u] K' → u = (asif_m64_mul_limb l n.toNat c).1 ∧
        Blocks h (bs.set i ⟨r.toNat, (asif_m64_mul_limb l n.toNat c).2, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨w, fun u K' k => ?_⟩
  unfold MulLimb.post at k
  dsimp only at k
  rw [x] at k
  exact ⟨(List.cons.inj k.1).1, v.wrote i g (Defined.mul_limb_length ..) k.2⟩

theorem DivLimb.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (d0 : d ≠ 0#64) : DivLimb.pre [r, n, d] K ∧
      ∀ u K', DivLimb.post [r, n, d] K [u] K' → u = (asif_m64_div_limb l n.toNat d).1 ∧
        Blocks h (bs.set i ⟨r.toNat, (asif_m64_div_limb l n.toNat d).2, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, d0⟩, fun u K' k => ?_⟩
  unfold DivLimb.post at k
  dsimp only at k
  rw [x] at k
  exact ⟨(List.cons.inj k.1).1, v.wrote i g (Defined.div_limb_length ..) k.2⟩

theorem Add.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (t : Source K bs i a.toNat n.toNat m) : Add.pre [r, a, n] K ∧
      ∀ u K', Add.post [r, a, n] K [u] K' → u = (asif_m64_add l m n.toNat).1 ∧
        Blocks h (bs.set i ⟨r.toNat, (asif_m64_add l m n.toNat).2, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, t.array, .inl (t.apart g e)⟩, fun u K' k => ?_⟩
  unfold Add.post at k
  dsimp only at k
  rw [x, t.words] at k
  exact ⟨(List.cons.inj k.1).1, v.wrote i g (Defined.add_length ..) k.2⟩

theorem Sub.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (t : Source K bs i a.toNat n.toNat m) : Sub.pre [r, a, n] K ∧
      ∀ u K', Sub.post [r, a, n] K [u] K' → u = (asif_m64_sub l m n.toNat).1 ∧
        Blocks h (bs.set i ⟨r.toNat, (asif_m64_sub l m n.toNat).2, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, t.array, t.apart g e⟩, fun u K' k => ?_⟩
  unfold Sub.post at k
  dsimp only at k
  rw [x, t.words] at k
  exact ⟨(List.cons.inj k.1).1, v.wrote i g (Defined.sub_length ..) k.2⟩

theorem Shr.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) : Shr.pre [r, n, s] K ∧ ∀ K', Shr.post [r, n, s] K [] K' →
      Blocks h (bs.set i ⟨r.toNat, asif_m64_shr l n.toNat (lo s), o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨w, fun K' k => ?_⟩
  have k := k.2
  rw [x] at k
  exact v.wrote i g (Defined.shr_length ..) k

theorem Mul.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = 2*n.toNat) (t : Source K bs i a.toNat n.toNat m)
    (t' : Source K bs i b.toNat n.toNat m') : Mul.pre [r, a, b, n] K ∧
      ∀ K', Mul.post [r, a, b, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_mul l m m' n.toNat, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, t.array, t'.array, t.apart g e, t'.apart g e⟩, fun K' k => ?_⟩
  have k := k.2
  rw [x, t.words, t'.words] at k
  exact v.wrote i g (Defined.mul_length ..) k

/-- `part` reads the limbs from `low` to `low + n` only. -/
theorem Part.congr (l : List W64) {m m' : List W64} {low : Nat} {n : Nat}
    (e : ∀ i, i < n → nth m (low + i) = nth m' (low + i)) :
    asif_m64_part l m low n = asif_m64_part l m' low n := by
  unfold asif_m64_part
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    show setNth (loop _ n l) n _ = setNth (loop _ n l) n _
    rw [ih fun i lt => e i (by omega), e n (by omega)]

/-- The array that `part` reads can be longer. -/
theorem Part.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) {k lw : Nat} (t : Source K bs i a.toNat k m) (el : s.toNat = lw)
    (le : lw + n.toNat ≤ k) : Part.pre [r, a, s, n] K ∧ ∀ K', Part.post [r, a, s, n] K [] K' →
      Blocks h (bs.set i ⟨r.toNat, asif_m64_part l m lw n.toNat, o⟩) K' := by
  subst el
  have ⟨w, x⟩ := v.dest i g e
  have r1 := t.array.room
  refine ⟨⟨w, ⟨by omega, fun y sp => t.array.ok y ?_⟩, ?_⟩, fun K' q => ?_⟩
  · rw [span_iff] at sp ⊢; omega
  · have := t.apart g e
    unfold Apart at this ⊢
    omega
  have q := q.2
  rw [x, Part.congr l (m' := m) fun j lt => ?_] at q
  · exact v.wrote i g (Defined.part_length ..) q
  · rw [← t.words]
    show (K.words 8 _ _).getD _ _ = (K.words 8 _ _).getD _ _
    exact (Heap.words_getD (by omega)).trans (Heap.words_getD (by omega)).symm

theorem Whole.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (e : l.length = n.toNat) (n0 : 0 < n.toNat) : Whole.pre [r, c, n] K ∧
      ∀ K', Whole.post [r, c, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_whole l c n.toNat, o⟩) K' := by
  have ⟨w, x⟩ := v.dest i g e
  refine ⟨⟨w, n0⟩, fun K' k => ?_⟩
  have k := k.2
  rw [x] at k
  exact v.wrote i g (Defined.whole_length ..) k

/-- A new array of `k` limbs. It comes last in the list. -/
theorem Limbs.on (v : Blocks h bs K) {k : Nat} (e : n.toNat = k) (k0 : 0 < k) :
    Limbs.pre [n] K ∧ ∀ u K', Limbs.post [n] K [u] K' →
      u ≠ 0#64 ∧ Blocks h (bs ++ [⟨u.toNat, limbs k, true⟩]) K' := by
  subst e
  refine ⟨trivial, ?_⟩
  rintro u K' ⟨p, p0, vs, room, f, rfl⟩
  cases vs
  exact ⟨p0, v.alloc f k0 room⟩

theorem Free.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨p.toNat, l, true⟩)
    (p0 : p ≠ 0#64) : Free.pre [p] K ∧ ∀ K', Free.post [p] K [] K' →
      Blocks h (bs.eraseIdx i) K' := by
  have r := v.free_ready i g rfl
  exact ⟨⟨p0, _, r⟩, fun K' k => k.2 _ r.1 ▸ v.free i g rfl⟩

/-- `order` reads two arrays, which may be the same one. The places `i` and `j` have no meaning. -/
theorem Order.on {i j : Nat} (t : Source K bs i a.toNat n.toNat m)
    (t' : Source K bs j b.toNat n.toNat m') (n0 : 0 < n.toNat) : Order.pre [a, b, n] K ∧
      ∀ u K', Order.post [a, b, n] K [u] K' → u = up (asif_m64_order m m' n.toNat) ∧ K' = K := by
  refine ⟨⟨t.array, t'.array, n0⟩, fun u K' k => ?_⟩
  unfold Order.post at k
  dsimp only at k
  rw [t.words, t'.words] at k
  exact ⟨(List.cons.inj k.1).1, k.2⟩

/-- An array of the caller goes back, and the heap is that of the caller with the result. -/
theorem Blocks.back (v : Blocks h [⟨r.toNat, l, false⟩] K) : K = h.fill 8 r.toNat l :=
  (v.give rfl).nil

end AsIf.Machine
