import AsIf.Machine.Math64.LimbBlocks
import AsIf.Machine.Math64.SeriesCalls

/-!
Calls of the functions of `kernels/math64/trig_side.h` in a heap with several arrays, in the form of
`LimbBlocks.lean`: `NAME.on` gives the precondition, and the new `Blocks` from the postcondition.
-/

namespace AsIf.Machine

open AsIf.Math64

variable {h K : Heap} {bs : List Block} {l m : List W64} {o : Bool} {i : Nat}
  {r t n q2 terms e c x k y yk u d : W64}

theorem Arctan.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (z : l.length = n.toNat) (n0 : 0 < n.toNat) (q0 : q2 ≠ 0#64) (lt : terms.toNat < 2^62) :
    Arctan.pre [r, q2, terms, n] K ∧ ∀ K', Arctan.post [r, q2, terms, n] K [] K' →
      Blocks h (bs.set i ⟨r.toNat, asif_m64_arctan l q2 terms.toNat n.toNat, o⟩) K' := by
  have ⟨w, z'⟩ := v.dest i g z
  refine ⟨⟨w, n0, q0, lt⟩, fun K' p => ?_⟩
  have p := p.2
  rw [z'] at p
  exact v.wrote i g (Defined.arctan_length ..) p

theorem Pi.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (z : l.length = n.toNat) (n0 : 0 < n.toNat) (lt : n.toNat < 2^57) : Pi.pre [r, n] K ∧
      ∀ K', Pi.post [r, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_pi l n.toNat, o⟩) K' := by
  have ⟨w, z'⟩ := v.dest i g z
  refine ⟨⟨w, n0, lt⟩, fun K' p => ?_⟩
  have p := p.2
  rw [z'] at p
  exact v.wrote i g (Defined.pi_length ..) p

theorem Tail.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (z : l.length = n.toNat) (s : Source K bs i t.toNat n.toNat m) (n0 : 0 < n.toNat)
    (lt : n.toNat < 2^57) (le : e.toNat < 2^60) : Tail.pre [r, t, e, n] K ∧
      ∀ K', Tail.post [r, t, e, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_tail l m e.toNat n.toNat, o⟩) K' := by
  have ⟨w, z'⟩ := v.dest i g z
  refine ⟨⟨w, s.array, s.apart g z, n0, lt, le⟩, fun K' p => ?_⟩
  have p := p.2
  rw [z', s.words] at p
  exact v.wrote i g (Defined.tail_length ..) p

theorem SeriesRest.on {f : List W64 → List W64 → Nat → List W64}
    (len : ∀ l m n, (f l m n).length = l.length)
    (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (z : l.length = n.toNat) (s : Source K bs i t.toNat n.toNat m) (n0 : 0 < n.toNat)
    (lt : n.toNat < 2^57) : SeriesRest.pre [r, t, n] K ∧
      ∀ K', SeriesRest.post f [r, t, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, f l m n.toNat, o⟩) K' := by
  have ⟨w, z'⟩ := v.dest i g z
  refine ⟨⟨w, s.array, s.apart g z, n0, lt⟩, fun K' p => ?_⟩
  have p := p.2
  rw [z', s.words] at p
  exact v.wrote i g (len ..) p

theorem CosRest.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (z : l.length = n.toNat) (s : Source K bs i t.toNat n.toNat m) (n0 : 0 < n.toNat)
    (lt : n.toNat < 2^57) : SeriesRest.pre [r, t, n] K ∧
      ∀ K', SeriesRest.post asif_m64_cos_rest [r, t, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_cos_rest l m n.toNat, o⟩) K' :=
  SeriesRest.on Defined.cos_rest_length v i g z s n0 lt

theorem SinRest.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (z : l.length = n.toNat) (s : Source K bs i t.toNat n.toNat m) (n0 : 0 < n.toNat)
    (lt : n.toNat < 2^57) : SeriesRest.pre [r, t, n] K ∧
      ∀ K', SeriesRest.post asif_m64_sin_rest [r, t, n] K [] K' →
        Blocks h (bs.set i ⟨r.toNat, asif_m64_sin_rest l m n.toNat, o⟩) K' :=
  SeriesRest.on Defined.sin_rest_length v i g z s n0 lt

/-- The function only reads the array. The place `i` has no meaning. -/
theorem AngleSide.on (s : Source K bs i t.toNat n.toNat m) (n0 : 0 < n.toNat)
    (lt : n.toNat < 2^57) : AngleSide.pre [c, t, y, yk, n] K ∧
      ∀ a K', AngleSide.post [c, t, y, yk, n] K [a] K' →
        a = up (asif_m64_angle_side (lo c) m y (lo yk) n.toNat) ∧ K' = K := by
  refine ⟨⟨s.array, n0, lt⟩, fun a K' p => ?_⟩
  unfold AngleSide.post at p
  dsimp only at p
  rw [s.words] at p
  exact ⟨(List.cons.inj p.1).1, p.2⟩

theorem Quarter.on (v : Blocks h bs K) (i : Nat) (g : bs[i]? = .some ⟨r.toNat, l, o⟩)
    (z : l.length = n.toNat) (n0 : 0 < n.toNat) (lt : n.toNat < 2^56) :
    Quarter.pre [r, x, u, d, n] K ∧ ∀ a K', Quarter.post [r, x, u, d, n] K [a] K' →
      a = up (asif_m64_quarter l x (lo u) (lo d) n.toNat).1 ∧
        Blocks h (bs.set i ⟨r.toNat, (asif_m64_quarter l x (lo u) (lo d) n.toNat).2, o⟩) K' := by
  have ⟨w, z'⟩ := v.dest i g z
  refine ⟨⟨w, n0, lt⟩, fun a K' p => ?_⟩
  unfold Quarter.post at p
  dsimp only at p
  rw [z'] at p
  exact ⟨(List.cons.inj p.1).1, v.wrote i g (Defined.quarter_length ..) p.2⟩

end AsIf.Machine
