import AsIf.Machine.Library

/-!
Rules for calls of `calloc`, `free` and `abort` in a proof. The hypothesis `e` says that the context
has the contracts of the library, as `Library.imported` gives them.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64

variable {l : Lib} {S : Specs} {X : HCtx} {Q : Post} {K : Heap} {ρ : Defs} {k : Prog} {i g : Nat}
  {a : List Val}

/-- `calloc(n, m)`: a proof for the null pointer, and one for a new block of zeros. -/
theorem Prog.calloc_at (e : X.specs = l.specs S) (hg : g = l.off) (n m : W64)
    (ha : a.map (·.eval X.base ρ) = [n, m]) (null : k.wpH X Q K (ρ.set i 0#64))
    (new : ∀ p : W64, p ≠ 0#64 → p.toNat + n.toNat*m.toNat ≤ 2^64 →
      K.Fresh p.toNat (n.toNat*m.toNat) →
      k.wpH X Q (K.alloc p.toNat (n.toNat*m.toNat)) (ρ.set i p)) :
    (Prog.heap g a i 1 k).wpH X Q K ρ := by
  subst hg
  have h1 := congrFun (congrArg Specs.hpre e) l.off
  have h2 := congrFun (congrArg Specs.hpost e) l.off
  simp only [Lib.specs, Nat.beq_refl, Bool.cond_true, HCtx.specs] at h1 h2
  unfold Prog.wpH
  rw [h1, h2, ha]
  refine ⟨trivial, fun vs K' _ post => ?_⟩
  rcases post with ⟨rfl, rfl⟩ | ⟨p, ne, rfl, room, fresh, rfl⟩
  · exact null
  · exact new p ne room fresh

/-- `free(p)` for a block that the heap has with all its `n` bytes. -/
theorem Prog.free_at (e : X.specs = l.specs S) (hg : g = l.off + 8) (p : W64) (n : Nat)
    (ha : a.map (·.eval X.base ρ) = [p]) (ne : p ≠ 0#64) (live : K.live p.toNat = some n)
    (rd : ∀ a, span p.toNat n a = true → K.rd a = true)
    (h : k.wpH X Q (K.free p.toNat n) ρ) : (Prog.heap g a i 0 k).wpH X Q K ρ := by
  subst hg
  have h1 := congrFun (congrArg Specs.hpre e) (l.off+8)
  have h2 := congrFun (congrArg Specs.hpost e) (l.off+8)
  have no : Nat.beq (l.off+8) l.off = false := beq_ne.2 (by omega)
  simp only [Lib.specs, Nat.beq_refl, no, Bool.cond_true, Bool.cond_false, HCtx.specs] at h1 h2
  unfold Prog.wpH
  rw [h1, h2, ha]
  refine ⟨.inr ⟨n, live, rd⟩, fun vs K' _ post => ?_⟩
  obtain ⟨rfl, rfl⟩ := post
  show Prog.wpH X Q k (cond (p == 0#64) K (K.free p.toNat ((K.live p.toNat).getD 0))) ρ
  rw [beq_eq_false_iff_ne.2 ne, live]
  exact h

/-- `abort()` does not return. -/
theorem Prog.abort_at (e : X.specs = l.specs S) (hg : g = l.off + 16) {r : Nat} :
    (Prog.heap g a i r k).wpH X Q K ρ := by
  subst hg
  have h1 := congrFun (congrArg Specs.hpre e) (l.off+16)
  have h2 := congrFun (congrArg Specs.hpost e) (l.off+16)
  have no : Nat.beq (l.off+16) l.off = false := beq_ne.2 (by omega)
  have no' : Nat.beq (l.off+16) (l.off+8) = false := beq_ne.2 (by omega)
  simp only [Lib.specs, Nat.beq_refl, no, no', Bool.cond_true, Bool.cond_false, HCtx.specs]
    at h1 h2
  unfold Prog.wpH
  rw [h1, h2]
  exact ⟨trivial, fun _ _ _ post => post.elim⟩

end AsIf.Machine.Sym
