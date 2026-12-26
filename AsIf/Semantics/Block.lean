import AsIf.Semantics.Observation

/-!
Zero-error messages for independent lanes. If a set of side inputs is
pairwise confusable, its Cartesian power remains pairwise confusable on
full vectors. A joint encoder can pack the digits, but cannot merge two
vectors in that product. No distribution on the inputs is needed.
-/

namespace AsIf.Observation

variable {q n : Nat}

/-- Least significant lane first. -/
def pack : {n : Nat} → (Fin n → Fin q) → Nat
  | 0, _ => 0
  | _+1, v => q * pack (fun i => v i.succ) + (v 0).val

def unpack (pos : 0 < q) : (n : Nat) → Nat → Fin n → Fin q
  | 0, _ => Fin.elim0
  | n+1, x => Fin.cases ⟨x%q, Nat.mod_lt _ pos⟩ (unpack pos n (x/q))

theorem pack_bound (v : Fin n → Fin q) : pack v < q^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have le := Nat.mul_le_mul_left q (ih (fun i => v i.succ))
    rw [pack, Nat.pow_succ']
    rw [Nat.mul_succ] at le
    have := (v 0).isLt
    omega

theorem unpack_pack (pos : 0 < q) (v : Fin n → Fin q) :
    unpack pos n (pack v) = v := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      apply Fin.ext
      simp only [pack, unpack, Fin.cases_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (v 0).isLt]
    | succ i =>
      simp only [pack, unpack, Fin.cases_succ, Nat.mul_add_div pos,
        Nat.div_eq_of_lt (v 0).isLt, Nat.add_zero, ih]

theorem pack_unpack (pos : 0 < q) {x : Nat} (lt : x < q^n) :
    pack (unpack pos n x) = x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at lt; rw [pack]; omega
  | succ n ih =>
    have small : x/q < q^n := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.pow_succ] at lt)
    simp only [unpack, pack, Fin.cases_zero, Fin.cases_succ, ih small]
    exact Nat.div_add_mod x q

variable {α β γ σ : Type} {main : α → γ} {side : α → σ} {observe : α → β}
  {xs : List σ}

/-- Lift one message per lane to a single bounded integer. -/
theorem pack_sufficient {send : σ → Fin q} (pos : 0 < q)
    (ok : Sufficient (fun x => (main x, send (side x))) observe) :
    Sufficient (fun x : Fin n → α => (main ∘ x, pack (send ∘ side ∘ x))) (fun x => observe ∘ x) := by
  intro x y eq
  have m := congrArg Prod.fst eq
  have tag := congrArg (fun z => unpack pos n z.2) eq
  dsimp only at m tag
  rw [unpack_pack, unpack_pack] at tag
  funext i
  exact ok _ _ (Prod.ext (congrFun m i) (congrFun tag i))

private theorem choose_pair (pairs : xs.Pairwise (Confusable main side observe))
    (realized : ∀ a ∈ xs, ∃ x, side x = a) (a b : Fin xs.length) :
    ∃ p : α × α, side p.1 = xs[a.val] ∧ side p.2 = xs[b.val] ∧
      main p.1 = main p.2 ∧ (observe p.1 = observe p.2 → a = b) := by
  rcases Nat.lt_trichotomy a.val b.val with lt | eq | gt
  · obtain ⟨x, y, hx, hy, same, diff⟩ :=
      pairs.rel_getElem_of_lt a.isLt b.isLt lt
    exact ⟨(x,y), hx, hy, same, fun h => False.elim (diff h)⟩
  · have same := Fin.ext eq
    subst b
    obtain ⟨x,hx⟩ := realized _ (List.getElem_mem a.isLt)
    exact ⟨(x,x), hx, hx, rfl, fun _ => rfl⟩
  · obtain ⟨x, y, hx, hy, same, diff⟩ :=
      pairs.rel_getElem_of_lt b.isLt a.isLt gt
    exact ⟨(y,x), hy, hx, same.symm, fun h => False.elim (diff h.symm)⟩

/-- Even an arbitrary joint message needs this many symbols. -/
theorem block_alphabet {k : Nat} {send : (Fin n → σ) → Fin k}
    (ok : Sufficient (fun x : Fin n → α => (main ∘ x, send (side ∘ x))) (fun x => observe ∘ x))
    (pos : 0 < xs.length) (pairs : xs.Pairwise (Confusable main side observe))
    (realized : ∀ a ∈ xs, ∃ x, side x = a) :
    xs.length ^ n ≤ k := by
  let digit := fun i : Fin xs.length => xs[i.val]
  let words := (List.range (xs.length^n)).map fun j => digit ∘ unpack pos n j
  have lifted : words.Pairwise
      (Confusable (fun x : Fin n → α => main ∘ x) (fun x => side ∘ x) (fun x => observe ∘ x)) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.length_range] at hi hj
    simp only [List.getElem_range]
    have pair (t : Fin n) := choose_pair pairs realized (unpack pos n i t) (unpack pos n j t)
    let p := fun t => Classical.choose (pair t)
    have valid (t : Fin n) := Classical.choose_spec (pair t)
    refine ⟨fun t => (p t).1, fun t => (p t).2, funext (fun t => (valid t).1),
      funext (fun t => (valid t).2.1), funext (fun t => (valid t).2.2.1), ?_⟩
    intro eq
    have same : unpack pos n i = unpack pos n j :=
      funext fun t => (valid t).2.2.2 (congrFun eq t)
    have h := congrArg pack same
    rw [pack_unpack pos hi, pack_unpack pos hj] at h
    omega
  simpa [words] using alphabet ok lifted

end AsIf.Observation
