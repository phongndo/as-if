import AsIf.Optimizations.HeadResume

/-!
Compare exact charges on mixtures, including charges that depend on
the tree's first probe. All weights are natural multiplicities. Equality
of two totals forces componentwise equality when every charge is bounded
in the same direction on the positive support.
-/

namespace AsIf.Head.Box.Index.Resume

variable {ps : Mixture} {f g : Tree → Nat}

/-- Ignore entries with zero probability, including at later branches. -/
def OnSupport (ps : Mixture) (P : Tree → Prop) : Prop :=
  ∀ x t, (x,t) ∈ ps → 0 < x → P t

def total (f : Tree → Nat) : Mixture → Nat
  | [] => 0
  | (x,t) :: rest => x * f t + total f rest

namespace total

theorem cost (s : Scores) (ps : Mixture) : total (fun t => t.cost s) ps = work s ps := by
  induction ps with
  | nil => rfl
  | cons head tail ih => exact congrArg (head.1 * head.2.cost s + ·) ih

theorem constant (k : Nat) (ps : Mixture) : total (fun _ => k) ps = mass ps * k := by
  induction ps with
  | nil => simp [total, mass]
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    rw [total, mass, ih, Nat.add_mul]

theorem plus (f g : Tree → Nat) (ps : Mixture) :
    total (fun t => f t + g t) ps = total f ps + total g ps := by
  induction ps with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    rw [total, total, total, ih, Nat.mul_add]
    omega

theorem times (f : Tree → Nat) (k : Nat) (ps : Mixture) :
    total (fun t => f t * k) ps = total f ps * k := by
  induction ps with
  | nil => simp [total]
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    rw [total, total, ih, Nat.add_mul, Nat.mul_assoc]

theorem lower (lo : OnSupport ps (fun t => f t ≤ g t)) :
    total f ps ≤ total g ps ∧
      (total g ps ≤ total f ps → OnSupport ps (fun t => g t ≤ f t)) := by
  induction ps with
  | nil => simp [total, OnSupport]
  | cons head tail ih =>
    obtain ⟨x,t⟩ := head
    have step : x * f t ≤ x * g t := by
      by_cases pos : 0 < x
      · exact Nat.mul_le_mul_left x (lo x t (List.mem_cons_self ..) pos)
      · simp [Nat.eq_zero_of_not_pos pos]
    obtain ⟨rest, exactTail⟩ := ih (fun _ _ mem => lo _ _ (List.mem_cons_of_mem _ mem))
    rw [total, total]
    refine ⟨Nat.add_le_add step rest, ?_⟩
    intro le y a mem pos
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact Nat.le_of_mul_le_mul_left (by omega) pos
    · exact exactTail (by omega) y a later pos

theorem congr (eq : OnSupport ps (fun t => f t = g t)) : total f ps = total g ps :=
  Nat.le_antisymm
    (lower (f := f) (g := g) (ps := ps) (fun x t m p => Nat.le_of_eq (eq x t m p))).1
    (lower (f := g) (g := f) (ps := ps) (fun x t m p => Nat.le_of_eq (eq x t m p).symm)).1

end total
end AsIf.Head.Box.Index.Resume
