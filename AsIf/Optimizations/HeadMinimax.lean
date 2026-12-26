import AsIf.Optimizations.HeadAdversary

/-!
A sharp expected-cost guarantee for each individual box. Allow the
algorithm an excess of f(K)/b probes when the shortest certificate has
length K. For any nondecreasing f, exactly two values of f can matter.
This includes a relative guarantee, an additive guarantee, and a mix
of the two. All comparisons are in the natural numbers.
-/

namespace AsIf.Head.Box.Index

variable {l u : Scores} {n h p q i j b : Nat} {ps : Mixture} {f : Nat → Nat}

def denominator (p q : Nat) := delta q * (p+q) + 2 * (p+1)

namespace Ranks

variable (r : Ranks l u n h p q)
include r

private theorem aggregate (pos : 0 < q) (ok : Sound l u n ps)
    (left : i = h ∨ i ∈ middle l u n h) (right : j = h ∨ j ∈ middle l u n h)
    (missed : ∀ T : Tree, T.IndexSound l u n → h ∉ (T.run l).2 →
      2*(p+1) + delta q ≤ T.cost (high l u h i) + T.cost (high l u h j)) :
    mass ps * (denominator p q + delta q) ≤
      delta q * work l ps + (work (high l u h i) ps + work (high l u h j) ps) := by
  induction ps with
  | nil => simp [mass, work]
  | cons entry ps ih =>
    obtain ⟨a,T⟩ := entry
    have tail := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    have good : T.IndexSound l u n := ok (a,T) (by simp)
    have path : denominator p q + delta q ≤
        delta q * T.cost l + (T.cost (high l u h i) + T.cost (high l u h j)) := by
      unfold denominator
      by_cases read : h ∈ (T.run l).2
      · have low := Nat.mul_le_mul_left (delta q) (r.low_extra good read)
        rw [Nat.mul_add, Nat.mul_one] at low
        have x := r.high_cost pos good left
        have y := r.high_cost pos good right
        omega
      · have low := Nat.mul_le_mul_left (delta q) (r.low_cost good)
        have pair := missed T good read
        omega
    have head := Nat.mul_le_mul_left a path
    simp only [mass, work, Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
      at head tail ⊢
    omega

/-- A necessary condition, even for allowances that are not monotone.
The same adversarial distribution works for every algorithm and budget. -/
theorem necessary (ok : Sound l u n ps) (positive : 0 < mass ps)
    (fits : WithinBudget l u n b f ps) : b * delta q ≤ capacity p q f := by
  by_cases empty : q = 0
  · simp [delta, empty]
  have pos : 0 < q := by omega
  obtain ⟨i, j, left, right, missed⟩ := r.pair pos
  have total := Nat.mul_le_mul_left b (r.aggregate pos ok left right missed)
  have low := fits l _ h r.box r.top r.low_cert
  rw [r.total] at low
  have upper (k : Nat) (choice : k = h ∨ k ∈ middle l u n h) :
      b * work (high l u h k) ps ≤ mass ps * (b * (p+1) + f (p+1)) := by
    have bound := fits _ _ h (r.inside k) (r.leader choice) (r.high_cert choice)
    rwa [List.length_cons, r.upper] at bound
  have expense := Nat.add_le_add (Nat.mul_le_mul_left (delta q) low)
    (Nat.add_le_add (upper i left) (upper j right))
  apply Nat.le_of_mul_le_mul_left _ positive
  simp only [denominator, capacity, Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_one, Nat.one_mul, Nat.mul_left_comm, Nat.mul_comm] at total expense ⊢
  omega

end Ranks

/-- Complete tradeoff for each box and each nondecreasing allowance.
The existential quantifier on the left ranges over all finite mixtures.
The proof constructs one with at most three trees when feasible. -/
theorem frontier (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) (den : 0 < b) (inc : Increasing f) :
    Feasible l u n b f ↔ b * delta q ≤ capacity p q f := by
  constructor
  · rintro ⟨ps, sound, positive, fits⟩
    have hh := best_top l hn
    obtain ⟨size, len⟩ := shape hv hh params
    have r : Ranks l u n (best l n) p q := ⟨hv, hh, size, len⟩
    exact r.necessary sound positive fits
  · exact fun room => ⟨_, balance_upper hn den params inc room⟩

/-- The best relative guarantee is 1 + delta(q) / denominator(p,q).
The left hand side asks whether 1 + a/b is possible on the entire box. -/
theorem ratio {a : Nat} (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) (den : 0 < b) :
    Feasible l u n b (fun k => a*k) ↔ b * delta q ≤ a * denominator p q := by
  rw [frontier hv hn params den (fun _ _ le => Nat.mul_le_mul_left a le)]
  rw [capacity, denominator, Nat.mul_add a (delta q * (p+q)),
    Nat.mul_left_comm a (delta q), Nat.mul_left_comm a 2]

/-- The best additive guarantee depends only on how many upper ranks
lie between the leader's two endpoint ranks. -/
theorem additive {a : Nat} (hv : Inside l u l n) (hn : 0 < n)
    (params : splitCounts l u n = (p,q)) (den : 0 < b) :
    Feasible l u n b (fun _ => a) ↔ b * delta q ≤ (delta q + 2) * a := by
  rw [frontier hv hn params den (fun _ _ _ => Nat.le_refl _)]
  simp only [capacity, Nat.add_mul]

/-- Specialize the constructive half to the sharp ratio, for use by
the executable checks. A zero middle count assigns zero to the search. -/
def tuned (l u : Scores) (n : Nat) := balance l u n (fun k => k)

theorem tuned_upper (hn : 0 < n) (params : splitCounts l u n = (p,q)) :
    Sound l u n (tuned l u n) ∧ 0 < mass (tuned l u n) ∧
      ∀ s seen w, Inside l u s n → Top s n w → IndexCertificate l u s n seen w →
      work s (tuned l u n) ≤ (mass (tuned l u n) + delta q) * seen.length := by
  have ok := mix_sound l u hn
  rw [tuned, balance, params]
  refine ⟨ok _ _, ?_, ?_⟩
  · rw [mix_mass]
    split <;> omega
  intro s seen w hs hw cert
  rw [mix_mass]
  rcases charges hs hw params cert (delta q * (p+q)) (if q = 0 then 1 else p+1)
    with cheap | ⟨past, low⟩ | ⟨past, high⟩
  · rw [Nat.add_mul]; exact Nat.le_trans cheap (Nat.le_add_right _ _)
  · rw [Nat.add_mul]
    exact Nat.le_trans low (Nat.add_le_add_left (Nat.mul_le_mul_left _ past) _)
  · rw [Nat.add_mul]
    apply Nat.le_trans high
    apply Nat.add_le_add_left
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by split <;> omega)

end AsIf.Head.Box.Index
