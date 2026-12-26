import AsIf.Optimizations.HeadWeighted.Frontier

/-!
A probe reveals its price together with its score, after the decision
to pay. The adversary fixes both vectors before the draw. The promise is
their full Cartesian product. Under this promise, revealing paid prices
cannot improve a constant additive allowance, even at fixed draw weights.

For the lower bound, simulate the price at each row as a function of the
score just returned. This is an ordinary score tree. Each input induces
one legal price vector shared by all draws, including for repeated probes.
-/

namespace AsIf.Head.Box.Index.Weighted.Feedback

open Game

/-- The row is chosen before either component of the reply is known.
Only the first component of the leaf is observed. -/
inductive Policy where
  | leaf (winner : Nat) (value : Int)
  | probe (i : Nat) (next : Int → Nat → Policy)

abbrev Draws := List (Nat × Policy)

/-- Simulate each paid price from the row and returned score.
The same row and score always give the same price. -/
def Policy.specialize (pay : Nat → Int → Nat) : Policy → Tree
  | .leaf i a => .leaf i a
  | .probe i next => .probe i fun x => (next x (pay i x)).specialize pay

def specialize (pay : Nat → Int → Nat) (ps : Draws) : Mixture :=
  ps.map fun d => (d.1, d.2.specialize pay)

/-- Fixing prices turns a policy into an ordinary score tree. Its
ordered list of probes is billed at c, repeats included. -/
def freeze (c : Prices) (ps : Draws) := specialize (fun i _ => c i) ps

/-- One finite distribution with integer weights must be correct on
every draw and meet the expected bill bound for every fixed price vector.
For b positive the allowed excess over any certificate bill k is f(k)/b. -/
def Guarantee (lo hi : Prices) (l u : Scores) (n b : Nat) (f : Nat → Nat) (ps : Draws) :=
  0 < (ps.map Prod.fst).sum ∧ ∀ c, Between lo hi c →
    Sound l u n (freeze c ps) ∧ Fits c l u n b f (freeze c ps)

variable {lo hi : Prices} {l u : Scores} {n h a b : Nat} {f : Nat → Nat} {ps : Draws}

/-- Embed a score tree as a policy that ignores all future prices.
This also supplies the continuation when a survey switches to score search. -/
def Policy.blind : Tree → Policy
  | .leaf i x => .leaf i x
  | .probe i next => .probe i fun x _ => Policy.blind (next x)

theorem blind_tree (t : Tree) (pay : Nat → Int → Nat) :
    (Policy.blind t).specialize pay = t := by
  induction t with
  | leaf => rfl
  | probe i next ih => simp [Policy.blind, Policy.specialize, ih]

theorem ignore_prices {qs : Mixture} (ok : Uniform lo hi l u n b f qs) :
    ∃ ps : Draws, ps.map Prod.fst = qs.map Prod.fst ∧ Guarantee lo hi l u n b f ps := by
  let ds := qs.map fun d => (d.1, Policy.blind d.2)
  have wt : ds.map Prod.fst = qs.map Prod.fst := by
    unfold ds
    rw [List.map_map]
    rfl
  refine ⟨ds,wt,by rw [wt,weights]; exact ok.2.1,?_⟩
  intro c range
  have eq : freeze c ds = qs := by
    simp [freeze, specialize, ds, Function.comp_def, blind_tree]
  rw [eq]
  exact ⟨ok.1,ok.2.2 c range⟩

/-- The simulated bill is from a single vector for the entire score
row. This equality preserves both the answer and the full probe trace. -/
theorem Policy.same (t : Policy) (pay : Nat → Int → Nat) (s : Scores) :
    ((t.specialize pay).run s) = ((t.specialize (fun i _ => pay i (s i))).run s) := by
  induction t with
  | leaf => rfl
  | probe i next ih => simp only [Policy.specialize, Tree.run, ih]

private theorem weights_eq (pay : Nat → Int → Nat) (ps : Draws) :
    (specialize pay ps).map Prod.fst = ps.map Prod.fst := by
  rw [specialize, List.map_map]
  rfl

private theorem spend_eq (ps : Draws) (pay : Nat → Int → Nat) (s : Scores) (c : Prices) :
    spend c s (specialize pay ps) = spend c s (freeze (fun i => pay i (s i)) ps) := by
  induction ps with
  | nil => rfl
  | cons head tail ih =>
    simp only [spend, specialize, freeze, List.map_cons, Resume.total, price] at ih ⊢
    rw [Policy.same head.2 pay s, ih]

/-- Any price rule local to a single answer induces necessary game
constraints. The schedule may depend on that rule, but the *same*
schedule must pass every test priced according to its own score row. -/
theorem test_prices {p q : Nat} (r : Ranks l u n h p q)
    (ok : Guarantee lo hi l u n b f ps) (pay : Nat → Int → Nat)
    (valid : ∀ s, Inside l u s n → Between lo hi (fun i => pay i (s i))) :
    let rows := middle l u n h
    ∃ d : Schedule, d.map Prod.fst = ps.map Prod.fst ∧ Legal rows d ∧
      ∀ i : Test,
        let c := fun j => pay j (i.input l u h j)
        i.admitted c h rows → b * charge (extra c h rows i) d ≤
          (d.map Prod.fst).sum * f (i.base c (bill c (above u n h)) h rows) := by
  have sound : Sound l u n (specialize pay ps) := by
    intro entry mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    intro s hs
    change Top s n ((e.2.specialize pay).run s).1.1
    rw [Policy.same]
    exact (ok.2 _ (valid s hs)).1 _ (List.mem_map_of_mem he) s hs
  obtain ⟨d,wt,good,bound⟩ := Game.extract r sound
  refine ⟨d,wt.trans (weights_eq ..),good,?_⟩
  intro i c admitted
  obtain ⟨inside,win,seen,cert,eq⟩ := Test.certificate r c admitted
  have lower := bound c i admitted
  rw [spend_eq] at lower
  have fits := (ok.2 c (valid _ inside)).2 _ _ _ inside win cert
  have le := Nat.le_trans (Nat.mul_le_mul_left b lower) fits
  have same : mass (freeze c ps) = mass (specialize pay ps) := by
    rw [← weights, ← weights, freeze, weights_eq, weights_eq]
  rw [eq, same, Nat.mul_add b, Nat.mul_left_comm b, Nat.mul_add (mass (specialize pay ps))] at le
  rw [wt, weights]
  exact Nat.le_of_add_le_add_left le

/-- On the floor, charge both the leader and the middle rows their
maximum prices. After a raised leader reply charge the minimum for
that row. The floor certificate may now cost more than in the blind
game. Its *additive allowance* is unchanged. -/
theorem remove (hv : Inside l u l n) (hh : Top l n h) (valid : ∀ i, lo i ≤ hi i)
    (ok : Guarantee lo hi l u n b (fun _ => a) ps) :
    ∃ qs : Mixture, qs.map Prod.fst = ps.map Prod.fst ∧ Uniform lo hi l u n b (fun _ => a) qs := by
  let rows := middle l u n h
  let z := rivalsMax lo hi rows
  let rate := fun i (x : Int) => if i = h ∧ x = l h then hi i else z i
  have range (s : Scores) : Between lo hi (fun i => rate i (s i)) := by
    intro i
    dsimp only [rate]
    split
    · exact ⟨valid i,Nat.le_refl _⟩
    · exact rivalsMax.valid valid rows i
  have size := (partition hv hh.1).length_eq
  rw [List.length_append] at size
  have r : Ranks l u n h (above u n h).length rows.length := ⟨hv,hh,rfl,size.symm⟩
  obtain ⟨d,wt,good,check⟩ := test_prices r ok rate (fun s _ => range s)
  refine ⟨implement l u n h d,(same_weights ..).trans wt,
    realize hh (fun _ _ _ => Nat.le_refl _) good (by rw [wt]; exact ok.1) ?_⟩
  have raised (j : Nat) (diff : l h ≠ u h) :
      (fun i => rate i (high l u h j i)) = z := by
    funext i
    by_cases eq : i = h
    · subst i
      simp [rate,high,Ne.symm diff]
    · simp [rate,eq]
  have openTop (j) (mem : j ∈ rows) : l h ≠ u h := by
    intro fixed
    obtain ⟨hit,miss⟩ := mem_middle.mp mem
    exact miss (by simpa [above,mem_rivals,fixed] using hit)
  refine ⟨?_,?_,?_⟩
  · have eq : extra (leaderMax lo hi h) h rows .floor =
        extra (fun i => rate i (l i)) h rows .floor := by
      funext action
      cases action <;> simp [extra,leaderMax,rate]
    rw [eq]
    exact check .floor trivial
  · by_cases pos : z h < bill z rows
    · have diff : l h ≠ u h := by
        intro fixed
        have nil : rows = [] := List.eq_nil_iff_forall_not_mem.mpr
          (fun j mem => openTop j mem fixed)
        rw [nil,bill] at pos
        exact Nat.not_lt_zero _ pos
      have le := check .alone
      simp only [Test.input,raised h diff] at le
      exact le (Nat.le_of_lt pos)
    · have zero : extra z h rows .alone = fun _ => 0 := by
        funext action
        cases action <;> simp [extra,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt pos)]
      rw [zero,charge_zero,Nat.mul_zero]
      exact Nat.zero_le _
  · intro j mem
    have le := check (.rival j)
    simp only [Test.input,raised j (openTop j mem),Test.admitted] at le
    exact le mem

/-- Exact preservation of the whole list of draw multiplicities,
so a restriction on support size or on the sampling budget survives. -/
theorem additive_draws (hv : Inside l u l n) (hh : Top l n h) (valid : ∀ i, lo i ≤ hi i)
    (xs : List Nat) :
    (∃ ps : Draws, ps.map Prod.fst = xs ∧ Guarantee lo hi l u n b (fun _ => a) ps) ↔
    (∃ qs : Mixture, qs.map Prod.fst = xs ∧ Uniform lo hi l u n b (fun _ => a) qs) := by
  constructor
  · rintro ⟨ps,rfl,ok⟩
    exact remove hv hh valid ok
  · rintro ⟨qs,rfl,ok⟩
    exact ignore_prices ok

/-- Sharp additive excess a/b, including arbitrary compulsory rows,
heterogeneous intervals and free probes. -/
theorem additive (hv : Inside l u l n) (hh : Top l n h) (valid : ∀ i, lo i ≤ hi i)
    (den : 0 < b) :
    (∃ ps, Guarantee lo hi l u n b (fun _ => a) ps) ↔
      let rows := middle l u n h
      let z := rivalsMax lo hi rows
      let m := risk z h rows
      b * (m * hi h) ≤ a * (m + hi h * bill z rows) := by
  have eq : (∃ ps, Guarantee lo hi l u n b (fun _ => a) ps) ↔
      ∃ qs, Uniform lo hi l u n b (fun _ => a) qs := by
    constructor
    · rintro ⟨ps,ok⟩
      obtain ⟨qs,_,hit⟩ := remove hv hh valid ok
      exact ⟨qs,hit⟩
    · rintro ⟨qs,ok⟩
      obtain ⟨ps,_,hit⟩ := ignore_prices ok
      exact ⟨ps,hit⟩
  rw [eq,robust_frontier (f := fun _ => a) hv hh valid den (fun _ _ _ => Nat.le_refl _)]
  simp [reserve,leaderMax,Nat.mul_add,Nat.mul_comm,Nat.mul_assoc]

end AsIf.Head.Box.Index.Weighted.Feedback
