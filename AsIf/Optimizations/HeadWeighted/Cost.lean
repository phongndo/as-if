import AsIf.Optimizations.HeadResumeWeights

/-!
A price is attached to the row, not its answer. The bill includes every
probe, even a repeated one or a probe outside the box. Zero prices are
allowed. Natural prices represent arbitrary nonnegative rational prices
after a common rescaling. Only the winning index is observable.
-/

namespace AsIf.Head.Box.Index.Weighted

abbrev Prices := Nat → Nat

def bill (c : Prices) : List Nat → Nat
  | [] => 0
  | i :: rows => c i + bill c rows

def price (c : Prices) (s : Scores) (t : Tree) := bill c (t.run s).2

def spend (c : Prices) (s : Scores) (ps : Mixture) := Resume.total (price c s) ps

variable {xs ys : List Nat} {i : Nat} {c d : Prices}

namespace bill

theorem append (c : Prices) (xs ys : List Nat) :
    bill c (xs ++ ys) = bill c xs + bill c ys := by
  induction xs with
  | nil => simp [bill]
  | cons x xs ih => simp [bill, ih, Nat.add_assoc]

theorem perm (c : Prices) (p : xs.Perm ys) : bill c xs = bill c ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [bill, bill, ih]
  | swap => simp only [bill]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem erase (c : Prices) (mem : i ∈ xs) :
    bill c xs = c i + bill c (xs.erase i) := perm c (List.perm_cons_erase mem)

theorem mono (c : Prices) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    bill c xs ≤ bill c ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨mem, tail⟩ := List.cons_subset.mp sub
    rw [bill, erase c mem]
    apply Nat.add_le_add_left
    apply ih distinct
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    exact (List.mem_erase_of_ne ne).mpr (tail hj)

theorem le (le : ∀ i ∈ xs, c i ≤ d i) : bill c xs ≤ bill d xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (le x (List.mem_cons_self ..))
      (ih (fun _ h => le _ (List.mem_cons_of_mem _ h)))

theorem add (c d : Prices) (xs : List Nat) :
    bill (fun j => c j + d j) xs = bill c xs + bill d xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [bill, ih]; omega

theorem mul (c : Prices) (k : Nat) (xs : List Nat) :
    bill (fun j => c j * k) xs = bill c xs * k := by
  induction xs with
  | nil => simp [bill]
  | cons _ _ ih => rw [bill, bill, ih, Nat.add_mul]

theorem erase_le (c : Prices) (xs : List Nat) (i : Nat) :
    bill c (xs.erase i) ≤ bill c xs := by
  by_cases mem : i ∈ xs
  · rw [erase c mem]; omega
  · simp [List.erase_of_not_mem mem]

theorem unit (xs : List Nat) : bill (fun _ => 1) xs = xs.length := by
  induction xs <;> simp_all [bill, Nat.add_comm]

end bill

theorem unit_spend (s : Scores) (ps : Mixture) :
    spend (fun _ => 1) s ps = work s ps := by
  rw [spend, ← Resume.total.cost]
  have eq : price (fun _ => 1) s = fun t => t.cost s := funext fun t => bill.unit (t.run s).2
  rw [eq]

theorem price_probe (c : Prices) (s : Scores) (i : Nat) (follow : Int → Tree) :
    price c s (.probe i follow) = c i + price c s (follow (s i)) := rfl

variable {l u s : Scores} {n h w : Nat} {seen : List Nat}

theorem score_le (hs : Inside l u s n) (hw : Top s n w)
    (cert : IndexCertificate l u s n seen w) (c : Prices) :
    price c s (search n l u n) ≤ c w + bill c seen ∧
    (w ∈ seen → price c s (search n l u n) ≤ bill c seen) := by
  have hn := Nat.zero_lt_of_lt hw.1
  have nd := (optimal hs hn (search_sound l u hn)).1
  have sub := (index_bound hs hw cert).1
  refine ⟨bill.mono c nd sub, fun hit => bill.mono c nd ?_⟩
  intro i hi
  exact (List.mem_cons.mp (sub hi)).elim (fun eq => eq.symm ▸ hit) id

theorem fixed_le (hs : Inside l u s n) (hw : Top s n w) (hh : Top l n h)
    (fixed : l h = u h) (cert : IndexCertificate l u s n seen w) (c : Prices) :
    price c s (search n l u n) ≤ bill c seen := by
  have hn := Nat.zero_lt_of_lt hw.1
  exact bill.mono c (optimal hs hn (search_sound l u hn)).1
    ((Resume.fixed_search hs hw hh fixed).2 seen cert)

/-- Sum over all suffix costs, weighted by the first row of the suffix.
Each square occurs once and so does each unordered product. -/
def triangle (c : Prices) : List Nat → Nat
  | [] => 0
  | i :: rows => c i * (c i + bill c rows) + triangle c rows

theorem triangle_twice (c : Prices) (xs : List Nat) :
    2 * triangle c xs = bill c xs * bill c xs + bill (fun i => c i * c i) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [triangle, Nat.mul_add 2, ih]
    simp only [bill, Nat.mul_add, Nat.two_mul, Nat.mul_comm]
    omega

theorem triangle_perm (c : Prices) (p : xs.Perm ys) :
    triangle c xs = triangle c ys := by
  have a := triangle_twice c xs
  rw [bill.perm c p, bill.perm _ p, ← triangle_twice] at a
  omega

theorem triangle_erase (c : Prices) (mem : i ∈ xs) :
    triangle c xs = c i * bill c xs + triangle c (xs.erase i) := by
  rw [triangle_perm c (List.perm_cons_erase mem), triangle, ← bill.erase c mem]

theorem triangle_pos (c : Prices) (positive : 0 < bill c xs) :
    0 < triangle c xs := by
  have := Nat.mul_pos positive positive
  have := triangle_twice c xs
  omega

def Fits (c : Prices) (l u : Scores) (n b : Nat) (f : Nat → Nat) (ps : Mixture) :=
  ∀ s seen w, Inside l u s n → Top s n w → IndexCertificate l u s n seen w →
    b * spend c s ps ≤ mass ps * (b * bill c seen + f (bill c seen))

def Possible (c : Prices) (l u : Scores) (n b : Nat) (f : Nat → Nat) :=
  ∃ ps, Sound l u n ps ∧ 0 < mass ps ∧ Fits c l u n b f ps

end AsIf.Head.Box.Index.Weighted
