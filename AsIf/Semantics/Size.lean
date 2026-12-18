/-!
Counting lemmas for disjoint indexed families. The witness is a
duplicate-free list with exactly the requested members, so a counting
proof need never construct one term per member in the kernel.
-/

namespace AsIf

def HasSize {α : Type} (p : α → Prop) (n : Nat) :=
  ∃ xs : List α, xs.Nodup ∧ xs.length = n ∧ ∀ x, x ∈ xs ↔ p x

namespace HasSize
variable {α β : Type} {p : α → Prop} {q : β → Prop} {n : Nat}

theorem unique {m : Nat} (a : HasSize p n) (b : HasSize p m) : n = m := by
  obtain ⟨l,u,rfl,h⟩ := a
  obtain ⟨r,v,rfl,k⟩ := b
  exact ((List.perm_ext_iff_of_nodup u v).mpr fun i => (h i).trans (k i).symm).length_eq

theorem proper {q : α → Prop} {m : Nat} (a : HasSize p n) (b : HasSize q m)
    (sub : ∀ x, p x → q x) (gap : ∃ x, q x ∧ ¬p x) : n < m := by
  classical
  obtain ⟨xs,nd,rfl,mem⟩ := b
  have small : HasSize p (xs.filter fun x => decide (p x)).length := by
    refine ⟨_,List.filter_sublist.nodup nd,rfl,?_⟩
    intro x
    rw [List.mem_filter, mem, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨sub x h,h⟩⟩
  rw [a.unique small, List.length_filter_lt_length_iff_exists]
  obtain ⟨x,h,ne⟩ := gap
  exact ⟨x,(mem x).mpr h,fun e => ne (of_decide_eq_true e)⟩

theorem image (h : HasSize p n) (f : α → β)
    (inj : ∀ a, p a → ∀ b, p b → f a = f b → a = b)
    (onto : ∀ b, (∃ a, p a ∧ f a = b) ↔ q b) : HasSize q n := by
  obtain ⟨xs,nd,rfl,mem⟩ := h
  refine ⟨xs.map f, ?_, List.length_map f, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact nd.imp_of_mem fun ha hb ne eq =>
      ne (inj _ ((mem _).mp ha) _ ((mem _).mp hb) eq)
  · intro b
    simp only [List.mem_map, mem, onto]

def total (lo : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total lo f n + f (lo+n)

theorem total_const (lo n c : Nat) : total lo (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem total_add (lo n : Nat) (f g : Nat → Nat) :
    total lo (fun i => f i + g i) n = total lo f n + total lo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_mul (lo n : Nat) (f : Nat → Nat) (x : Nat) :
    total lo (fun i => f i * x) n = total lo f n * x := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.add_mul]

theorem total_congr {lo n : Nat} {f g : Nat → Nat}
    (h : ∀ i, lo ≤ i → i < lo+n → f i = g i) :
    total lo f n = total lo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (fun i hi lt => h i hi (by omega)), h _ (by omega) (by omega)]

/-- The index is retained in each member; fibers at different indices
are disjoint, even if they enumerate the very same list of values. -/
theorem fibers (lo n : Nat) (p : Nat → α → Prop) (f : Nat → Nat)
    (h : ∀ i, lo ≤ i → i < lo+n → HasSize (p i) (f i)) :
    HasSize (fun r : Nat × α => lo ≤ r.1 ∧ r.1 < lo+n ∧ p r.1 r.2) (total lo f n) := by
  induction n with
  | zero =>
    refine ⟨[], by simp, rfl, ?_⟩
    intro r; simp; omega
  | succ n ih =>
    obtain ⟨l,u,b,mem⟩ := ih (fun i hi lt => h i hi (by omega))
    obtain ⟨r,v,c,tail⟩ := h (lo+n) (by omega) (by omega)
    let append := fun x : α => (lo+n, x)
    refine ⟨l ++ r.map append, ?_, by rw [List.length_append, List.length_map, b, c, total], ?_⟩
    · rw [List.nodup_append]
      refine ⟨u, ?_, ?_⟩
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact v.imp fun ne eq => ne (Prod.mk.inj eq).2
      · intro a ha b hb
        have lt := ((mem _).mp ha).2.1
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
        intro eq
        exact (Nat.ne_of_lt lt) (congrArg Prod.fst eq)
    · rintro ⟨j,x⟩
      simp only [List.mem_append, mem, List.mem_map, append, Prod.mk.injEq, tail]
      constructor
      · rintro (⟨a,b,c⟩ | ⟨y,h,rfl,rfl⟩)
        · exact ⟨a, by omega, c⟩
        · exact ⟨by omega, by omega, h⟩
      · rintro ⟨a,b,c⟩
        by_cases last : lo+n = j
        · subst j; exact .inr ⟨_, c, rfl, rfl⟩
        · exact .inl ⟨a, by omega, c⟩

theorem interval (lo hi : Nat) (p : Nat → α → Prop) (f : Nat → Nat)
    (h : ∀ i, lo ≤ i → i < hi → HasSize (p i) (f i)) :
    HasSize (fun r : Nat × α => lo ≤ r.1 ∧ r.1 < hi ∧ p r.1 r.2)
      (total lo f (hi-lo)) := by
  by_cases b : lo ≤ hi
  · have r := fibers lo (hi-lo) p f (fun i a t => h i a (by omega))
    rwa [Nat.add_sub_of_le b] at r
  rw [Nat.sub_eq_zero_of_le (by omega : hi ≤ lo)]
  refine ⟨[], by simp, rfl, ?_⟩
  intro r; simp; omega

end HasSize
end AsIf
