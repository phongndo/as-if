/-!
A greedy covering step gives a lower bound when its choice serves at
least the remaining requests that any alternative for that request
could serve. Retain the request at each step. No one action can serve
two retained requests. This yields an independently checkable certificate
of optimality for both schedules and tests.
-/

namespace AsIf.Observation

structure Cover (D T : Type) where
  need : D → Prop
  serves : T → D → Prop

namespace Cover

variable {D T : Type} (p : Cover D T)

def Covers (ts : List T) := ∀ d, p.need d → ∃ t ∈ ts, p.serves t d

/-- A packing consists of requests that require distinct actions. -/
inductive Packing : List D → Prop where
  | nil : Packing []
  | cons {d ds} (want : p.need d)
      (alone : ∀ e ∈ ds, ∀ t, p.serves t d → ¬ p.serves t e)
      (tail : Packing ds) : Packing (d :: ds)

theorem bound {ds : List D} (many : p.Packing ds) {ts : List T} (ok : p.Covers ts) :
    ds.length ≤ ts.length := by
  classical
  suffices pair : ∀ vs : List T, (∀ d ∈ ds, ∃ t ∈ vs, p.serves t d) →
      ds.length ≤ vs.length from pair ts (fun d hd => ok d (by
        clear pair ok
        induction many with
        | nil => simp at hd
        | cons want _ _ ih => exact (List.mem_cons.mp hd).elim (fun e => e.symm ▸ want) ih))
  clear ok ts
  induction many with
  | nil => simp
  | @cons d ds _ alone _ ih =>
    intro vs meet
    obtain ⟨t, member, handles⟩ := meet d List.mem_cons_self
    have rest := ih (vs.erase t) (by
      intro e mem
      obtain ⟨u, inside, good⟩ := meet e (List.mem_cons_of_mem _ mem)
      have ne : u ≠ t := by
        rintro rfl
        exact alone e mem u handles good
      exact ⟨u, (List.mem_erase_of_ne ne).mpr inside, good⟩)
    rw [List.length_erase_of_mem member] at rest
    have pos := List.length_pos_of_mem member
    simp only [List.length_cons]
    omega

def Left (used : T → Prop) (d : D) := p.need d ∧ ∀ t, used t → ¬ p.serves t d

/-- In a tight cover every listed action serves a real demand. -/
theorem useful {ds : List D} (many : p.Packing ds) {ts : List T} (ok : p.Covers ts)
    (size : ts.length = ds.length) {t} (mem : t ∈ ts) :
    ∃ d, p.need d ∧ p.serves t d := by
  classical
  apply Classical.byContradiction
  intro none
  have small : p.Covers (ts.erase t) := by
    intro d hd
    obtain ⟨s, taken, good⟩ := ok d hd
    have ne : s ≠ t := fun eq => none ⟨d,hd,eq ▸ good⟩
    exact ⟨s, (List.mem_erase_of_ne ne).mpr taken,good⟩
  have lower := p.bound many small
  rw [List.length_erase_of_mem mem] at lower
  have := List.length_pos_of_mem mem
  omega

/-- Choose a still-unmet request and one action maximal for that request,
where only the as-yet-unmet requests count. -/
def Greedy :=
  ∀ used, (∃ d, p.Left used d) →
    ∃ d t, p.Left used d ∧ p.serves t d ∧
      ∀ u, p.serves u d → ∀ e, p.Left used e → p.serves u e → p.serves t e

/-- A finite list bounding the requests is enough. The action space can
be infinite. Each step removes at least the chosen request. -/
theorem attain (finite : ∃ ds : List D, ∀ d, p.need d → d ∈ ds) (step : p.Greedy) :
    ∃ (ts : List T) (ds : List D), p.Covers ts ∧ p.Packing ds ∧ ts.length = ds.length := by
  classical
  have aux (n : Nat) : ∀ (used : T → Prop) (pool : List D), pool.length ≤ n →
      (∀ d, p.Left used d → d ∈ pool) →
      ∃ (ts : List T) (ds : List D),
        (∀ d, p.Left used d → ∃ t ∈ ts, p.serves t d) ∧
        p.Packing ds ∧ ts.length = ds.length ∧ (∀ d ∈ ds, p.Left used d) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro used pool len all
      by_cases any : ∃ d, p.Left used d
      · obtain ⟨d,t,need,hit,best⟩ := step used any
        have member := all d need
        let more := fun x => x = t ∨ used x
        have sub (e) (h : p.Left more e) : p.Left used e :=
          ⟨h.1, fun x hx => h.2 x (.inr hx)⟩
        have shorter : (pool.erase d).length < n := by
          rw [List.length_erase_of_mem member]
          have := List.length_pos_of_mem member
          omega
        obtain ⟨ts,ds,meet,many,size,remain⟩ :=
          ih _ shorter more (pool.erase d) (Nat.le_refl _) (fun e he => by
            have ne : e ≠ d := by
              rintro rfl
              exact he.2 t (.inl rfl) hit
            exact (List.mem_erase_of_ne ne).mpr (all e (sub e he)))
        refine ⟨t :: ts, d :: ds, ?_, .cons need.1 ?_ many, by simp [size], ?_⟩
        · intro e he
          by_cases served : p.serves t e
          · exact ⟨t, List.mem_cons_self, served⟩
          have wait : p.Left more e := by
            refine ⟨he.1, ?_⟩
            rintro u (rfl | hu)
            · exact served
            · exact he.2 u hu
          obtain ⟨u,m,ok⟩ := meet e wait
          exact ⟨u,List.mem_cons_of_mem _ m,ok⟩
        · intro e m u hd he
          have left := remain e m
          exact left.2 t (.inl rfl) (best u hd e (sub e left) he)
        · intro e m
          rcases List.mem_cons.mp m with rfl | h
          · exact need
          · exact sub e (remain e h)
      · exact ⟨[], [], fun d hd => False.elim (any ⟨d,hd⟩), .nil, rfl, by simp⟩
  obtain ⟨pool,full⟩ := finite
  obtain ⟨ts,ds,meet,many,size,_⟩ :=
    aux pool.length (fun _ => False) pool (Nat.le_refl _) fun d h => full d h.1
  exact ⟨ts,ds,fun d h => meet d ⟨h, by simp⟩,many,size⟩

end Cover

end AsIf.Observation
