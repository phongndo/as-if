import AsIf.Optimizations.LineCertificates
import AsIf.Optimizations.LineShift
import AsIf.Semantics.Verification

/-!
How much does the interface of a test matter? For an output displaced
by one row, every gap needs its own single-mark Boolean query, even if
the next probe can depend on the preceding answers. In the same layout
one complete output image suffices when two distinct rows are fixed.
-/

namespace AsIf.Optimizations.LineBatch

open AsIf.Observation

variable {ι α : Type} {w : Nat} {d : Layout ι w} {base mark : α}
  {F : (Fin w → α) → Fin w → α} {visit : Turn ι α}

open Classical in
noncomputable def response (d : Layout ι w) (base mark : α) (visit : Turn ι α)
    (n : Nat) (ns : List Nat) (q : Cell n w) :=
  decide (blank d base mark visit ns q)

/-- Bound the cost on actual schedules. No assumptions about what
the next query would be after an impossible sequence of answers. -/
def Verifiable (d : Layout ι w) (base mark : α) (visit : Turn ι α)
    (ns : List Nat) (budget : Nat) :=
  let ask := response d base mark visit ns.sum
  ∃ t, Verification.Checks ask (fun ms => ms.sum = ns.sum)
        (fun ms => turns visit 0 ms 0) ns t ∧
    ∀ ms, ms.sum = ns.sum → (Verification.path ask t ms).length ≤ budget

theorem adaptive_iff (d : Layout ι w) (base mark : α) (visit : Turn ι α)
    (ns : List Nat) (budget : Nat) :
    Verifiable d base mark visit ns budget ↔
      ∃ ts, ts.length ≤ budget ∧ Certifies d base mark visit visit ns ts := by
  have stable (ms : List Nat) (_ : ms.sum = ns.sum) (eq : turns visit 0 ms 0 = turns visit 0 ns 0) :
      response d base mark visit ns.sum ms = response d base mark visit ns.sum ns := by
    funext q
    unfold response
    apply decide_eq_decide.mpr
    simp only [blank,eq]
  unfold Verifiable
  dsimp only
  rw [Verification.checks_iff _ (fun ms : List Nat => ms.sum = ns.sum)
    (fun ms => turns visit 0 ms 0) (x := ns) rfl stable]
  simp only [Verification.agrees,response,decide_eq_decide,Certifies]

namespace Shift

open Carry

variable {ns : List Nat} {step : Turn (Nat × Fin w) α}

theorem independent (w : Nat) : (layout w).Independent := by
  intro j k r i eq
  exact Prod.mk.inj eq

/-- Every pulse probes exactly the gap just before its row. -/
theorem gap (h : Snapshot (layout w) F step) (sense : Sensitive F base mark)
    {n : Nat} (total : ns.sum = n) (q : Cell n w) :
    blank (layout w) base mark step ns q ↔ profile n (restart ns) q.1 = false := by
  obtain ⟨⟨_|j,hj⟩,k⟩ := q
  · rw [blank,h.pulse (independent w) sense _ _ (by simpa [total] using hj)]
    exact iff_of_false (initial _ _) (by simp [profile])
  · have lt : j+1 < ns.sum := by omega
    rw [blank,h.pulse (independent w) sense _ _ lt,previous lt]
    simp [profile,restart]

theorem all_rows (h : Snapshot (layout w) F step) (sense : Sensitive F base mark)
    (k : Fin w) (ts : List (Cell ns.sum w)) :
    Certifies (layout w) base mark step step ns ts ↔
      ∀ j, j+1 < ns.sum → j+1 ∈ ts.map (fun q => q.1.val) := by
  constructor
  · intro force j hj
    apply Classical.byContradiction
    intro missing
    let p := restart ns
    obtain ⟨ms,total,_,change⟩ := realize ns.sum (Carry.flip p (j+1))
    have different : profile ns.sum (restart ms) ⟨j+1,hj⟩ ≠ profile ns.sum p ⟨j+1,hj⟩ := by
      rw [change]
      simp [profile,Carry.flip]
    have equal : turns step 0 ms 0 = turns step 0 ns 0 := by
      refine force ms ⟨total,?_⟩
      intro q mem
      have away : q.1.val ≠ j+1 := fun eq => missing (List.mem_map.mpr ⟨_,mem,eq⟩)
      rw [gap h sense total,gap h sense rfl,change]
      simp [profile,Carry.flip,away,p]
    let q : Cell ns.sum w := (⟨j+1,hj⟩,k)
    have pair := (gap h sense total q).symm.trans
      ((show blank _ _ _ _ ms q ↔ blank (layout w) base mark step ns q by
        simp only [blank,equal]).trans (gap h sense rfl q))
    apply different
    exact Bool.eq_iff_iff.mpr (by simpa [q,p] using not_congr pair)
  · rintro rows ms ⟨total,ok⟩
    apply same h h total
    rw [total]
    apply profile_iff.mpr
    intro j hj
    obtain ⟨q,mem,eq⟩ := List.mem_map.mp (rows j hj)
    have matchQ := ok q mem
    rw [gap h sense total,gap h sense rfl] at matchQ
    have bits : profile ns.sum (restart ms) q.1 = profile ns.sum (restart ns) q.1 :=
      Bool.eq_iff_iff.mpr (by simpa using not_congr matchQ)
    simp [profile,eq] at bits
    exact bits

/-- Exactly one Boolean pulse per gap. This holds for every target,
regardless of the number of gaps where a cut is actually present. -/
theorem pulse_cost (h : Snapshot (layout w) F step) (sense : Sensitive F base mark)
    (k : Fin w) (ns : List Nat) (budget : Nat) :
    Verifiable (layout w) base mark step ns budget ↔ ns.sum - 1 ≤ budget := by
  rw [adaptive_iff]
  constructor
  · rintro ⟨ts,cost,ok⟩
    have sub : List.range' 1 (ns.sum - 1) ⊆ ts.map (fun q => q.1.val) := by
      intro x mem
      obtain ⟨j,hj,eq⟩ := List.mem_range'.mp mem
      rw [Nat.one_mul,Nat.add_comm] at eq
      rw [eq]
      exact (all_rows h sense k ts).mp ok _ (by omega)
    have le := (List.nodup_range' _).length_le_of_subset sub
    rw [List.length_range',List.length_map] at le
    exact Nat.le_trans le cost
  · intro cost
    let probe (i : Fin (ns.sum - 1)) : Cell ns.sum w := (⟨i.val + 1,by omega⟩,k)
    refine ⟨(List.finRange _).map probe,by simpa using cost,?_⟩
    apply (all_rows h sense k _).mpr
    intro j hj
    let i : Fin (ns.sum - 1) := ⟨j,by omega⟩
    exact List.mem_map.mpr ⟨probe i,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩

end Shift
end AsIf.Optimizations.LineBatch
