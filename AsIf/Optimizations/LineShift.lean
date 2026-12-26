import AsIf.Optimizations.LineBoundaries
import AsIf.Semantics.DigitRows

/-!
When the output is one row ahead of the input, a row starts fresh
exactly when the preceding output has not yet become visible. This
realizes the restart model on *the same allocation*. The result and
the initial state are functions of actual storage locations.
-/

namespace AsIf.Optimizations.LineBatch.Shift

open AsIf.Observation.Carry

def layout (w : Nat) : Layout (Nat × Fin w) w where
  src j k := (j,k)
  dst j k := (j+1,k)
  unique := by simp

def restart (ns : List Nat) : Schedule := fun j => decide (j ∉ cuts ns)

variable {α β : Type} {w n : Nat} {ns ms : List Nat}
  {F : (Fin w → α) → Fin w → α} {visit other : Turn (Nat × Fin w) α}

/-- All restart profiles are realized by positive buffer sizes. -/
theorem realize (n : Nat) (p : Schedule) :
    ∃ ns : List Nat, ns.sum = n ∧ (∀ l ∈ ns, 0 < l) ∧
      profile n (restart ns) = profile n p := by
  let C := fun j => p j = false
  refine ⟨partition n C,partition_sum _ _,partition_positive n C,profile_iff.mpr ?_⟩
  intro j hj
  simp [restart,partition_cuts,hj,C]

theorem previous {j : Nat} (hj : j+1 < ns.sum) (k : Fin w) :
    (layout w).visible ns (j+1) k ↔ j+1 ∈ cuts ns := by
  constructor
  · rintro ⟨i,_,early,u,hit⟩
    have eq : i = j := Nat.succ.inj (congrArg Prod.fst hit)
    subst i
    obtain ⟨v,mem,lo,hi⟩ := (separates ns j _ hj).mp early
    rwa [show j+1 = v by omega]
  · intro cut
    exact ⟨j,Nat.zero_le _,(separates ns _ _ hj).mpr
      ⟨_,cut,Nat.lt_succ_self _,Nat.le_refl _⟩,k,rfl⟩

theorem initial (ns : List Nat) (k : Fin w) : ¬ (layout w).visible ns 0 k := by
  rintro ⟨_,_,_,_,hit⟩
  exact Nat.succ_ne_zero _ (congrArg Prod.fst hit)

/-- With this layout retaining the cut profile suffices for *any* line
transform, including non-linear transforms which change constant rows. -/
theorem same (h : Snapshot (layout w) F visit) (g : Snapshot (layout w) F other)
    (total : ns.sum = ms.sum) (eq : profile ns.sum (restart ns) = profile ns.sum (restart ms)) :
    turns visit 0 ns 0 = turns other 0 ms 0 := by
  apply funext
  apply h.same g total
  intro j hj k
  cases j with
  | zero => exact iff_of_false (initial _ _) (initial _ _)
  | succ j =>
    rw [previous hj,previous (by omega)]
    have fresh := profile_iff.mp eq j hj
    simpa [restart] using fresh

/-- Every row arises either from the initial allocation or by one more
application of the transform to the previous output. -/
theorem row (h : Snapshot (layout w) F visit) (s : Nat × Fin w → α)
    (j : Nat) (hj : j < ns.sum) :
    turns visit 0 ns 0 s ∘ (layout w).dst j =
      scan (fun _ => F) (fun i => F (s ∘ (layout w).src i)) (restart ns) j := by
  induction j with
  | zero =>
    rw [h.at_row ns s _ hj,scan]
    apply congrArg F
    funext k
    exact ite_eq_right (initial ns k)
  | succ j ih =>
    rw [h.at_row ns s _ hj,scan]
    by_cases cut : j+1 ∈ cuts ns
    · rw [ite_eq_right (show ¬restart ns (j+1) = true by simp [restart,cut]),← ih (by omega)]
      apply congrArg F
      funext k
      exact ite_eq_left ((previous hj k).mpr cut)
    · rw [ite_eq_left (show restart ns (j+1) = true by simp [restart,cut])]
      apply congrArg F
      funext k
      exact ite_eq_right (mt (previous hj k).mp cut)

def paint (encode : β → Fin w → α) (x : Sample β) (a : Nat × Fin w) := encode (x a.1) a.2

variable {encode : β → Fin w → α}

/-- Fixed rows may serve as colors. No assumptions on F at other inputs. -/
theorem observe (h : Snapshot (layout w) F visit) (fixed : ∀ b, F (encode b) = encode b)
    (x : Sample β) (j : Nat) (hj : j < ns.sum) :
    turns visit 0 ns 0 (paint encode x) ∘ (layout w).dst j =
      encode (scan AsIf.Observation.Carry.copy x (restart ns) j) := by
  rw [row h _ j hj]
  induction j with
  | zero => exact fixed (x 0)
  | succ j ih =>
    rw [scan,scan,ih (by omega)]
    split
    · exact fixed (x (j+1))
    · exact fixed _

/-- Only the output rows are observed, across all their columns. -/
def output (n : Nat) (s : Nat × Fin w → α) (j : Fin n) := s ∘ (layout w).dst j

theorem output_eq (h : Snapshot (layout w) F visit) (fixed : ∀ b, F (encode b) = encode b)
    (total : ns.sum = n) (x : Sample β) :
    output n (turns visit 0 ns 0 (paint encode x)) =
      encode ∘ image n AsIf.Observation.Carry.copy x (restart ns) :=
  funext fun j => observe h fixed _ j (by omega)

/-- One binary output image is a complete test of an entire memory
transformer, on this layout and among implementations with the stated
snapshot behavior. Nothing about other bugs is inferred from a match. -/
theorem one_image {colors : Bool → Fin w → α}
    (h : Snapshot (layout w) F visit) (g : Snapshot (layout w) F other)
    (fixed : ∀ b, F (colors b) = colors b) (distinct : ∀ a b, colors a = colors b → a = b)
    (total : ns.sum = ms.sum) :
    let s := paint colors (certificate (restart ns))
    output ns.sum (turns other 0 ms 0 s) = output ns.sum (turns visit 0 ns 0 s) ↔
      turns other 0 ms 0 = turns visit 0 ns 0 := by
  intro s
  constructor
  · intro eq
    dsimp only [s] at eq
    rw [output_eq g fixed total.symm,output_eq h fixed rfl] at eq
    apply Eq.symm
    apply same h g total
    apply Eq.symm
    apply (certify _ _ _).mp
    exact funext fun j => distinct _ _ (congrFun eq j)
  · intro eq
    rw [eq]

end AsIf.Optimizations.LineBatch.Shift
