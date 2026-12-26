import AsIf.Optimizations.SoftmaxSearch

/-!
For an external denominator the eight cutoffs are necessary even if
the receiver knows the rounded peak probability. The denser examples
use subnormal quotients. An ordinary three-element serial sum already
separates the two classes in the normal range.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane Observation

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

structure Query where
  z : W
  d : W
  shift : Nonpositive z
  valid : Denominator d

def Query.peak (q : Query) := fdiv one q.d
def Query.hit (q : Query) := fdiv (as_if_expf_cr q.z) q.d == q.peak

def tagWord (d : W) : Fin 8 := ⟨tag d, tag_bound d⟩

theorem tag_sufficient (law : AntitoneExp) :
    Sufficient (fun q : Query => ((q.z, q.peak), tagWord q.d)) Query.hit := by
  apply sufficient_of_decoder (fun v => decide (v.1.1.toNat % F.sign ≤ cutoff v.2.val))
  intro q
  apply Bool.eq_iff_iff.mpr
  rw [Query.hit, decide_eq_true_eq, beq_iff_eq]
  exact (classify law q.valid q.shift).2.symm

def large (i : Nat) : W := BitVec.ofNat 32 (0x7f7ffffc - i)

set_option maxHeartbeats 2000000 in
theorem eight : ∀ i : Fin 8, Denominator (large i.val) ∧
    tag (large i.val) = i.val ∧ fdiv one (large i.val) = 0x00200001 := by
  unfold Denominator
  decide +kernel

private def edge (i j : Fin 8) : Query where
  z := shifted (cutoff j.val)
  d := large i.val
  shift := by
    have all : ∀ j : Fin 8, Nonpositive (shifted (cutoff j.val)) := by
      unfold Nonpositive
      decide +kernel
    exact all j
  valid := (eight i).1

private theorem edge_hit (i j : Fin 8) : (edge i j).hit = true ↔ j.val ≤ i.val := by
  have w := (adjacent_cuts j).2.1
  have upper := Nat.le_trans (Nat.le_of_eq w) (Nat.sub_le ..)
  rw [Query.hit, beq_iff_eq, Query.peak]
  change fdiv (as_if_expf_cr (shifted (cutoff j.val))) (large i.val) = fdiv one (large i.val) ↔ _
  rw [(normalize (eight i).1 upper).2, w, (eight i).2.1]
  have : one.toNat = 0x3f800000 := rfl
  omega

/-- The message is a function of the denominator alone. The receiver
gets the shifted input and the peak probability for free. -/
theorem eight_minimum {k : Nat} {send : W → Fin k}
    (ok : Sufficient (fun q : Query => ((q.z, q.peak), send q.d)) Query.hit) : 8 ≤ k := by
  let ds := (List.finRange 8).map fun j => large j.val
  have pairs : ds.Pairwise (Confusable (fun q : Query => (q.z, q.peak)) Query.d Query.hit) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    let u := (List.finRange 8)[i]
    let v := (List.finRange 8)[j]
    refine ⟨edge u v, edge v v, rfl, rfl, Prod.ext rfl ?_, ?_⟩
    · exact (eight u).2.2.trans (eight v).2.2.symm
    · intro eq
      have le := (edge_hit u v).mp (eq.trans ((edge_hit v v).mpr (Nat.le_refl _)))
      exact Nat.not_le_of_lt lt (by simpa [v, u] using le)
  simpa [ds] using alphabet (side := Query.d) ok pairs

/-- Same two leading logits and their positions, same two candidate
indices and exact same rounded peak. Changing the losing third term
alters the denominator by one step and changes the winning index. -/
theorem third_word :
    let a : W := 0xb3800000
    let left := [a, 0, 0xb5000000]
    let right := [a, 0, 0xb4800000]
    candidates left 0 = (0,1) ∧ candidates right 0 = (0,1) ∧
    serial left 0 = 0x403ffffe ∧ serial right 0 = 0x403fffff ∧
    normalized left 0 (serial left 0) = [0x3eaaaaac, 0x3eaaaaac, 0x3eaaaaa7] ∧
    normalized right 0 (serial right 0) = [0x3eaaaaab, 0x3eaaaaac, 0x3eaaaaa9] ∧
    winner left 0 = 0 ∧ winner right 0 = 1 := by
  decide +kernel

/-- Reparenthesizing the same three rounded weights can change the winner.
Both addition trees are legal. The selector needs the reference sum. -/
theorem regroup :
    let x : W := 0xb3800000
    let z : W := 0xb5900000
    let xs := [x, 0, z]
    let left := serial xs 0
    let right := fadd (weight 0 x) (fadd one (weight 0 z))
    left = 0x403ffffc ∧ right = 0x403ffffb ∧
    first (normalized xs 0 left) = 0 ∧ first (normalized xs 0 right) = 1 := by
  decide +kernel

end AsIf.SoftmaxArgmax
