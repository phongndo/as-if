import AsIf.Optimizations.SoftmaxSearch

/-!
How much of a prefix must survive? Give the receiver the rounded subtotal
and the entire suffix for free. Both parties may know the peak value and
the first position of that value. The sender cannot see the suffix.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane Grid

variable {xs ys : List W} {p a b : W}

theorem candidates_bound (xs : List W) (p : W) :
    (candidates xs p).1 ≤ (candidates xs p).2 ∧ (candidates xs p).2 ≤ xs.length := by
  refine ⟨List.findIdx_le_findIdx ?_, List.findIdx_le_length⟩
  intro x _ h
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) (by decide : cutoff 0 ≤ cutoff 1))

def continueAt (m i j : Nat) := if i < m then i else j + m

def merge (m : Nat) (a b : Nat × Nat) :=
  (continueAt m a.1 b.1, continueAt m a.2 b.2)

theorem candidates_append (xs ys : List W) (p : W) :
    candidates (xs ++ ys) p = merge xs.length (candidates xs p) (candidates ys p) := by
  simp only [candidates, merge, search, List.findIdx_append, continueAt]
  rfl

theorem serial_append (xs ys : List W) (p : W) :
    serial (xs ++ ys) p = (ys.map (weight p)).foldl fadd (serial xs p) := by
  rw [serial, List.map_append, List.foldl_append]
  rfl

/-- Decode from the two sentinelled indices and the continued subtotal. -/
theorem continue_correct (law : AntitoneExp) (h : Peak (xs ++ ys) p) :
    winner (xs ++ ys) p =
      select (merge xs.length (candidates xs p) (candidates ys p))
        ((ys.map (weight p)).foldl fadd (serial xs p)) := by
  rw [serial_select law h, candidates_append, serial_append]

namespace Prefix

/-- Both indices are in [0,m]. Order by the narrow index, then the wide one. -/
def triangle (n : Nat) := n * (n+1) / 2

private theorem step (n : Nat) : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by
  rw [Nat.mul_succ, Nat.succ_mul n (n+1), Nat.two_mul, Nat.add_assoc]

theorem triangle_size (n : Nat) : 2 * triangle n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => unfold triangle at *; rw [step]; omega

theorem triangle_succ (n : Nat) : triangle (n+1) = triangle n + (n+1) := by
  have x := triangle_size n
  have y := triangle_size (n+1)
  rw [step] at y
  omega

theorem triangle_mono {i j : Nat} (h : i ≤ j) : triangle i ≤ triangle j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [triangle_succ]; omega

def slot (v : Nat × Nat) := triangle v.2 + v.1

theorem slot_bound {m : Nat} {v : Nat × Nat} (h : v.1 ≤ v.2 ∧ v.2 ≤ m) :
    slot v < triangle (m+1) := by
  have := triangle_mono h.2
  rw [slot, triangle_succ]
  omega

theorem slot_injective {v w : Nat × Nat} (hv : v.1 ≤ v.2) (hw : w.1 ≤ w.2)
    (same : slot v = slot w) : v = w := by
  have eq : v.2 = w.2 := by
    rcases Nat.lt_trichotomy v.2 w.2 with lt | eq | gt
    · have h := slot_bound (v := v) ⟨hv, Nat.le_refl _⟩
      have b := triangle_mono (show v.2+1 ≤ w.2 from lt)
      unfold slot at *
      omega
    · exact eq
    · have h := slot_bound (v := w) ⟨hw, Nat.le_refl _⟩
      have b := triangle_mono (show w.2+1 ≤ v.2 from gt)
      unfold slot at *
      omega
  rw [slot, slot, eq] at same
  exact Prod.ext (Nat.add_left_cancel same) eq

theorem all_slots (m : Nat) {k : Nat} (hk : k < triangle (m+1)) :
    ∃ i j, i ≤ j ∧ j ≤ m ∧ slot (i,j) = k := by
  induction m with
  | zero =>
    change k < 1 at hk
    exact ⟨0, 0, Nat.le_refl _, Nat.le_refl _, (Nat.eq_zero_of_le_zero (by omega)).symm⟩
  | succ m ih =>
    by_cases small : k < triangle (m+1)
    · obtain ⟨i, j, le, b, r⟩ := ih small
      exact ⟨i, j, le, Nat.le.step b, r⟩
    rw [triangle_succ] at hk
    exact ⟨k - triangle (m+1), m+1, by omega, Nat.le_refl _,
      Nat.add_sub_of_le (Nat.le_of_not_gt small)⟩

/-- Find the triangular row containing a label. Each step halves the
remaining interval of narrow indices. -/
def locate (k lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo+hi+1) / 2
    if triangle mid ≤ k then locate k mid hi else locate k lo (mid-1)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem locate_slot {v : Nat × Nat} (h : v.1 ≤ v.2) (lo hi : Nat)
    (left : lo ≤ v.2) (right : v.2 ≤ hi) :
    locate (slot v) lo hi = v.2 := by
  rw [locate]
  split
  · let mid := (lo+hi+1) / 2
    have halves : lo < mid ∧ mid ≤ hi := by unfold mid; omega
    have inside := slot_bound (v := v) ⟨h,Nat.le_refl _⟩
    dsimp only
    split
    · rename_i ok
      have le : mid ≤ v.2 := Nat.le_of_not_gt fun gt =>
        Nat.not_lt_of_le ok (Nat.lt_of_lt_of_le inside (triangle_mono gt))
      exact locate_slot h mid hi le right
    · rename_i no
      have lt : v.2 < mid := Nat.lt_of_not_ge fun ge =>
        no (Nat.le_trans (triangle_mono ge) (Nat.le_add_right _ _))
      exact locate_slot h lo (mid-1) left (by omega)
  · omega
termination_by hi - lo
decreasing_by all_goals omega

def unrank (m k : Nat) :=
  let j := locate k 0 m
  (k - triangle j, j)

theorem unrank_slot {m : Nat} {v : Nat × Nat} (h : v.1 ≤ v.2 ∧ v.2 ≤ m) :
    unrank m (slot v) = v := by
  simp only [unrank, locate_slot h.1 _ _ (Nat.zero_le _) h.2]
  simp [slot]

def cost (m : Nat) := if m ≤ 1 then 1 else if m = 2 then 5 else triangle (m+1)

/-- Two-element prefixes admit one merger. Slots 1 and 5 correspond to
(0,1) and (2,2), which cannot share a rounded subtotal. -/
def label (m : Nat) (v : Nat × Nat) :=
  if m ≤ 1 then 0 else if m = 2 ∧ slot v = 5 then 1 else slot v

theorem label_lt (xs : List W) (p : W) :
    label xs.length (candidates xs p) < cost xs.length := by
  have h := slot_bound (candidates_bound xs p)
  unfold label cost
  by_cases short : xs.length ≤ 1
  · simp [short]
  by_cases two : xs.length = 2
  · rw [two] at h
    change _ < 6 at h
    simp only [two, ↓reduceIte, true_and, show ¬2 ≤ 1 by decide]
    split <;> omega
  simpa [short, two] using h

theorem add_zero (ha : a.toNat ≤ cap) : fadd 0 a = a ∧ fadd a 0 = a := by
  have hi := Nat.le_trans ha (by decide : cap ≤ F.inf)
  have exact_round := round_exact F (by decide : 0 < 1) hi
  rw [Nat.one_mul] at exact_round
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [add_positive (by decide) ha, show value F.n (0 : W).toNat = 0 by decide,
      Nat.zero_add, exact_round]
  · rw [add_positive ha (by decide), show value F.n (0 : W).toNat = 0 by decide,
      Nat.add_zero, exact_round]

theorem single (ha : (weight p a).toNat ≤ one.toNat) : serial [a] p = weight p a :=
  (add_zero (Nat.le_trans ha (by decide : one.toNat ≤ cap))).1

theorem double (ha : (weight p a).toNat ≤ one.toNat) :
    serial [a,b] p = fadd (weight p a) (weight p b) := by
  change fadd (serial [a] p) (weight p b) = _
  rw [single ha]

variable {m : Nat}

structure Stream (m : Nat) where
  left : List W
  right : List W
  pivot : W
  size : left.length = m
  valid : Peak (left ++ right) pivot

abbrev Side := List W × W × Nat

def peakIndex (s : Stream m) :=
  (s.left ++ s.right).findIdx fun x => decide (val x = val s.pivot)

def side (s : Stream m) : Side := (s.left, s.pivot, peakIndex s)

def main (s : Stream m) := (s.pivot, peakIndex s, serial s.left s.pivot, s.right)

def answer (s : Stream m) := winner (s.left ++ s.right) s.pivot

def Enough {k : Nat} (send : Side → Fin k) (m : Nat) :=
  Observation.Sufficient (fun s : Stream m => (main s, send (side s))) answer

def encode (m : Nat) (v : Side) : Fin (cost m) :=
  if h : v.1.length = m then
    ⟨label v.1.length (candidates v.1 v.2.1), h ▸ label_lt v.1 v.2.1⟩
  else ⟨0, by
    unfold cost
    split <;> first | decide | split <;> first | decide | rw [triangle_succ]; omega⟩

theorem encode_value (s : Stream m) :
    (encode m (side s)).val = label m (candidates s.left s.pivot) := by
  simp [encode, side, s.size]

end Prefix
end AsIf.SoftmaxArgmax
