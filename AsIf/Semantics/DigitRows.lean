import AsIf.Semantics.AdaptiveRows

/-!
An executable protocol meets the adaptive lower bound. Write the row
number in base m, one digit per image. A row is fresh if and only if
every returned digit at that row matches the one we wrote there.
-/

namespace AsIf.Observation.Carry

variable {m n : Nat} (pos : 0 < m)

def source (p : Schedule) : Nat → Nat
  | 0 => 0
  | i+1 => if p (i+1) then i+1 else source p i

theorem source_le (p : Schedule) (i : Nat) : source p i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [source]; split <;> omega

theorem scan_copy {α : Type} (x : Sample α) (p : Schedule) (i : Nat) :
    scan copy x p i = x (source p i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [scan,source,ih]; split <;> rfl

theorem fresh (p : Schedule) (i : Fin n) :
    decide (source p i = i.val) = profile n p i := by
  obtain ⟨_|i,hi⟩ := i
  · rfl
  · have diff : source p i ≠ i+1 := Nat.ne_of_lt (Nat.lt_succ_of_le (source_le p i))
    cases eq : p (i+1) <;> simp [source,profile,eq,diff]

def digit (a : Nat → Nat) (j : Nat) : Fin m := ⟨a j % m,Nat.mod_lt _ pos⟩

def readDigits : Nat → (Nat → Nat) → (Fin n → Bool) → Tree m n
  | 0, _, keep => .done keep
  | d+1, a, keep =>
    .ask () (digit pos a) fun response =>
      readDigits d (fun j => a j / m)
        (fun i => keep i && response i == digit pos a i)

theorem length_digits (d : Nat) (a : Nat → Nat) (keep : Fin n → Bool) (p : Schedule) :
    cost (readDigits pos d a keep) p = d := by
  induction d generalizing a keep with
  | zero => rfl
  | succ d ih =>
    simp only [readDigits,cost,Protocol.trace,ite_true,List.length_cons]
    exact congrArg Nat.succ (ih _ _)

private theorem digits_eq (i j m : Nat) :
    ((i % m == j % m) && decide (i / m = j / m)) = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨rem,quo⟩
    exact (Nat.mod_add_div i m).symm.trans (by rw [rem,quo,Nat.mod_add_div])
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem read_digits (d : Nat) (a : Nat → Nat) (keep : Fin n → Bool) (p : Schedule)
    (fit : ∀ i < n, a i < m^d) (i : Fin n) :
    answer (readDigits pos d a keep) p i = (keep i && decide (a (source p i) = a i)) := by
  induction d generalizing a keep with
  | zero =>
    have left := fit _ (Nat.lt_of_le_of_lt (source_le p _) i.isLt)
    have right := fit _ i.isLt
    rw [Nat.pow_zero] at left right
    rw [show a (source p i) = a i by omega,decide_eq_true rfl,Bool.and_true]
    rfl
  | succ d ih =>
    have rest (j : Nat) (hj : j < n) : a j / m < m^d := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_succ']
      exact fit _ hj
    rw [readDigits]
    change answer (readDigits pos d _ _) p i = _
    rw [ih _ _ rest]
    simp only [respond,image,scan_copy,Bool.and_assoc]
    exact congrArg (fun x => keep i && x) (digits_eq (a (source p i)) (a i) m)

def decode (n d : Nat) : Tree m n := readDigits pos d id (fun _ => true)

theorem decode_correct {d : Nat} (fit : n ≤ m^d) (p : Schedule) :
    answer (decode pos n d) p = profile n p ∧ cost (decode pos n d) p = d := by
  refine ⟨?_,length_digits pos _ _ _ _⟩
  funext i
  rw [decode,read_digits pos d id _ _ (fun j hj => Nat.lt_of_lt_of_le hj fit),
    Bool.true_and]
  exact fresh p i

/-- The same number of images is optimal for fixed and adaptive tests.
A query supplies one of m labels per row and reads every output label. -/
theorem identify_iff (pos : 0 < m) (n d : Nat) :
    (∃ t : Tree m n, ∀ p, answer t p = profile n p ∧ cost t p ≤ d) ↔ n ≤ m^d := by
  constructor
  · rintro ⟨_,ok⟩
    exact adaptive_lower pos ok
  · intro fit
    exact ⟨decode pos n d,fun p =>
      ⟨(decode_correct pos fit p).1, Nat.le_of_eq (decode_correct pos fit p).2⟩⟩

end AsIf.Observation.Carry
