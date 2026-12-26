import AsIfReal.SparseCapacity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
Certificates for the optimal number of private messages.

Fix the number of forced positions. The corresponding class size cannot
be smaller in the interior of an interval than at *both* ends. This
allows a list of intervals to rule out every smaller private alphabet.
Different intervals can require different public vectors as witnesses.

All comparisons are over natural numbers. In particular the proof
allows zero multiplicities and uses no real logarithms.
-/

namespace AsIfReal.SparseCode

open Finset

/-- Relaxing the budget by one admits exactly one new weight. -/
theorem extra (b n r : Nat) :
    sparse b n (r+1) = sparse b n r + n.choose (r+1) * b^(r+1) := by
  induction n generalizing r with
  | zero => simp [sparse]
  | succ n ih =>
    cases r with
    | zero => simp [sparse_one]
    | succ r =>
      have hs : sparse b (n+1) (r+1) = sparse b n (r+1) + b * sparse b n r := by
        rw [sparse]
      rw [sparse, ih (r+1), Nat.choose_succ_succ' n (r+1), Nat.pow_succ b (r+1),
        hs, ih r]
      ring

theorem closed (b n r : Nat) :
    sparse b n r = ∑ j ∈ range (r+1), n.choose j * b^j := by
  induction r with
  | zero => simp
  | succ r ih => rw [extra, ih, sum_range_succ _ (r+1)]

/-- Split exception tags into two disjoint sets. Choose the positions
and contents of the first set, then fill the remaining positions. -/
theorem expand (x e n r : Nat) :
    sparse (x+e) n r =
      ∑ j ∈ range (r+1), n.choose j * x^j * sparse e (n-j) (r-j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [extra, ih, add_pow, Finset.mul_sum, sum_range_succ _ (r+1),
      sum_range_succ _ (r+1)]
    simp only [Nat.sub_self, sparse_zero, pow_zero, mul_one, Nat.choose_self, Nat.cast_id]
    rw [← Nat.add_assoc, ← sum_add_distrib]
    apply congrArg (· + _)
    apply sum_congr rfl
    intro j hj
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    have diff : r + 1 - j = r - j + 1 := by omega
    have coeff := Nat.choose_mul (n := n) (k := r+1) (s := j) (by omega)
    rw [diff] at coeff
    rw [diff, extra, Nat.mul_add]
    apply congrArg (n.choose j * x^j * sparse e (n-j) (r-j) + ·)
    calc
      _ = (n.choose (r+1) * (r+1).choose j) * (x^j * e^(r-j+1)) := by ring
      _ = _ := by rw [coeff]; ring

theorem sparse_budget (b n : Nat) {r s : Nat} (le : r ≤ s) :
    sparse b n r ≤ sparse b n s := by
  induction s, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ s _ ih => rw [extra]; exact ih.trans (Nat.le_add_right _ _)

private theorem cross {a b c d : Nat} (ab : b ≤ a) (cd : d ≤ c) :
    a*d + b*c ≤ a*c + b*d := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le cd
  have := Nat.mul_le_mul_right t ab
  rw [ht, Nat.mul_add, Nat.mul_add]
  omega

/-- Cross-multiplied comparison of two weighted averages of a decreasing
function. Pair the (i,j) term with the (j,i) term, including the diagonal. -/
private theorem average (s : Finset Nat) (u v g : Nat → Nat)
    (order : ∀ i j, i ≤ j → u j * v i ≤ u i * v j)
    (dec : ∀ i j, i ≤ j → g j ≤ g i) :
    (∑ i ∈ s, u i) * (∑ j ∈ s, v j * g j) ≤
    (∑ i ∈ s, u i * g i) * (∑ j ∈ s, v j) := by
  have pair (i j : Nat) :
      u i * (v j * g j) + u j * (v i * g i) ≤
      u i * g i * v j + u j * g j * v i := by
    have perm (i j : Nat) (h : i ≤ j) :
        u i * (v j * g j) + u j * (v i * g i) ≤
        u i * g i * v j + u j * g j * v i := by
      calc
        _ = u i * v j * g j + u j * v i * g i := by ac_rfl
        _ ≤ u i * v j * g i + u j * v i * g j := cross (order i j h) (dec i j h)
        _ = _ := by ac_rfl
    rcases le_total i j with h | h
    · exact perm i j h
    rw [Nat.add_comm, Nat.add_comm _ (u j * g j * v i)]
    exact perm j i h
  have h := sum_le_sum (s := s) fun i _ => sum_le_sum (s := s) fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  omega

/-- The relative benefit of extra tags decreases with the alphabet. -/
theorem add_ratio {x y : Nat} (e n r : Nat) (h : x ≤ y) :
    sparse x n r * sparse (y+e) n r ≤ sparse (x+e) n r * sparse y n r := by
  rw [closed x, closed y, expand x, expand y]
  apply average (range (r+1)) (fun j => n.choose j * x^j)
    (fun j => n.choose j * y^j) (fun j => sparse e (n-j) (r-j))
  · intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, pow_add]
    calc
      _ = (n.choose (i+d) * n.choose i * x^i * y^i) * x^d := by ac_rfl
      _ ≤ (n.choose (i+d) * n.choose i * x^i * y^i) * y^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by ac_rfl
  · intro i j hij
    exact (sparse_length _ _ (Nat.sub_le_sub_left hij n)).trans
      (sparse_budget _ _ (Nat.sub_le_sub_left hij r))

/-- The smallest possible class bound at fixed b and a forced positions,
where b bounds every bucket other than that of the ordinary symbol. -/
def volume (q p n r a b : Nat) : Nat :=
  b^a * sparse (q-p*b) (n-a) (r-a)

theorem volume_ratio (q p n r a : Nat) {i j : Nat} (ij : i ≤ j) (last : p*(j+1) ≤ q) :
    volume q p n r a i * volume q p n r a (j+1) ≤
    volume q p n r a (i+1) * volume q p n r a j := by
  have powers : i^a * (j+1)^a ≤ (i+1)^a * j^a := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by rw [Nat.mul_succ, Nat.succ_mul]; omega) _
  have step (k : Nat) (hk : k ≤ j) : q - p*(k+1) + p = q - p*k := by
    have := Nat.mul_le_mul_left p hk
    rw [Nat.mul_succ] at last ⊢
    omega
  have tags := add_ratio (x := q-p*(j+1)) (y := q-p*(i+1)) p (n-a) (r-a)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ ij)) _)
  rw [step i ij, step j le_rfl] at tags
  unfold volume
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((i+1)^a),
    Nat.mul_comm (sparse _ _ _), Nat.mul_comm (sparse (q - p*(i+1)) _ _)]
  exact Nat.mul_le_mul powers tags

private theorem between (f : Nat → Nat) {lo b hi m : Nat}
    (ratio : ∀ i j, i ≤ j → j < hi → f i * f (j+1) ≤ f (i+1) * f j)
    (left : m ≤ f lo) (right : m ≤ f hi) (lb : lo ≤ b) (bh : b ≤ hi) :
    m ≤ f b := by
  by_contra low
  have descent : ∃ i, lo ≤ i ∧ i < b ∧ f (i+1) < f i := by
    by_contra none
    have up (j : Nat) (lj : lo ≤ j) (jb : j ≤ b) : m ≤ f j := by
      induction j, lj using Nat.le_induction with
      | base => exact left
      | succ j hj ih =>
        have le : f j ≤ f (j+1) :=
          le_of_not_gt (fun lt => none ⟨j,hj,jb,lt⟩)
        exact (ih (by omega)).trans le
    exact low (up b lb le_rfl)
  obtain ⟨i, _, ib, drop⟩ := descent
  have down (j : Nat) (bj : b ≤ j) (jh : j ≤ hi) : f j ≤ f b := by
    induction j, bj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have le := (ratio i j (by omega) jh).trans (Nat.mul_le_mul_right (f j) drop.le)
      exact (Nat.le_of_mul_le_mul_left le (Nat.zero_lt_of_lt drop)).trans (ih (by omega))
  exact low (right.trans (down hi bh le_rfl))

/-- A single forced count can exclude an entire interval of allocations. -/
theorem endpoints {q p n r m lo b hi a : Nat} (last : p*hi ≤ q)
    (left : m ≤ volume q p n r a lo) (right : m ≤ volume q p n r a hi)
    (lb : lo ≤ b) (bh : b ≤ hi) : m ≤ volume q p n r a b := by
  apply between _ _ left right lb bh
  exact fun i j ij jh => volume_ratio q p n r a ij ((Nat.mul_le_mul_left p jh).trans last)

/-- A certificate starts at zero. Each pair (hi, a) covers the next
closed interval by a forced positions. Past the final interval, use
all min(n,r) positions. -/
def Covers (q p n r m start : Nat) : List (Nat × Nat) → Prop
  | [] => q ≤ p*start ∧ m ≤ start^min n r
  | (hi,a) :: rest =>
    start ≤ hi ∧ p*hi ≤ q ∧ a ≤ min n r ∧
    m ≤ volume q p n r a start ∧ m ≤ volume q p n r a hi ∧
    Covers q p n r m (hi+1) rest

variable {q p n r m k d b : Nat}

private theorem Covers.bound {start : Nat} {parts : List (Nat × Nat)}
    (cert : Covers q p n r m start parts) (bs : start ≤ b) :
    ∃ a, a ≤ min n r ∧ m ≤ volume q p n r a b := by
  induction parts generalizing start with
  | nil =>
    rw [Covers] at cert
    have be := cert.1.trans (Nat.mul_le_mul_left _ bs)
    refine ⟨min n r, le_rfl, ?_⟩
    rw [volume, Nat.sub_eq_zero_of_le be, no_tags, Nat.mul_one]
    exact cert.2.trans (Nat.pow_le_pow_left bs _)
  | cons step rest ih =>
    obtain ⟨hi,a⟩ := step
    rw [Covers] at cert
    obtain ⟨_,last,fit,left,right,more⟩ := cert
    rcases le_or_gt b hi with bh | hb
    · exact ⟨a, fit, endpoints last left right bs bh⟩
    exact ih more hb

theorem Covers.lower {parts : List (Nat × Nat)}
    (cert : Covers q p n r m 0 parts) (feasible : Fits q p n r k) : m ≤ k := by
  obtain ⟨d,b,capacity,all⟩ := feasible
  obtain ⟨a,fit,h⟩ := cert.bound (Nat.zero_le b)
  exact h.trans ((Nat.mul_le_mul_left _ (sparse_mono (show q-p*b ≤ d by omega) _ _)).trans
    (all a (le_trans fit (min_le_left _ _)) (le_trans fit (min_le_right _ _))))

end AsIfReal.SparseCode
