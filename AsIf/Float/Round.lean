import AsIf.Float.Directed
import AsIf.Float.Format

/-!
Rounding of nonnegative rationals. `z/d` counts units of the least
subnormal. Comparisons use cross multiplication, with exact integers.
The last point is the virtual finite successor at the infinity encoding.
Nearest-even rounding to that code means overflow to infinity.
-/

namespace AsIf.Grid

def exceeds (n d z i : Nat) : Bool :=
  let a := d * value n i
  let b := d * value n (i+1)
  decide (a + b < 2*z ∨ (a + b = 2*z ∧ i % 2 = 1))

theorem exceeds_iff (n d z i : Nat) :
    exceeds n d z i = true ↔ Above (d * value n i) (d * value n (i+1)) i z :=
  decide_eq_true_iff

def round (f : Format) (d z : Nat) := bisect (exceeds f.n d z) 0 f.inf

theorem scaled_increasing (f : Format) {d i j : Nat} (hd : 0 < d) (lt : i < j) :
    d * value f.n i < d * value f.n j :=
  Nat.mul_lt_mul_of_pos_left (increasing f.nt lt) hd

theorem round_correct (f : Format) {d : Nat} (hd : 0 < d) (z : Nat) :
    round f d z ≤ f.inf ∧ ∀ i, i < f.inf →
      (i < round f d z ↔ Above (d * value f.n i) (d * value f.n (i+1)) i z) := by
  have init : Initial (exceeds f.n d z) := by
    intro i j lt
    rw [exceeds_iff, exceeds_iff]
    unfold Above
    have := scaled_increasing f hd lt
    have := scaled_increasing f hd (show i+1 < j+1 by omega)
    omega
  have ⟨_, b, cut⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨b, fun i hi => (cut i (Nat.zero_le _) hi).trans (exceeds_iff ..)⟩

theorem round_optimal (f : Format) {d : Nat} (hd : 0 < d) (z j : Nat)
    (hj : j ≤ f.inf) (diff : j ≠ round f d z) :
    let g i := d * value f.n i
    let k := round f d z
    distance z (g k) < distance z (g j) ∨
    (distance z (g k) = distance z (g j) ∧ k % 2 = 0 ∧ j % 2 = 1) := by
  have ⟨b, cut⟩ := round_correct f hd z
  exact optimal_bounded (g := fun i => d * value f.n i)
    (scaled_increasing f hd) b cut j hj diff

theorem round_exact (f : Format) {d i : Nat} (hd : 0 < d) (hi : i ≤ f.inf) :
    round f d (d * value f.n i) = i := by
  have ⟨bound, cut⟩ := round_correct f hd (d * value f.n i)
  rcases Nat.lt_trichotomy (round f d (d * value f.n i)) i with lt | eq | gt
  · have := (cut (i-1) (by omega)).mpr (by
      rw [Nat.sub_add_cancel (by omega)]
      have := scaled_increasing f hd (show i-1 < i by omega)
      exact Or.inl (by omega))
    omega
  · exact eq
  · have h := (cut i (by omega)).mp gt
    have := scaled_increasing f hd (show i < i+1 by omega)
    unfold Above at h
    omega

theorem round_mono (f : Format) {d e a b : Nat} (hd : 0 < d) (he : 0 < e)
    (le : e*a ≤ d*b) : round f d a ≤ round f e b := by
  let i := round f e b
  have ⟨ha, ca⟩ := round_correct f hd a
  have ⟨_, cb⟩ := round_correct f he b
  apply Nat.le_of_not_gt
  intro lt
  have hi : i < f.inf := Nat.lt_of_lt_of_le lt ha
  have h := (ca i hi).mp lt
  apply Nat.lt_irrefl i
  apply (cb i hi).mpr
  unfold Above at *
  let v := value f.n i + value f.n (i+1)
  rw [← Nat.mul_add] at h ⊢
  have cmp : e * (d * v) = d * (e * v) := Nat.mul_left_comm ..
  have bound : e * (2*a) ≤ d * (2*b) := by
    rw [Nat.mul_left_comm, Nat.mul_left_comm d]
    exact Nat.mul_le_mul_left _ le
  rcases h with strict | ⟨eq, odd⟩
  · have scaled : e * (d * v) < e * (2*a) := Nat.mul_lt_mul_of_pos_left strict he
    rw [cmp] at scaled
    exact Or.inl ((Nat.mul_lt_mul_left hd).mp (Nat.lt_of_lt_of_le scaled bound))
  · have scaled : e * (d * v) = e * (2*a) := congrArg (e * ·) eq
    rw [cmp] at scaled
    have final : e * v ≤ 2*b := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq scaled) bound) hd
    exact (Nat.eq_or_lt_of_le final).elim (fun h => .inr ⟨h, odd⟩) Or.inl

end AsIf.Grid
