import AsIf.Optimizations.ExpCut

/-!
Rational Laplace continued fraction for a normal tail.
At index i, Tᵢ = 1/(1 + (i+1)·p/q·Tᵢ₊₁). The finite convergents
start with a terminal zero. Every longer suffix belongs to [0,1].
Each step reverses the order and exchanges the interval endpoints.
-/

namespace AsIf.NormalTail
open ExpCut

def step (p q i : Nat) (x : Ratio) : Ratio :=
  ⟨q*x.d, q*x.d + ((i+1)*p)*x.n⟩

theorem positive {q : Nat} {x : Ratio} (hq : 0 < q) (hx : 0 < x.d) (p i : Nat) :
    0 < (step p q i x).d :=
  Nat.add_pos_left (Nat.mul_pos hq hx) _

theorem anti {x y : Ratio} (h : le x y) (p q i : Nat) :
    le (step p q i y) (step p q i x) := by
  simp only [le,step,Nat.mul_add]
  rw [Nat.mul_comm (q*y.d) (q*x.d)]
  have u := Nat.mul_le_mul_left (q*((i+1)*p)) h
  apply Nat.add_le_add_left
  rw [show q*y.d*((i+1)*p*x.n) = q*((i+1)*p)*(x.n*y.d) by ac_rfl,
      show q*x.d*((i+1)*p*y.n) = q*((i+1)*p)*(y.n*x.d) by ac_rfl]
  exact u

def convergent (p q i : Nat) : Nat → Ratio
  | 0 => ⟨0,1⟩
  | n+1 => step p q i (convergent p q (i+1) n)

theorem valid {q : Nat} (hq : 0 < q) (p i n : Nat) :
    0 < (convergent p q i n).d ∧ (convergent p q i n).n ≤ (convergent p q i n).d := by
  induction n generalizing i with
  | zero => exact ⟨show 0 < 1 by decide,Nat.zero_le _⟩
  | succ n ih => exact ⟨positive hq (ih (i+1)).1 _ _,Nat.le_add_right _ _⟩

def ends (p q i : Nat) : Nat → Ratio × Ratio
  | 0 => (⟨0,1⟩,⟨1,1⟩)
  | k+1 =>
    let v := ends p q (i+1) k
    (step p q i v.2, step p q i v.1)

theorem enclosure {k j q : Nat} (hq : 0 < q) (p i : Nat) (hj : k ≤ j) :
    let v := ends p q i k
    let x := convergent p q i j
    0 < v.1.d ∧ 0 < v.2.d ∧ le v.1 x ∧ le x v.2 := by
  induction k generalizing i j with
  | zero =>
    have hu := (valid hq p i j).2
    simp only [ends,le,Nat.zero_mul,Nat.mul_one,Nat.one_mul]
    exact ⟨by decide,by decide,Nat.zero_le _,hu⟩
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hl,hu,lo,hi⟩ := ih (i+1) (Nat.le_of_succ_le_succ hj)
      exact ⟨positive hq hu _ _,positive hq hl _ _,anti hi _ _ _,anti lo _ _ _⟩

end AsIf.NormalTail
