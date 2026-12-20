import AsIf.Optimizations.ExpCut
import Init.Data.Nat.Sqrt.Lemmas

/-!
Square root of a rational at dyadic precision. A bound computed at k
fractional bits must also bound all the finer approximations j ≥ k.
Rounding down preserves the coarse lower endpoint because the finer
dyadic grid contains the coarse grid.
-/

namespace AsIf.RootWindow
open ExpCut

def sq (a : Ratio) : Ratio := ⟨a.n*a.n,a.d*a.d⟩
def digits (k : Nat) (x : Ratio) := Nat.sqrt (x.n * (2^k * 2^k) / x.d)
def floor (k : Nat) (x : Ratio) : Ratio := ⟨digits k x,2^k⟩
def ceiling (k : Nat) (x : Ratio) : Ratio := ⟨digits k x + 1,2^k⟩

private theorem reflect {a b : Nat} (h : a*a ≤ b*b) : a ≤ b := by
  apply Classical.byContradiction
  intro h'
  have g := Nat.lt_of_not_ge h'
  have u := Nat.pow_lt_pow_left g (show (2 : Nat) ≠ 0 by decide)
  rw [Nat.pow_two, Nat.pow_two] at u
  exact Nat.not_le_of_lt u h

theorem sq_reflect {a b : Ratio} (h : le (sq a) (sq b)) : le a b := by
  simp only [sq,le] at h
  rw [Nat.mul_mul_mul_comm a.n, Nat.mul_mul_mul_comm b.n] at h
  exact reflect h

theorem digit_spec {x : Ratio} (h : 0 < x.d) (k m : Nat) :
    m ≤ digits k x ↔ le (sq ⟨m,2^k⟩) x := by
  simp only [digits,sq,le,← Nat.le_div_iff_mul_le h]
  constructor
  · intro hm
    exact Nat.le_trans (Nat.mul_le_mul hm hm) (Nat.sqrt_le _)
  · intro hm
    apply Classical.byContradiction
    intro bad
    have succ := Nat.lt_of_not_ge bad
    exact Nat.not_le_of_lt (Nat.lt_succ_sqrt _) (Nat.le_trans (Nat.mul_le_mul succ succ) hm)

theorem below {x : Ratio} (h : 0 < x.d) (k : Nat) : le (sq (floor k x)) x :=
  (digit_spec h k _).mp (Nat.le_refl _)

theorem above {x : Ratio} (h : 0 < x.d) (k : Nat) : le x (sq (ceiling k x)) :=
  Nat.le_of_lt (Nat.lt_of_not_ge (fun bad =>
    Nat.not_succ_le_self _ ((digit_spec h k _).mpr bad)))

theorem finer {x : Ratio} (h : 0 < x.d) (k j m : Nat) (hk : k ≤ j)
    (g : le (sq ⟨m,2^k⟩) x) : le ⟨m,2^k⟩ (floor j x) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have t := Nat.mul_le_mul_right (2^l * 2^l) g
  have u : le (sq ⟨m*2^l,2^(k+l)⟩) x := by
    simp only [sq,le,Nat.pow_add]
    simp only [sq] at t
    rw [Nat.mul_mul_mul_comm m, Nat.mul_right_comm _ (2^l*2^l),
      Nat.mul_mul_mul_comm (2^k), ← Nat.mul_assoc x.n]
    exact t
  have hd := Nat.mul_le_mul_right (2^k) ((digit_spec h _ _).mpr u)
  simp only [le,floor,Nat.pow_add]
  rw [Nat.mul_comm (2^k) (2^l), ← Nat.mul_assoc]
  exact hd

theorem enclose {a b x : Ratio} (ha : 0 < a.d) (hb : 0 < b.d) (hx : 0 < x.d)
    (lo : le a x) (hi : le x b) {k j : Nat} (hk : k ≤ j) :
    le (floor k a) (floor j x) ∧ le (floor j x) (ceiling k b) :=
  ⟨finer hx k j _ hk (chain ha (below ha k) lo),
    sq_reflect (chain hx (below hx j) (chain hb hi (above hb k)))⟩

end AsIf.RootWindow
