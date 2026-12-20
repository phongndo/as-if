import AsIf.Optimizations.ActivationBoundary

/-!
Two plateaus determined by the same positive expression 1 + exp(−a).
For a ≥ 0 this decreases. Its logarithm rounds to zero beyond one
boundary, and its reciprocal rounds to one beyond another. Work with
the whole Euler sequence, including a uniform positive lower bound on
exp(−a) for each fixed a, even at the largest finite binary32 input.
-/

namespace AsIf.ActivationPlateau
open Grid Format ExpCut ExpExpr Exp2Boundary ActivationBoundary

def sum (p : Nat) : Expr := .plus (.rat 1 1) (.inverse (.exp p scale32))

private theorem num_pos (p j : Nat) : 0 < (lower p scale32 j).n :=
  Nat.pow_pos (Nat.add_pos_left (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) _)

theorem sum_den (p j : Nat) : 0 < (eval j (sum p)).d :=
  Nat.mul_pos (show 0 < 1 by decide) (num_pos p j)

theorem sum_num (p j : Nat) : 0 < (eval j (sum p)).n :=
  Nat.add_pos_left (sum_den p j) _

theorem sum_anti {p r : Nat} (h : p ≤ r) (j : Nat) : le (eval j (sum r)) (eval j (sum p)) :=
  add_mono (a := ⟨1,1⟩) (b := ⟨1,1⟩) (c := inv (lower r scale32 j))
    (d := inv (lower p scale32 j)) (Nat.le_refl _) (inv_mono (arg_mono h _ _))

theorem above_one (p : Nat) : separated (threshold true binary32 0) (sum p) := by
  have h : p < scale scale32 p := by
    have hx := Nat.lt_two_pow_self (n := p)
    have hy : 1 ≤ scale32 := by decide
    exact Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _ hy)
  let u := upper p scale32 p
  have hu : 0 < u.n := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have hd : 0 < u.d := upper_pos h
  refine ⟨⟨1,1⟩,add ⟨1,1⟩ (inv u),0,by decide,Nat.mul_pos (by decide) hu,?_,?_⟩
  · simp only [lt,add,inv,Nat.mul_one,Nat.one_mul]
    exact Nat.lt_add_of_pos_right hd
  · intro j _
    refine ⟨lower_pos (Nat.pow_pos (by decide)) _ _,sum_den _ _,?_,?_⟩
    · simp only [threshold,eval,le,lower,Nat.add_zero,Nat.mul_one,Nat.one_mul,Nat.le_refl,↓reduceIte]
    · exact add_mono (a := ⟨1,1⟩) (b := ⟨1,1⟩) (c := inv u) (d := inv (lower p scale32 j))
        (Nat.le_refl _) (inv_mono (enclosure (by decide) h j))

theorem softplus_tail {p r : Nat} (h : p ≤ r) (start : magnitude true binary32 (sum p) 0) :
    magnitude true binary32 (sum r) 0 := by
  refine ⟨fun _ => above_one _, start.2.1, fun i hi => ⟨by omega, fun hz => ?_⟩⟩
  exact smaller ((start.2.2 i hi).2 hz) (fun j => ⟨sum_den r j, sum_anti h j⟩)

theorem sigmoid_tail {p r : Nat} (h : p ≤ r)
    (start : magnitude false binary32 (.inverse (sum p)) 0x3f800000) :
    magnitude false binary32 (.inverse (sum r)) 0x3f800000 := by
  refine ⟨by simp, start.2.1, fun i hi => ⟨fun hlo => ?_, fun hhi => ?_⟩⟩
  · apply bigger ((start.2.2 i hi).1 hlo)
    exact fun j => ⟨sum_num r j, inv_mono (sum_anti h j)⟩
  · have upperOne : separated (.rat 1 1)
        (threshold false binary32 (midpoint binary32 0x3f800000)) :=
      checked (B := 1) (k := 0) (by decide) (by decide +kernel)
    apply smaller (bigger upperOne (fun j => (threshold_mono false binary32
      (StrictRound.mid_mono binary32 hhi) j).2))
    intro j
    refine ⟨sum_num r j, ?_⟩
    simp only [le,eval,sum,inv,add,Nat.mul_one,Nat.one_mul]
    exact Nat.le_add_right _ _


private theorem units_mono {i j : Nat} (h : i % binary32.sign ≤ j % binary32.sign) :
    units i ≤ units j := by
  unfold units
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · rw [eq]
    exact Nat.le_refl _
  · exact Nat.le_of_lt (increasing binary32.nt lt)

/-- All finite negative binary32 inputs at or past the first zero. -/
theorem softplus_zero {x : Nat} (hx : 0xc2cff1b5 ≤ x) (hf : x < 0xff800000) :
    rounded binary32 .softplus x 0 := by
  have s : binary32.sign = 0x80000000 := by decide
  have i : binary32.inf = 0x7f800000 := by decide
  have hn : binary32.sign ≤ x := by omega
  have p : units 0xc2cff1b5 ≤ units x := units_mono (by rw [s]; omega)
  have base : magnitude true binary32 (sum (units 0xc2cff1b5)) 0 :=
    sound (B := 2^352) (k := 128) (Nat.pow_pos (by decide)) (by decide +kernel)
  refine ⟨?_,Nat.zero_le _,?_⟩
  · simp only [domain, Bool.and_eq_true, decide_eq_true_eq,s,i]
    exact ⟨by omega, trivial⟩
  · simp only [formula, offset, decide_eq_true hn, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    exact softplus_tail p base

/-- All finite positive binary32 inputs at or past the first one. -/
theorem sigmoid_one {x : Nat} (hx : 0x418aa123 ≤ x) (hf : x < 0x7f800000) :
    rounded binary32 .sigmoid x 0x3f800000 := by
  have s : binary32.sign = 0x80000000 := by decide
  have i : binary32.inf = 0x7f800000 := by decide
  have hn : ¬ binary32.sign ≤ x := by omega
  have p : units 0x418aa123 ≤ units x := units_mono (by rw [s]; omega)
  have base : magnitude false binary32 (.inverse (sum (units 0x418aa123))) 0x3f800000 :=
    sound (B := 2^352) (k := 128) (Nat.pow_pos (by decide)) (by decide +kernel)
  refine ⟨?_,Nat.zero_le _,?_⟩
  · simp only [domain, Bool.and_eq_true, decide_eq_true_eq,s,i]
    exact ⟨by omega, trivial⟩
  · simp only [formula, offset, decide_eq_false hn, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    exact sigmoid_tail p base

end AsIf.ActivationPlateau
