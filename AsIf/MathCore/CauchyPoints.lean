import AsIf.MathCore.CauchyRuns
import AsIf.MathCore.CauchyLast

/-! The listed inputs of the sweeps: their distance from the midpoints is computed exactly. -/

namespace AsIf.Cauchy
open MathCore EFT EFT.Lane Alg Grid Fused

set_option exponentiation.threshold 1100

/-! ### The exact distance -/

/-- The distance of `P` from the odd multiples of `H`, up to `H/4`. -/
def gap (P H : Nat) : Nat := min (max (P % (2*H) - H) (H - P % (2*H))) (H/4)

theorem gap_le (P H : Nat) {z : Int} (hz : z % 2 = 1) : gap P H ≤ ((P:Int) - z*(H:Int)).natAbs := by
  obtain ⟨n, hn⟩ : ∃ n, z = 2*n+1 := ⟨z/2, by omega⟩
  have e := Nat.div_add_mod P (2*H)
  have x : (P:Int) - z*H = ((P % (2*H) : Nat) : Int) - H + (2*H)*(((P/(2*H) : Nat) : Int) - n) := by
    have : (P:Int) = (2*H)*((P/(2*H) : Nat) : Int) + ((P % (2*H) : Nat) : Int) := by exact_mod_cast e.symm
    rw [hn]; grind
  unfold gap
  by_cases H0 : H = 0
  · subst H0; simp
  have l := Nat.mod_lt P (show 0 < 2*H by omega)
  rw [x]
  generalize P % (2*H) = r at *
  generalize ((P/(2*H) : Nat) : Int) - n = k at *
  rcases Int.lt_trichotomy k 0 with neg | zero | pos
  · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show (0:Int) ≤ 2*H by omega)
    omega
  · rw [zero, Int.mul_zero]; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show (0:Int) ≤ 2*H by omega)
    omega

/-- Midpoints near `P` are the odd multiples of `2^(200-h)`. -/
def fine (P : Nat) : Nat := cond (Nat.ble (2^198) P) 26 (cond (Nat.ble (2^197) P) 27 28)

/-- The same distance from the midpoints at any scale for which the result is normal. -/
def Base (b m C : Nat) : Prop := ∀ q ≤ 122, Far q C (exact b m)

theorem base_of_gap {b m : Nat} (lo : 2^196 ≤ exact b m) (hi : exact b m ≤ 2^199) :
    Base b m (gap (exact b m) (2^(200 - fine (exact b m)))) := by
  intro q hq
  generalize exact b m = P at *
  have c : (fine P = 26 ∧ 2^198 ≤ P) ∨ (fine P = 27 ∧ 2^197 ≤ P ∧ P < 2^198) ∨ (fine P = 28 ∧ P < 2^197) := by
    unfold fine
    cases h1 : Nat.ble (2^198) P with
    | true => left; exact ⟨rfl, Nat.le_of_ble_eq_true h1⟩
    | false =>
      right
      have h1 : P < 2^198 := Nat.lt_of_not_le fun h => by
        rw [Nat.ble_eq_true_of_le h] at h1; cases h1
      cases h2 : Nat.ble (2^197) P with
      | true => left; exact ⟨rfl, Nat.le_of_ble_eq_true h2, h1⟩
      | false => right; exact ⟨rfl, Nat.lt_of_not_le fun h => by
          rw [Nat.ble_eq_true_of_le h] at h2; cases h2⟩
  refine far_normal (a := fine P) (by omega) (by unfold gap; omega) ?_ ?_ (fun z hz => gap_le P _ hz)
  · rcases c with ⟨e, h⟩ | ⟨e, h, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
  · rcases c with ⟨e, _⟩ | ⟨e, _, h⟩ | ⟨e, h⟩ <;> rw [e] <;> omega

theorem low_of_gap {b m : Nat} (hi : exact b m ≤ 2^199) (hb : 189 ≤ b) :
    Far (2*(b-127)) (gap (exact b m) (2^(2*(b-127)+50))) (exact b m) := by
  have p : 2^174 ≤ 2^(2*(b-127)+50) := Nat.pow_le_pow_right (by decide) (by omega)
  refine far_low (by unfold gap; omega) (by omega) ?_ (fun z hz => gap_le _ _ hz)
  generalize 2^(2*(b-127)+50) = H at *
  omega

/-! ### The normalization, by running the arithmetic -/

noncomputable def digitsF {α : Type} (d0 d1 d2 : W) (k : W → W → W → α) : α :=
  divF p0 d0 fun q1 => negF q1 fun n1 => fmaF n1 d0 p0 fun e0 => twoProdF n1 d1 fun m1 =>
  twoSumF e0 p1 fun s1 => twoSumF s1.hi m1.hi fun s2 => addF s1.lo s2.lo fun a => addF a m1.lo fun a =>
  addF a p2 fun a => mulF q1 d2 fun w => subF a w fun r => divF s2.hi d0 fun q2 => negF q2 fun n2 =>
  fmaF n2 d0 s2.hi fun y => addF y r fun y => mulF q2 d1 fun z => subF y z fun y => divF y d0 fun q3 =>
  k q1 q2 q3

theorem digitsF_eq {α : Type} (d0 d1 d2 : W) (k : W → W → W → α) :
    digitsF d0 d1 d2 k = k (digits d0 d1 d2).1 (digits d0 d1 d2).2.1 (digits d0 d1 d2).2.2 := by
  simp only [digitsF, divF_eq, negF_eq, fmaF_eq, twoProdF_eq, twoSumF_eq, addF_eq, mulF_eq, subF_eq]
  rfl

/-- Is the pair of the scaling step normalized for the magnitude `a`? -/
noncomputable def normalOk (a : W) : Bool :=
  mulF a 0x27800000#32 fun m => twoProdF m m fun p => digitsF p.hi p.lo 0#32 fun q1 q2 q3 =>
  twoSumF q1 q2 fun r => addF r.lo q3 fun l => addF r.hi l fun s => Nat.beq s.toNat r.hi.toNat

theorem normal_of_ok {x : W} (h : normalOk (mag x) = true) : Normal x := by
  simp only [normalOk, digitsF_eq, mulF_eq, twoProdF_eq, twoSumF_eq, addF_eq] at h
  exact BitVec.eq_of_toNat_eq (Nat.beq_eq.mp h)

/-! ### The checks -/

def pointA (b m : Nat) : Bool := Nat.ble (2^136) (gap (exact b m) (2^(200 - fine (exact b m))))

noncomputable def pointB (b m : Nat) : Bool :=
  Nat.ble (22*exact b m) (2^48*gap (exact b m) (2^(200 - fine (exact b m)))) ||
    normalOk (BitVec.ofNat 32 (b*2^23 + (m - 2^23)))

def pointB' (b m : Nat) : Bool :=
  Nat.ble (2*exact b m) (2^48*gap (exact b m) (2^(200 - fine (exact b m))))

def pointC (b m : Nat) : Bool :=
  Nat.ble (2*exact b m) (2^48*gap (exact b m) (2^(2*(b-127)+50)))

/-- The listed inputs of the shared sweep, in each of its binades. -/
noncomputable def sharedOk (m : Nat) : Bool :=
  (List.range 37).all (fun i => pointA (151+i) m) && pointB' 188 m &&
    (List.range 14).all (fun i => pointB (188+i) m)

theorem points_low : (runs.all fun u => Nat.blt 150 u.b || u.skip.all (pointA u.b)) = true := by
  decide +kernel
theorem points_shared : (runs.all fun u => !Nat.beq u.b 151 || u.skip.all sharedOk) = true := by
  decide +kernel
theorem points_coarse : (runs.all fun u => Nat.blt u.b 189 || u.skip.all (pointC u.b)) = true := by
  decide +kernel

end AsIf.Cauchy
