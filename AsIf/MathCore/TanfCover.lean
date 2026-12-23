import AsIf.MathCore.TrigConst
import AsIf.Float.Fast32
import AsIf.Float.Sweep

/-!
The inputs `x = X*2^e` of one binade and the angles `φ = ±(x - Kπ)` form a lattice. With two steps `d1`, `d2` that turn by
`E1`, `E2` every input is `z = i*d1 + j*d2` with the angle `i*E1 + j*E2`. The kernel walks over boxes of `2^a` times `2^b`
pairs `(i, j)`; here is the proof that the boxes cover all inputs with an angle between `A` and `B`. Angles are integers in units
of `2^-331`.
-/

namespace AsIf.Tanf
open AsIf.EFT.Lane AsIf.Trig AsIf.Sweep

/-- `π/2`. -/
def P : Nat := pi330

/-- The two steps and the range of `z`. -/
structure Lat where
  d1 : Int
  d2 : Int
  E1 : Nat
  E2 : Nat
  Zlo : Int
  Zhi : Int

/-- The input and the angle of a pair. -/
def Lat.z (g : Lat) (i j : Int) : Int := i*g.d1 + j*g.d2
def Lat.φ (g : Lat) (i j : Int) : Int := i*g.E1 + j*g.E2

/-! ### Ranges -/

def lowB (d x0 x1 Z0 Z1 : Int) : Int := if 0 < d then (Z0 - x1)/d else (x0 - Z1)/(-d)
def highB (d x0 x1 Z0 Z1 : Int) : Int := if 0 < d then (Z1 - x0)/d else (x1 - Z0)/(-d)

/-- The `i` with `Z0 ≤ i*d + x ≤ Z1` for some `x` between `x0` and `x1`. -/
theorem bound_spec {d x x0 x1 Z0 Z1 i : Int} (hd : d ≠ 0) (h0 : x0 ≤ x) (h1 : x ≤ x1) (l : Z0 ≤ i*d + x) (u : i*d + x ≤ Z1) :
    lowB d x0 x1 Z0 Z1 ≤ i ∧ i ≤ highB d x0 x1 Z0 Z1 := by
  unfold lowB highB
  by_cases c : 0 < d
  · rw [ite_eq_left c, ite_eq_left c]
    constructor
    · have := Int.ediv_le_ediv c (show Z0 - x1 ≤ i*d by omega)
      rwa [Int.mul_ediv_cancel _ hd] at this
    · exact (Int.le_ediv_iff_mul_le c).mpr (by omega)
  · have p : 0 < -d := by omega
    rw [ite_eq_right c, ite_eq_right c]
    have e : i*(-d) = -(i*d) := Int.mul_neg _ _
    constructor
    · have := Int.ediv_le_ediv p (show x0 - Z1 ≤ i*(-d) by omega)
      rwa [Int.mul_ediv_cancel _ (by omega)] at this
    · exact (Int.le_ediv_iff_mul_le p).mpr (by omega)

noncomputable def boundF (d x0 x1 Z0 Z1 : Int) (f : Int → Int → Bool) : Bool :=
  cond (decide (0 < d)) (forceInt ((Z0 - x1)/d) fun a => forceInt ((Z1 - x0)/d) fun b => f a b)
    (forceInt ((x0 - Z1)/(-d)) fun a => forceInt ((x1 - Z0)/(-d)) fun b => f a b)

theorem boundF_eq (d x0 x1 Z0 Z1 : Int) (f : Int → Int → Bool) : boundF d x0 x1 Z0 Z1 f = f (lowB d x0 x1 Z0 Z1) (highB d x0 x1 Z0 Z1) := by
  unfold boundF lowB highB
  simp only [forceInt_eq]
  by_cases c : 0 < d
  · rw [decide_eq_true c, Bool.cond_true, ite_eq_left c, ite_eq_left c]
  · rw [decide_eq_false c, Bool.cond_false, ite_eq_right c, ite_eq_right c]

/-! ### Steps through a range -/

/-- `body` at `i`, `i+s`, ..., `n` times. -/
noncomputable def walk (body : Int → Bool) (s : Int) (n : Nat) : Int → Bool :=
  Nat.rec (motive := fun _ => Int → Bool) (fun _ => true) (fun _ ih i => and (body i) (forceInt (i + s) ih)) n

theorem walk_spec {body : Int → Bool} {s : Int} {n : Nat} {i0 : Int} (ok : walk body s n i0 = true) {i : Int} (l : i0 ≤ i)
    (u : i < i0 + n*s) : ∃ k, body k = true ∧ k ≤ i ∧ i < k + s := by
  induction n generalizing i0 with
  | zero => simp at u; omega
  | succ n ih =>
    change and (body i0) (forceInt (i0 + s) (walk body s n)) = true at ok
    rw [Bool.and_eq_true, forceInt_eq] at ok
    by_cases c : i < i0 + s
    · exact ⟨i0, ok.1, l, c⟩
    · refine ih ok.2 (by omega) ?_
      have : ((n+1 : Nat) : Int)*s = n*s + s := by push_cast; rw [Int.add_mul, Int.one_mul]
      omega

/-- `body` from `i0` in steps of `2^a` until `i1` is reached. -/
noncomputable def span (body : Int → Bool) (a : Nat) (i0 i1 : Int) : Bool :=
  cond (decide (i1 < i0)) true (walk body ((2^a : Nat) : Int) (Nat.add (Nat.div (i1-i0).toNat (2^a)) 1) i0)

theorem span_spec {body : Int → Bool} {a : Nat} {i0 i1 : Int} (ok : span body a i0 i1 = true) {i : Int} (l : i0 ≤ i) (u : i ≤ i1) :
    ∃ k, body k = true ∧ k ≤ i ∧ i < k + (2^a : Nat) := by
  unfold span at ok
  rw [decide_eq_false (by omega), Bool.cond_false] at ok
  have p : 0 < 2^a := Nat.two_pow_pos a
  refine walk_spec ok l ?_
  have m := Nat.lt_div_mul_add (a := (i1-i0).toNat) p
  change i < i0 + (((i1-i0).toNat/2^a + 1 : Nat) : Int)*((2^a : Nat) : Int)
  have e : (((i1-i0).toNat/2^a + 1 : Nat) : Int)*((2^a : Nat) : Int) = (((i1-i0).toNat/2^a*2^a + 2^a : Nat) : Int) := by
    push_cast; rw [Int.add_mul, Int.one_mul]
  rw [e]
  generalize (i1-i0).toNat/2^a*2^a + 2^a = M at *
  omega

/-! ### The rows and the boxes of an arc -/

/-- The boxes with the second coordinate from `j` on. -/
noncomputable def row (body : Int → Int → Bool) (A B : Nat) (g : Lat) (a b : Nat) (j : Int) : Bool :=
  forceInt (j*g.d2) fun x0 => forceInt ((j + ((2^b-1 : Nat) : Int))*g.d2) fun x1 =>
  boundF g.d1 (min x0 x1) (max x0 x1) g.Zlo g.Zhi fun i0 i1 =>
  boundF g.E1 (j*g.E2) ((j + ((2^b-1 : Nat) : Int))*g.E2) A B fun k0 k1 =>
  forceInt (max i0 k0) fun i0 => forceInt (min i1 k1) fun i1 => span (fun i => body i j) a i0 i1

theorem mul_between {j j' n d : Int} (l : j ≤ j') (u : j' ≤ j+n) : min (j*d) ((j+n)*d) ≤ j'*d ∧ j'*d ≤ max (j*d) ((j+n)*d) := by
  rcases Int.le_total 0 d with p | p
  · have h1 := Int.mul_le_mul_of_nonneg_right l p
    have h2 := Int.mul_le_mul_of_nonneg_right u p
    omega
  · have h1 := Int.mul_le_mul_of_nonpos_right l p
    have h2 := Int.mul_le_mul_of_nonpos_right u p
    omega

theorem row_spec {body : Int → Int → Bool} {A B : Nat} {g : Lat} {a b : Nat} {j : Int} (ok : row body A B g a b j = true)
    (d0 : g.d1 ≠ 0) (e0 : g.E1 ≠ 0) {i j' : Int} (l : j ≤ j') (u : j' < j + (2^b : Nat)) (z0 : g.Zlo ≤ g.z i j') (z1 : g.z i j' ≤ g.Zhi)
    (f0 : (A:Int) ≤ g.φ i j') (f1 : g.φ i j' ≤ B) : ∃ i0, body i0 j = true ∧ i0 ≤ i ∧ i < i0 + (2^a : Nat) := by
  unfold row at ok
  simp only [forceInt_eq, boundF_eq] at ok
  have p : 0 < 2^b := Nat.two_pow_pos b
  have u' : j' ≤ j + ((2^b-1 : Nat) : Int) := by omega
  have m1 := mul_between (d := g.d2) l u'
  have h1 := bound_spec d0 m1.1 m1.2 z0 z1
  have h2 := bound_spec (d := g.E1) (x := j'*g.E2) (by omega) (Int.mul_le_mul_of_nonneg_right l (by omega))
    (Int.mul_le_mul_of_nonneg_right u' (by omega)) f0 f1
  exact span_spec ok (by omega) (by omega)

/-- All boxes for the angles from `A` to `B`. -/
noncomputable def boxes (body : Int → Int → Bool) (A B : Nat) (g : Lat) (a b : Nat) : Bool :=
  forceInt (g.E2*g.d1 - g.E1*g.d2) fun Q => and (and (Nat.beq Q.natAbs (2*P)) (and (!decide (g.d1 = 0)) (!Nat.beq g.E1 0)))
  (forceInt (-(A*g.d1)) fun x0 => forceInt (-(B*g.d1)) fun x1 =>
  boundF Q (min x0 x1) (max x0 x1) (-(g.Zhi*g.E1)) (-(g.Zlo*g.E1)) fun j0 j1 => span (row body A B g a b) b j0 j1)

theorem boxes_spec {body : Int → Int → Bool} {A B : Nat} {g : Lat} {a b : Nat} (ok : boxes body A B g a b = true) {i j : Int}
    (z0 : g.Zlo ≤ g.z i j) (z1 : g.z i j ≤ g.Zhi) (f0 : (A:Int) ≤ g.φ i j) (f1 : g.φ i j ≤ B) :
    ∃ i0 j0, body i0 j0 = true ∧ i0 ≤ i ∧ i < i0 + (2^a : Nat) ∧ j0 ≤ j ∧ j < j0 + (2^b : Nat) := by
  unfold boxes at ok
  simp only [forceInt_eq, boundF_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ok
  obtain ⟨⟨hQ, d0, e0⟩, ok⟩ := ok
  have e0 : g.E1 ≠ 0 := fun h => by rw [h] at e0; exact absurd e0 (by decide)
  have Q0 : (g.E2:Int)*g.d1 - g.E1*g.d2 ≠ 0 := by
    intro h
    rw [h] at hQ
    exact absurd hQ (by decide +kernel)
  -- `j*Q = φ*d1 - z*E1`
  have key : j*((g.E2:Int)*g.d1 - g.E1*g.d2) + -(g.φ i j*g.d1) = -(g.z i j*g.E1) := by unfold Lat.φ Lat.z; grind
  have m : min (-(A*g.d1)) (-(B*g.d1)) ≤ -(g.φ i j*g.d1) ∧ -(g.φ i j*g.d1) ≤ max (-(A*g.d1)) (-(B*g.d1)) := by
    rcases Int.le_total 0 g.d1 with p | p
    · have h1 := Int.mul_le_mul_of_nonneg_right f0 p
      have h2 := Int.mul_le_mul_of_nonneg_right f1 p
      omega
    · have h1 := Int.mul_le_mul_of_nonpos_right f0 p
      have h2 := Int.mul_le_mul_of_nonpos_right f1 p
      omega
  have e1 : (0:Int) ≤ g.E1 := by omega
  have h := bound_spec Q0 m.1 m.2 (Z0 := -(g.Zhi*g.E1)) (Z1 := -(g.Zlo*g.E1))
    (by rw [key]; have := Int.mul_le_mul_of_nonneg_right z1 e1; omega) (by rw [key]; have := Int.mul_le_mul_of_nonneg_right z0 e1; omega)
  obtain ⟨j0, r, l, u⟩ := span_spec ok h.1 h.2
  obtain ⟨i0, t, l', u'⟩ := row_spec r d0 e0 l u z0 z1 f0 f1
  exact ⟨i0, j0, t, l', u', l, u⟩

/-- Every input `z` with the angle `z*U - K*2P` is a pair. -/
theorem pair_of {g : Lat} {U : Int} {k1 k2 : Int} (h1 : (g.E1:Int) = g.d1*U - k1*(2*P)) (h2 : (g.E2:Int) = g.d2*U - k2*(2*P))
    (Q : (g.E2*g.d1 - g.E1*g.d2 : Int).natAbs = 2*P) (z K : Int) : ∃ i j, g.z i j = z ∧ g.φ i j = z*U - K*(2*P) := by
  have p0 : (P:Int) ≠ 0 := by decide +kernel
  have e : (g.E2:Int)*g.d1 - g.E1*g.d2 = (2*P)*(k1*g.d2 - k2*g.d1) := by rw [h1, h2]; grind
  have D : k1*g.d2 - k2*g.d1 = 1 ∨ k1*g.d2 - k2*g.d1 = -1 := by
    rw [e, Int.natAbs_mul] at Q
    have a : ((2*P : Int)).natAbs = 2*P := by omega
    rw [a] at Q
    have := Nat.eq_of_mul_eq_mul_left (show 0 < 2*P by omega) (Q.trans (Nat.mul_one _).symm)
    omega
  generalize (P:Int) = p at *
  unfold Lat.z Lat.φ
  rcases D with D | D
  · refine ⟨K*g.d2 - z*k2, z*k1 - K*g.d1, ?_, ?_⟩
    · have : (K*g.d2 - z*k2)*g.d1 + (z*k1 - K*g.d1)*g.d2 = z*(k1*g.d2 - k2*g.d1) := by grind
      rw [this, D, Int.mul_one]
    · have : (K*g.d2 - z*k2)*(g.d1*U - k1*(2*p)) + (z*k1 - K*g.d1)*(g.d2*U - k2*(2*p)) =
        (z*U - K*(2*p))*(k1*g.d2 - k2*g.d1) := by grind
      rw [h1, h2, this, D, Int.mul_one]
  · refine ⟨-(K*g.d2 - z*k2), -(z*k1 - K*g.d1), ?_, ?_⟩
    · have : -(K*g.d2 - z*k2)*g.d1 + -(z*k1 - K*g.d1)*g.d2 = -(z*(k1*g.d2 - k2*g.d1)) := by grind
      rw [this, D]; omega
    · have : -(K*g.d2 - z*k2)*(g.d1*U - k1*(2*p)) + -(z*k1 - K*g.d1)*(g.d2*U - k2*(2*p)) =
        -((z*U - K*(2*p))*(k1*g.d2 - k2*g.d1)) := by grind
      rw [h1, h2, this, D]; omega

/-- The step `d` in the inputs turns by `±E`; the sign goes to the step. The step 0 turns by the period. -/
noncomputable def stepF (U d : Nat) (f : Int → Nat → Bool) : Bool :=
  forceNat (Nat.mod (Nat.mul d U) (2*P)) fun r => cond (and (Nat.ble 1 r) (Nat.ble r P)) (f (.ofNat d) r)
    (forceInt (Int.negOfNat d) fun d => forceNat (Nat.sub (2*P) r) fun r => f d r)

theorem stepF_spec {U d : Nat} {f : Int → Nat → Bool} (ok : stepF U d f = true) : ∃ (d' : Int) (E : Nat) (k : Int),
    f d' E = true ∧ (E:Int) = d'*U - k*(2*P) := by
  unfold stepF at ok
  rw [forceNat_eq] at ok
  have m := Nat.div_add_mod (d*U) (2*P)
  have lt := Nat.mod_lt (d*U) (show 0 < 2*P by decide +kernel)
  have m' : (((2*P)*(d*U/(2*P)) + d*U%(2*P) : Nat) : Int) = ((d*U : Nat) : Int) := congrArg _ m
  push_cast at m'
  cases c : and (Nat.ble 1 (Nat.mod (Nat.mul d U) (2*P))) (Nat.ble (Nat.mod (Nat.mul d U) (2*P)) P) with
  | true =>
    rw [c, Bool.cond_true] at ok
    refine ⟨d, _, ((d*U/(2*P) : Nat) : Int), ok, ?_⟩
    change ((d*U%(2*P) : Nat) : Int) = _
    push_cast
    rw [Int.mul_comm _ (2*(P:Int))]
    omega
  | false =>
    rw [c, Bool.cond_false, forceInt_eq, forceNat_eq] at ok
    refine ⟨_, _, -((d*U/(2*P) : Nat) : Int) - 1, ok, ?_⟩
    rw [Int.negOfNat_eq]
    change ((2*P - d*U%(2*P) : Nat) : Int) = _
    rw [Int.ofNat_sub (Nat.le_of_lt lt)]
    push_cast
    have : (-((d:Int)*U/(2*P)) - 1)*(2*(P:Int)) = -((2*P)*((d:Int)*U/(2*P))) - 2*P := by grind
    rw [this, Int.neg_mul, Int.ofNat_eq_natCast]
    omega

end AsIf.Tanf
