import Init

/-!
A strip certificate excludes hard reciprocal-square-root midpoints.
Write Y = 2j + 1 and suppose t = d·s. The tests bound 2qs + pY
strictly between K = 2k + p and K + 2, which would force the integer
qs + pj strictly between k and k + 1.

For the binary32 filter one can take M = 2^24, C = 4M³ and E = 300M
or 600M. The proof treats all these parameters as natural numbers.
It concerns the exact midpoint inequalities alone.
-/

namespace AsIf.MidpointStrip

/-- The strict gap test |t·(2j+1)² − C| < E, written without subtraction. -/
def Hard (C E j t : Nat) : Prop :=
  C < t*(2*j+1)^2 + E ∧ t*(2*j+1)^2 < C + E

theorem hard_iff (C E j t : Nat) :
    Hard C E j t ↔
    let v := t*(2*j+1)*(2*j+1)
    (if v < C then C - v else v - C) < E := by
  simp only [Hard, Nat.pow_two, ← Nat.mul_assoc]
  split <;> omega

/-- The integer gap from `RootError.midpoint_gap_iff` with i = 2j+1
and input x = A·2⁻²³. Doubling both sides gives the strip scale
t = 2A and C = 4M³, where M = 2²⁴. -/
theorem hard_binary32_iff (A j radius : Nat) :
    Hard (4*(2^24)^3) (4*radius*2^24) j (2*A) ↔
    let v := A*(2*j+1)*(2*j+1)
    (if v < 2^73 then 2^73 - v else v - 2^73) < 2*radius*2^24 := by
  rw [← hard_iff]
  unfold Hard
  rw [Nat.mul_assoc 2 A, Nat.mul_assoc 4 radius, Nat.mul_assoc 2 radius]
  omega

/-- Check the strip k < qs + pj < k + 1 on the interval [a,b).
For R(X,Y) = (X − pY)Y² the two endpoint tests give lower bounds
on d·R(K+2,Y). The last disjunction bounds d·R(K,Y) from above
using the left endpoint, the right endpoint or the global maximum.
All tests move negative terms to the other side of the inequality. -/
def check (C E d a b p q k : Nat) : Bool :=
  let A := 2*a+1
  let B := 2*b-1
  let K := 2*k+p
  let above := fun Y => Nat.ble (2*q*(C+E) + d*p*Y^3) (d*(K+2)*Y^2)
  let below := fun Y => Nat.ble (d*K*Y^2 + 2*q*E) (2*q*C + d*p*Y^3)
  Nat.blt 0 p && Nat.blt 0 q && above A && above B &&
    ((Nat.ble (2*K) (3*p*A) && below A) || (Nat.ble (3*p*B) (2*K) && below B) ||
       Nat.ble (4*d*K^3 + 54*q*p^2*E) (54*q*p^2*C))

/- On either side of 3pY = 2X, compare the cubic at two points.
With v = u + s, twice the difference is the slope bound times
s(v+u), plus a nonnegative multiple of s². -/
private theorem rising {u v p X : Nat} (uv : u ≤ v) (bound : 3*p*v ≤ 2*X) :
    X*u^2 + p*v^3 ≤ X*v^2 + p*u^3 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le uv
  have h := Nat.mul_le_mul_right (s*(u+s+u)) bound
  grind

private theorem falling {u v p X : Nat} (uv : u ≤ v) (bound : 2*X ≤ 3*p*u) :
    X*v^2 + p*u^3 ≤ X*u^2 + p*v^3 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le uv
  have h := Nat.mul_le_mul_right (s*(u+s+u)) bound
  grind

/-- 4X³ − 27p²R(X,Y) factors as (2X − 3pY)²(X + 3pY). -/
private theorem peak (p X Y : Nat) :
    27*p^2*(X*Y^2) ≤ 4*X^3 + 27*p^2*(p*Y^3) := by
  have hs : ∀ a b : Nat, 2*a*b ≤ a^2 + b^2 := by
    intro a b
    rcases Nat.le_total a b with l | l <;>
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le l <;> grind
  have h := Nat.mul_le_mul_right (X+3*p*Y) (hs (2*X) (3*p*Y))
  grind

private theorem minimum {d p X A B Y L : Nat} (lo : A ≤ Y) (hi : Y ≤ B)
    (left : L + d*p*A^3 ≤ d*X*A^2) (right : L + d*p*B^3 ≤ d*X*B^2) :
    L + d*p*Y^3 ≤ d*X*Y^2 := by
  rcases Nat.le_total (3*p*Y) (2*X) with l | l
  · have h := Nat.mul_le_mul_left d (rising lo l)
    grind
  · have h := Nat.mul_le_mul_left d (falling hi l)
    grind

private theorem maximum {C E d p q K A B Y : Nat} (lo : A ≤ Y) (hi : Y ≤ B)
    (hp : 0 < p)
    (test : (2*K ≤ 3*p*A ∧ d*K*A^2 + 2*q*E ≤ 2*q*C + d*p*A^3) ∨
            (3*p*B ≤ 2*K ∧ d*K*B^2 + 2*q*E ≤ 2*q*C + d*p*B^3) ∨
            4*d*K^3 + 54*q*p^2*E ≤ 54*q*p^2*C) :
    d*K*Y^2 + 2*q*E ≤ 2*q*C + d*p*Y^3 := by
  rcases test with ⟨l, _⟩ | ⟨l, _⟩ | _
  · have h := Nat.mul_le_mul_left d (falling lo l)
    grind
  · have h := Nat.mul_le_mul_left d (rising hi l)
    grind
  · have h := Nat.mul_le_mul_left d (peak p K Y)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 27*p^2 from Nat.mul_pos (by decide) (Nat.pow_pos hp))
    grind

private theorem between {C E d p q K Y s : Nat} (hq : 0 < q)
    (above : 2*q*(C+E) + d*p*Y^3 ≤ d*(K+2)*Y^2)
    (below : d*K*Y^2 + 2*q*E ≤ 2*q*C + d*p*Y^3)
    (gap : C < d*s*Y^2 + E ∧ d*s*Y^2 < C+E) :
    K < 2*q*s + p*Y ∧ 2*q*s + p*Y < K + 2 := by
  have pos : 0 < 2*q := by omega
  constructor
  · have h := Nat.mul_lt_mul_of_pos_left gap.1 pos
    apply Nat.lt_of_mul_lt_mul_left (a := d*Y^2)
    grind
  · have h := Nat.mul_lt_mul_of_pos_left gap.2 pos
    apply Nat.lt_of_mul_lt_mul_left (a := d*Y^2)
    grind

/-- An accepted strip excludes every hard pair with j in [a,b) and t
a multiple of d. Neither t nor j needs any additional range bound. -/
theorem sound {C E d a b p q k j t : Nat}
    (ok : check C E d a b p q k = true) (lo : a ≤ j) (hi : j < b) (dvd : d ∣ t) :
    ¬ Hard C E j t := by
  unfold check at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, and_assoc, or_assoc] at ok
  obtain ⟨hp, hq, left, right, test⟩ := ok
  obtain ⟨s, rfl⟩ := dvd
  have hlo : 2*a+1 ≤ 2*j+1 := by omega
  have hhi : 2*j+1 ≤ 2*b-1 := by omega
  intro gap
  have h := between hq (minimum hlo hhi left right) (maximum hlo hhi hp test) gap
  rw [show 2*q*s + p*(2*j+1) = 2*(q*s+p*j)+p by grind] at h
  omega

/- Binary32 examples exercise each branch of the upper bound.
The last interval starts at the hard midpoint with t = 4M − 8. -/
section Examples
local notation "M" => (2^24 : Nat)

example : check (4*M^3) (300*M) 4 8388864 8389120 4 1 50331646 = true := by decide +kernel
example : check (4*M^3) (600*M) 2 11902464 11902720 14 5 249969201 = true := by decide +kernel
example : check (4*M^3) (600*M) 4 8406016 8406272 159 40 2004868470 = true := by decide +kernel
example (p q k : Nat) : check (4*M^3) (300*M) 4 (M/2) 8388864 p q k = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact sound ok (j := M/2) (t := 4*M-8) (Nat.le_refl _) (by decide) (by decide)
    (by unfold Hard; decide +kernel)

end Examples

end AsIf.MidpointStrip
