import AsIf.MathCore.AlgTools
import AsIf.MathCore.SinpiTiny

/-!
The sweeps of `cauchy_pdff`. For a word with exponent field `b` and significand `m`, the result times
`4^(b-127)` is `num/(pi*(c + m^2))`. Its Taylor cubic at the start of each block stays away from the
midpoints, except at listed inputs.
-/

namespace AsIf.Cauchy
open Packed Sweep Alg

set_option exponentiation.threshold 1100

/-- `2^200/pi`. -/
def invPi : Nat := 2^300/Sincos.pi100.toNat

/-- `|x| = m*2^(b-150)`. Beyond `b = 150` the constant 1 is below the margin. -/
def baseOf (b : Nat) : Nat := cond (Nat.ble b 150) (4^(150-b)) 0
def numOf (b : Nat) : Nat := cond (Nat.ble b 127) (4^(150-b)) (4^23)

/-- The Taylor cubic of `N/(c + x^2)` at `X`, for a block of `B` integers. The rest of the series is
at most `E`; `B4` is `B^4`. -/
noncomputable def coef (N c B B4 E M X _g : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceNat (Nat.add c (Nat.mul X X)) fun S => forceNat (Nat.mul 2 X) fun T =>
  forceNat (Nat.div N S) fun q0 => forceNat (Nat.div (Nat.mul T q0) S) fun q1 =>
  forceNat (Nat.div (Nat.mul T q1) S) fun a2 => forceNat (Nat.div q0 S) fun b2 =>
  forceNat (Nat.div (Nat.mul T a2) S) fun a3 =>
  forceNat (Nat.div (Nat.add q1 (Nat.mul T b2)) S) fun b3 =>
  cond (Nat.ble (Nat.mul B4 (Nat.add (Nat.mul (Nat.add T B) (Nat.add (Nat.sub a3 b3) (Nat.sub b3 a3)))
    (Nat.add (Nat.sub a2 b2) (Nat.sub b2 a2)))) (Nat.mul E S))
  (f (Nat.mod q0 M) (Nat.mod (Nat.sub M (Nat.mod q1 M)) M)
    (Nat.mod (Nat.add a2 (Nat.sub M (Nat.mod b2 M))) M)
    (Nat.mod (Nat.add b3 (Nat.sub M (Nat.mod a3 M))) M) 0) false

/-- The cubic is within `powers B + E` of the quotient. -/
def Good (N c B E X : Nat) (c0 c1 c2 c3 : Int) : Prop := 0 < c + X*X → ∀ i < B,
  (cubicAt c0 c1 c2 c3 i*((c + (X+i)*(X+i) : Nat) : Int) - N).natAbs ≤ (powers B + E)*(c + (X+i)*(X+i))

theorem residue_sub {M : Nat} (h : 0 < M) (a b : Nat) :
    residue M ((a:Int) - b) = (a + (M - b % M)) % M := by
  apply Int.ofNat.inj
  change ((residue M ((a:Int) - b) : Nat) : Int) = (((a + (M - b % M)) % M : Nat) : Int)
  rw [residue_cast h, Int.natCast_emod, Int.natCast_add, Int.natCast_sub (Nat.le_of_lt (Nat.mod_lt b h))]
  have e : (a:Int) + (M - ((b % M : Nat) : Int)) = (a:Int) - b + M*(1 + ((b/M : Nat) : Int)) := by
    have := Nat.div_add_mod b M
    have : (M:Int)*((b/M : Nat) : Int) + ((b%M : Nat) : Int) = b := by exact_mod_cast this
    rw [Int.mul_add]
    omega
  rw [e, Int.add_mul_emod_self_left]

theorem absorb {x S n : Int} (n0 : 0 ≤ n) (lo : -S ≤ x) (hi : x ≤ S) : -(S*n) ≤ x*n ∧ x*n ≤ S*n := by
  have h1 := Int.mul_le_mul_of_nonneg_right lo n0
  have h2 := Int.mul_le_mul_of_nonneg_right hi n0
  rw [Int.neg_mul] at h1
  exact ⟨h1, h2⟩

/-- The cubic times the denominator, with the remainders of the six divisions. -/
theorem cubic_identity {N S T q0 q1 a2 b2 a3 b3 r0 r1 s2 t2 s3 t3 i : Int} (h0 : S*q0 + r0 = N)
    (h1 : S*q1 + r1 = T*q0) (h2 : S*a2 + s2 = T*q1) (h3 : S*b2 + t2 = q0)
    (h4 : S*a3 + s3 = T*a2) (h5 : S*b3 + t3 = q1 + T*b2) :
    (q0 + -q1*i + (a2-b2)*(i*i) + (b3-a3)*(i*i*i))*(S + T*i + i*i) - N =
      -r0*1 + r1*i + (t2-s2)*(i*i) + (s3-t3)*(i*i*i) + i*i*(i*i)*((T+i)*(b3-a3) + (a2-b2)) := by
  obtain rfl : r0 = N - S*q0 := by omega
  obtain rfl : r1 = T*q0 - S*q1 := by omega
  obtain rfl : s2 = T*q1 - S*a2 := by omega
  obtain rfl : t2 = q0 - S*b2 := by omega
  obtain rfl : s3 = T*a2 - S*a3 := by omega
  obtain rfl : t3 = q1 + T*b2 - S*b3 := by omega
  clear h0 h1 h2 h3 h4 h5
  grind

/-- The bound for the five terms of the remainder. -/
theorem cubic_bound {N c X B E q0 q1 a2 b2 a3 b3 : Nat} (pos : 0 < c + X*X)
    (h0 : q0 = N/(c+X*X)) (h1 : q1 = 2*X*q0/(c+X*X)) (h2 : a2 = 2*X*q1/(c+X*X))
    (h3 : b2 = q0/(c+X*X)) (h4 : a3 = 2*X*a2/(c+X*X)) (h5 : b3 = (q1 + 2*X*b2)/(c+X*X))
    (tail : B*B*(B*B)*((2*X+B)*(a3-b3+(b3-a3)) + (a2-b2+(b2-a2))) ≤ E*(c+X*X)) {i : Nat} (hi : i < B) :
    (cubicAt q0 (-(q1:Int)) ((a2:Int)-b2) ((b3:Int)-a3) i*((c + (X+i)*(X+i) : Nat) : Int) - N).natAbs ≤
      (powers B + E)*(c + (X+i)*(X+i)) := by
  have d (n : Nat) : ((c+X*X : Nat) : Int)*((n/(c+X*X) : Nat) : Int) + ((n % (c+X*X) : Nat) : Int) = n := by
    exact_mod_cast Nat.div_add_mod n (c+X*X)
  have l (n : Nat) : n % (c+X*X) < c+X*X := Nat.mod_lt _ pos
  have d0 := d N
  have d1 := d (2*X*q0)
  have d2 := d (2*X*q1)
  have d3 := d q0
  have d4 := d (2*X*a2)
  have d5 := d (q1 + 2*X*b2)
  have l0 := l N
  have l1 := l (2*X*q0)
  have l2 := l (2*X*q1)
  have l3 := l q0
  have l4 := l (2*X*a2)
  have l5 := l (q1 + 2*X*b2)
  rw [← h0] at d0
  rw [← h1] at d1
  rw [← h2] at d2
  rw [← h3] at d3
  rw [← h4] at d4
  rw [← h5] at d5
  clear h0 h1 h2 h3 h4 h5 d l
  generalize N % (c+X*X) = r0 at *
  generalize 2*X*q0 % (c+X*X) = r1 at *
  generalize 2*X*q1 % (c+X*X) = s2 at *
  generalize q0 % (c+X*X) = t2 at *
  generalize 2*X*a2 % (c+X*X) = s3 at *
  generalize (q1 + 2*X*b2) % (c+X*X) = t3 at *
  rw [Int.natCast_mul (2*X)] at d1 d2 d4
  rw [Int.natCast_add q1, Int.natCast_mul (2*X)] at d5
  have key := cubic_identity (i := (i:Int)) d0 d1 d2 d3 d4 d5
  have e : ((c + (X+i)*(X+i) : Nat) : Int) = ((c+X*X : Nat) : Int) + ((2*X : Nat) : Int)*i + i*i := by
    push_cast; grind
  have grow : c + X*X ≤ c + (X+i)*(X+i) := by
    have := Nat.mul_le_mul (Nat.le_add_right X i) (Nat.le_add_right X i)
    omega
  unfold cubicAt
  rw [← e] at key
  rw [key]
  clear key e d0 d1 d2 d3 d4 d5
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ grow)
  generalize c + X*X = S at *
  have big : (i:Int)*i*(i*i) = ((i*i*(i*i) : Nat) : Int) := by push_cast; rfl
  have last : ((i:Int)*i*(i*i)*((((2*X : Nat) : Int)+i)*((b3:Int)-a3) + ((a2:Int)-b2))).natAbs ≤ E*S := by
    refine Nat.le_trans ?_ tail
    rw [big, Int.natAbs_mul, Int.natAbs_natCast]
    have ii := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
    refine Nat.mul_le_mul (Nat.mul_le_mul ii ii) (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ ?_))
    · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
    · omega
  have a0 := absorb (x := -(r0:Int)) (S := S) (n := 1) (by decide) (by omega) (by omega)
  have a1 := absorb (x := (r1:Int)) (S := S) (n := i) (by omega) (by omega) (by omega)
  have a2' := absorb (x := (t2:Int)-s2) (S := S) (n := (i:Int)*i) (by exact_mod_cast Nat.zero_le _) (by omega) (by omega)
  have a3' := absorb (x := (s3:Int)-t3) (S := S) (n := (i:Int)*i*i) (by exact_mod_cast Nat.zero_le _) (by omega) (by omega)
  have p2 := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
  have p3 := Nat.mul_le_mul p2 (Nat.le_of_lt hi)
  have q1 := Nat.mul_le_mul_left S (Nat.le_of_lt hi)
  have q2 := Nat.mul_le_mul_left S p2
  have q3 := Nat.mul_le_mul_left S p3
  have total : (powers B + E)*S = S*1 + S*B + S*(B*B) + S*(B*B*B) + E*S := by unfold powers; grind
  rw [total]
  have c1 : (S:Int)*i = ((S*i : Nat) : Int) := by push_cast; rfl
  have c2 : (S:Int)*((i:Int)*i) = ((S*(i*i) : Nat) : Int) := by push_cast; rfl
  have c3 : (S:Int)*((i:Int)*i*i) = ((S*(i*i*i) : Nat) : Int) := by push_cast; rfl
  rw [c1] at a1
  rw [c2] at a2'
  rw [c3] at a3'
  generalize (i:Int)*i*(i*i)*((((2*X : Nat) : Int)+i)*((b3:Int)-a3) + ((a2:Int)-b2)) = Z at *
  generalize S*(i*i*i) = A3 at *
  generalize S*(i*i) = A2 at *
  generalize S*i = A1 at *
  generalize S*(B*B*B) = B3 at *
  generalize S*(B*B) = B2 at *
  generalize S*B = B1 at *
  generalize ((s3:Int)-t3)*((i:Int)*i*i) = X3 at *
  generalize ((t2:Int)-s2)*((i:Int)*i) = X2 at *
  generalize (r1:Int)*i = X1 at *
  omega

theorem coef_spec {N c B E M X g : Nat} (hM : 0 < M) {f : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : coef N c B (B*B*(B*B)) E M X g f = true) : ∃ c0 c1 c2 c3 g', Good N c B E X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  simp only [coef, forceNat_eq] at h
  change cond (Nat.ble (B*B*(B*B)*((2*X+B)*(2*X*(2*X*(2*X*(N/(c+X*X))/(c+X*X))/(c+X*X))/(c+X*X) -
    (2*X*(N/(c+X*X))/(c+X*X) + 2*X*(N/(c+X*X)/(c+X*X)))/(c+X*X) + ((2*X*(N/(c+X*X))/(c+X*X) +
    2*X*(N/(c+X*X)/(c+X*X)))/(c+X*X) - 2*X*(2*X*(2*X*(N/(c+X*X))/(c+X*X))/(c+X*X))/(c+X*X))) +
    (2*X*(2*X*(N/(c+X*X))/(c+X*X))/(c+X*X) - N/(c+X*X)/(c+X*X) + (N/(c+X*X)/(c+X*X) -
    2*X*(2*X*(N/(c+X*X))/(c+X*X))/(c+X*X))))) (E*(c+X*X))) (f (N/(c+X*X) % M)
    ((M - 2*X*(N/(c+X*X))/(c+X*X) % M) % M)
    ((2*X*(2*X*(N/(c+X*X))/(c+X*X))/(c+X*X) + (M - N/(c+X*X)/(c+X*X) % M)) % M)
    (((2*X*(N/(c+X*X))/(c+X*X) + 2*X*(N/(c+X*X)/(c+X*X)))/(c+X*X) +
      (M - 2*X*(2*X*(2*X*(N/(c+X*X))/(c+X*X))/(c+X*X))/(c+X*X) % M)) % M) 0) false = true at h
  have nat (n : Nat) : residue M n = n % M := by unfold residue; omega
  have neg (n : Nat) : residue M (-(n:Int)) = (M - n % M) % M := by
    have := residue_sub hM 0 n
    rwa [Int.natCast_zero, Int.zero_sub, Nat.zero_add] at this
  cases t : (Nat.ble _ (E*(c+X*X)) : Bool) with
  | false => rw [t, Bool.cond_false] at h; cases h
  | true =>
    rw [t, Bool.cond_true] at h
    refine ⟨_, _, _, _, 0, fun pos i hi => cubic_bound pos rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true t) hi, ?_⟩
    rw [nat, neg, residue_sub hM, residue_sub hM]
    exact h

/-! The exact result and the runs. -/

/-- The result times `2^(2*(b-127))`, in units of `2^-200`. -/
def exact (b m : Nat) : Nat := invPi*(4^150*2^(2*(b-127)))/(4^150 + m*m*4^b)

/-- The same with the constant of the sweeps. -/
def swept (b m : Nat) : Nat := invPi*numOf b/(baseOf b + m*m)

/-- The significands from `lo` up to `hi` in blocks of `2^k` from `X`. The midpoints are the odd
multiples of `2^-h`. In units of `2^-(26+3*k+h)`, the required distance is `D` and the rest of the
Taylor series is at most `E`. -/
structure Run where
  b : Nat
  h : Nat
  k : Nat
  X : Nat
  n : Nat
  lo : Nat
  hi : Nat
  D : Nat
  E : Nat
  skip : List Nat

noncomputable def Run.clear (s : Moments) (u : Run) : Bool :=
  forceNat (invPi/2^(200-(26+3*u.k+u.h))*numOf u.b) fun N => forceNat (baseOf u.b) fun c =>
  forceNat (2^u.k) fun B => forceNat (B*B*(B*B)) fun B4 =>
  sweep s (28+6*u.k) u.k (26+3*u.k) u.D (coef N c B B4 u.E) u.n u.X 0 u.skip

/-- The units of a run in those of `exact`. -/
def Run.unit (u : Run) : Nat := 2^(200-(26+3*u.k+u.h))

/-- The distance from the midpoints that the run gives for `swept`. -/
def Run.margin (u : Run) : Nat := (u.D - powers (2^u.k) - u.E - 2)*u.unit

/-- From the cubic `C` in units of `w` to the quotient `P`. -/
theorem units_apart {C z : Int} {S n K k t w r P H D e : Nat} (near : (C*S - ((k*n : Nat) : Int)).natAbs ≤ e*S)
    (far : D ≤ (C - z*(H:Int)).natAbs) (d1 : w*k + t = K) (d2 : t < w) (d3 : S*P + r = K*n) (d4 : r < S)
    (S1 : n ≤ S) : (D - e - 2)*w ≤ ((P:Int) - z*((H*w : Nat) : Int)).natAbs := by
  have S0 : 0 < S := by omega
  have close : ((P:Int) - C*w).natAbs ≤ (e+2)*w := by
    have h1 : S*((P:Int) - C*w).natAbs ≤ S*((e+2)*w) := by
      have id : (S:Int)*((P:Int) - C*w) = -(w*(C*S - ((k*n : Nat) : Int))) + ((t*n : Nat) : Int) - r := by
        have : (S:Int)*P + r = (w*k+t)*n := by rw [← d1] at d3; exact_mod_cast d3
        push_cast
        grind
      have a : (S:Int).natAbs*((P:Int) - C*w).natAbs = _ := (Int.natAbs_mul _ _).symm
      rw [Int.natAbs_natCast, id] at a
      rw [a]
      have b1 : ((w:Int)*(C*S - ((k*n : Nat) : Int))).natAbs ≤ w*(e*S) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ near
      have b2 : t*n ≤ w*S := Nat.mul_le_mul (Nat.le_of_lt d2) S1
      have b3 : 1*S ≤ w*S := Nat.mul_le_mul_right _ (by omega)
      have e1 : S*((e+2)*w) = w*(e*S) + w*S + w*S := by grind
      rw [e1]
      generalize (w:Int)*(C*S - ((k*n : Nat) : Int)) = x at *
      omega
    exact Nat.le_of_mul_le_mul_left h1 S0
  have wide : w*D ≤ (C*w - z*((H*w : Nat) : Int)).natAbs := by
    have : C*w - z*((H*w : Nat) : Int) = w*(C - z*(H:Int)) := by push_cast; grind
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ far
  have e1 : (D-e-2)*w + (e+2)*w ≤ w*D ∨ D-e-2 = 0 := by
    by_cases h : e + 2 ≤ D
    · left; rw [← Nat.add_mul, show D-e-2+(e+2) = D by omega, Nat.mul_comm]; exact Nat.le_refl _
    · right; omega
  rcases e1 with e1 | z0
  · generalize C*w = X at *
    generalize z*((H*w : Nat) : Int) = Y at *
    omega
  · rw [z0, Nat.zero_mul]; exact Nat.zero_le _

/-- What the sweep says about one significand. -/
theorem run_far {u : Run} (clear : u.clear (moments (28+6*u.k) u.k) = true)
    (units : 26+3*u.k+u.h ≤ 200) (one : numOf u.b ≤ baseOf u.b + u.X*u.X) (pos : 0 < u.X)
    {m : Nat} (lo : u.X ≤ m) (hi : m < u.X + u.n*2^u.k) (hl : m ∉ u.skip) :
    ∀ z : Int, z % 2 = 1 → u.margin ≤ ((swept u.b m : Int) - z*((2^(200-u.h) : Nat) : Int)).natAbs := by
  simp only [Run.clear, forceNat_eq] at clear
  obtain ⟨Z, c0, c1, c2, c3, Z0, Z1, Z2, good, far⟩ := sweep_sound (moments_of _ _)
    (fun X g f h => coef_spec (X := X) (g := g) (f := f) (Nat.two_pow_pos _) h) clear lo hi hl
  intro z hz
  have near := good (by have := Nat.mul_le_mul pos pos; have := Nat.mul_le_mul Z0 Z0; omega) (m-Z) (by omega)
  have far := far z hz
  rw [show Z + (m-Z) = m by omega] at near
  have S1 : numOf u.b ≤ baseOf u.b + m*m := by have := Nat.mul_le_mul lo lo; omega
  have split : 2^(200-u.h) = 2^(26+3*u.k)*u.unit := by
    unfold Run.unit; rw [← Nat.pow_add]; congr 1; omega
  have d1 := Nat.div_add_mod invPi u.unit
  have d2 := Nat.mod_lt invPi (show 0 < u.unit from Nat.two_pow_pos _)
  have d3 := Nat.div_add_mod (invPi*numOf u.b) (baseOf u.b + m*m)
  have S0 : 0 < baseOf u.b + m*m := by
    have := Nat.mul_le_mul (show 1 ≤ m by omega) (show 1 ≤ m by omega); omega
  have d4 := Nat.mod_lt (invPi*numOf u.b) S0
  rw [split]
  unfold swept Run.margin
  change (_ - ((invPi/u.unit*numOf u.b : Nat) : Int)).natAbs ≤ _ at near
  rw [show u.D - powers (2^u.k) - u.E - 2 = u.D - (powers (2^u.k) + u.E) - 2 by omega]
  exact units_apart near far d1 d2 d3 d4 S1

theorem invPi_lt : invPi < 3*2^197 := by decide +kernel

theorem exact_low {b : Nat} (h : b ≤ 150) (m : Nat) : exact b m = swept b m := by
  have e : (4:Nat)^150 = 4^(150-b)*4^b := by rw [← Nat.pow_add]; congr 1; omega
  have n : 4^150*2^(2*(b-127)) = numOf b*4^b := by
    unfold numOf
    rcases Nat.lt_or_ge 127 b with g | g
    · have p1 := Nat.pow_add 4 150 (b-127)
      have p2 := Nat.pow_add 4 23 b
      rw [show Nat.ble b 127 = false from Bool.eq_false_iff.mpr fun t => by
        have := Nat.le_of_ble_eq_true t; omega, Bool.cond_false, Nat.pow_mul 2 2,
        show (2:Nat)^2 = 4 from rfl, ← p1, ← p2, show 150+(b-127) = 23+b by omega]
    · rw [show Nat.ble b 127 = true from Nat.ble_eq_true_of_le g, Bool.cond_true,
        show b-127 = 0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      exact e
  have d : 4^150 + m*m*4^b = (baseOf b + m*m)*4^b := by
    unfold baseOf
    rw [show Nat.ble b 150 = true from Nat.ble_eq_true_of_le h, Bool.cond_true, Nat.add_mul, ← e]
  unfold exact swept
  rw [n, d, ← Nat.mul_assoc]
  exact Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))

/-- Dropping the constant 1 beyond `b = 150`. -/
theorem quotient_gap {A M Q T : Nat} (M0 : 0 < M) (Q0 : 0 < Q) (big : A + M ≤ T*(M*M*Q)) :
    A*Q/(1+M*Q) ≤ A/M ∧ A/M ≤ A*Q/(1+M*Q) + T := by
  constructor
  · rw [Nat.le_div_iff_mul_le M0]
    have h := Nat.div_mul_le_self (A*Q) (1+M*Q)
    generalize A*Q/(1+M*Q) = p at *
    have : p*M*Q ≤ A*Q := by
      have : p*(1+M*Q) = p + p*M*Q := by grind
      omega
    exact Nat.le_of_mul_le_mul_right this Q0
  · have h := Nat.div_add_mod (A*Q) (1+M*Q)
    have l := Nat.mod_lt (A*Q) (show 0 < 1+M*Q by omega)
    generalize A*Q % (1+M*Q) = r at *
    have small := Nat.div_mul_le_self A M
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul M0]
    have up : A*Q/(1+M*Q) ≤ A*Q/(M*Q) := Nat.div_le_div_left (by omega) (Nat.mul_pos M0 Q0)
    rw [Nat.mul_div_mul_right _ _ Q0] at up
    generalize A*Q/(1+M*Q) = p at *
    apply Nat.lt_of_mul_lt_mul_right (a := Q)
    have e1 : (1+M*Q)*p = p + p*M*Q := by grind
    have e2 : (p+T).succ*M*Q = p*M*Q + T*(M*Q) + M*Q := by rw [Nat.succ_eq_add_one]; grind
    have tail : p < T*(M*Q) := by
      apply Nat.lt_of_mul_lt_mul_right (a := M)
      have := Nat.mul_le_mul_right M up
      have e3 : T*(M*Q)*M = T*(M*M*Q) := by grind
      omega
    omega

theorem exact_high {b m : Nat} (h : 150 < b) (lo : 2^23 ≤ m) :
    exact b m ≤ swept b m ∧ swept b m ≤ exact b m + 2^151 := by
  have e := Nat.pow_add 4 150 (b-150)
  rw [show 150+(b-150) = b by omega] at e
  have n := Nat.pow_add 4 23 (b-150)
  rw [show 23+(b-150) = b-127 by omega, show 4 = 2^2 from rfl, ← Nat.pow_mul 2 2 (b-127)] at n
  have d : 4^150 + m*m*4^b = 4^150*(1 + m*m*4^(b-150)) := by rw [e]; grind
  have x : exact b m = invPi*4^23*4^(b-150)/(1 + m*m*4^(b-150)) := by
    unfold exact
    rw [d, n, show invPi*(4^150*(4^23*4^(b-150))) = 4^150*(invPi*4^23*4^(b-150)) by
      generalize 4^150 = y; generalize (4:Nat)^23 = z; grind]
    exact Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))
  have s : swept b m = invPi*4^23/(m*m) := by
    unfold swept numOf baseOf
    rw [show Nat.ble b 127 = false from Bool.eq_false_iff.mpr fun t => by
        have := Nat.le_of_ble_eq_true t; omega, show Nat.ble b 150 = false from
        Bool.eq_false_iff.mpr fun t => by have := Nat.le_of_ble_eq_true t; omega, Bool.cond_false,
        Bool.cond_false, Nat.zero_add]
  rw [x, s]
  have mm := Nat.mul_le_mul lo lo
  have q4 : 4^1 ≤ 4^(b-150) := Nat.pow_le_pow_right (by decide) (by omega)
  refine quotient_gap (by omega) (by omega) ?_
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul mm (Nat.le_refl (m*m))) q4
  have k := invPi_lt
  generalize 4^(b-150) = Q at *
  generalize m*m = M at *
  generalize invPi = K at *
  generalize M*M*Q = Y at *
  omega

theorem quotient_close {A N W P s c : Int} (W0 : 0 < W) (s1 : 1 ≤ s) (lo : P*W ≤ N) (hi : N < (P+1)*W)
    (h1 : A*W - s*N ≤ s*c*W) (h2 : -(s*c*W) ≤ A*W - s*N) : -((c+1)*s) ≤ A - P*s ∧ A - P*s ≤ (c+1)*s := by
  have a := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ s by omega)
  have b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hi) (show 0 ≤ s by omega)
  constructor
  · apply Int.le_of_mul_le_mul_right (a := W) _ W0
    have p := Int.mul_nonneg (show 0 ≤ s by omega) (Int.le_of_lt W0)
    grind
  · apply Int.le_of_mul_le_mul_right (a := W) _ W0
    grind

theorem scale_le {b m : Nat} (lo : 2^23 ≤ m) : 4^150*2^(2*(b-127)) ≤ 4^150 + m*m*4^b := by
  rcases Nat.lt_or_ge 127 b with g | g
  · have p1 := Nat.pow_add 4 150 (b-127)
    have p2 := Nat.pow_add 4 23 b
    rw [Nat.pow_mul 2 2, show (2:Nat)^2 = 4 from rfl, ← p1, show 150+(b-127) = 23+b by omega, p2]
    have := Nat.mul_le_mul_right (4^b) (Nat.mul_le_mul lo lo)
    generalize 4^150 = y
    omega
  · rw [show b-127 = 0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_add_right _ _

/-- From a rational bound to the integers that are compared with midpoints. -/
theorem close_of_rat {V s b m : Nat} (lo : 2^23 ≤ m)
    (h : Model.Within ((V:Rat)/2^149*(1 + (m:Rat)*m*4^b/4^150) - 2^s*((invPi:Rat)/2^200))
      (2^s*(71/2^72))) :
    (((V*2^(51+2*(b-127)) : Nat) : Int) - (exact b m : Int)*((2^s : Nat) : Int)).natAbs ≤ 2^135*2^s := by
  have W1 := scale_le (b := b) lo
  have lo' := Nat.div_mul_le_self (invPi*(4^150*2^(2*(b-127)))) (4^150 + m*m*4^b)
  have hi' := Nat.lt_div_mul_add (a := invPi*(4^150*2^(2*(b-127)))) (show 0 < 4^150 + m*m*4^b by
    have : 0 < 4^150 := by decide
    omega)
  change exact b m*(4^150 + m*m*4^b) ≤ _ at lo'
  change _ < exact b m*(4^150 + m*m*4^b) + _ at hi'
  rw [Nat.pow_add 2 51]
  have c1 : ((4^150 : Nat) : Rat) = 4^150 := by decide +kernel
  have c2 : (2:Rat)^149 = 2^149 := rfl
  have Q0 : 0 < 2^(2*(b-127)) := Nat.pow_pos (by decide)
  have s0 : 0 < 2^s := Nat.pow_pos (by decide)
  have e1 : (2:Rat)^s = ((2^s : Nat) : Rat) := by push_cast; rfl
  have e2 : (4:Rat)^b = ((4^b : Nat) : Rat) := by push_cast; rfl
  rw [e1, e2] at h
  generalize 2^(2*(b-127)) = Q at *
  generalize 2^s = t at *
  generalize 4^b = y at *
  generalize exact b m = P at *
  generalize invPi = K at *
  have Zp : 0 < 4^150 := by decide
  have Zr : (0:Rat) < 4^150 := by decide +kernel
  have F0 : (0:Rat) ≤ 2^200*4^150*(Q:Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt Zr)) (Rat.natCast_nonneg)
  have h1 := Rat.mul_le_mul_of_nonneg_right h.2 F0
  have h2 := Rat.mul_le_mul_of_nonneg_right h.1 F0
  rw [← c1] at h1 h2 Zr
  generalize 4^150 = Z at *
  have l : ((V:Rat)/2^149*(1 + (m:Rat)*m*(y:Rat)/(Z:Rat)) - (t:Rat)*((K:Rat)/2^200))*(2^200*(Z:Rat)*(Q:Rat)) =
      (((V*(2^51*Q)*(Z+m*m*y) : Nat) : Int) - ((t*(K*(Z*Q)) : Nat) : Int) : Int) := by
    have k : ((2^51 : Nat) : Rat) = 2^51 := by decide +kernel
    simp only [Rat.intCast_sub, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_add, k]
    have : (Z:Rat) ≠ 0 := by grind
    grind
  obtain ⟨c, hc, kc⟩ : ∃ c : Nat, c = 71*2^128 ∧ (c:Rat) = 71*2^128 := ⟨_, rfl, by decide +kernel⟩
  have r : (t:Rat)*(71/2^72)*(2^200*(Z:Rat)*(Q:Rat)) = (((t*c*(Z*Q) : Nat) : Int) : Rat) := by
    simp only [Rat.intCast_natCast, Rat.natCast_mul, kc]
    grind
  rw [l, r, Rat.intCast_le_intCast] at h1
  rw [Rat.neg_mul, l, r, ← Rat.intCast_neg, Rat.intCast_le_intCast] at h2
  have big := Nat.mul_le_mul_left (t*c) W1
  have q := quotient_close (A := ((V*(2^51*Q) : Nat) : Int)) (N := ((K*(Z*Q) : Nat) : Int))
    (W := ((Z+m*m*y : Nat) : Int)) (P := (P:Int)) (s := (t:Int)) (c := (c:Int)) (by omega) (by omega)
    (by exact_mod_cast lo') (by rw [Int.add_mul, Int.one_mul]; exact_mod_cast hi')
    (by simp only [← Int.natCast_mul]; omega) (by simp only [← Int.natCast_mul]; omega)
  have fin : (c+1)*t ≤ 2^135*t := Nat.mul_le_mul_right _ (by omega)
  have e3 : ((c:Int)+1)*t = (((c+1)*t : Nat) : Int) := by push_cast; rfl
  rw [e3] at q
  omega

end AsIf.Cauchy
