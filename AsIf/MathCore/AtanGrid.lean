import AsIf.MathCore.AlgTools

/-!
The sweeps of the functions `κ*arctan(x)`. The arctangent is computed with integers in units of
`2^-128`: a table of `arctan(k/8)` and a few terms of the series. For every block of inputs, a Taylor
cubic around its start stays away from the midpoints, except at listed inputs.
-/

namespace AsIf.Atan
open Packed Sweep Alg

set_option exponentiation.threshold 1100

/-! ### The arctangent of a fraction -/

/-- `2^128`. -/
def U : Nat := 340282366920938463463374607431768211456

theorem U_pos : 0 < U := by decide +kernel

/-- `arctan(k/8)` and `π/2`. -/
def steps : List Nat := [
  0, 42315811882812376351915516644790702559, 83361919333936566143630937862326224377,
  122083332861481885144902929376341860930, 157771105808028117754327952606648682114,
  190081497185523123745301769652711733064, 218972080416427138421184281367638027423,
  244605173685023686809798414603445879869, 267257146016241686964920093290467695825]
def halfPi : Nat := 534514292032483373929840186580935391650

/-- The coefficients `1/(2*j+1)` of the series. -/
def terms (n : Nat) : List Nat := (List.range n).map fun j => U/(2*j+1)

/-- `l_0 - v*(l_1 - v*(l_2 - ...))`. -/
def alt : List Nat → Nat → Nat
  | [], _ => 0
  | c::l, v => c - v*alt l v/U

/-- The arctangent of the small number `u`. -/
def part (l : List Nat) (u : Nat) : Nat := u*alt l (u*u/U)/U

/-- The table index of `a/d`. -/
def near8 (a d : Nat) : Nat := (16*a+d)/(2*d)

/-- The arctangent of `a/d ≤ 1`. -/
def centre (l : List Nat) (a d : Nat) : Nat :=
  let k := near8 a d
  cond (Nat.ble (k*d) (8*a)) (steps.getD k 0 + part l ((8*a-k*d)*U/(8*d+k*a)))
    (steps.getD k 0 - part l ((k*d-8*a)*U/(8*d+k*a)))

/-- The arctangent of `a/d`. -/
def value (l : List Nat) (a d : Nat) : Nat :=
  cond (Nat.ble a d) (centre l a d) (halfPi - centre l d a)

/-! The same for the kernel. -/

def terms6 : List Nat := [
  340282366920938463463374607431768211456, 113427455640312821154458202477256070485,
  68056473384187692692674921486353642291, 48611766702991209066196372490252601636,
  37809151880104273718152734159085356828, 30934760629176223951215873402888019223]

theorem terms6_eq : terms6 = terms 6 := by decide +kernel

attribute [local irreducible] U steps halfPi terms terms6 value centre

noncomputable def altF (l : List Nat) (v : Nat) : Nat :=
  List.rec 0 (fun c _ ih => Nat.sub c (Nat.div (Nat.mul v ih) U)) l

theorem altF_eq (l : List Nat) (v : Nat) : altF l v = alt l v := by
  induction l with
  | nil => rfl
  | cons c l ih => unfold alt; rw [← ih]; unfold altF; generalize U = D; rfl

noncomputable def partF (l : List Nat) (u : Nat) : Nat :=
  forceNat (Nat.div (Nat.mul u u) U) fun v => Nat.div (Nat.mul u (altF l v)) U

theorem div_eq (a b : Nat) : Nat.div a b = a/b := rfl
theorem mod_eq (a b : Nat) : Nat.mod a b = a%b := rfl

theorem partF_eq (l : List Nat) (u : Nat) : partF l u = part l u := by
  unfold partF part
  simp only [forceNat_eq, altF_eq, Nat.mul_eq, div_eq]

/-- The two signs of the remaining angle. -/
theorem choose {α : Type} (b : Bool) (x y : Nat) (f : Nat → α) : cond b (f x) (f y) = f (cond b x y) := by
  cases b <;> rfl

noncomputable def centreF {α : Type} (l : List Nat) (a d : Nat) (f : Nat → α) : α :=
  forceNat (Nat.div (Nat.add (Nat.mul 16 a) d) (Nat.mul 2 d)) fun k =>
  forceNat (Nat.mul k d) fun kd => forceNat (Nat.mul 8 a) fun a8 =>
  forceNat (Nat.add (Nat.mul 8 d) (Nat.mul k a)) fun e =>
  cond (Nat.ble kd a8)
    (forceNat (Nat.div (Nat.mul (Nat.sub a8 kd) U) e) fun u =>
      forceNat (Nat.add (steps.getD k 0) (partF l u)) f)
    (forceNat (Nat.div (Nat.mul (Nat.sub kd a8) U) e) fun u =>
      forceNat (Nat.sub (steps.getD k 0) (partF l u)) f)

theorem centreF_eq {α : Type} (l : List Nat) (a d : Nat) (f : Nat → α) :
    centreF l a d f = f (centre l a d) := by
  unfold centreF centre near8
  simp only [forceNat_eq, partF_eq, Nat.mul_eq, div_eq, Nat.add_eq, Nat.sub_eq]
  exact choose _ _ _ f

noncomputable def valueF {α : Type} (l : List Nat) (a d : Nat) (f : Nat → α) : α :=
  cond (Nat.ble a d) (centreF l a d f) (centreF l d a fun c => forceNat (Nat.sub halfPi c) f)

theorem valueF_eq {α : Type} (l : List Nat) (a d : Nat) (f : Nat → α) :
    valueF l a d f = f (value l a d) := by
  unfold valueF value
  simp only [forceNat_eq, centreF_eq, Nat.sub_eq]
  exact choose _ _ _ f

/-! ### The Taylor cubic -/

/-- The cubic of `C*arctan(X*p/q)` in the number of the input. -/
structure Cubic (C p q X : Nat) (c0 c1 c2 c3 : Int) : Prop where
  c0 : c0 = (C*value (terms 6) (p*X) q/U : Nat)
  c1 : c1 = (C*p*q/(q*q + p*X*(p*X)) : Nat)
  c2 : c2 = -(C*p*q/(q*q + p*X*(p*X))*(p*(p*X))/(q*q + p*X*(p*X)) : Nat)
  c3 : c3 = ((C*p*q/(q*q + p*X*(p*X))*(p*(p*X))/(q*q + p*X*(p*X))*(p*(p*X))/(q*q + p*X*(p*X)) : Nat) : Int) -
    (C*p*q/(q*q + p*X*(p*X))*(p*p*(q*q))/(3*((q*q + p*X*(p*X))*(q*q + p*X*(p*X)))) : Nat)

/-- `c`, `s` and `r` are `C*p*q`, `q^2` and `p^2*q^2`. -/
noncomputable def coef (C p q c s r M X _g : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceNat (Nat.mul p X) fun a => forceNat (Nat.add s (Nat.mul a a)) fun S =>
  forceNat (Nat.mul p a) fun Y =>
  valueF terms6 a q fun v => forceNat (Nat.div (Nat.mul C v) U) fun c0 =>
  forceNat (Nat.div c S) fun c1 => forceNat (Nat.div (Nat.mul c1 Y) S) fun a2 =>
  forceNat (Nat.div (Nat.mul a2 Y) S) fun a3 =>
  forceNat (Nat.div (Nat.mul c1 r) (Nat.mul 3 (Nat.mul S S))) fun b3 =>
  f (Nat.mod c0 M) (Nat.mod c1 M) (Nat.mod (Nat.sub M (Nat.mod a2 M)) M)
    (Nat.mod (Nat.add a3 (Nat.sub M (Nat.mod b3 M))) M) 0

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

theorem coef_spec {C p q M X g : Nat} (hM : 0 < M) {f : Nat → Nat → Nat → Nat → Nat → Bool}
    (h : coef C p q (C*p*q) (q*q) (p*p*(q*q)) M X g f = true) :
    ∃ c0 c1 c2 c3 g', Cubic C p q X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  simp only [coef, forceNat_eq, valueF_eq, terms6_eq, Nat.mul_eq, div_eq, Nat.add_eq, Nat.sub_eq, mod_eq] at h
  have nat (n : Nat) : residue M n = n % M := by unfold residue; omega
  have neg (n : Nat) : residue M (-(n:Int)) = (M - n % M) % M := by
    have := residue_sub hM 0 n
    rwa [Int.natCast_zero, Int.zero_sub, Nat.zero_add] at this
  refine ⟨_, _, _, _, 0, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [nat, nat, neg, residue_sub hM]
  generalize terms 6 = l at h ⊢
  generalize U = D at h ⊢
  exact h

/-! ### The runs -/

/-- `x = m*p/q` for the exponent field `b` and the significand `m`. -/
def top (b : Nat) : Nat := cond (Nat.ble b 150) 1 (2^(b-150))
def bot (b : Nat) : Nat := cond (Nat.ble b 150) (2^(150-b)) 1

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

/-- The units of a run in those of `2^-200`. -/
def Run.unit (u : Run) : Nat := 2^(200-(26+3*u.k+u.h))

/-- `K` is `κ*2^200`. -/
def Run.const (K : Nat) (u : Run) : Nat := K/u.unit

noncomputable def Run.clear (K : Nat) (s : Moments) (u : Run) : Bool :=
  forceNat (u.const K) fun C => forceNat (top u.b) fun p => forceNat (bot u.b) fun q =>
  forceNat (C*p*q) fun c => forceNat (q*q) fun qq => forceNat (p*p*qq) fun r =>
  sweep s (28+6*u.k) u.k (26+3*u.k) u.D (coef C p q c qq r) u.n u.X 0 u.skip

/-- What the sweep says about one significand. -/
theorem run_cubic {K : Nat} {u : Run} (clear : u.clear K (moments (28+6*u.k) u.k) = true) {m : Nat}
    (lo : u.X ≤ m) (hi : m < u.X + u.n*2^u.k) (hl : m ∉ u.skip) :
    ∃ Z c0 c1 c2 c3, u.X ≤ Z ∧ Z ≤ m ∧ m < Z + 2^u.k ∧ Cubic (u.const K) (top u.b) (bot u.b) Z c0 c1 c2 c3 ∧
      ∀ z : Int, z % 2 = 1 → u.D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)).natAbs := by
  simp only [Run.clear, forceNat_eq] at clear
  exact sweep_sound (moments_of _ _) (fun X g f h => coef_spec (X := X) (g := g) (f := f)
    (Nat.two_pow_pos _) h) clear lo hi hl

/-- The distance from the midpoints that a run gives, in units of `2^-200`. -/
def Run.slack (u : Run) : Nat := 3*powers (2^u.k) + u.E + 8
def Run.margin (u : Run) : Nat := (u.D - u.slack)*u.unit

/-- `κ*arctan(x)` in units of `2^-200`. -/
def exact (K b m : Nat) : Nat := K*value (terms 12) (top b*m) (bot b)/U

/-- A bound for the error of the double-word arctangent on significands from `lo` up to `hi`, in
units of `2^-200`. -/
def errAt (b lo hi : Nat) : Nat :=
  cond (Nat.blt b 123) (41*hi*2^(b+1)) (cond (Nat.blt b 127) (11*2^151 + 20*hi*2^(b+1))
    (11*2^153 + 15*2^303/(2^b*lo) + 1))

/-- The sizes of a run: the rest of the Taylor series, the rest of the arctangent series, the
binade of the results. -/
def Run.ok (K : Nat) (u : Run) : Bool :=
  let B := 2^u.k; let C := u.const K; let p := top u.b; let q := bot u.b
  let S := q*q + p*u.X*(p*u.X); let Z := u.X + u.n*B
  Nat.ble (26+3*u.k+u.h) 200 && Nat.ble (2^23) u.X && Nat.ble u.X u.lo && Nat.ble u.hi Z &&
  Nat.ble (C*(p*B)^4*(p*Z)*q*(5*S^2) + C*(p*B)^5*q^5) (u.E*(5*S^5)) &&
  Nat.ble 1 C && Nat.ble C (2^118) && Nat.ble u.E C && Nat.ble u.E (2^90) && Nat.ble (powers B) (2^43) &&
  (Nat.ble C (13*2^52*powers B) || Nat.ble (C*(p*Z)) (13*2^48*powers B*q)) &&
  Nat.ble (4*u.margin) (2^(200-u.h)) && Nat.ble u.slack u.D && Nat.ble 24 u.h && Nat.ble u.h 150 &&
  Nat.ble (2^24*2^(200-u.h)) (exact K u.b u.lo + 2^120) &&
  Nat.ble (exact K u.b (u.hi-1) + 2^110) (2^25*2^(200-u.h))

end AsIf.Atan
