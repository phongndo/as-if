import AsIf.MathCore.AsinCell
import AsIf.MathCore.AlgTools

/-!
Taylor models in the kernel, for the gamma functions. A model is a polynomial in `v`, `|v| ≤ 1`, with
integer coefficients in units of `2^-P`, and a bound of its error in the same units. The functions pass
their results on, so that the kernel evaluates every number once.
-/

namespace AsIf.Stirling
open Packed Sweep Cell Poly EFT.Lane

variable {α : Type}

structure Model where
  c : List Int
  e : Nat

/-- `x + s*y`. -/
def axpy (s : Int) : List Int → List Int → List Int
  | x, [] => x
  | [], b::y => s*b :: axpy s [] y
  | a::x, b::y => (a + s*b) :: axpy s x y

noncomputable def axpyF (s : Int) : List Int → List Int → (List Int → α) → α
  | x, [], f => f x
  | [], b::y, f => forceInt (s*b) fun c => axpyF s [] y fun l => f (c::l)
  | a::x, b::y, f => forceInt (a + s*b) fun c => axpyF s x y fun l => f (c::l)

theorem axpyF_eq (s : Int) (x y : List Int) (f : List Int → α) : axpyF s x y f = f (axpy s x y) := by
  induction y generalizing x f with
  | nil => cases x <;> rfl
  | cons b y ih => cases x <;> simp only [axpyF, forceInt_eq, ih, axpy]

/-- The product of two polynomials. -/
def conv : List Int → List Int → List Int
  | [], _ => []
  | a::x, y => axpy a (0 :: conv x y) y

noncomputable def convF : List Int → List Int → (List Int → α) → α
  | [], _, f => f []
  | a::x, y, f => convF x y fun r => axpyF a (0::r) y f

theorem convF_eq (x y : List Int) (f : List Int → α) : convF x y f = f (conv x y) := by
  induction x generalizing f with
  | nil => rfl
  | cons a x ih => simp only [convF, ih, axpyF_eq, conv]

/-- The sum of the absolute values. -/
def norm : List Int → Nat
  | [] => 0
  | a::l => a.natAbs + norm l

noncomputable def normF : List Int → Nat → (Nat → α) → α
  | [], s, f => f s
  | a::l, s, f => forceNat (s + a.natAbs) fun s => normF l s f

theorem normF_eq (l : List Int) (s : Nat) (f : Nat → α) : normF l s f = f (s + norm l) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [normF, forceNat_eq, ih, norm, Nat.add_assoc]

/-- The first `n` coefficients in units of `M`. -/
def trim (M : Nat) : Nat → List Int → List Int
  | _, [] => []
  | 0, _ => []
  | n+1, a::l => a/(M:Int) :: trim M n l

/-- `trim`, and the sum of what follows. -/
noncomputable def trimF (M : Nat) : Nat → List Int → (List Int → Nat → α) → α
  | _, [], f => f [] 0
  | 0, a::l, f => normF (a::l) 0 (f [])
  | n+1, a::l, f => forceInt (a/(M:Int)) fun a => trimF M n l fun r s => f (a::r) s

theorem trimF_eq (M n : Nat) (l : List Int) (f : List Int → Nat → α) :
    trimF M n l f = f (trim M n l) (norm (l.drop n)) := by
  induction l generalizing n f with
  | nil => cases n <;> rfl
  | cons a l ih =>
    cases n with
    | zero => simp only [trimF, normF_eq, Nat.zero_add]; rfl
    | succ n => simp only [trimF, forceInt_eq, ih, trim, List.drop_succ_cons]

/-! The operations. `M` is `2^P`, and `K` coefficients are kept. -/

variable (M K : Nat)

def Model.add (a b : Model) : Model := ⟨axpy 1 a.c b.c, a.e + b.e⟩
noncomputable def addF (a b : Model) (f : Model → α) : α :=
  axpyF 1 a.c b.c fun c => forceNat (a.e + b.e) fun e => f ⟨c, e⟩
theorem addF_eq (a b : Model) (f : Model → α) : addF a b f = f (a.add b) := by
  simp only [addF, axpyF_eq, forceNat_eq, Model.add]

/-- `a + s*b` for an integer `s`. -/
def Model.axpy (a : Model) (s : Int) (b : Model) : Model := ⟨Stirling.axpy s a.c b.c, a.e + s.natAbs*b.e⟩
noncomputable def modelAxpyF (a : Model) (s : Int) (b : Model) (f : Model → α) : α :=
  axpyF s a.c b.c fun c => forceNat (a.e + s.natAbs*b.e) fun e => f ⟨c, e⟩
theorem modelAxpyF_eq (a : Model) (s : Int) (b : Model) (f : Model → α) : modelAxpyF a s b f = f (a.axpy s b) := by
  simp only [modelAxpyF, axpyF_eq, forceNat_eq, Model.axpy]

def Model.mul (a b : Model) : Model :=
  ⟨trim M K (conv a.c b.c), (norm a.c*b.e + norm b.c*a.e + a.e*b.e + norm ((conv a.c b.c).drop K))/M + K + 2⟩
noncomputable def mulF (a b : Model) (f : Model → α) : α :=
  convF a.c b.c fun c => trimF M K c fun c s => normF a.c 0 fun na => normF b.c 0 fun nb =>
  forceNat ((na*b.e + nb*a.e + a.e*b.e + s)/M + K + 2) fun e => f ⟨c, e⟩
theorem mulF_eq (a b : Model) (f : Model → α) : mulF M K a b f = f (a.mul M K b) := by
  simp only [mulF, convF_eq, trimF_eq, normF_eq, forceNat_eq, Model.mul, Nat.zero_add]

/-- A constant in units of `1/M`, with an error of at most 1. -/
def Model.const (n : Int) : Model := ⟨[n], 1⟩

/-- The model divided by a natural number. -/
def Model.div (a : Model) (d : Nat) : Model := ⟨trim d a.c.length a.c, a.e/d + a.c.length + 1⟩
noncomputable def divF (a : Model) (d : Nat) (f : Model → α) : α :=
  trimF d a.c.length a.c fun c _ => forceNat (a.e/d + a.c.length + 1) fun e => f ⟨c, e⟩
theorem divF_eq (a : Model) (d : Nat) (f : Model → α) : divF a d f = f (a.div d) := by
  simp only [divF, trimF_eq, forceNat_eq, Model.div]

/-- The coefficients of `c/(1 + (H/A)*v)` and, times `N/A`, of the square, and the next coefficient. -/
def geo (N : Nat) (H : Int) (A : Nat) : Nat → Nat → Int → List Int × List Int × Int
  | 0, _, c => ([], [], c)
  | n+1, k, c => let r := geo N H A n (k+1) (-(c*H)/(A:Int))
    (c :: r.1, ((k+1 : Nat) : Int)*(c*(N:Int))/(A:Int) :: r.2.1, r.2.2)

noncomputable def geoF (N : Nat) (H : Int) (A : Nat) : Nat → Nat → Int → (List Int → List Int → Int → α) → α
  | 0, _, c, f => f [] [] c
  | n+1, k, c, f => forceInt (-(c*H)/(A:Int)) fun d => forceInt (((k+1 : Nat) : Int)*(c*(N:Int))/(A:Int)) fun q =>
    geoF N H A n (k+1) d fun l s z => f (c::l) (q::s) z

theorem geoF_eq (N : Nat) (H : Int) (A n k : Nat) (c : Int) (f : List Int → List Int → Int → α) :
    geoF N H A n k c f = f (geo N H A n k c).1 (geo N H A n k c).2.1 (geo N H A n k c).2.2 := by
  induction n generalizing k c f with
  | zero => rfl
  | succ n ih => simp only [geoF, forceInt_eq, ih, geo]

/-- Models of `N/(A+H*v)` and of its square, for `2*|H| ≤ A`. -/
def recip (N : Nat) (H : Int) (A : Nat) : Model × Model :=
  let r := geo N H A K 0 ((M*N/A : Nat) : Int)
  (⟨r.1, 2*K + 2*r.2.2.natAbs + 4⟩, ⟨r.2.1, (2*K*K + (r.2.2.natAbs+2)*(2*K+4))*(N/A+1) + K⟩)

noncomputable def recipF (N : Nat) (H : Int) (A : Nat) (f : Model → Model → α) : α :=
  forceInt ((M*N/A : Nat) : Int) fun c => geoF N H A K 0 c fun l s z => forceNat z.natAbs fun z =>
  forceNat (2*K + 2*z + 4) fun e => forceNat ((2*K*K + (z+2)*(2*K+4))*(N/A+1) + K) fun g => f ⟨l, e⟩ ⟨s, g⟩

theorem recipF_eq (N : Nat) (H : Int) (A : Nat) (f : Model → Model → α) :
    recipF M K N H A f = f (recip M K N H A).1 (recip M K N H A).2 := by
  simp only [recipF, forceInt_eq, geoF_eq, forceNat_eq, recip]

/-- The polynomial in `w` with the constants of a list, the leading one first, continued from `p`. -/
def horner (w : Model) : List Int → Model → Model
  | [], p => p
  | c::l, p => horner w l ((Model.const c).add (p.mul M K w))

noncomputable def hornerF (w : Model) : List Int → Model → (Model → α) → α
  | [], p, f => f p
  | c::l, p, f => mulF M K p w fun p => addF (Model.const c) p fun p => hornerF w l p f

theorem hornerF_eq (w : Model) (l : List Int) (p : Model) (f : Model → α) :
    hornerF M K w l p f = f (horner M K w l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih => simp only [hornerF, mulF_eq, addF_eq, ih, horner]

/-- `r` plus the squares of `N/(A+j*N+H*v)` for `j < n`. -/
def shifts (N : Nat) (H : Int) : Nat → Nat → Model → Model
  | 0, _, r => r
  | n+1, A, r => shifts N H n (A+N) (r.add (recip M K N H A).2)

noncomputable def shiftsF (N : Nat) (H : Int) : Nat → Nat → Model → (Model → α) → α
  | 0, _, r, f => f r
  | n+1, A, r, f => recipF M K N H A fun _ s => addF r s fun r => forceNat (A+N) fun A => shiftsF N H n A r f

theorem shiftsF_eq (N : Nat) (H : Int) (n A : Nat) (r : Model) (f : Model → α) :
    shiftsF M K N H n A r f = f (shifts M K N H n A r) := by
  induction n generalizing A r with
  | zero => rfl
  | succ n ih => simp only [shiftsF, recipF_eq, addF_eq, forceNat_eq, ih, shifts]

/-! One piece of `2^l` inputs. The polynomial leaves the midpoints of 25 bits alone. -/

/-- The bounds of a model with the first coefficient `c`. -/
def Model.lo (a : Model) : Int := a.c.headD 0 - (norm a.c.tail + a.e : Nat)
def Model.hi (a : Model) : Nat := norm a.c + a.e

/-- What a piece needs beside its model: `2^l` inputs from `start`, blocks of `2^k` lanes with `t` bits below
the midpoints, and the relative distance `eps/2^60`. -/
structure Shape where
  P : Nat
  l : Nat
  k : Nat
  t : Nat
  eps : Nat

/-- The numbers `F` with `2^h ≤ F*2^P < 2^(h+1)` have their midpoints at the odd multiples of `2^(h-24)`. In
units of `2^-(P+j)` for `j = (l-1)*(n-1)`, where `n` coefficients make the polynomial. -/
noncomputable def Shape.sweeps (s : Shape) (S : Moments) (a : Model) (start h : Nat) (skip : List Nat) : Bool :=
  forceNat ((s.l-1)*(a.c.length-1)) fun j =>
  forceNat ((s.eps*a.hi/2^60 + a.e + 1)*2^j) fun D => forceNat (h - 24 + j - s.t) fun v =>
  forceInts (Arc.lineFrom (s.l-1) (a.c.length-1) a.c) fun p =>
  Nat.ble (24 + s.t) (h + j) && Nat.ble 24 h &&
  Cell.clear S s.k s.t skip ⟨start, 2^s.l, 1, 1, -(2:Int)^(s.l-1), p, v, D⟩

/-- A piece inside of a binade, or one that meets two of them. Then twice the number plus one half step
stays away from the odd multiples of the smaller step, so the number stays away from all multiples. -/
noncomputable def Shape.piece (s : Shape) (S : Moments) (a : Model) (start h : Nat) (skip : List Nat) : Bool :=
  forceInt a.lo fun lo => forceNat a.hi fun hi =>
  cond (decide ((2:Int)^h ≤ lo)) (Nat.blt hi (2^(h+1)) && s.sweeps S a start h skip)
    (decide ((2:Int)^(h-1) ≤ lo) && Nat.blt 0 h &&
      modelAxpyF ⟨[2^(h-1-24)], 0⟩ 2 a fun a => s.sweeps S a start (h-1) skip)

/-- The exponent of `x`, if it is at most 2 away from the guess `h`. -/
noncomputable def pick (h x : Nat) (f : Nat → α) : α :=
  cond (Nat.ble (2^(h+1)) x) (cond (Nat.ble (2^(h+2)) x) (forceNat (h+2) f) (forceNat (h+1) f))
    (cond (Nat.ble (2^h) x) (f h) (cond (Nat.ble (2^(h-1)) x) (forceNat (h-1) f) (forceNat (h-2) f)))

theorem pick_eq (h x : Nat) (f : Nat → α) : ∃ g, pick h x f = f g := by
  unfold pick
  simp only [forceNat_eq]
  cases Nat.ble (2^(h+1)) x <;> cases Nat.ble (2^(h+2)) x <;> cases Nat.ble (2^h) x <;> cases Nat.ble (2^(h-1)) x <;>
    exact ⟨_, rfl⟩

end AsIf.Stirling
