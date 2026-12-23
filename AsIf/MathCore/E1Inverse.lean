import AsIf.MathCore.E1Cells

/-!
The walk over the results for inputs up to 5/4. A rounding midpoint `m` belongs to an input `X(m)`, and a result can
only round wrongly if a word lies very close to such a number. `X` solves `E*X' = -X`, where `E = e^-X` for `E_1` and
`E = 1 - m*X` for `e^x*E_1`. Nothing has to be known about the way in which the coefficients are found.
-/

namespace AsIf.E1
open Packed Poly Sweep Cell EFT.Lane MathCore Grid
open Erf (total totalN totalN_eq)
open Arc (lineFrom)
set_option exponentiation.threshold 6000

variable {α : Type}

/-! ### The coefficients -/

noncomputable def dotI : List Int → List Int → Int → (Int → Bool) → Bool
  | a::l, b::r, s, f => forceInt (s + a*b) fun s => dotI l r s f
  | _, _, s, f => f s

theorem dotI_sound {l r : List Int} {s : Int} {f : Int → Bool} (h : dotI l r s f = true) : ∃ v, f v = true := by
  induction l generalizing r s with
  | nil => exact ⟨_, h⟩
  | cons a l ih =>
    cases r with
    | nil => exact ⟨_, h⟩
    | cons b r => rw [dotI, forceInt_eq] at h; exact ih h

/-- Taylor coefficients of `X` and `E` around `M/2^h`. `xs` holds the first `n+1` of `X`, `ds` those of `X'`, and `es` those
of `E` from the last one to the first, `e0`. -/
noncomputable def fit (own : Bool) (U h M : Nat) (e0 : Int) : Nat → Nat → Int → List Int → List Int → List Int →
    (List Int → List Int → Bool) → Bool
  | 0, _, _, xs, _, es, f => f xs es.reverse
  | k+1, n, x, xs, ds, es, f => dotI es ds (x*2^U/2^h) fun s => forceInt (-s/(((n+1 : Nat) : Int)*e0)) fun x' =>
    forceInt (cond own (x/((2^h*(n+1) : Nat) : Int)) (-((M:Int)*x' + x)/2^h)) fun e => forceInt (((n+1 : Nat) : Int)*x') fun d =>
    forceNat (n+1) fun n => fit own U h M e0 k n x' (xs ++ [x']) (ds ++ [d]) (e::es) f

theorem fit_sound {own : Bool} {U h M : Nat} {e0 : Int} {k n : Nat} {x : Int} {xs ds es : List Int}
    {f : List Int → List Int → Bool} (h : fit own U h M e0 k n x xs ds es f = true) : ∃ X E, f X E = true := by
  induction k generalizing n x xs ds es with
  | zero => exact ⟨_, _, h⟩
  | succ k ih =>
    obtain ⟨s, h⟩ := dotI_sound h
    simp only [forceInt_eq, forceNat_eq] at h
    exact ih h

/-! ### One cell of midpoints -/

/-- `2^(h+U)*E`. -/
def fullE (own : Bool) (U h M : Nat) (X E : List Int) : List Int :=
  cond own (scaled ((2^h : Nat) : Int) E) (plus [((2^(h+U) : Nat) : Int)] (scaled (-1) (times [(M:Int), 1] X)))
/-- The residual of `E*X' + X = 0`, in units of `2^-(2*U)`. -/
def residX (U : Nat) (X EE : List Int) : List Int := plus (times EE (der X)) (scaled ((2^U : Nat) : Int) X)
/-- The residual of `E' = X`. -/
def residE (own : Bool) (h : Nat) (X E : List Int) : List Int := cond own (plus (scaled ((2^h : Nat) : Int) (der E)) (scaled (-1) X)) []

noncomputable def fullI (own : Bool) (U h M : Nat) (X E : List Int) (f : List Int → Bool) : Bool :=
  cond own (scaledI ((2^h : Nat) : Int) E f)
    (timesI [(M:Int), 1] X fun a => scaledI (-1) a fun a => plusI [((2^(h+U) : Nat) : Int)] a f)

theorem fullI_eq (own : Bool) (U h M : Nat) (X E : List Int) (f : List Int → Bool) :
    fullI own U h M X E f = f (fullE own U h M X E) := by
  cases own <;> simp only [fullI, fullE, cond_t, cond_f, scaledI_eq, timesI_eq, plusI_eq]

noncomputable def residI (own : Bool) (h : Nat) (X E : List Int) (f : List Int → Bool) : Bool :=
  cond own (derI E fun a => scaledI ((2^h : Nat) : Int) a fun a => scaledI (-1) X fun b => plusI a b f) (f [])

theorem residI_eq (own : Bool) (h : Nat) (X E : List Int) (f : List Int → Bool) :
    residI own h X E f = f (residE own h X E) := by
  cases own <;> simp only [residI, residE, cond_t, cond_f, scaledI_eq, derI_eq, plusI_eq]

/-- The state at the lower end `M/2^g` of a cell: `X`, `E`, the errors `κ` of `E*e^X` and `η` of the result at `X`, and
the exponent of the spacing of the inputs. All are in units of `2^-U`. -/
structure Mark where
  M : Nat
  x : Nat
  e : Nat
  κ : Nat
  η : Nat
  a : Nat
deriving DecidableEq

/-- A midpoint with a word near its input: the number of the midpoint, the word and its result. -/
structure Hit where
  s : Nat
  x : Nat
  w : Nat

/-- The word below midpoint `s`. -/
def Par.low (P : Par) (s : Nat) : Nat := (149 - (P.g + P.r))*2^23 + s

/-- The word of a hit lies on the side of `X` that its result says, and it is the multiple of `2^a` nearest to `X`. `V` is
`u*X` in units of `2^-U`, up to `d`. -/
noncomputable def Par.hitOk (P : Par) (u xlo a : Nat) (V : Int) (d : Nat) (c : Hit) : Bool :=
  forceNat (u*(value F.n c.x*2^(P.U-149))) fun N =>
  Nat.blt 0 c.x && (Nat.blt c.x 0x7f800000 && (decide ((((V - (N:Int)).natAbs + d)*2^(P.g+P.r+1)) ≤ u*xlo) &&
  (Nat.ble (((V - (N:Int)).natAbs + d)*2) (u*2^a) &&
  ((decide ((N:Int) + (d:Int) < V) && Nat.beq c.w (P.low c.s + 1)) || (decide (V + (d:Int) < (N:Int)) && Nat.beq c.w (P.low c.s))))))

/-- No word is near `X`: the nearest multiple `w*2^a` is odd, and `X` is so large that words are multiples of
`2^(a+1)` there. This happens where a cell contains a power of 2. Such a hit has `x = 0`. -/
noncomputable def deadOk (u a : Nat) (V : Int) (c : Hit) : Bool :=
  Nat.beq (c.w % 2) 1 && (decide (((u*(2^(a+24) + 2^a) : Nat) : Int) ≤ V) &&
    Nat.ble ((V - ((u*(c.w*2^a) : Nat) : Int)).natAbs*2) (u*2^a))

noncomputable def hits (lo hi : Nat) (test : Hit → Bool) : List Hit → Bool
  | [] => true
  | c::l => cond (Nat.ble lo c.s && Nat.blt c.s hi) (test c) true && hits lo hi test l

theorem hits_sound {lo hi : Nat} {test : Hit → Bool} {l : List Hit} (h : hits lo hi test l = true)
    {c : Hit} (m : c ∈ l) (h1 : lo ≤ c.s) (h2 : c.s < hi) : test c = true := by
  induction l with
  | nil => cases m
  | cons b l ih =>
    simp only [hits, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with e | m
    · subst e
      have := h.1
      rwa [Nat.ble_eq.mpr h1, Nat.blt_eq.mpr h2, Bool.and_self, cond_t] at this
    · exact ih h.2 m

/-- The errors after a cell. `q` and `p` are the residuals of `X` and `E`, and `xl` is the least `X`. -/
def Par.nextκ (P : Par) (κ q p : Nat) : Nat := κ + 4*(q/2^P.U + p + 2)/2^P.g + 1
def Par.nextη (P : Par) (κ η q xl : Nat) : Nat := η + (3*κ + 4*(q/xl + 1))/2^P.g + 1
/-- How far an input has to be from `X`, so that its result is far from the midpoint. `xh` is the largest `X`, and
`el/2^(U+g)` the least `E`. -/
def Par.theta (P : Par) (M η xh el : Nat) : Nat := (P.T*(M+1)*2^P.U/2^(52+P.g) + 2*η + 2)*xh*2^P.g*1025/(el*1024) + 1
/-- How far `X` can be from the input that belongs to the midpoint. -/
def Par.zeta (P : Par) (η xh el : Nat) : Nat := (2*η + 2)*xh*2^P.g*1025/(el*1024) + 1

noncomputable def addHead (c : Int) : List Int → (List Int → α) → α
  | [], f => f []
  | a::l, f => forceInt (a+c) fun a => f (a::l)

noncomputable def Par.inv (P : Par) (own : Bool) (m : List Nat) (list : List Hit) (skip : List Nat) (fin : Mark → Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, M, x, e, κ, η, a => fin ⟨M, x, e, κ, η, a⟩
  | i+1, M, x, e, κ, η, a =>
    forceInt (cond own (e:Int) (2^P.U - (M*x : Nat)/2^P.g)) fun e0 =>
    fit own P.U P.g M e0 P.K 0 x [(x:Int)] [] [e0] fun X E =>
    firstI X fun x1 => firstI E fun e1 => forceNat x1.toNat fun x1 => forceNat e1.toNat fun e1 =>
    fullI own P.U P.g M X E fun EE =>
    totalN X.tail 0 fun tx => totalN EE.tail 0 fun te => forceNat (x - tx) fun xl => forceNat (x + tx) fun xh =>
    forceNat ((EE.headD 0).toNat - te) fun el =>
    (derI X fun dX => timesI EE dX fun p => scaledI ((2^P.U : Nat) : Int) X fun q => plusI p q fun R => totalN R 0 fun q =>
    residI own P.g X E fun S => totalN S 0 fun p =>
    forceNat (P.nextκ κ q p) fun κ => forceNat (P.nextη κ η q xl) fun η =>
    forceNat (cond (Nat.ble (64*2^(a+23)) (63*xl)) a (max (a-1) (P.U-149))) fun a =>
    forceNat (P.theta M η xh el) fun D => forceNat (P.zeta η xh el) fun d => forceNat (2^((P.r+1)*P.K)) fun u =>
    decide (X.headD 0 = (x:Int)) && (Nat.beq (E.headD 0).toNat (cond own e (E.headD 0).toNat) && (Nat.ble 1 xl && (Nat.ble (2^(P.U+P.g)) (4*el) &&
    (Nat.ble (10*xh) (13*2^P.U) && (Nat.ble (κ*2^40) (2^P.U) && (Nat.ble (q*2^50) (xl*2^P.U) && (Nat.ble (η*2^40) (2^P.U) &&
    ((Nat.beq (a+149) P.U || Nat.ble P.U (a+149) && Nat.ble (64*2^(a+23)) (63*xl)) && (Nat.ble (4*D) (2^a) &&
    (Nat.ble (2^20*D) xl && (Nat.ble X.length (P.K+1) && (Nat.ble 149 P.U && (Nat.ble 1 x1 && (Nat.ble 1 (cond own e1 1) &&
    lineI (P.r+1) P.K X fun L => forceNat (M*2^P.r) fun lo =>
    hits lo (lo + 2^P.r) (fun c => Arc.evalI L (2*((c.s:Int) - (lo:Int)) + 1) fun V =>
      cond (Nat.beq c.x 0) (deadOk u a V c) (P.hitOk u xl a V (u*d) c)) list &&
    (Nat.ble (P.t+1) ((P.r+1)*P.K + a) && (
    addHead ((2^((P.r+1)*P.K + a - 1) : Nat) : Int) L (fun L =>
      P.test m skip (2^(P.r+1)) lo (2^P.r) 2 1 L ((P.r+1)*P.K + a - 1 - P.t) (u*D)) &&
    forceNat (M+1) fun M => inv P own m list skip fin i M x1 e1 κ η a)))))))))))))))))

/-- What a cell proves. `X` and `E` are the polynomials, `xl ≤ X ≤ xh`, and `el/2^(U+g) ≤ E`. -/
structure Tile (P : Par) (own : Bool) (list : List Hit) (skip : List Nat) (M x e κ η : Nat) (X E : List Int)
    (x1 e1 κ' η' a : Nat) (xl xh el : Nat) : Prop where
  first : X.headD 0 = (x:Int)
  firstE : own = true → (E.headD 0).toNat = e
  last : eval X 1 = (x1:Nat)
  lastE : own = true → eval E 1 = (e1:Nat)
  xl0 : 1 ≤ xl
  el0 : 2^(P.U+P.g) ≤ 4*el
  xl1 : xl + total X.tail = x
  xh1 : xh = x + total X.tail
  el1 : ((el + total (fullE own P.U P.g M X E).tail : Nat) : Int) = (fullE own P.U P.g M X E).headD 0
  high : 10*xh ≤ 13*2^P.U
  κ1 : κ'*2^40 ≤ 2^P.U
  η1 : η'*2^40 ≤ 2^P.U
  res : total (residX P.U X (fullE own P.U P.g M X E))*2^50 ≤ xl*2^P.U
  κn : κ' = P.nextκ κ (total (residX P.U X (fullE own P.U P.g M X E))) (total (residE own P.g X E))
  ηn : η' = P.nextη κ' η (total (residX P.U X (fullE own P.U P.g M X E))) xl
  space : a + 149 = P.U ∨ P.U ≤ a + 149 ∧ 64*2^(a+23) ≤ 63*xl
  θ1 : 4*P.theta M η' xh el ≤ 2^a
  θ2 : 2^20*P.theta M η' xh el ≤ xl
  len : X.length ≤ P.K+1
  U1 : 149 ≤ P.U
  hit : ∀ c ∈ list, M*2^P.r ≤ c.s → c.s < M*2^P.r + 2^P.r →
    cond (Nat.beq c.x 0) (deadOk (2^((P.r+1)*P.K)) a (eval (lineFrom (P.r+1) P.K X) (2*((c.s:Int) - ((M*2^P.r : Nat) : Int)) + 1)) c)
     (P.hitOk (2^((P.r+1)*P.K)) xl a (eval (lineFrom (P.r+1) P.K X) (2*((c.s:Int) - ((M*2^P.r : Nat) : Int)) + 1))
      (2^((P.r+1)*P.K)*P.zeta η' xh el) c) = true
  far : ∀ j < 2^P.r, M*2^P.r + j ∉ skip → ∀ z : Int,
    2^((P.r+1)*P.K)*P.theta M η' xh el ≤ (eval (lineFrom (P.r+1) P.K X) (2*(j:Int)+1) - z*2^((P.r+1)*P.K + a)).natAbs

theorem addHead_spec {c : Int} {l : List Int} {f : List Int → α} (h : l ≠ []) :
    ∃ r, addHead c l f = f r ∧ ∀ x, eval r x = eval l x + c := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨(a+c)::l, by rw [addHead, forceInt_eq], fun x => by simp only [eval]; omega⟩

/-- Numbers that stay away from the odd multiples of `P` after a shift by `P` stay away from the multiples of `2*P`. -/
theorem shift_odd {D n : Nat} {V z : Int} (hn : 1 ≤ n) (h : D ≤ (V + ((2^(n-1) : Nat) : Int) - (2*z+1)*2^(n-1)).natAbs) :
    D ≤ (V - z*2^n).natAbs := by
  have e : (2:Int)^n = 2*2^(n-1) := by
    have := Int.pow_succ 2 (n-1)
    rw [Nat.succ_eq_add_one, show n-1+1 = n by omega] at this
    rw [this]; exact Int.mul_comm _ _
  rw [e]
  refine Nat.le_trans h (Nat.le_of_eq (congrArg Int.natAbs ?_))
  push_cast
  grind

theorem lineFrom_ne {g n : Nat} {l : List Int} (h : l ≠ []) : lineFrom g n l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rw [lineFrom]; exact List.cons_ne_nil _ _

theorem inv_step {P : Par} {own : Bool} {m : List Nat} (hm : m = P.lanes) {list : List Hit}
    {skip : List Nat} {fin : Mark → Bool} {i M x e κ η a : Nat}
    (h : P.inv own m list skip fin (i+1) M x e κ η a = true) : ∃ X E x1 e1 κ' η' a' xl xh el,
      Tile P own list skip M x e κ η X E x1 e1 κ' η' a' xl xh el ∧
      P.inv own m list skip fin i (M+1) x1 e1 κ' η' a' = true := by
  simp only [Par.inv, forceInt_eq] at h
  obtain ⟨X, E, h⟩ := fit_sound h
  simp only [forceNat_eq, firstI_eq, fullI_eq, totalN_eq, derI_eq, timesI_eq, scaledI_eq, plusI_eq, residI_eq, lineI_eq,
    Nat.add_zero, Arc.evalI_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨first, firstE, xl0, el0, high, κ1, res, η1, space, θ1, θ2, len, U1, last, lastE, hit, ht, far, rest⟩ := h
  have ne : X ≠ [] := by
    intro z; subst z
    have z : (0:Int) = x := first
    omega
  obtain ⟨L, eL, vL⟩ := addHead_spec (c := ((2^((P.r+1)*P.K + _ - 1) : Nat) : Int)) (f := fun L =>
      P.test m skip (2^(P.r+1)) (M*2^P.r) (2^P.r) 2 1 L _ _) (lineFrom_ne (g := P.r+1) (n := P.K) ne)
  rw [eL] at far
  refine ⟨X, E, _, _, _, _, _, _, _, _, ⟨first, fun o => ?_, ?_, fun o => ?_, xl0, el0, by omega, rfl, ?_, high, κ1, η1, res,
    rfl, rfl, space, θ1, θ2, len, U1, fun c hc h1 h2 => hits_sound hit hc h1 h2, fun j hj hs z => ?_⟩, rest⟩
  · subst o; exact firstE
  · exact (Int.toNat_of_nonneg (by omega)).symm
  · subst o; rw [cond_t] at lastE; exact (Int.toNat_of_nonneg (by omega)).symm
  · have p0 : 0 < 2^(P.U+P.g) := Nat.two_pow_pos _
    omega
  · have c := Par.test_sound hm far hj hs (by rw [Nat.pow_succ]; omega) (z := 2*z+1) (by omega)
    rw [vL, Nat.sub_add_cancel (by omega)] at c
    exact shift_odd (by omega) c

end AsIf.E1
