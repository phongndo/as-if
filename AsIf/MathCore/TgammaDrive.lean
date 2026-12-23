import AsIf.MathCore.TgammaSweep
import AsIf.MathCore.GammaPoly

/-!
What the sweeps of `tgammaf` run. With `d` the distance to a pole `-k`, `|Γ|` is `A(d)/d`, and `A` comes from the polynomial `refR` by
divisions with linear functions. Far from the poles a block needs a polynomial only, near them the sweeps add a multiple of `1/d`.
-/

namespace AsIf.Tgamma
open Packed Poly Sweep EFT.Lane
open Cell (forceInts)
set_option exponentiation.threshold 3000

variable {α : Type}

/-- The coefficients of `p(-x)`. -/
def mirror : List Int → List Int
  | [] => []
  | [a] => [a]
  | a::b::l => a :: -b :: mirror l

/-- `refR` in units of `2^-120`. -/
def fine : List Int := GammaPoly.refR.map (· * 2^20)

/-- `R(t)` for the poles seen from the right, `R(-t)` from the left. -/
def ref (neg : Bool) : List Int := cond neg (mirror fine) fine

/-- The first `n` coefficients, with the others in the error. -/
noncomputable def cut (n : Nat) (l : List Int) (e : Nat) (f : List Int → Nat → α) : α :=
  totalF (l.drop n) e fun e => forceInts (l.take n) fun l => f l e

/-- The coefficients of `(a + w)*p(w)/M`. `c` is the coefficient before the first one. -/
def times (a : Nat) (M : Nat) : Int → List Int → List Int
  | c, [] => [c/(M:Int)]
  | c, p::l => ((a:Int)*p + c)/(M:Int) :: times a M p l

noncomputable def timesF (a M : Nat) (l : List Int) : Int → (List Int → α) → α :=
  List.rec (motive := fun _ => Int → (List Int → α) → α) (fun c f => divI M c fun c => f [c])
    (fun p _ ih c f => mulAdd c a p fun q => divI M q fun q => ih p fun l => f (q::l)) l

/-- A multiplication by `(a + w)/2^r`. -/
noncomputable def expand (a r : Nat) (l : List Int) (e : Nat) (f : List Int → Nat → α) : α :=
  forceNat (2^r) fun M => timesF a M l 0 fun q => forceNat (e*(a+1)/M + l.length + 2) fun e => f q e

/-! ### Nodes without a pole -/

/-- No reciprocals. -/
def noComb : Comb := ⟨0, 0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩⟩

/-- The parts of a node from `a` on, each with its own bound `need` and its list of inputs. With `third` the polynomial is divided by
`3+w`, `w` the variable of the node. -/
noncomputable def Lanes.smooth (u : Lanes) (third : Bool) (γ₁ K γ₂ δ low : Nat) (l : List Int) (e : Nat) (S : List (Nat × List Skips)) :
    Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun p _ ih a =>
    (diff (2*a+1) (2^γ₁) fun c => part γ₁ c K l e fun l e =>
      cond third (divide 1 (2*2^γ₁+2*a+1) γ₁ l e fun l e => u.node noComb false false 0 0 γ₂ δ [⟨0, l, e, p.1, low⟩] (2^(γ₂+1)) 0 p.2)
        (u.node noComb false false 0 0 γ₂ δ [⟨0, l, e, p.1, low⟩] (2^(γ₂+1)) 0 p.2)) && ih (a+1)) S

/-- Parts `a₀, a₀+1, ...` of a node without a pole. The node has `2^γ₁` parts with `K` coefficients, each of `2^(γ₂+1)` blocks of `2^k` lanes. -/
structure Plain where
  w : Nat
  k : Nat
  n : Nat
  t : Nat
  third : Bool
  γ₁ : Nat
  K : Nat
  γ₂ : Nat
  δ : Nat
  low : Nat
  a₀ : Nat
  S : List (Nat × List Skips)

/-- The number `N` of the node is in one of the parts. -/
def Plain.Covers (h : Plain) (N : Nat) : Prop := h.a₀ ≤ N/2^(h.γ₂+1+h.k) ∧ N/2^(h.γ₂+1+h.k) < h.a₀ + h.S.length

noncomputable def Plain.run (h : Plain) (l : List Int) (e : Nat) : Bool :=
  Nat.ble (h.a₀+h.S.length) (2^h.γ₁) && mkLanes h.w h.k h.n (h.t+2) h.t fun u => u.smooth h.third h.γ₁ h.K h.γ₂ h.δ h.low l e h.S h.a₀

/-- The node has `2^(ν+1)` numbers and its values are `2^Q` times those of the function, where the polynomial has `2^P`. -/
def Plain.fits (h : Plain) (ν P : Nat) : Bool :=
  Nat.beq (h.γ₁+h.γ₂+h.k) ν && Nat.ble h.δ P && Nat.beq h.low (P-h.δ-150)

/-- `d*|Γ(±d)|` for `d = (3+w)/2^(s+1)`, times `2^120`. -/
noncomputable def edge (neg : Bool) (s : Nat) (f : List Int → Nat → α) : α :=
  diff 3 (2^s) fun c => part (s+1) c 25 (ref neg) 0 fun l e =>
  cond neg (divide (-1) (2^(s+1)-3) (s+1) l e fun l e => divide (-1) (2^(s+2)-3) (s+1) l e f)
    (divide 1 (2^(s+1)+3) (s+1) l e f)

/-- `Γ(n+d)` for `d = (1+w)/2`, by the recurrence. -/
noncomputable def climb (l : List Nat) : Nat → List Int → Nat → (List Int → Nat → α) → α :=
  List.rec (motive := fun _ => Nat → List Int → Nat → (List Int → Nat → α) → α) (fun _ l e f => f l e)
    (fun r _ ih a l e f => expand a r l e fun l e => cut 25 l e fun l e => ih (a+2) l e f) l

/-! ### Poles -/

/-- `A₀(d)` for `d = (1+w)/8`, or `(3+w)/8`, times `2^120`. -/
noncomputable def root (neg high : Bool) (f : List Int → Nat → α) : α :=
  forceNat (cond high 3 1) fun a => diff a 4 fun c => part 3 c 25 (ref neg) 0 fun l e =>
  cond neg (divide (-1) (8-a) 3 l e fun l e => divide (-1) (16-a) 3 l e f) (divide 1 (8+a) 3 l e f)

def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

/-- The scale of `A_k`, about `1/k!`. -/
def gain (k : Nat) : Nat := Nat.log2 (fact k)

/-- `A_{k+1}` from `A_k`. -/
noncomputable def descend (neg high : Bool) (k : Nat) (l : List Int) (e : Nat) (f : List Int → Nat → α) : α :=
  forceNat (3 + gain (k+1) - gain k) fun r =>
  cond neg (divide 1 (8*(k+1) + cond high 3 1) r l e f) (divide (-1) (8*(k+1) - cond high 3 1) r l e f)

/-- `A_k(d)` on the same node, times `2^(120+gain k)`. -/
noncomputable def pole (neg high : Bool) (k : Nat) : (List Int → Nat → α) → α :=
  Nat.rec (motive := fun _ => (List Int → Nat → α) → α) (root neg high) (fun k ih f => ih fun l e => descend neg high k l e f) k

/-- One side of the pole `-k`, with the distances `M/2^g`. The nodes for the distances from 1/4 to 1/2 and from 1/8 to 1/4. -/
structure Side where
  neg : Bool
  k : Nat
  g : Nat
  far : Plain
  mid : Plain

noncomputable def Side.runFar (h : Side) : Bool := h.far.fits (h.g-3) (117 + gain h.k) && Nat.ble 4 h.g && h.far.third &&
  pole h.neg true h.k fun l e => h.far.run l e

noncomputable def Side.runMid (h : Side) : Bool := h.mid.fits (h.g-4) (116 + gain h.k) && Nat.ble 4 h.g && h.mid.third &&
  pole h.neg false h.k fun l e => part 1 1 25 l e fun l e => h.mid.run l e

/-! ### Close to the poles -/

/-- One side of a pole: `l` is `2^P*A` for `d` up to `2^(s+1-g)`, or up to 1/4 while `s+3 > g`. -/
structure Branch where
  g : Nat
  P : Nat
  need : Nat
  l : List Int
  e : Nat

/-- The numbers `M` from `2^s` to `2^(s+1)` for all sides with `d = M/2^g ≤ 1/8`. The values are `C*2^T/M` and a polynomial. -/
structure Ring where
  w : Nat
  k : Nat
  n : Nat
  t : Nat
  κ : Nat
  E : Nat
  T : Nat
  r : Nat
  δ : Nat
  K : Nat
  K' : Nat
  S : List Skips

/-- `p(-1)` for a positive value, by `p(x) = a + x*q(x)`. -/
noncomputable def least (l : List Int) : (Int → α) → α :=
  List.rec (motive := fun _ => (Int → α) → α) (fun f => f 0) (fun a _ ih f => ih fun q => mulAdd a (-1) q f) l

/-- The functions of a ring: `2^r*(l - C*2^x)/(2+w)` for the sides that reach it. -/
noncomputable def Ring.fns (h : Ring) (s : Nat) (B : List Branch) : (List Fn → Bool) → Bool :=
  List.rec (motive := fun _ => (List Fn → Bool) → Bool) (fun f => f []) (fun b _ ih f =>
    cond (Nat.ble (s+4) b.g) (Nat.ble (b.g+h.δ) (h.r+b.P+s) && least b.l fun m => forceNat (m.toNat/2^(h.T+h.δ-(h.r+s))) fun C =>
      part 1 0 h.K b.l b.e fun l e => List.rec (motive := fun _ => Bool) false (fun a l _ =>
      mulAdd a (-1) ((C*2^(h.T+h.δ-(h.r+s)) : Nat) : Int) fun a => divide 1 2 h.r (a::l) e fun l e =>
      forceNat (h.r+b.P+s-(b.g+h.δ)-150) fun low => ih fun Fs => f (⟨C, l, e, b.need, low⟩::Fs)) l) (f [])) B

/-- The sides at the ring `s`: from `d` up to 1/4 to `d` up to `2^(s+1-g)`. -/
noncomputable def Ring.close (h : Ring) (s : Nat) (B : List Branch) : (List Branch → Bool) → Bool :=
  List.rec (motive := fun _ => (List Branch → Bool) → Bool) (fun f => f []) (fun b _ ih f =>
    cond (Nat.ble (s+4) b.g) (forceNat (b.g-(s+3)) fun m => diff 1 (2^m) fun c => part m c h.K' b.l b.e fun l e =>
      ih fun B => f (⟨b.g, b.P, b.need, l, e⟩::B)) (ih fun B => f (b::B))) B

noncomputable def Ring.run (h : Ring) (s : Nat) (B : List Branch) : Bool :=
  Nat.ble 1 h.E && Nat.ble h.κ h.k && Nat.ble h.k s && Nat.ble (h.r+s) (h.T+h.δ) && h.fns s B fun Fs =>
  mkComb h.w (h.t+2) h.T h.κ h.E fun cb => mkLanes h.w h.k h.n (h.t+2) h.t fun u =>
  u.node cb true (Nat.beq h.κ 0) (2^(h.k-h.κ)) (2^s) (s-h.k) h.δ Fs (2^(s-h.k)) 0 h.S

/-- The rings from `2^(s-1)` on, `2^(s-2)` on, ..., one for each member of the list. -/
noncomputable def rings (R : List Ring) : Nat → List Branch → Bool :=
  List.rec (motive := fun _ => Nat → List Branch → Bool) (fun _ _ => true) (fun h _ ih s B =>
    Nat.blt 0 s && (h.close s B fun B => h.run (s-1) B) && forceNat (s-1) fun s => ih s B) R

/-- For `k` from 1 to `K` the sides with their `g` and `need`. -/
noncomputable def branches (neg : Bool) (S : List (Nat × Nat)) : Nat → List Int → Nat → (List Branch → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → List Int → Nat → (List Branch → Bool) → Bool) (fun _ _ _ f => f []) (fun p _ ih k l e f =>
    descend neg false k l e fun l e => forceNat (120 + gain (k+1)) fun P => ih (k+1) l e fun B => f (⟨p.1, P, p.2, l, e⟩::B)) S

/-! ### The pole at 0 for small arguments -/

/-- The argument is `±M/2^(23+s)`, and `need` the bound of its binade. -/
structure Binade where
  neg : Bool
  s : Nat
  need : Nat

/-- `A₀` for `d` up to 1/32, with `d = (1+w)/64`. -/
noncomputable def small (neg : Bool) (f : List Int → Nat → α) : α := root neg false fun l e => part 3 (-7) 12 l e f

/-- `(A₀(d)-1)/d` for `d = (3+w)/2^(s+1)`, times `2^(121-s)`. -/
noncomputable def Binade.poly (b : Binade) (l : List Int) (e : Nat) (f : Fn → Bool) : Bool :=
  diff 3 (2^(b.s-5)) fun c => part (b.s-5) c 7 l e fun l e => List.rec (motive := fun _ => Bool) false (fun a l _ =>
    mulAdd a (-1) ((2^120 : Nat) : Int) fun a => divide 1 3 2 (a::l) e fun l e => f ⟨1, l, e, b.need, 0⟩) l

/-- The functions of all binades. -/
noncomputable def gather (p : List Int) (ep : Nat) (n : List Int) (en : Nat) (bs : List Binade) : (List Fn → Bool) → Bool :=
  List.rec (motive := fun _ => (List Fn → Bool) → Bool) (fun f => f []) (fun b _ ih f =>
    b.poly (cond b.neg n p) (cond b.neg en ep) fun F => ih fun Fs => f (F::Fs)) bs

/-- `m` blocks of `2^16` numbers `M` from `2^23 + 2^16*i` on, for all binades, with `o` coefficients. `2^108/M` is off by at most `E`. -/
noncomputable def polar (κ E o : Nat) (bs : List Binade) (m i : Nat) (S : List Skips) : Bool :=
  Nat.ble κ 16 && Nat.ble (i+m) 128 && small false fun p ep => small true fun n en => gather p ep n en bs fun Fs =>
  mkComb 100 63 108 κ E fun cb => mkLanes 100 16 o 63 60 fun u =>
  u.node cb true false (2^(16-κ)) (2^23) 6 36 Fs m i S

end AsIf.Tgamma
