import AsIf.MathCore.TanfPack

/-!
What a sweep shows for one binade: 14 arcs from each side, and the inputs next to a zero or a pole.
-/

namespace AsIf.Tanf

/-- The error of the C code relative to the tangent, in units of `2^-48`: for `x < 1/2`, `x < 2^15` and the rest, by the number of the arc.
The last entry is for the angles below `π/2^15`. -/
def errs : List (List Nat) := [
  [97, 93, 108, 142, 210, 213, 126, 126, 126, 126, 126, 126, 126, 126, 126],
  [100, 95, 110, 144, 213, 215, 128, 128, 128, 128, 128, 128, 128, 128, 128],
  [113, 105, 119, 152, 221, 223, 136, 136, 136, 136, 136, 136, 136, 136, 136]]

def errOf (t s : Nat) : Nat := (errs.getD (cond (Nat.blt t 11) 0 (cond (Nat.blt t 27) 1 2)) []).getD s 0

/-- The absolute part of the error, in units of `2^-110`. -/
def extOf (t : Nat) : Nat := cond (Nat.blt t 11) 1 (cond (Nat.blt t 27) (2^(t+28)) (2^48))

def topOf (s : Nat) (flip : Bool) : Nat := cond flip (112+s) (111-s)

/-- The steps, the size of the boxes, the powers and the error budget of an arc. -/
structure Par where
  d1 : Nat
  d2 : Nat
  a : Nat
  b : Nat
  N : Nat
  K : Nat
  eta : Nat
  β : Nat

noncomputable def arcOk (t : Nat) (skip : List Nat) (s : Nat) (flip : Bool) (p : Par) : Bool :=
  arcF t s flip (errOf t s) (extOf t) (topOf s flip) p.d1 p.d2 p.a p.b p.N p.K p.eta p.β skip

noncomputable def tailOk (t : Nat) (skip : List Nat) (flip : Bool) (d1 d2 : Nat) : Bool :=
  tailF t 14 flip (errOf t 14) (extOf t) (cond flip 142 97) d1 d2 skip

/-- The arcs from `s` on, from both sides. -/
def Arcs (t : Nat) (skip : List Nat) : Nat → List (Par × Par) → Prop
  | _, [] => True
  | s, p::l => arcOk t skip s false p.1 = true ∧ arcOk t skip s true p.2 = true ∧ Arcs t skip (s+1) l

theorem Arcs.get {t : Nat} {skip : List Nat} : ∀ {s : Nat} {l : List (Par × Par)}, Arcs t skip s l → ∀ i < l.length, ∀ flip, ∃ p, arcOk t skip (s+i) flip p = true
  | _, [], _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | s, p::l, h, 0, _, flip => by cases flip; exact ⟨_, h.1⟩; exact ⟨_, h.2.1⟩
  | s, p::l, h, i+1, hi, flip => by
    have := h.2.2.get i (Nat.lt_of_succ_lt_succ hi) flip
    rwa [show s+1+i = s+(i+1) by omega] at this

theorem Arcs.nil {t s : Nat} {skip : List Nat} : Arcs t skip s [] := trivial

theorem Arcs.cons {t s : Nat} {skip : List Nat} {p q : Par} {l : List (Par × Par)} (a : arcOk t skip s false p = true) (b : arcOk t skip s true q = true)
    (h : Arcs t skip (s+1) l) : Arcs t skip s ((p, q)::l) := ⟨a, b, h⟩

/-- **All inputs `X*2^(t-35)` that are not on the list are far from the midpoints.** -/
structure Swept (t : Nat) (skip : List Nat) : Prop where
  arcs : ∃ l, Arcs t skip 0 l ∧ l.length = 14
  low : ∃ d1 d2, tailOk t skip false d1 d2 = true
  high : ∃ d1 d2, tailOk t skip true d1 d2 = true

end AsIf.Tanf
