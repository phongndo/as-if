import AsIf.MathCore.ErfcfOnce

/-!
A third test for pieces. `Piece.once` moves a polynomial with about 28 coefficients to the first input of the piece, and that is
most of its time. Here the moved polynomial is one number, its value at a large power of 2, and its coefficients are lanes of
that number. One Horner scheme gives it.
-/

namespace AsIf.Erf
open Packed Poly Sweep EFT.Lane MathCore
open Cell (moveI moveI_eq spec powers powers_eq divs_eq)
open Arc (low low_eq loss cutList cut_near)
set_option exponentiation.threshold 6000
set_option autoImplicit false

variable {α : Type}

/-! ### The definitions -/

/-- Horner's scheme for natural numbers. -/
noncomputable def hornerN : List Nat → Nat → (Nat → α) → α
  | [], _, f => f 0
  | c::l, x, f => hornerN l x fun r => forceNat (c + x*r) f

/-- `n` lanes of `b` bits, each shifted by `z` and cut to `t` bits. -/
noncomputable def lanesOf (z b t : Nat) : Nat → Nat → (List Nat → α) → α
  | 0, _, f => f []
  | n+1, X, f => forceNat (Nat.mod (Nat.shiftRight X z) (2^t)) fun a =>
    forceNat (Nat.shiftRight X b) fun X => lanesOf z b t n X fun l => f (a::l)

/-- The numbers that the pieces of a patch share. `2^b` is the lane of a packed polynomial, `len` its number of coefficients,
`r` bounds the moves and `A` the values up to `r+2^k`. `P` is the packed bound of all moved polynomials, and `H` has `2^(b-1)`
in every lane. -/
structure Pack where
  b : Nat
  len : Nat
  r : Nat
  A : Nat
  P : Nat
  H : Nat

/-- `Cell.once` for given residues. -/
noncomputable def finish (S : List Nat) (w k t D m deg : Nat) (q l : List Nat) : Bool :=
  forceNat (D + 1 + Cell.ones (2^k) deg) fun G =>
  Cell.roomy w (2^k) t G deg && Nat.ble l.length cap && l.all (Nat.blt · (2^k)) &&
  Nat.ble m (2^k) && forceNat (2^(w*m)) fun T =>
  clear (t+1) (2*G) (S.headD 0 % T) (((2^t+G)*S.headD 0 + Cell.dot q S + marks w (2^t) l) % T)

/-- `Piece.once`, where the moved polynomial is one number: its value at `2^b`. -/
noncomputable def Piece.swift (S : List Nat) (w k d : Nat) (L : List Int) (U : Nat) (o E : Int) (need : Piece → Int → Int → Nat) (a : Pack) (u : Piece) : Bool :=
  Nat.beq (u.band.h + (-126-(E-u.j)).toNat) (24+u.j) && Nat.ble (u.j+28) U && Nat.blt 0 u.band.n && Nat.ble u.band.n (2^k) &&
  Nat.ble u.band.e U && Nat.ble u.band.h u.band.e && u.band.skip.all (Nat.ble u.band.lo ·) && Nat.blt 0 u.band.deg &&
  Nat.ble u.band.deg d && Nat.ble u.band.deg a.len &&
  forceInt ((u.band.lo:Int)-o) fun s => Nat.ble s.natAbs a.r &&
  Arc.evalI L (((2^a.b : Nat) : Int)+s) fun Q => forceNat (Q+(a.H:Int)).toNat fun X =>
  (forceInt (((Nat.mod X (2^a.b) : Nat) : Int)-(2^(a.b-1) : Nat)) fun c => between U u.j c &&
    forceNat (2^a.b-(u.band.n-1)) fun W => forceNat (Q % (W:Int)).toNat fun v => (Nat.blt (v+a.A) W && between U u.j (v:Int)) &&
    forceNat (need u c (v:Int)) fun N => Nat.blt (N*2^u.band.e) (u.band.D*2^(60+u.g)) && Nat.ble (N*2^(u.j+28)) (2^(60+u.g))) &&
  forceNat (U-u.band.e) fun z => forceNat (u.band.e-u.band.h) fun t => Nat.ble (z+(t+1)) (a.b-1) &&
  Nat.ble (2^z*Cell.ones u.band.n u.band.deg + u.band.n^u.band.deg*Nat.mod (Nat.shiftRight a.P (a.b*u.band.deg)) (2^a.b-u.band.n))
    (u.band.c*2^z) &&
  lanesOf z a.b (t+1) u.band.deg X fun q => forceList (Erf.shift u.band.lo u.band.skip) fun l =>
  finish S w k t (u.band.D+u.band.c) u.band.n u.band.deg q l

/-- The numbers of a patch. -/
noncomputable def packed (k : Nat) (L : List Int) (U r : Nat) (f : Pack → Bool) : Bool :=
  forceNat (U+100) fun b => forceNat L.length fun len => forceList (L.map Int.natAbs) fun N =>
  hornerN N (r+2^k) fun A => Nat.ble 2 b && Nat.blt A (2^(b-1)) && Nat.ble (2^k) (2^(b-1)) &&
  hornerN N (2^b+r) fun P => forceNat (2^(b-1)) fun h => hornerN (List.replicate len h) (2^b) fun H => f ⟨b, len, r, A, P, H⟩

/-- A test of the pieces of a patch. The moves are at most `r`, and the errors depend on the first and the last value of the piece. -/
abbrev Many := List Int → Nat → Int → Int → Nat → (Piece → Int → Int → Nat) → List Piece → Bool

noncomputable def swift (S : List Nat) (w k d : Nat) : Many := fun L U o E r need us =>
  packed k L U r fun a => us.all fun u => u.swift S w k d L U o E need a

/-! ### What the definitions compute -/

theorem hornerN_eq (l : List Nat) (x : Nat) (f : Nat → α) : hornerN l x f = f (valueN l x) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => simp only [hornerN, ih, forceNat_eq, valueN]

def cutLanes (z b t : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, X => X/2^z % 2^t :: cutLanes z b t n (X/2^b)

theorem right_eq (a b : Nat) : Nat.shiftRight a b = a/2^b := Nat.shiftRight_eq_div_pow a b
theorem mod_eq' (a b : Nat) : Nat.mod a b = a % b := rfl

theorem lanesOf_eq (z b t n X : Nat) (f : List Nat → α) : lanesOf z b t n X f = f (cutLanes z b t n X) := by
  induction n generalizing X f with
  | zero => rfl
  | succ n ih => simp only [lanesOf, forceNat_eq, ih, cutLanes, right_eq, mod_eq']

/-! ### Values of polynomials with natural coefficients -/

def blendN (r : Nat) : List Nat → List Nat → List Nat
  | a::x, b::y => (a+r*b) :: blendN r x y
  | x, _ => x
def moveN (r : Nat) : List Nat → List Nat
  | [] => []
  | a::l => blendN r (a :: moveN r l) (moveN r l)

theorem blendN_length (r : Nat) (x y : List Nat) : (blendN r x y).length = x.length := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih => cases y <;> simp [blendN, ih]
theorem moveN_length (r : Nat) (l : List Nat) : (moveN r l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [moveN, blendN_length, ih]

theorem valueN_blend (r : Nat) {x y : List Nat} (h : y.length ≤ x.length) (t : Nat) :
    valueN (blendN r x y) t = valueN x t + r*valueN y t := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [blendN, valueN]
  | cons a x ih =>
    cases y with
    | nil => simp [blendN, valueN]
    | cons b y =>
      simp only [blendN, valueN, ih (by simpa using h)]
      grind
theorem valueN_move (r : Nat) (l : List Nat) (t : Nat) : valueN (moveN r l) t = valueN l (t+r) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [moveN, valueN_blend r (by simp), valueN, valueN, ih]; grind

theorem valueN_mono (l : List Nat) {x y : Nat} (h : x ≤ y) : valueN l x ≤ valueN l y := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => simp only [valueN]; exact Nat.add_le_add_left (Nat.mul_le_mul h ih) a

theorem valueN_tail {N : Nat} (pos : 0 < N) (l : List Nat) (n : Nat) : valueN (l.drop n) N ≤ valueN l N := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons, valueN]
      have := Nat.le_mul_of_pos_left (valueN l N) pos
      exact Nat.le_trans (ih l) (by omega)

theorem mem_le {N : Nat} (pos : 0 < N) {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ valueN l N := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [valueN]
    have := Nat.le_mul_of_pos_left (valueN l N) pos
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- A shift drops the first coefficients. -/
theorem valueN_drop {B : Nat} (hB : 0 < B) {l : List Nat} (small : ∀ a ∈ l, a < B) (n : Nat) :
    valueN l B / B^n = valueN (l.drop n) B := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp [valueN]
    | cons a l =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, valueN, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (small a (by simp)),
        Nat.zero_add, ih fun x hx => small x (by simp [hx]), List.drop_succ_cons]

/-- The value at `n` is the value at `B`, modulo `B-n`. -/
theorem valueN_mod {B n : Nat} (l : List Nat) (hn : n ≤ B) (small : valueN l n < B-n) : valueN l B % (B-n) = valueN l n := by
  have h : ∃ K, valueN l B = valueN l n + (B-n)*K := by
    clear small
    obtain ⟨W, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left]
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a l ih =>
      obtain ⟨K, e⟩ := ih
      refine ⟨valueN l n + (n+W)*K, ?_⟩
      rw [valueN, valueN, e]; grind
  obtain ⟨K, e⟩ := h
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

theorem eval_congr (l : List Int) (x y : Int) : ∃ K, eval l x = eval l y + (x-y)*K := by
  induction l with
  | nil => exact ⟨0, by simp [eval]⟩
  | cons a l ih =>
    obtain ⟨K, e⟩ := ih
    refine ⟨eval l y + x*K, ?_⟩
    rw [eval, eval, e]; grind

/-! ### Bounds of all coefficients -/

/-- `b` bounds the coefficients of `a`. -/
def Dom : List Int → List Nat → Prop
  | [], [] => True
  | a::x, b::y => a.natAbs ≤ b ∧ Dom x y
  | _, _ => False

theorem dom_abs (l : List Int) : Dom l (l.map Int.natAbs) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨Nat.le_refl _, ih⟩

theorem dom_blend {s : Int} {r : Nat} (hs : s.natAbs ≤ r) {x y : List Int} {x' y' : List Nat} (hx : Dom x x') (hy : Dom y y') :
    Dom (blend s x y) (blendN r x' y') := by
  induction x generalizing y x' y' with
  | nil =>
    cases x' with
    | nil => cases y <;> cases y' <;> trivial
    | cons => exact hx.elim
  | cons a x ih =>
    cases x' with
    | nil => exact hx.elim
    | cons a' x' =>
      cases y with
      | nil =>
        cases y' with
        | nil => exact hx
        | cons => exact hy.elim
      | cons b y =>
        cases y' with
        | nil => exact hy.elim
        | cons b' y' =>
          refine ⟨?_, ih hx.2 hy.2⟩
          have t := Int.natAbs_add_le a (s*b)
          rw [Int.natAbs_mul] at t
          have := Nat.mul_le_mul hs hy.1
          have := hx.1
          omega
theorem dom_move {s : Int} {r : Nat} (hs : s.natAbs ≤ r) {l : List Int} {l' : List Nat} (h : Dom l l') :
    Dom (move s l) (moveN r l') := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => trivial
    | cons => exact h.elim
  | cons a l ih =>
    cases l' with
    | nil => exact h.elim
    | cons a' l' => exact dom_blend hs ⟨h.1, ih h.2⟩ (ih h.2)
theorem dom_drop {l : List Int} {l' : List Nat} (h : Dom l l') (n : Nat) : Dom (l.drop n) (l'.drop n) := by
  induction n generalizing l l' with
  | zero => simpa using h
  | succ n ih =>
    cases l with
    | nil =>
      cases l' with
      | nil => trivial
      | cons => exact h.elim
    | cons a l =>
      cases l' with
      | nil => exact h.elim
      | cons a' l' => rw [List.drop_succ_cons, List.drop_succ_cons]; exact ih h.2
theorem dom_size {l : List Int} {l' : List Nat} (h : Dom l l') (x : Nat) : size l x ≤ valueN l' x := by
  induction l generalizing l' with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    cases l' with
    | nil => exact h.elim
    | cons a' l' => rw [size, valueN]; exact Nat.add_le_add h.1 (Nat.mul_le_mul_left x (ih h.2))
theorem dom_mem {l : List Int} {l' : List Nat} (h : Dom l l') {N : Nat} (pos : 0 < N) {a : Int} (ha : a ∈ l) :
    a.natAbs ≤ valueN l' N := by
  induction l generalizing l' with
  | nil => cases ha
  | cons b l ih =>
    cases l' with
    | nil => exact h.elim
    | cons b' l' =>
      rw [valueN]
      have := Nat.le_mul_of_pos_left (valueN l' N) pos
      have := h.1
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · have := ih h.2 ha; omega

/-! ### The lanes of the packed polynomial -/

/-- The numbers `a+h`. -/
def raised (h : Nat) (l : List Int) : List Nat := l.map fun a => (a+(h:Int)).toNat

theorem raised_value {h : Nat} (B : Nat) {c : List Int} (small : ∀ a ∈ c, a.natAbs ≤ h) :
    eval c B + ((valueN (List.replicate c.length h) B : Nat) : Int) = ((valueN (raised h c) B : Nat) : Int) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    have s := small a (by simp)
    have ih := ih fun x hx => small x (by simp [hx])
    have e : (((a+(h:Int)).toNat : Nat) : Int) = a+h := Int.toNat_of_nonneg (by omega)
    rw [List.length_cons, List.replicate_succ, valueN, eval, show raised h (a::c) = (a+(h:Int)).toNat :: raised h c from rfl, valueN,
      Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, e, ← ih, Int.mul_add]
    omega

theorem digit {z b t : Nat} (room : z+t ≤ b-1) (hb : 1 ≤ b) {a : Int} (ha : a.natAbs < 2^(b-1)) (R : Nat) :
    ((a+((2^(b-1) : Nat) : Int)).toNat + 2^b*R)/2^z % 2^t = residue (2^t) (a/((2^z : Nat) : Int)) := by
  obtain ⟨j, hj⟩ : ∃ j, b-1 = z+(t+j) := ⟨b-1-z-t, by omega⟩
  have e : 2^(b-1) = 2^z*(2^t*2^j) := by rw [hj, Nat.pow_add, Nat.pow_add]
  have e2 : 2^b = 2*2^(b-1) := by rw [← Nat.pow_succ', show (b-1).succ = b by omega]
  have z0 : 0 < 2^z := Nat.pow_pos (by decide)
  have t0 : 0 < 2^t := Nat.pow_pos (by decide)
  have x : (((a+((2^(b-1) : Nat) : Int)).toNat : Nat) : Int) = a+((2^(b-1) : Nat) : Int) := Int.toNat_of_nonneg (by omega)
  apply Int.ofNat_inj.mp
  rw [residue_cast t0, Int.natCast_emod, Int.natCast_ediv, Int.natCast_add, x, Int.natCast_mul, e2, e]
  clear x e2 ha e hj room
  generalize 2^z = Z at *
  generalize 2^t = T at *
  generalize 2^j = J at *
  rw [show a+((Z*(T*J) : Nat) : Int)+((2*(Z*(T*J)) : Nat) : Int)*(R:Int) = a+(Z:Int)*((T:Int)*((J:Int)*(1+2*R))) by
    simp only [Int.natCast_mul]; grind,
    Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left]

theorem cutLanes_eq {z b t : Nat} (room : z+t ≤ b-1) (hb : 1 ≤ b) {c : List Int} (small : ∀ a ∈ c, a.natAbs < 2^(b-1)) {n : Nat}
    (hn : n ≤ c.length) :
    cutLanes z b t n (valueN (raised (2^(b-1)) c) (2^b)) = (cutList (2^z) n c).map (residue (2^t)) := by
  induction c generalizing n with
  | nil => rw [Nat.le_zero.mp hn]; rfl
  | cons a c ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have s := small a (by simp)
      have e2 : 2^b = 2*2^(b-1) := by rw [← Nat.pow_succ', show (b-1).succ = b by omega]
      rw [show raised (2^(b-1)) (a::c) = (a+((2^(b-1) : Nat) : Int)).toNat :: raised (2^(b-1)) c from rfl, valueN, cutLanes,
        digit room hb s, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (by omega), Nat.zero_add,
        ih (fun x hx => small x (by simp [hx])) (by simpa using hn), cutList, List.map_cons]

theorem cutList_length' (M : Nat) {n : Nat} {l : List Int} (h : n ≤ l.length) : (cutList M n l).length = n := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n ih =>
    cases l with
    | nil => cases h
    | cons a l => rw [cutList, List.length_cons, ih (by simpa using h)]

theorem loss_drop (M B : Nat) {n : Nat} {l : List Int} (h : n ≤ l.length) :
    loss M B n l = M*Cell.ones B n + B^n*size (l.drop n) B := by
  induction n generalizing l with
  | zero => cases l <;> simp [loss, Cell.ones, size]
  | succ n ih =>
    cases l with
    | nil => cases h
    | cons a l =>
      rw [loss, ih (by simpa using h), Cell.ones, List.drop_succ_cons, Nat.pow_succ']
      grind

theorem finish_once {S : List Nat} {w k t D m : Nat} {p : List Int} {l : List Nat}
    (h : finish S w k t D m p.length (p.map (residue (2^(t+1)))) l = true) : Cell.once S w k 0 t D m p l = true := by
  simp only [Cell.once, finish, divs_eq, forceNat_eq, Nat.pow_zero, Nat.div_one, Nat.zero_add] at h ⊢
  exact h

/-! ### The test proves the same facts -/

/-- What `packed` computes. -/
structure Good (k : Nat) (L : List Int) (a : Pack) : Prop where
  two : 2 ≤ a.b
  len : a.len = L.length
  A : a.A = valueN (L.map Int.natAbs) (a.r+2^k)
  P : a.P = valueN (L.map Int.natAbs) (2^a.b+a.r)
  H : a.H = valueN (List.replicate L.length (2^(a.b-1))) (2^a.b)
  high : a.A < 2^(a.b-1)
  wide : 2^k ≤ 2^(a.b-1)

theorem swift_fine {w k d : Nat} {L : List Int} {U : Nat} {o E : Int} {need : Piece → Int → Int → Nat} {a : Pack} {u : Piece} (good : Good k L a)
    (h : u.swift (spec w (2^k) 0 d) w k d L U o E need a = true) :
    u.Fine L U o E (need u (eval L ((u.band.lo:Int)-o)) (eval L ((u.band.last:Int)-o))) := by
  obtain ⟨two, len, eA, eP, eH, high, wide⟩ := good
  simp only [Piece.swift, forceInt_eq, forceNat_eq, Arc.evalI_eq, forceList_eq, lanesOf_eq, right_eq, mod_eq', Bool.and_eq_true,
    Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h⟩ := h
  obtain ⟨move_le, ⟨first, ⟨over, final⟩, room, small⟩, ⟨deep, lose⟩, h⟩ := h
  obtain ⟨b, ln, r, A, P, H⟩ := a
  dsimp only at *
  subst len eP eH
  generalize hs : (u.band.lo:Int)-o = s at *
  obtain ⟨c, hc⟩ : ∃ c, c = move s L := ⟨_, rfl⟩
  have K0 : 0 < 2^k := Nat.pow_pos (by decide)
  have B2 : 2^b = 2*2^(b-1) := by rw [← Nat.pow_succ', show (b-1).succ = b by omega]
  have cl : c.length = L.length := by rw [hc, move_length]
  have dom : Dom c (moveN r (L.map Int.natAbs)) := hc ▸ dom_move move_le (dom_abs L)
  have eA : valueN (moveN r (L.map Int.natAbs)) (2^k) = A := by rw [valueN_move, eA, Nat.add_comm]
  have eP : valueN (L.map Int.natAbs) (2^b+r) = valueN (moveN r (L.map Int.natAbs)) (2^b) := (valueN_move _ _ _).symm
  rw [eP] at lose
  generalize moveN r (L.map Int.natAbs) = N at *
  have cs : ∀ x ∈ c, x.natAbs < 2^(b-1) := fun x hx => by have := dom_mem dom K0 hx; omega
  have value (x : Int) : eval c x = eval L (x+s) := by rw [hc, eval_move]
  -- The packed polynomial.
  have X := raised_value (2^b) fun x hx => Nat.le_of_lt (cs x hx)
  rw [cl, value] at X
  rw [X, Int.toNat_natCast] at first h room small
  -- The first value.
  have c0 : ((valueN (raised (2^(b-1)) c) (2^b) % 2^b : Nat) : Int) - ((2^(b-1) : Nat) : Int) = eval L s := by
    rw [show eval L s = eval c 0 by rw [value, Int.zero_add]]
    cases c with
    | nil => rw [← cl] at h10; simp at h10; omega
    | cons x c =>
      have sx := cs x (by simp)
      rw [show raised (2^(b-1)) (x::c) = (x+((2^(b-1) : Nat) : Int)).toNat :: raised (2^(b-1)) c from rfl, valueN,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega), eval, Int.zero_mul]
      omega
  rw [c0] at first room small
  -- The last value.
  have last : (((eval L (((2^b : Nat) : Int)+s) % ((2^b-(u.band.n-1) : Nat) : Int)).toNat : Nat) : Int) =
      eval L ((u.band.last:Int)-o) := by
    have W0 : (0:Int) < ((2^b-(u.band.n-1) : Nat) : Int) := by omega
    have nn := Int.emod_nonneg (eval L (((2^b : Nat) : Int)+s)) (Int.ne_of_gt W0)
    obtain ⟨K, eK⟩ := eval_congr c ((2^b : Nat) : Int) ((u.band.n-1 : Nat) : Int)
    rw [value, value, show ((u.band.n-1 : Nat) : Int)+s = (u.band.last:Int)-o by unfold Band.last; omega,
      show ((2^b : Nat) : Int)-((u.band.n-1 : Nat) : Int) = ((2^b-(u.band.n-1) : Nat) : Int) by omega] at eK
    have big : (eval L ((u.band.last:Int)-o)).natAbs ≤ A := by
      rw [show (u.band.last:Int)-o = ((u.band.n-1 : Nat) : Int)+s by unfold Band.last; omega, ← value]
      refine Nat.le_trans (size_bound c (h := 2^k) (by omega)) ?_
      rw [← eA]; exact dom_size dom _
    have ov : eval L (((2^b : Nat) : Int)+s) % ((2^b-(u.band.n-1) : Nat) : Int) + (A:Int) < ((2^b-(u.band.n-1) : Nat) : Int) := by omega
    rw [Int.toNat_of_nonneg nn]
    have dm := Int.emod_add_mul_ediv (eval L (((2^b : Nat) : Int)+s)) ((2^b-(u.band.n-1) : Nat) : Int)
    generalize eval L (((2^b : Nat) : Int)+s) = Q at *
    generalize ((2^b-(u.band.n-1) : Nat) : Int) = W at *
    generalize eval L ((u.band.last:Int)-o) = V at *
    clear h lose final first room small over value cs dom X
    have e : V-Q%W = W*(Q/W-K) := by rw [Int.mul_sub]; omega
    have z : Q/W-K = 0 := by
      rcases Int.lt_trichotomy (Q/W-K) 0 with j | j | j
      · have := Int.mul_le_mul_of_nonneg_left (show Q/W-K ≤ -1 by omega) (Int.le_of_lt W0)
        rw [← e] at this; omega
      · exact j
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ Q/W-K by omega) (Int.le_of_lt W0)
        rw [← e] at this; omega
    rw [z, Int.mul_zero] at e; omega
  rw [last] at final room small
  -- The coefficients that are left out.
  have lose : loss (2^(U-u.band.e)) u.band.n u.band.deg c ≤ u.band.c*2^(U-u.band.e) := by
    have low : valueN (N.drop u.band.deg) u.band.n ≤ A := by
      rw [← eA]; exact Nat.le_trans (valueN_mono _ h4) (valueN_tail K0 N _)
    rw [Nat.pow_mul, valueN_drop (Nat.pow_pos (by decide)) (fun x hx => by have := mem_le K0 hx; omega),
      valueN_mod _ (by omega) (by omega)] at lose
    rw [loss_drop _ _ (by omega)]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (dom_size (dom_drop dom _) _)) _) lose
  -- The test in the lanes.
  have pl : (cutList (2^(U-u.band.e)) u.band.deg c).length = u.band.deg := cutList_length' _ (by omega)
  rw [cutLanes_eq deep (by omega) cs (by omega)] at h
  have h := finish_once (p := cutList (2^(U-u.band.e)) u.band.deg c) (by rw [pl]; exact h)
  subst hs
  have once : u.band.once (spec w (2^k) 0 d) w k d L U o = true := by
    simp only [Band.once, moveI_eq, forceNat_eq, low_eq, forceList_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    rw [← hc]
    exact ⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, Nat.lt_of_lt_of_le h8 h9⟩, h9⟩, lose, h⟩
  exact ⟨h1, h2, h3, room, small, first, final, h5, h6, fun lo hi skip _ hz => Band.once_far once lo hi skip hz⟩

theorem packed_good {k : Nat} {L : List Int} {U r : Nat} {f : Pack → Bool} (h : packed k L U r f = true) :
    ∃ a, Good k L a ∧ f a = true := by
  simp only [packed, forceNat_eq, forceList_eq, hornerN_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  generalize U+100 = b at h
  obtain ⟨⟨⟨two, high⟩, wide⟩, h⟩ := h
  exact ⟨⟨b, L.length, r, _, _, _⟩, ⟨two, rfl, rfl, rfl, rfl, high, wide⟩, h⟩

def Many.Sound (ok : Many) : Prop := ∀ {L U o E r need us}, ok L U o E r need us = true →
  ∀ u ∈ us, u.Fine L U o E (need u (eval L ((u.band.lo:Int)-o)) (eval L ((u.band.last:Int)-o)))

/-- `swift`, or the test by blocks where the table of the lanes has no coefficients. -/
noncomputable def many (S : List Nat) (w k d : Nat) : Many := fun L U o E r need us =>
  cond (Nat.ble 1 d) (swift S w k d L U o E r need us)
    (us.all fun u => Arc.evalI L ((u.band.lo:Int)-o) fun A => Arc.evalI L ((u.band.last:Int)-o) fun B =>
      forceNat (need u A B) fun N => u.ok L U o E N)

theorem many_sound {w k d : Nat} : Many.Sound (many (spec w (2^k) 0 d) w k d) := by
  intro L U o E r need us h u hu
  unfold many at h
  cases c : Nat.ble 1 d with
  | true =>
    rw [c, Bool.cond_true] at h
    obtain ⟨a, good, h⟩ := packed_good h
    exact swift_fine good (List.all_eq_true.mp h u hu)
  | false =>
    rw [c, Bool.cond_false] at h
    have h := List.all_eq_true.mp h u hu
    rw [Arc.evalI_eq, Arc.evalI_eq, forceNat_eq] at h
    exact ok_sound h

/-- Supplies `many` for lanes of `w` bits, up to `2^k` inputs and `d` coefficients. -/
noncomputable def wires (w d k : Nat) (f : Many → Bool) : Bool := powers w d k fun S => f (many S w k d)

theorem wires_spec {w d k : Nat} {f : Many → Bool} (h : wires w d k f = true) : ∃ ok : Many, ok.Sound ∧ f ok = true := by
  rw [wires, powers_eq] at h
  exact ⟨_, many_sound, h⟩

end AsIf.Erf
