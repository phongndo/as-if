import AsIf.MathCore.BesselJDeep

/-!
The range below 8 for `j0f`, `j1f`, `y0f` and `y1f`. There the exact function is a polynomial in `x` up to `2^-122`,
the C code uses polynomials in `x^2` or in the distance to a zero, and bands of consecutive inputs keep away from the
rounding midpoints. The error analysis is in `real/AsIfReal/BesselJNear.lean`.
-/

namespace AsIf.BesselJ
open MathCore EFT.Lane Alg Erf Poly BesselI
open Sweep (forceNat forceNat_eq move)
open Cell (moveI moveI_eq forceInts forceInts_eq)
open Arc (lineFrom evalI evalI_eq)
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### The exact functions -/

/-- The coefficients of `s*p(-x)`. -/
def alt (s : Int) : List Int → List Int
  | [] => []
  | a::l => s*a :: alt (-s) l

/-- `J_n (8*v)` in units of `2^-130`. -/
def jList (n : Nat) : List Int := cond (Nat.beq n 0) (even (alt 1 (besList 0))) (0 :: even (alt 1 (scale 4 (besList 1))))

/-- The function `2^E*p(v)` for the polynomial `p` with the coefficients `L` in units of `2^-U`, where `2^s*x = c + 2^b*v`. -/
structure Local where
  L : List Int
  U : Nat
  b : Nat
  c : Nat
  s : Nat
  E : Nat

def jLocal (n : Nat) : Local := ⟨jList n, 130, 7, 0, 4, 0⟩

/-- For `x = m/2^g` it is `line` at `m - start`, in units of `2^-unit`. -/
def Local.place (D : Local) (g : Nat) : Nat := g + D.b - D.s
def Local.unit (D : Local) (g : Nat) : Nat := D.U + D.place g*(D.L.length-1)
def Local.start (D : Local) (g : Nat) : Nat := D.c*2^(g-D.s)

/-- With the opposite sign for `neg`. -/
def signL (neg : Bool) (l : List Int) : List Int := cond neg (scale (-1) l) l

def Local.line (D : Local) (neg : Bool) (g : Nat) : List Int := lineFrom (D.place g) (D.L.length-1) (signL neg D.L)

noncomputable def Local.lineF (D : Local) (neg : Bool) (g : Nat) (k : List Int → α) : α :=
  forceInts D.L fun L => forceInts (signL neg L) fun S => forceInts (lineFrom (D.place g) (L.length-1) S) k

theorem Local.lineF_eq (D : Local) (neg : Bool) (g : Nat) (k : List Int → α) : D.lineF neg g k = k (D.line neg g) := by
  simp only [Local.lineF, forceInts_eq, Local.line]

/-! ### Polynomials on an interval -/

/-- The coefficients of `k*p(w*x)`. -/
def wide (w : Nat) : Nat → List Int → List Int
  | _, [] => []
  | k, a::l => (k:Int)*a :: wide w (k*w) l

/-- The coefficients of `p((c+w*x)/2^q)`, rounded down. -/
def span (q : Nat) (c : Int) (w : Nat) (l : List Int) : List Int :=
  floorAll (2^(q*(l.length-1))) (wide w 1 (move c (lineFrom q (l.length-1) l)))

noncomputable def spanF (q : Nat) (c : Int) (w : Nat) (l : List Int) (k : List Int → α) : α :=
  moveI c (lineFrom q (l.length-1) l) fun p => forceInts (wide w 1 p) fun p => floorI (2^(q*(l.length-1))) p k

theorem spanF_eq (q : Nat) (c : Int) (w : Nat) (l : List Int) (k : List Int → α) : spanF q c w l k = k (span q c w l) := by
  simp only [spanF, moveI_eq, forceInts_eq, floorI_eq, span]

/-- `p((c+w*x)/2^q)` is not negative on `[-1, 1]`. -/
noncomputable def posF (q : Nat) (c : Int) (w : Nat) (l : List Int) : Bool :=
  spanF q c w l fun p => forceInts (lower l.length p) fun p => below 12 p []

/-! ### Zones -/

/-- The inputs `m/2^g` for `lo ≤ m < hi`, where the code uses its segment `seg`. The function is negative there if
`neg`, and it is monotone, or its size is concave and at most `2^(1-cap)`. -/
structure Zone where
  g : Nat
  lo : Nat
  hi : Nat
  seg : Nat
  neg : Bool
  cap : Nat

/-- The polynomial `L` of the arguments `(c+w*t)/2^q` for `|t| ≤ 1`: it is monotone, or it is concave and below
`2^(U+1-cap)`. -/
noncomputable def arcOk (U cap q : Nat) (c : Int) (w : Nat) (L : List Int) : Bool :=
  forceInts (der L) fun d =>
  cond (Nat.beq cap 0) (or (posF q c w d) (forceInts (scale (-1) d) fun d => posF q c w d))
    (and (forceInts (scale (-1) (der d)) fun d => posF q c w d)
      (spanF q c w L fun p => below 12 [((2^(U+1-cap) : Nat) : Int) - ((2^(U-110) : Nat) : Int)] p))

noncomputable def shapeOk (D : Local) (z : Zone) : Bool :=
  forceInts D.L fun L => forceInts (signL z.neg L) fun L => forceNat (D.place z.g + 1) fun q =>
  forceInt (((z.lo+z.hi : Nat) : Int) - ((2*D.start z.g : Nat) : Int)) fun c => forceNat (z.hi-z.lo) fun w =>
  and (Nat.ble (c.natAbs+w) (2^q)) (arcOk D.U z.cap q c w L)

/-- The error of the code is at most `(a-1)*2^-60 + b*|x-z|*2^-48`, for the zero `z` in units of `2^-149`. -/
structure Seg where
  z : Nat
  a : Nat
  b : Nat

def dist (a c : Nat) : Nat := (a-c) + (c-a)

/-- The room for the errors in units of `2^-(60+g)`. -/
def Seg.need (S : Seg) (g c : Nat) (u : Band) : Nat := S.a*2^g + S.b*2^12*(Nat.max (dist u.lo c) (dist u.last c) + 1)

noncomputable def sliceOk (D : Local) (S : Seg) (z : Zone) (l : List Piece) : Bool :=
  D.lineF z.neg z.g fun L => forceNat (D.unit z.g) fun U => forceInt (D.start z.g : Nat) fun o => forceNat (S.z/2^(149-z.g)) fun c =>
  l.all fun u => forceNat (S.need z.g c u.band) fun need =>
    and (and (Nat.beq u.g z.g) (or (Nat.beq z.cap 0) (Nat.beq u.j z.cap))) (u.ok L U o D.E need)

theorem sliceOk_add {D : Local} {S : Seg} {z : Zone} {a b : Nat} {l : List Piece} (h : sliceOk D S z (l.take a) = true)
    (s : sliceOk D S z ((l.drop a).take b) = true) : sliceOk D S z (l.take (a+b)) = true := by
  simp only [sliceOk, Local.lineF_eq, forceNat_eq, forceInt_eq] at *
  rw [List.take_add, List.all_append, h, s]; rfl

/-- The code on the listed inputs. -/
noncomputable def pointsOk (D : Local) (run : W → (Int → Bool) → Bool) (hard : List (List W)) (z : Zone) (l : List Piece) : Bool :=
  D.lineF false z.g fun L => forceNat (D.unit z.g - 100 - D.E) fun U => forceInt (D.start z.g : Nat) fun o =>
  l.all fun u => forceNat (u.band.lo+u.band.n) fun top => u.band.skip.all fun m => or (Nat.ble top m)
    (forceWord (BesselI.wordOf z.g m) fun x => or (hard.any fun l => l.getD 0 0 == x)
      (run x fun t => evalI L ((m:Int)-o) fun S => forceInt (S >>> U) fun a => Run.sameR t a))

theorem pointsOk_add {D : Local} {run : W → (Int → Bool) → Bool} {hard : List (List W)} {z : Zone} {a b : Nat} {l : List Piece}
    (h : pointsOk D run hard z (l.take a) = true) (s : pointsOk D run hard z ((l.drop a).take b) = true) :
    pointsOk D run hard z (l.take (a+b)) = true := by
  simp only [pointsOk, Local.lineF_eq, forceNat_eq, forceInt_eq] at *
  rw [List.take_add, List.all_append, h, s]; rfl

/-- All checks of one zone. -/
structure ZoneOk (D : Local) (S : Seg) (run : W → (Int → Bool) → Bool) (hard : List (List W)) (z : Zone) (l : List Piece) : Prop where
  size : (Nat.ble D.s z.g && Nat.ble z.g 149 && Nat.blt z.lo z.hi && Nat.ble z.cap 60) = true
  shape : shapeOk D z = true
  cover : chain z.hi l z.lo = true
  slice : sliceOk D S z l = true
  points : pointsOk D run hard z l = true

theorem ZoneOk.of {D : Local} {S : Seg} {run : W → (Int → Bool) → Bool} {hard : List (List W)} {z : Zone} {l : List Piece} {a b : Nat}
    (easy : ((Nat.ble D.s z.g && Nat.ble z.g 149 && Nat.blt z.lo z.hi && Nat.ble z.cap 60) && chain z.hi l z.lo &&
      Nat.ble l.length a && Nat.ble l.length b) = true) (shape : shapeOk D z = true)
    (slice : sliceOk D S z (l.take a) = true) (points : pointsOk D run hard z (l.take b) = true) : ZoneOk D S run hard z l := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at easy
  obtain ⟨⟨⟨size, cover⟩, a1⟩, b1⟩ := easy
  rw [List.take_of_length_le a1] at slice
  rw [List.take_of_length_le b1] at points
  exact ⟨size, shape, cover, slice, points⟩

/-- The input `m/2^g` as a word. -/
def Zone.at (z : Zone) (m : Nat) : Nat := (149-z.g)*2^23 + m

/-- The zones follow each other from the word `a` up to `e`, and each lies between the bounds `cuts` of its segment. -/
def zonesOk (cuts : List Nat) : List Zone → Nat → Nat → Bool
  | [], a, e => Nat.beq a e
  | z::l, a, e => Nat.beq (z.at z.lo) a && (Nat.ble (2^23) z.lo || Nat.beq z.g 149) && Nat.ble z.hi (2^24) && Nat.ble z.g 149 &&
      Nat.ble (cuts.getD z.seg (2^32)) (z.at z.lo) && Nat.ble (z.at z.hi) (cuts.getD (z.seg+1) 0) && zonesOk cuts l (z.at z.hi) e

theorem zones_spec {cuts : List Nat} {l : List Zone} {a e w : Nat} (h : zonesOk cuts l a e = true) (lo : a ≤ w) (hi : w < e) :
    ∃ i : Nat, ∃ z : Zone, l[i]? = some z ∧ ∃ m, z.lo ≤ m ∧ m < z.hi ∧ w = z.at m ∧ (2^23 ≤ m ∨ z.g = 149) ∧ m < 2^24 ∧ z.g ≤ 149 ∧
      cuts.getD z.seg (2^32) ≤ w ∧ w < cuts.getD (z.seg+1) 0 := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons z l ih =>
    simp only [zonesOk, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    by_cases c : w < z.at z.hi
    · unfold Zone.at at *
      have k : w = (149-z.g)*2^23 + (w - (149-z.g)*2^23) := by omega
      exact ⟨0, z, rfl, w - (149-z.g)*2^23, by omega, by omega, k, h2.imp (fun h => by omega) id, by omega, h4, by omega, by omega⟩
    · obtain ⟨i, r⟩ := ih h7 (by omega)
      exact ⟨i+1, r⟩

/-- An input of the table, with its result `w`. -/
noncomputable def entryOk (D : Local) (g m : Nat) (w : W) : Bool :=
  D.lineF false g fun L => forceNat (D.unit g - 100 - D.E) fun U => and (decide (finite w))
    (evalI L ((m:Int)-(D.start g : Nat)) fun S => forceInt (S >>> U) fun a => forceInt (val w) fun t => Run.sameR t a)

/-- The entries of a table below 8. -/
def lowOk (D : Local) (hard : List (List W)) : Prop := ∀ l ∈ hard, (l.getD 0 0).toNat < 0x41000000 →
  0x32800000 ≤ (l.getD 0 0).toNat ∧ entryOk D (150 - (l.getD 0 0).toNat/2^23) (2^23 + (l.getD 0 0).toNat%2^23) (l.getD 1 0) = true

/-! ### The code -/

/-- `x - z` for the zero `z = c1 + c2 + c3`. -/
def zeroArg (c1 c2 c3 x : W) : DF := asif_df_add_f (asif_df_add_f (asif_df_2sum x (fneg c1)) (fneg c2)) (fneg c3)

/-- `(x-z)*T(x-z)`. -/
def zeroOf (T : List DF) (c1 c2 c3 x : W) : DF := asif_df_mul (zeroArg c1 c2 c3 x) (evalJ T (zeroArg c1 c2 c3 x))

/-- `T(x^2)`. -/
def evenOf (T : List DF) (x : W) : DF := evalJ T (asif_df_2prod x x)

/-- `T(x^2)*x`. -/
def oddOf (T : List DF) (x : W) : DF := asif_df_mul_f (evenOf T x) x

namespace Run

noncomputable def zeroArgR (c1 c2 c3 x : W) (k : Int → Int → Nat → Bool) : Bool :=
  wordK x fun a e => wordK (fneg c1) fun b f => twoP (Nat.add (maxE e f) 2) a b fun s t e =>
  wordK (fneg c2) fun b f => addW s t e b f fun s t e => wordK (fneg c3) fun b f => addW s t e b f k

theorem zeroArgR_sound {c1 c2 c3 x : W} {k : Int → Int → Nat → Bool} (h : zeroArgR c1 c2 c3 x k = true) :
    ∃ s t e, IsD (zeroArg c1 c2 c3 x) s t ∧ k s t e = true := by
  unfold zeroArgR at h
  obtain ⟨_, i0, h⟩ := wordK_sound h
  obtain ⟨_, i1, h⟩ := wordK_sound h
  obtain ⟨_, _, _, d0, h⟩ := twoP_sound i0 i1 h
  obtain ⟨_, i2, h⟩ := wordK_sound h
  obtain ⟨_, _, _, d1, h⟩ := addW_sound d0 i2 h
  obtain ⟨_, i3, h⟩ := wordK_sound h
  exact addW_sound d1 i3 h

noncomputable def zeroR (C : List Coef) (c1 c2 c3 x : W) (k : Int → Bool) : Bool :=
  zeroArgR c1 c2 c3 x fun s t e => polyR C s t e fun ph pl pe => mulD s t e ph pl pe fun h l _ => forceInt (h+l) k

theorem zeroR_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {c1 c2 c3 x : W} {k : Int → Bool}
    (h : zeroR C c1 c2 c3 x k = true) : ∃ s t, IsD (zeroOf T c1 c2 c3 x) s t ∧ k (s+t) = true := by
  unfold zeroR at h
  obtain ⟨_, _, _, d, h⟩ := zeroArgR_sound h
  obtain ⟨_, _, _, p, h⟩ := polyR_sound ok d h
  obtain ⟨_, _, _, r, h⟩ := mulD_sound d p h
  rw [forceInt_eq] at h
  exact ⟨_, _, r, h⟩

noncomputable def evenK (C : List Coef) (x : W) (k : Int → Int → Nat → Bool) : Bool :=
  wordK x fun a e => prodP (Nat.add (Nat.add e e) 2) a a fun h l _ e => polyR C h l (Nat.sub e 149) k

theorem evenK_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {x : W} {k : Int → Int → Nat → Bool}
    (h : evenK C x k = true) : ∃ s t e, IsD (evenOf T x) s t ∧ k s t e = true := by
  unfold evenK at h
  obtain ⟨_, i, h⟩ := wordK_sound h
  obtain ⟨_, _, _, s, h⟩ := prodP_sound i.fin i.eq i.fin i.eq h
  exact polyR_sound ok s h

noncomputable def evenR (C : List Coef) (x : W) (k : Int → Bool) : Bool := evenK C x fun h l _ => forceInt (h+l) k

theorem evenR_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {x : W} {k : Int → Bool}
    (h : evenR C x k = true) : ∃ s t, IsD (evenOf T x) s t ∧ k (s+t) = true := by
  obtain ⟨_, _, _, r, h⟩ := evenK_sound ok h
  rw [forceInt_eq] at h
  exact ⟨_, _, r, h⟩

noncomputable def oddR (C : List Coef) (x : W) (k : Int → Bool) : Bool :=
  evenK C x fun h l e => wordK x fun a f => mulW h l e a f fun h l _ => forceInt (h+l) k

theorem oddR_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {x : W} {k : Int → Bool}
    (h : oddR C x k = true) : ∃ s t, IsD (oddOf T x) s t ∧ k (s+t) = true := by
  obtain ⟨_, _, _, r, h⟩ := evenK_sound ok h
  obtain ⟨_, i, h⟩ := wordK_sound h
  obtain ⟨_, _, _, r, h⟩ := mulW_sound r i.fin i.eq h
  rw [forceInt_eq] at h
  exact ⟨_, _, r, h⟩

/-- The input `m*2^(e-20)` of the table, with its result `w`, against the exact value. -/
noncomputable def hardR (second shift : Bool) (X : Exact) (e m : Nat) (w : W) : Bool :=
  forceNat (halfExpo (BitVec.ofNat 32 ((e+129)*2^23 + m))).toNat fun k => and (decide (finite w))
    (forceInt (val w*((2^k : Nat) : Int)) fun t =>
      exactF (second == shift) X e m fun a => sameR t (cond (second && shift) (-a) a))

/-- The entries of a table from 8 on. -/
def hardOk (second shift : Bool) (X : Exact) (hard : List (List W)) : Prop := ∀ l ∈ hard, 0x41000000 ≤ (l.getD 0 0).toNat →
  (l.getD 0 0).toNat < 0x7f800000 ∧ hardR second shift X ((l.getD 0 0).toNat/2^23 - 130) (2^23 + (l.getD 0 0).toNat%2^23) (l.getD 1 0) = true

end Run

/-! ### The list of the sweeps -/

theorem rows_one {C : List Nat → Prop} (h : C [0, 1, 2, 3, 4, 5, 6, 7]) : ∀ j < 8, ∃ js, j ∈ js ∧ C js :=
  fun j hj => ⟨[0, 1, 2, 3, 4, 5, 6, 7], by simp only [List.mem_cons]; omega, h⟩

theorem rows_two {C : List Nat → Prop} (h : C [0, 1, 2, 3]) (h' : C [4, 5, 6, 7]) : ∀ j < 8, ∃ js, j ∈ js ∧ C js := fun j hj => by
  rcases Nat.lt_or_ge j 4 with c | c
  · exact ⟨[0, 1, 2, 3], by simp only [List.mem_cons]; omega, h⟩
  · exact ⟨[4, 5, 6, 7], by simp only [List.mem_cons]; omega, h'⟩

theorem rows_none {P : Nat → Prop} (a : Nat) : ∀ e, a ≤ e → e < a → P e := fun _ h1 h2 => absurd h1 (Nat.not_le.mpr h2)

theorem rows_add {P : Nat → Prop} {a n : Nat} (h : ∀ e, a ≤ e → e < n → P e) (p : P n) : ∀ e, a ≤ e → e < n+1 → P e := fun e h1 h2 => by
  rcases Nat.lt_or_ge e n with c | c
  · exact h e h1 c
  · exact (show n = e by omega) ▸ p

/-! ### The tables -/

/-- As `reach`, for tables with very small last coefficients: every bound is at least `2^-60/Q`. -/
def climb (Q : Rat) : List DF → Bool × Rat × Rat
  | [] => (true, 0, 0)
  | [c] => (wordsOk c, max (((val c.hi).natAbs : Rat)/2^149) (1/2^60/Q), 0)
  | c::d::l =>
    let r := climb Q (d::l)
    (r.1 && wordsOk c && decide (1/2^60 ≤ r.2.1*Q) && decide (r.2.1*Q ≤ 2^60) &&
        decide (((val c.hi).natAbs : Rat)/2^149 + r.2.1*Q*(1+1/2^19) ≤ 2^60),
      max ((((val c.hi).natAbs : Rat)/2^149 + r.2.1*Q*(1+1/2^19))*(1+1/2^19)) (1/2^60/Q),
      r.2.2*(Q*(1+1/2^20)) + (prodErr*(r.2.1*Q) + (3+1/2^6)*(((val c.hi).natAbs : Rat)/2^149 + r.2.1*Q*(1+1/2^19)))/2^48)

/-- Horner's scheme for arguments of size at most `Q`. -/
def reachAt (Q : Rat) (T : List DF) (A E : Rat) : Bool :=
  (climb Q T).1 && decide ((climb Q T).2.1 ≤ A) && decide ((climb Q T).2.2 ≤ E/2^48)

/-- Bounds of the polynomial and of its derivative for arguments of size at most `Q`. -/
def slopeAt (Q : Rat) : List DF → Rat × Rat
  | [] => (0, 0)
  | c::l => let r := slopeAt Q l
    ((((val c.hi).natAbs + (val c.lo).natAbs : Nat) : Rat)/2^149 + Q*r.1, r.1 + Q*r.2)

/-- `T(y)` is within `δ*2^-149` of `2^s*p(y/64)`, with units of `2^-(130+s)`, for `y` from 0 to 4. -/
noncomputable def evenTab (T : List DF) (s δ : Nat) (p : List Int) : Bool :=
  forceInts (ints T) fun c => spanF 1 4 4 c fun A => forceInts p fun p => spanF 7 4 4 p fun B => forceInts (scale (2^s) B) fun B =>
  forceInts (sub A B) fun d => below 12 [(δ:Int)] d

/-- `(f(z+d)-f(z))/d` in units of `2^-149`, for `d = (p+w*t)/2^e` and `z = Z/2^149`, rounded down. -/
noncomputable def slopeF (Z : Nat) (D : Local) (e : Nat) (p : Int) (w : Nat) (k : Int → List Int → Bool) : Bool :=
  forceInts D.L fun L => forceNat (149-D.s+D.b) fun G => forceNat (L.length-1) fun n =>
  moveI ((Z:Int) - ((D.c*2^(149-D.s) : Nat) : Int)) (lineFrom G n L) fun N => match N with
  | [] => false
  | a::N => forceInts (wide (2^(149-e)) 1 N) fun M => moveI p M fun M => forceInts (wide w 1 M) fun M =>
    floorI (2^(G*n+D.U-298)) M fun A => k a A

/-- `d*T(d)` is within `|d|*δ*2^-149 + 2^-61` of the function, and the function at the zero is at most `2^-62`. -/
noncomputable def zeroTab (T : List DF) (Z : Nat) (D : Local) (e : Nat) (p : Int) (w δ : Nat) : Bool :=
  slopeF Z D e p w fun a A => and (Nat.beq D.E 0 && Nat.ble D.s 149 && Nat.ble 298 ((149-D.s+D.b)*(D.L.length-1)+D.U) &&
      Nat.ble (a.natAbs) (2^((149-D.s+D.b)*(D.L.length-1)+D.U-62)))
    (forceInts (ints T) fun c => spanF e p w c fun B => forceInts (sub B A) fun d => below 12 [(δ:Int)] d)

/-- The zero `c1+c2+c3`: `c1` is a multiple of `2^-u`, as the inputs are, and `c2` is at most half of that unit. -/
def zeroOk (c1 c2 c3 : W) (u : Nat) : Bool :=
  decide (finite c1) && decide (finite c2) && decide (finite c3) && decide (((2^(149-u) : Nat) : Int) ∣ val c1) && Nat.ble u 149 &&
    Nat.ble (2^21*(val c3).natAbs) (val c2).natAbs && Nat.ble (2*(val c2).natAbs) (2^(149-u)) && Nat.ble (2^119) (val c2).natAbs &&
    Nat.ble (val c1).natAbs (2^152)

/-- The error of `d*T(d)` for `|d| ≤ Q` is at most `b*|d|*2^-48`, where `δ` is that of the table. -/
def zeroFit (T : List DF) (Q A E : Rat) (δ b : Nat) : Bool :=
  reachAt Q T A E && decide (0 ≤ Q ∧ 1/2^20 ≤ A ∧ A ≤ 2^20 ∧ 0 ≤ E ∧
    607/100*A + 1001/1000*E + 507/100*((slopeAt Q T).1 + (slopeAt Q T).2*Q) + ((δ+2^11 : Nat) : Rat)/2^101 ≤ b)

/-- The largest argument of the tables in `x^2`. -/
def squareMax : Rat := 4*(1+1/2^10)

/-- The table `T` in `x^2` for order `n`: the errors `E*2^-48` of Horner's scheme and `δ*2^-149` of the coefficients. -/
noncomputable def squareFit (T : List DF) (n : Nat) (A E : Rat) (δ : Nat) : Bool :=
  reachAt squareMax T A E && decide ((slopeAt squareMax T).2 ≤ 2^10 ∧ 1/2^20 ≤ A ∧ A ≤ 2^20 ∧ 0 ≤ E) &&
    evenTab T (19-n) δ (alt 1 (besList n))

end AsIf.BesselJ
