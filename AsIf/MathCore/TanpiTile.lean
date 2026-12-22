import AsIf.MathCore.SincosMono

/-!
The inputs `t = m/2^g` of the tangent and the cotangent, cut into tiles. On a tile the quotient of
the two polynomials is far from every rounding midpoint, except at listed inputs. The sweeps work
on polynomials that approximate the quotient; the kernel checks how well.
-/

namespace AsIf.Sincos
open MathCore Stage Real32 Model Poly

/-! ### The cosine decreases -/

theorem cos_slope_check : relate (2^100) [(2^155, 2^155), (2^155, 2^155)]
    [(slopeEx (v 0) (v 1) cosPi, (-(5*2^160), 5*2^160))] = true := by decide +kernel

theorem cos_anti' {x y : Rat} (hx : 0 ≤ x ∧ x ≤ 1/4) (hy : 0 ≤ y ∧ y ≤ 1/4) (h : y ≤ x) :
    horner (piPoly true) x ≤ horner (piPoly true) y := by
  have up := unit_pos
  have sq {x : Rat} (hx : 0 ≤ x ∧ x ≤ 1/4) : In (2^155, 2^155) (x*x) := by
    have a := Rat.mul_nonneg hx.1 hx.1
    have b := Rat.mul_le_mul_of_nonneg_left hx.2 hx.1
    have a := Rat.mul_nonneg a (Rat.le_of_lt up)
    have b := Rat.mul_le_mul_of_nonneg_right (show x*x ≤ 1/16 by grind) (Rat.le_of_lt up)
    have e : ((2^155 : Int) : Rat) = 1/32*unit := by decide +kernel
    have e' : ((2^155 : Nat) : Rat) = 1/32*unit := by decide +kernel
    unfold In Within
    dsimp only
    rw [e, e']
    constructor <;> grind
  have c := relate_sound cos_slope_check (v := [x*x, y*y]) ⟨sq hx, sq hy, trivial⟩ _
    (List.mem_singleton.mpr rfl)
  simp only [Ex.value, slopeEx_value, List.getD_cons_zero, List.getD_cons_succ] at c
  have s := slope_eq cosPi (x*x) (y*y)
  have shape : piPoly true = evens cosPi := by decide +kernel
  rw [shape, horner_evens, horner_evens]
  have neg : slope cosPi (x*x) (y*y) ≤ 0 := by
    apply Rat.le_of_mul_le_mul_right _ up
    unfold In Within at c
    dsimp only at c
    have e : ((-(5*2^160) : Int) : Rat) = -((5*2^160 : Nat) : Rat) := by decide +kernel
    rw [e] at c
    grind
  have p1 := Rat.mul_nonneg (show 0 ≤ x - y by grind) (show 0 ≤ x + y by grind)
  have := Rat.mul_nonneg p1 (show 0 ≤ -slope cosPi (x*x) (y*y) by grind)
  generalize slope cosPi (x*x) (y*y) = S at *
  grind

theorem cos_anti {g a b : Nat} (g2 : 2 ≤ g) (h : a ≤ b) (hb : b ≤ 2^(g-2)) :
    eval (line true g) b ≤ eval (line true g) a := by
  rw [← Rat.intCast_le_intCast, eval_line, eval_line]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Rat.pow_pos (by decide)))
  apply cos_anti' (quarter g2 hb) (quarter g2 (Nat.le_trans h hb))
  have p : (0:Rat) < 2^g := Rat.pow_pos (by decide)
  have c : (((a:Int)):Rat) ≤ ((b:Int):Rat) := Rat.intCast_le_intCast.mpr (by omega)
  generalize (((a:Int)):Rat) = A at *
  generalize (((b:Int)):Rat) = B at *
  generalize (2:Rat)^g = G at *
  apply Rat.le_of_mul_le_mul_left _ p
  have : G*(A/G) = A := by grind
  have : G*(B/G) = B := by grind
  grind

end AsIf.Sincos

namespace AsIf.Tanpi
open MathCore Real32 Poly Sincos Packed Sweep
open EFT.Lane (forceInt forceInt_eq)

/-! ### Polynomials with every coefficient evaluated -/

noncomputable def forceInts : List Int → (List Int → Bool) → Bool
  | [], f => f []
  | c::l, f => forceInt c fun c => forceInts l fun l => f (c::l)

theorem forceInts_eq (l : List Int) (f : List Int → Bool) : forceInts l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => rw [forceInts, forceInt_eq, ih]

noncomputable def product : List Int → List Int → (List Int → Bool) → Bool
  | [], _, f => f []
  | a::l, r, f => product l r fun s => forceInts (add (scale a r) (0::s)) f

theorem product_eq (l r : List Int) (f : List Int → Bool) : product l r f = f (mul l r) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [product, ih, forceInts_eq, mul]

/-! ### Tiles -/

/-- `len` inputs. If `q` is empty, each is checked by itself. Otherwise `q` approximates the
quotient, in units of `2^-w`, and a sweep of `blocks` blocks of `2^k` inputs shows that `q` is at
least `D` from every midpoint. `skip` lists the exceptions. -/
structure Piece where
  len : Nat
  k : Nat
  blocks : Nat
  w : Nat
  D : Nat
  q : List Int
  skip : List Nat

/-- The inputs `m/2^g` with `m0 ≤ m < m1`. The function is the cotangent if `flip` is true, and
otherwise the tangent, times `2^-p`. The midpoints are the odd multiples of `2^-h`. The errors of
the sine and the cosine are at most `ds*2^-es` and `dc*2^-ec`; the unrounded quotient is within
`d*2^-e` of the function. The analysis of the core takes the inputs as `m*2^sh/2^(g+sh)`, because
its accuracy depends on the grid. -/
structure Tile where
  flip : Bool
  g : Nat
  sh : Nat
  m0 : Nat
  m1 : Nat
  p : Nat
  h : Nat
  ds : Nat
  es : Nat
  dc : Nat
  ec : Nat
  d : Nat
  e : Nat
  pieces : List Piece

namespace Tile

/-- The polynomials have the unit `2^-t.unit`. -/
def unit (t : Tile) : Nat := 200+24*t.g

/-- The numerator and the denominator. -/
def top (t : Tile) (m : Int) : Int := eval (line t.flip t.g) m
def bot (t : Tile) (m : Int) : Int := eval (line (!t.flip) t.g) m

/-- The function that the sweeps cover, rounded down. -/
def target (t : Tile) (m : Int) : Int := t.top m*2^(t.unit-t.p)/t.bot m

/-- Half the spacing of the results, and the error. -/
def half (t : Tile) : Int := 2^(t.unit-t.h)
def margin (t : Tile) : Nat := t.d*2^(t.unit-t.e)

/-- Where the function is smallest and largest. -/
def least (t : Tile) : Nat := if t.flip then t.m1-1 else t.m0
def most (t : Tile) : Nat := if t.flip then t.m0 else t.m1-1

def inside (t : Tile) : Bool :=
  decide (25 ≤ t.g) && decide (t.g + t.sh ≤ 48) && decide (t.m1-1 ≤ 2^(t.g-2)) && decide (1 ≤ t.m0) &&
    decide (t.m0 < t.m1) && decide (t.p ≤ 100) && decide (t.h ≤ 150) && decide (t.e ≤ 200) &&
    decide (t.es ≤ 200) && decide (t.ec ≤ 200)

/-- The errors of the numerator and the denominator. -/
def errTop (t : Tile) : Nat := if t.flip then t.dc*2^(t.unit-t.ec) else t.ds*2^(t.unit-t.es)
def errBot (t : Tile) : Nat := if t.flip then t.ds*2^(t.unit-t.es) else t.dc*2^(t.unit-t.ec)

/-- A bound `Y` for the quotient of the pairs, and the comparison of all errors with the margin `Δ`.
`N` and `M` are the numerator and the denominator where the function is largest, and `dn` and `dm`
are their errors. The division adds `17*2^-48` of the numerator. -/
def small (U F G Δ : Nat) (N M : Int) (dn dm : Nat) : Bool :=
  let Y := (N + dn)*(2^U + 17*2^(U-48))/(M - dm) + 1
  decide (0 ≤ Y) && decide (Y*dm + 17*2^(U-48)*(N + dn) + dn*2^U < ((Δ:Int) - F - G)*M)

/-- The conditions of `inside`, the errors, and the binade of the results. -/
noncomputable def shape (t : Tile) : Bool :=
  t.inside &&
  forceInt (t.top t.least) fun Na => forceInt (t.bot t.least) fun Ma =>
  forceInt (t.top t.most) fun Nb => forceInt (t.bot t.most) fun Mb =>
  decide (2^(t.unit-38) + (t.errTop:Int) ≤ Na) && decide (2^(t.unit-38) + (t.errBot:Int) ≤ Mb) &&
  decide (Nb + t.errTop ≤ 2^(t.unit+2)) && decide (Ma + t.errBot ≤ 2^(t.unit+2)) &&
  small t.unit (2^(120+24*t.g+t.p)) (2^t.p) (t.margin*2^t.p) Nb Mb t.errTop t.errBot &&
  decide (((2^25-1)*t.half + 2*t.margin + 4)*Ma ≤ 2*(Na*2^(t.unit-t.p))) &&
  decide (Nb*2^(t.unit-t.p) < (2^25+1)*t.half*Mb)

/-- The runs of the sine and the cosine on the tile. -/
def wave (t : Tile) (cos : Bool) : Run :=
  ⟨cos, t.g+t.sh, t.m0*2^t.sh, (t.m1-1)*2^t.sh+1, (t.m1-1)*2^t.sh+1, 0, 0, if cos then t.dc else t.ds,
    if cos then t.ec else t.es, []⟩

noncomputable def ranges (t : Tile) : Bool := (t.wave false).rangeCheck && (t.wave true).rangeCheck

/-- The check of `n` single inputs from `a` on. -/
noncomputable def single (t : Tile) (skip : List Nat) (n a : Nat) : Bool :=
  forceInts (line t.flip t.g) fun N => forceInts (line (!t.flip) t.g) fun M =>
  forceInt (2^(t.unit-t.p)) fun U => forceInt t.half fun H => forceNat t.margin fun D =>
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih a =>
    (skip.contains a || forceInt (eval N (a:Nat)*U/eval M (a:Nat)) fun P =>
      decide ((D:Int) ≤ (P % (2*H) - H).natAbs)) && forceNat (a+1) ih) n a

/-- `q` approximates the quotient on the piece that starts at `a`. `M` is a lower bound of the
denominator. -/
noncomputable def close (t : Tile) (a : Nat) (M : Int) (c : Piece) : Bool :=
  forceInts (move a (line (!t.flip) t.g)) fun m => forceInts (move a (line t.flip t.g)) fun n =>
  product c.q m fun q => forceInts (add (scale (2^(t.unit-c.w)) q) (scale (-2^(t.unit-t.p)) n)) fun r =>
  decide (((t.margin:Int) + 1)*M + (size r c.len : Nat) ≤ (c.D:Int)*2^(t.unit-c.w)*M)

noncomputable def clear (t : Tile) (a : Nat) (M : Int) (c : Piece) : Bool :=
  cond c.q.isEmpty (single t (c.skip.map (a+·)) c.len a)
    (close t a M c && decide (c.w ≤ t.unit) && decide (71 + t.h ≤ c.w) &&
      decide (c.len ≤ c.blocks*2^c.k) &&
      forceMoments (moments (73+3*c.k) c.k) fun s =>
        sweep s (73+3*c.k) c.k (c.w-t.h-71) 71 c.D c.blocks c.q c.skip)

noncomputable def clearFrom (t : Tile) (M : Int) : Nat → List Piece → Bool
  | a, [] => Nat.ble t.m1 a
  | a, c::l => clear t a M c && forceNat (a+c.len) fun a => clearFrom t M a l

/-- The sweeps of a tile. -/
noncomputable def far (t : Tile) : Bool := forceInt (t.bot t.most) fun M => clearFrom t M t.m0 t.pieces

def pointsFrom : Nat → List Piece → List Nat
  | _, [] => []
  | a, c::l => c.skip.map (a+·) ++ pointsFrom (a+c.len) l

/-- The exceptions of a tile. -/
def points (t : Tile) : List Nat := pointsFrom t.m0 t.pieces

end Tile

end AsIf.Tanpi
