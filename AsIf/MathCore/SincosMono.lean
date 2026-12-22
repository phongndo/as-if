import AsIf.MathCore.SincosValue

/-!
The polynomial of the sine increases on `[0, 1/4]`, and the one of the cosine stays between
`11/16` and 1. So the ends of a run bound the results of the whole run.
-/

namespace AsIf.Sincos
open MathCore Stage Real32 Model Poly

/-- `(l(x) - l(y))/(x - y)`. -/
def slope : List Int → Rat → Rat → Rat
  | [], _, _ => 0
  | _::l, x, y => horner l x + y*slope l x y

theorem slope_eq (l : List Int) (x y : Rat) : horner l x - horner l y = (x-y)*slope l x y := by
  induction l with
  | nil => simp only [horner, slope]; grind
  | cons c l ih =>
    simp only [horner, slope]
    generalize horner l x = X at *
    generalize horner l y = Y at *
    generalize slope l x y = S at *
    grind

def slopeEx (a b : Ex) : List Int → Ex
  | [] => .const 0
  | _::l => .add (.poly l a) (.mul b (slopeEx a b l))

theorem slopeEx_value (f : Nat → Rat) (a b : Ex) (l : List Int) :
    (slopeEx a b l).value f = slope l (a.value f) (b.value f) := by
  induction l with
  | nil => simp only [slopeEx, Ex.value, slope]; decide +kernel
  | cons c l ih => simp only [slopeEx, Ex.value, slope, ih]

def alternate : List Int → List Int
  | a::_::l => a :: alternate l
  | l => l

/-- `sin (π*x) = x*sinPi(x^2)` and `cos (π*x) = cosPi(x^2)`, as polynomials. -/
def sinPi : List Int := alternate (piPoly false).tail
def cosPi : List Int := alternate (piPoly true)

theorem pi_shape : piPoly false = odds sinPi ∧ piPoly true = evens (2^160 :: cosPi.tail) := by
  decide +kernel

abbrev squareOf (i : Nat) : Ex := .mul (v i) (v i)

theorem slope_check : relate (2^100) [(2^157, 2^157), (2^157, 2^157)]
    [(.add (.poly sinPi (squareOf 0)) (.mul (.mul (v 1) (pair 0 1))
      (slopeEx (squareOf 0) (squareOf 1) sinPi)), (5*2^159, 5*2^159))] = true := by decide +kernel

theorem cos_check' : relate (2^100) [(2^155, 2^155)]
    [(.poly cosPi.tail (v 0), (-(5*2^159), 5*2^159))] = true := by decide +kernel

theorem quarter {g m : Nat} (g2 : 2 ≤ g) (h : m ≤ 2^(g-2)) :
    0 ≤ ((m:Int):Rat)/2^g ∧ ((m:Int):Rat)/2^g ≤ 1/4 := by
  have p : (0:Rat) < 2^(g-2) := Rat.pow_pos (by decide)
  have e : (2:Rat)^g = 2^(g-2)*4 := by
    rw [show (4:Rat) = 2^2 from rfl, ← two_pow]; congr 1; omega
  have a := Rat.natCast_le_natCast.mpr h
  have b : (0:Rat) ≤ (m:Nat) := Rat.natCast_nonneg
  rw [Rat.natCast_pow, show ((2:Nat):Rat) = 2 from rfl] at a
  rw [e, Rat.intCast_natCast]
  generalize (2:Rat)^(g-2) = G at *
  generalize ((m:Nat):Rat) = M at *
  have x : G*(M/(G*4)) = M/4 := by grind
  constructor <;> apply Rat.le_of_mul_le_mul_left _ p <;> grind

theorem in_quarter {x : Rat} (h : 0 ≤ x ∧ x ≤ 1/4) : In (2^157, 2^157) x := by
  have up := unit_pos
  have a := Rat.mul_le_mul_of_nonneg_right h.2 (Rat.le_of_lt up)
  have b := Rat.mul_nonneg h.1 (Rat.le_of_lt up)
  have e : ((2^157 : Int) : Rat) = 1/8*unit := by decide +kernel
  have e' : ((2^157 : Nat) : Rat) = 1/8*unit := by decide +kernel
  unfold In Within
  dsimp only
  rw [e, e']
  constructor <;> grind

theorem sin_mono' {x y : Rat} (hx : 0 ≤ x ∧ x ≤ 1/4) (hy : 0 ≤ y ∧ y ≤ 1/4) (h : y ≤ x) :
    horner (piPoly false) y ≤ horner (piPoly false) x := by
  have c := relate_sound slope_check (v := [x, y]) ⟨in_quarter hx, in_quarter hy, trivial⟩ _
    (List.mem_singleton.mpr rfl)
  simp only [Ex.value, slopeEx_value, List.getD_cons_zero, List.getD_cons_succ] at c
  have s := slope_eq sinPi (x*x) (y*y)
  rw [pi_shape.1, horner_odds, horner_odds]
  have up := unit_pos
  have pos : 0 ≤ horner sinPi (x*x) + y*(x+y)*slope sinPi (x*x) (y*y) := by
    apply Rat.le_of_mul_le_mul_right _ up
    unfold In Within at c
    dsimp only at c
    have e : ((5*2^159 : Int) : Rat) = ((5*2^159 : Nat) : Rat) := by decide +kernel
    rw [e] at c
    grind
  have := Rat.mul_nonneg (show 0 ≤ x - y by grind) pos
  generalize horner sinPi (x*x) = X at *
  generalize horner sinPi (y*y) = Y at *
  generalize slope sinPi (x*x) (y*y) = S at *
  have e : x*X - y*Y = (x-y)*(X + y*(x+y)*S) := by
    have : Y = X - (x*x - y*y)*S := by grind
    rw [this]; grind
  grind

theorem cos_range' {x : Rat} (hx : 0 ≤ x ∧ x ≤ 1/4) :
    11/16 ≤ horner (piPoly true) x ∧ horner (piPoly true) x ≤ 1 := by
  have up := unit_pos
  have sq : 0 ≤ x*x ∧ x*x ≤ 1/16 := by
    have a := Rat.mul_nonneg hx.1 hx.1
    have b := Rat.mul_le_mul_of_nonneg_left hx.2 hx.1
    constructor <;> grind
  have bx : In (2^155, 2^155) (x*x) := by
    have a := Rat.mul_le_mul_of_nonneg_right sq.2 (Rat.le_of_lt up)
    have b := Rat.mul_nonneg sq.1 (Rat.le_of_lt up)
    have e : ((2^155 : Int) : Rat) = 1/32*unit := by decide +kernel
    have e' : ((2^155 : Nat) : Rat) = 1/32*unit := by decide +kernel
    unfold In Within
    dsimp only
    rw [e, e']
    constructor <;> grind
  have c := relate_sound cos_check' (v := [x*x]) ⟨bx, trivial⟩ _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, List.getD_cons_zero] at c
  rw [pi_shape.2, horner_evens, horner, show ((2^160 : Int) : Rat)/unit = 1 by decide +kernel]
  unfold In Within at c
  dsimp only at c
  have e : ((-(5*2^159) : Int) : Rat) = -(5/2)*unit := by decide +kernel
  have e' : ((5*2^159 : Nat) : Rat) = 5/2*unit := by decide +kernel
  rw [e, e'] at c
  generalize horner cosPi.tail (x*x) = C at *
  have c1 : -5 ≤ C := by apply Rat.le_of_mul_le_mul_right _ up; grind
  have c2 : C ≤ 0 := by apply Rat.le_of_mul_le_mul_right _ up; grind
  have d1 := Rat.mul_nonneg sq.1 (show 0 ≤ -C by grind)
  have d2 := Rat.mul_le_mul_of_nonneg_left c1 sq.1
  constructor <;> grind

/-! ### On the grid -/

theorem eval_line (cos : Bool) (g : Nat) (m : Int) : ((eval (line cos g) m : Int) : Rat) =
    2^(200+24*g)*horner (piPoly cos) ((m:Rat)/2^g) := by
  have := eval_lineFrom g 24 (taylor cos) (by cases cos <;> decide +kernel) m
  rw [Nat.mul_comm g 24] at this
  exact this

theorem sin_mono {g a b : Nat} (g2 : 2 ≤ g) (h : a ≤ b) (hb : b ≤ 2^(g-2)) :
    eval (line false g) a ≤ eval (line false g) b := by
  rw [← Rat.intCast_le_intCast, eval_line, eval_line]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Rat.pow_pos (by decide)))
  apply sin_mono' (quarter g2 hb) (quarter g2 (Nat.le_trans h hb))
  have p : (0:Rat) < 2^g := Rat.pow_pos (by decide)
  have c : (((a:Int)):Rat) ≤ ((b:Int):Rat) := Rat.intCast_le_intCast.mpr (by omega)
  generalize (((a:Int)):Rat) = A at *
  generalize (((b:Int)):Rat) = B at *
  generalize (2:Rat)^g = G at *
  apply Rat.le_of_mul_le_mul_left _ p
  have : G*(A/G) = A := by grind
  have : G*(B/G) = B := by grind
  grind

theorem cos_range {g m : Nat} (g2 : 2 ≤ g) (h : m ≤ 2^(g-2)) :
    11*((2^(196+24*g) : Nat) : Int) ≤ eval (line true g) m ∧
      eval (line true g) m ≤ ((2^(200+24*g) : Nat) : Int) := by
  have r := cos_range' (quarter g2 h)
  have p : (0:Rat) < 2^(200+24*g) := Rat.pow_pos (by decide)
  have e : (2:Rat)^(200+24*g) = 2^(196+24*g)*16 := by
    rw [show (16:Rat) = 2^4 from rfl, ← two_pow]; congr 1; omega
  constructor <;> rw [← Rat.intCast_le_intCast, eval_line]
  · have := Rat.mul_le_mul_of_nonneg_left r.1 (Rat.le_of_lt p)
    rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, show ((2:Nat):Rat) = 2 from rfl,
      show ((11:Int):Rat) = 11 from rfl]
    rw [e] at this ⊢
    grind
  · have := Rat.mul_le_mul_of_nonneg_left r.2 (Rat.le_of_lt p)
    rw [show (((2^(200+24*g) : Nat) : Int) : Rat) = 2^(200+24*g) by
      rw [Rat.intCast_natCast, Rat.natCast_pow]; rfl]
    grind

/-! ### The binade of a run -/

/-- Half the spacing of the results, in units of `2^-u.unit`. -/
def Run.half (u : Run) : Nat := 2^(u.unit-u.h)

/-- The error bound of a run, in the same units. -/
def Run.margin (u : Run) : Nat := u.d*2^(u.unit-u.e)

def ends (u : Run) : Bool :=
  decide (26 ≤ u.g ∧ u.m1 ≤ 2^24+1 ∨ u.g = 25 ∧ u.m1 ≤ 2^15) && decide (u.h ≤ 48 ∧ u.margin ≤ u.half) &&
  if u.cos then decide (u.h = 25) else
    decide ((2^25-1)*(u.half:Int) + 2*(u.margin:Int) < 2*eval (line false u.g) u.m0) &&
    decide (eval (line false u.g) (u.m1-1 : Nat) < (2^25+1)*(u.half:Int))

theorem ends_check : ((List.range 60).all fun i => ends (nth i)) = true := by decide +kernel

theorem binade_run {i : Nat} (h : i < 60) {m : Nat} (lo : (nth i).m0 ≤ m) (hi : m < (nth i).m1) :
    let u := nth i
    let P := eval (line u.cos u.g) m
    (2^25-1)*(u.half:Int) + 2*(u.margin:Int) < 2*P ∧ P < (2^25+1)*(u.half:Int) := by
  have c := List.all_eq_true.mp ends_check i (List.mem_range.mpr h)
  generalize nth i = u at *
  simp only [ends, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨size, h48, small⟩, c⟩ := c
  have top : u.m1 - 1 ≤ 2^(u.g-2) := by
    rcases size with s | s
    · have : 2^24 ≤ 2^(u.g-2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [s.1]; omega
  dsimp only
  cases hc : u.cos with
  | true =>
    simp only [hc, ↓reduceIte, decide_eq_true_eq] at c
    have r := cos_range (g := u.g) (m := m) (by omega) (by omega)
    have e : u.half = 2^(120+24*u.g)*2^55 := by
      unfold Run.half Run.unit; rw [c, ← Nat.pow_add]; congr 1; omega
    have e1 : 2^(196+24*u.g) = 2^(120+24*u.g)*2^76 := by rw [← Nat.pow_add]; congr 1; omega
    have e2 : 2^(200+24*u.g) = 2^(120+24*u.g)*2^80 := by rw [← Nat.pow_add]; congr 1; omega
    have p : 0 < 2^(120+24*u.g) := Nat.pow_pos (by decide)
    rw [e1, e2] at r
    rw [e] at small ⊢
    generalize u.margin = D at *
    generalize 2^(120+24*u.g) = E at *
    generalize eval (line true u.g) m = P at *
    omega
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at c
    have a := sin_mono (g := u.g) (by omega) lo (by omega)
    have b := sin_mono (g := u.g) (a := m) (b := u.m1-1) (by omega) (by omega) top
    generalize eval (line false u.g) m = P at *
    generalize eval (line false u.g) u.m0 = A at *
    generalize eval (line false u.g) (u.m1-1 : Nat) = B at *
    omega

end AsIf.Sincos
