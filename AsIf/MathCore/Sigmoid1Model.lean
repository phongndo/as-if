import AsIf.MathCore.ExpPoints

/-!
Polynomials that carry a bound for their distance from a real function, and sweeps over them. A cell of
inputs has a centre and a radius; a maker composes the function on it from products, quotients and
exponentials. The same maker with radius 0 gives the value at a single input. Nothing here depends on the
function, and nothing here is a statement about real numbers: see `real/AsIfReal/Sigmoid1.lean`.
-/

namespace AsIf.Sigmoid1
open Packed Poly Sweep Cell MathCore EFT EFT.Lane Grid
open AsIf.Exp (ceilDiv ceilDiv_le lt_ceilDiv wordOf)
open AsIf.Exp2 (entry)

/-- Coefficients of powers of the distance `y` from the centre, and a bound for the error of the value, all in
units of `2^-100`. The radius `R` of a cell is in units of `2^-80`. -/
structure Near where
  p : List Int
  e : Nat

/-- Evaluates every number once. -/
noncomputable def Near.hold (m : Near) (f : Near → Bool) : Bool :=
  forceInts m.p fun p => forceNat m.e fun e => f ⟨p, e⟩

def addP : List Int → List Int → List Int
  | a::x, b::y => (a+b) :: addP x y
  | [], y => y
  | x, [] => x

def scaleP (c : Int) (x : List Int) : List Int := x.map (c * ·)

/-- Each coefficient is rounded down. -/
def divP (c : Nat) (x : List Int) : List Int := x.map (· / (c : Int))

def mulP : List Int → List Int → List Int
  | [], _ => []
  | a::x, y => addP (scaleP a y) (0 :: mulP x y)

/-- A bound for the polynomial inside the cell. -/
def norm (R : Nat) : List Int → Nat
  | [] => 0
  | a::l => a.natAbs + R*norm R l/2^80 + 1

noncomputable def Near.add (t u : Near) (f : Near → Bool) : Bool := Near.hold ⟨addP t.p u.p, t.e + u.e⟩ f

noncomputable def Near.sub (t u : Near) (f : Near → Bool) : Bool :=
  Near.hold ⟨addP t.p (scaleP (-1) u.p), t.e + u.e⟩ f

/-- The number `c/2^100`. -/
def const (c : Int) : Near := ⟨[c], 0⟩

/-- Keeps `n` coefficients of a polynomial in units of `2^-200`. `e` is an error in units of `2^-100`. -/
noncomputable def trim (R n : Nat) (l : List Int) (e : Nat) (f : Near → Bool) : Bool :=
  Near.hold ⟨divP (2^100) (l.take n), norm R (l.drop n)*R^n/2^(80*n+100) + 1 + n + e⟩ f

noncomputable def Near.mul (R n : Nat) (t u : Near) (f : Near → Bool) : Bool :=
  forceInts (mulP t.p u.p) fun l =>
  trim R n l ((norm R t.p*u.e + norm R u.p*t.e + t.e*u.e)/2^100 + 1) f

/-- Long division by `b + y*d`: `n` coefficients and a bound for what is left. -/
noncomputable def divide (R : Nat) (b : Int) (d : List Int) : Nat → List Int → (List Int → Nat → Bool) → Bool
  | 0, r, f => forceNat (norm R r) fun e => f [] e
  | n+1, r, f => forceInt (r.headD 0/b) fun q => forceNat (r.headD 0 - q*b).natAbs fun a =>
    forceInts (addP r.tail (scaleP (-q) d)) fun r =>
    divide R b d n r fun l e => forceNat (a + R*e/2^80 + 1) fun e => f (q::l) e

/-- The divisor must be positive on the whole cell. -/
noncomputable def Near.div (R n : Nat) (t u : Near) (f : Near → Bool) : Bool :=
  forceNat ((u.p.headD 0).toNat - (R*norm R u.p.tail/2^80 + 1 + u.e)) fun low => Nat.blt 0 low &&
  divide R (u.p.headD 0) u.p.tail n (scaleP ((2^100 : Nat) : Int) t.p) fun q x =>
  Near.hold ⟨q, (t.e*2^100 + x + norm R q*u.e)/low + 1⟩ f

/-! Series in packed form. A polynomial is held as one integer, its value at a large power of 2, so a product costs one
multiplication. The distance is scaled to `y*2^s`, which is at most 1. -/

/-- The sum of the coefficients. -/
def mass (l : List Int) : Int := eval l 1

def sizes (l : List Int) : List Int := l.map fun a => (a.natAbs : Int)

/-- Coefficient `i` divided by `2^(m+s*i)`, rounded down. -/
def squeeze (s : Nat) : Nat → List Int → List Int
  | _, [] => []
  | m, a::l => a/((2^m : Nat) : Int) :: squeeze s (m+s) l

/-- Coefficient `i` times `2^(m+s*i)`. -/
def stretch (s : Nat) : Nat → List Int → List Int
  | _, [] => []
  | m, a::l => a*((2^m : Nat) : Int) :: stretch s (m+s) l

/-- The largest `s ≤ m` with `R*2^s ≤ 2^80`. -/
def slack (R : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => cond (Nat.ble (R*2^(m+1)) (2^80)) (m+1) (slack R m)

def slackOf (R : Nat) : Nat := cond (Nat.beq R 0) 200 (slack R 80)

/-- Entry `i` times `2^(100*(m+i))`. -/
def weigh : Nat → List Int → List Int
  | _, [] => []
  | m, c::l => c*((2^(100*m) : Nat) : Int) :: weigh (m+1) l

/-- Horner's scheme. The last coefficient comes first. -/
def climb (P : Int) : List Int → Int → Int
  | [], w => w
  | c::l, w => climb P l (c + P*w)

noncomputable def climbing (P : Int) : List Int → Int → (Int → Bool) → Bool
  | [], w, f => f w
  | c::l, w, f => forceInt (c + P*w) fun w => climbing P l w f

/-- The first `m` digits in base `B = 2*H`, from `-H` to `H-1`. -/
noncomputable def peel (B H : Int) : Nat → Int → (List Int → Bool) → Bool
  | 0, _, f => f []
  | m+1, w, f => forceInt (w + H) fun z => forceInt (z % B - H) fun a => forceInt (z/B) fun w =>
    peel B H m w fun l => f (a::l)

/-- Conditions on the coefficients. They keep the digits apart. -/
def fits (cs : List Int) (D : Nat) : Bool :=
  Nat.blt 0 D && decide (mass (sizes cs) < ((2^100 : Nat) : Int)) && cs.all fun c => Nat.ble c.natAbs D

/-- The series with the coefficients `cs/D`, the last one first. `Q` and `M` bound the digits of `P` and `w`; the
digits of `M` after the first `n` bound what is left out. -/
noncomputable def packed (R n : Nat) (v : Near) (cs : List Int) (D : Nat) (f : Near → Bool) : Bool :=
  forceInts cs fun cs => forceNat D fun D => fits cs D && forceNat (slackOf R) fun s =>
  forceInts (squeeze s 0 v.p) fun p => forceInts (sizes p) fun q => forceNat (v.e + p.length) fun e =>
  decide (mass q + e ≤ ((2^99 : Nat) : Int)) &&
  forceNat (2^(100*cs.length)) fun h => forceInt ((2*h : Nat) : Int) fun B =>
  forceInt (eval p B) fun P => forceInt (eval q B) fun Q => forceInts (weigh 0 cs) fun cs =>
  climbing P cs 0 fun w => climbing Q (sizes cs) 0 fun M => peel B h n w fun l => forceNat (D*h) fun E =>
  Near.hold ⟨stretch s 0 (divP E (scaleP ((2^200 : Nat) : Int) l)), n + (M/B^n % (B-1)).toNat*2^200/E + 1 + 4*e⟩ f

/-- `i*(i+1)*...*(i+k-1)`. -/
def rise (i : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => rise i k*(i+k)

/-- `c, c*(i+k-1), c*(i+k-1)*(i+k-2), ..., c*rise i k`. -/
def rises (i : Nat) : Nat → Nat → List Int
  | 0, c => [(c : Int)]
  | k+1, c => (c : Int) :: rises i k (c*(i+k))

/-- `1 + v/i*(1 + v/(i+1)*(...))` with `k` steps. -/
noncomputable def horner (R n : Nat) (v : Near) (k i : Nat) (f : Near → Bool) : Bool :=
  packed R n v (rises i k 1) (rise i k) f

/-! What the packed operations compute. -/

theorem eval_addP (x z : List Int) (b : Int) : eval (addP x z) b = eval x b + eval z b := by
  induction x generalizing z with
  | nil => cases z <;> simp [addP, eval]
  | cons a x ih =>
    cases z with
    | nil => simp [addP, eval]
    | cons c z => simp only [addP, eval, ih]; grind

theorem eval_scaleP (c : Int) (x : List Int) (b : Int) : eval (scaleP c x) b = c*eval x b := by
  induction x with
  | nil => simp [scaleP, eval]
  | cons a x ih =>
    unfold scaleP at *
    simp only [List.map_cons, eval, ih]; grind

theorem eval_mulP (x z : List Int) (b : Int) : eval (mulP x z) b = eval x b*eval z b := by
  induction x with
  | nil => simp [mulP, eval]
  | cons a x ih => simp only [mulP, eval_addP, eval_scaleP, eval, ih]; grind

/-- Horner's scheme on lists of coefficients. -/
def climbL (p : List Int) : List Int → List Int → List Int
  | [], L => L
  | c::l, L => climbL p l (addP [c] (mulP p L))

theorem eval_climbL (p cs L : List Int) (b : Int) : eval (climbL p cs L) b = climb (eval p b) cs (eval L b) := by
  induction cs generalizing L with
  | nil => rfl
  | cons c l ih => rw [climbL, ih, climb, eval_addP, eval_mulP]; simp [eval]

theorem climbing_eq (P : Int) (cs : List Int) (w : Int) (f : Int → Bool) : climbing P cs w f = f (climb P cs w) := by
  induction cs generalizing w with
  | nil => rfl
  | cons c l ih => rw [climbing, forceInt_eq, ih, climb]

/-- The second list bounds the first one. -/
def Under : List Int → List Int → Prop
  | [], [] => True
  | a::x, b::y => (a.natAbs : Int) ≤ b ∧ Under x y
  | _, _ => False

theorem under_sizes (l : List Int) : Under l (sizes l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨Int.le_refl _, ih⟩

theorem under_scale {c d : Int} (h : (c.natAbs : Int) ≤ d) {x u : List Int} (hx : Under x u) :
    Under (scaleP c x) (scaleP d u) := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil => trivial
    | cons b u => exact hx.elim
  | cons a x ih =>
    cases u with
    | nil => exact hx.elim
    | cons b u =>
      refine ⟨?_, ih hx.2⟩
      have := Int.mul_le_mul h hx.1 (by omega) (by omega)
      rwa [Int.natAbs_mul, Int.natCast_mul]

theorem under_add {x u z v : List Int} (hx : Under x u) (hz : Under z v) : Under (addP x z) (addP u v) := by
  induction x generalizing u z v with
  | nil =>
    cases u with
    | nil => cases z <;> cases v <;> exact hz
    | cons b u => exact hx.elim
  | cons a x ih =>
    cases u with
    | nil => exact hx.elim
    | cons b u =>
      cases z with
      | nil =>
        cases v with
        | nil => exact hx
        | cons d v => exact hz.elim
      | cons c z =>
        cases v with
        | nil => exact hz.elim
        | cons d v =>
          refine ⟨?_, ih hx.2 hz.2⟩
          have := hx.1; have := hz.1; omega

theorem under_mul {x u z v : List Int} (hx : Under x u) (hz : Under z v) : Under (mulP x z) (mulP u v) := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil => trivial
    | cons b u => exact hx.elim
  | cons a x ih =>
    cases u with
    | nil => exact hx.elim
    | cons b u =>
      exact under_add (under_scale hx.1 hz) (show Under (0 :: mulP x z) (0 :: mulP u v) from ⟨by decide, ih hx.2⟩)

theorem under_climbL {p q : List Int} (hp : Under p q) (cs : List Int) {L K : List Int} (h : Under L K) :
    Under (climbL p cs L) (climbL q (sizes cs) K) := by
  induction cs generalizing L K with
  | nil => exact h
  | cons c l ih => exact ih (under_add (show Under [c] [(c.natAbs : Int)] from ⟨Int.le_refl _, trivial⟩) (under_mul hp h))

theorem under_drop {x u : List Int} (h : Under x u) (n : Nat) : Under (x.drop n) (u.drop n) := by
  induction n generalizing x u with
  | zero => exact h
  | succ n ih =>
    cases x with
    | nil =>
      cases u with
      | nil => trivial
      | cons b u => exact h.elim
    | cons a x =>
      cases u with
      | nil => exact h.elim
      | cons b u => exact ih h.2

theorem mass_cons (a : Int) (l : List Int) : mass (a::l) = a + mass l := by simp [mass, eval]

theorem under_pos {x u : List Int} (h : Under x u) : 0 ≤ mass u := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil => decide
    | cons b u => exact h.elim
  | cons a x ih =>
    cases u with
    | nil => exact h.elim
    | cons b u => rw [mass_cons]; have := h.1; have := ih h.2; omega

/-- Every digit is at most the sum of the bounds. -/
theorem under_all {x u : List Int} (h : Under x u) : ∀ a ∈ x, (a.natAbs : Int) ≤ mass u := by
  induction x generalizing u with
  | nil => simp
  | cons a x ih =>
    cases u with
    | nil => exact h.elim
    | cons b u =>
      have t := under_pos h.2
      have s := h.1
      rw [mass_cons]
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · have := ih h.2 c hc; omega

theorem mass_drop {x u : List Int} (h : Under x u) (n : Nat) : mass (u.drop n) ≤ mass u := by
  induction n generalizing x u with
  | zero => exact Int.le_refl _
  | succ n ih =>
    cases x with
    | nil =>
      cases u with
      | nil => exact Int.le_refl _
      | cons b u => exact h.elim
    | cons a x =>
      cases u with
      | nil => exact h.elim
      | cons b u =>
        have := ih h.2; have := h.1
        rw [mass_cons, List.drop_succ_cons]; omega

/-- The first `m` coefficients, with zeros if there are fewer. -/
def firsts : Nat → List Int → List Int
  | 0, _ => []
  | m+1, l => l.headD 0 :: firsts m l.tail

theorem peel_eq {B H : Int} (pos : 0 < H) (hB : B = 2*H) (m : Nat) (L : List Int) (small : ∀ a ∈ L, (a.natAbs : Int) < H)
    (f : List Int → Bool) : peel B H m (eval L B) f = f (firsts m L) := by
  induction m generalizing L f with
  | zero => rfl
  | succ m ih =>
    simp only [peel, forceInt_eq, firsts]
    cases L with
    | nil =>
      have z : (eval [] B + H) % B - H = 0 := by
        rw [show eval [] B = 0 from rfl, Int.zero_add, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have w : (eval [] B + H)/B = eval [] B := by
        rw [show eval [] B = 0 from rfl, Int.zero_add]; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [z, w, ih [] (by simp)]
      rfl
    | cons a l =>
      have s := small a List.mem_cons_self
      have e : eval (a::l) B + H = (a + H) + B*eval l B := by simp only [eval]; omega
      have z : (eval (a::l) B + H) % B - H = a := by
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have w : (eval (a::l) B + H)/B = eval l B := by
        rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]
      rw [z, w, ih l fun b hb => small b (List.mem_cons_of_mem _ hb)]
      rfl

/-- Division drops digits that are not negative. -/
theorem drop_digits {x u : List Int} (h : Under x u) {B : Int} (lt : mass u < B) (n : Nat) :
    eval u B/B^n = eval (u.drop n) B := by
  have B0 : 0 < B := by have := under_pos h; omega
  induction n generalizing x u with
  | zero => simp
  | succ n ih =>
    cases x with
    | nil =>
      cases u with
      | nil => simp [eval]
      | cons b u => exact h.elim
    | cons a x =>
      cases u with
      | nil => exact h.elim
      | cons b u =>
        have p := under_pos h.2
        have q := h.1
        rw [mass_cons] at lt
        rw [Int.pow_succ, Int.mul_comm, ← Int.ediv_ediv_of_nonneg (by omega), List.drop_succ_cons, ← ih h.2 (by omega)]
        congr 1
        rw [eval, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]

/-- The sum of digits is the rest modulo `B-1`. -/
theorem mass_digits {x u : List Int} (h : Under x u) {B : Int} (lt : mass u < B-1) : eval u B % (B-1) = mass u := by
  have t : ∃ c, eval u B = mass u + (B-1)*c := by
    clear lt h
    induction u with
    | nil => exact ⟨0, by simp [mass, eval]⟩
    | cons b u ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨mass u + B*c, ?_⟩
      rw [mass_cons, eval, hc]; grind
  obtain ⟨c, hc⟩ := t
  rw [hc, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (under_pos h) lt]

theorem sizes_weigh (m : Nat) (cs : List Int) : sizes (weigh m cs) = weigh m (sizes cs) := by
  induction cs generalizing m with
  | nil => rfl
  | cons c l ih =>
    have e : ((c*((2^(100*m) : Nat) : Int)).natAbs : Int) = (c.natAbs : Int)*((2^(100*m) : Nat) : Int) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
    show (_ :: sizes (weigh (m+1) l)) = (_ :: weigh (m+1) (sizes l))
    rw [ih]
    exact congrArg (fun z => z :: weigh (m+1) (sizes l)) e

/-- The size of the digits after Horner's scheme. -/
theorem climb_size {N : Int} (N0 : 0 ≤ N) (hN : N ≤ ((2^100 : Nat) : Int)) (cs : List Int) (m : Nat) {w S : Int} (w0 : 0 ≤ w)
    (h : ((2^100 : Nat) : Int)*w ≤ S*((2^(100*m) : Nat) : Int)) : ((2^100 : Nat) : Int)*climb N (weigh m (sizes cs)) w ≤
      (S + mass (sizes cs))*((2^(100*(m + cs.length)) : Nat) : Int) := by
  induction cs generalizing m w S with
  | nil => simpa [climb, sizes, weigh, mass, eval] using h
  | cons c l ih =>
    have pw : 2^(100*(m+1)) = 2^100*2^(100*m) := by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have U0 : (0:Int) ≤ ((2^(100*m) : Nat) : Int) := by omega
    have k1 := Int.mul_le_mul_of_nonneg_right hN w0
    have k2 := Int.mul_nonneg N0 w0
    have k3 := Int.mul_nonneg (show (0:Int) ≤ (c.natAbs : Int) by omega) U0
    have step := ih (m+1) (w := (c.natAbs : Int)*((2^(100*m) : Nat) : Int) + N*w) (S := S + (c.natAbs : Int)) (by omega) (by
      rw [pw, Int.natCast_mul]
      generalize ((2^(100*m) : Nat) : Int) = U at *
      generalize ((2^100 : Nat) : Int) = T at *
      have T0 : 0 ≤ T := by omega
      have g := Int.le_trans (Int.mul_le_mul_of_nonneg_left k1 T0) (Int.mul_le_mul_of_nonneg_left h T0)
      rw [Int.mul_add, Int.add_mul, Int.mul_left_comm S, Int.mul_left_comm (c.natAbs : Int), Int.add_comm]
      exact Int.add_le_add_right g _)
    have len : m + (c::l).length = m + 1 + l.length := by simp; omega
    have s : mass (sizes (c::l)) = (c.natAbs : Int) + mass (sizes l) := mass_cons _ _
    rw [len, s, ← Int.add_assoc]
    exact step

theorem slack_ok (R m : Nat) (h : R ≤ 2^80) : R*2^(slack R m) ≤ 2^80 := by
  induction m with
  | zero => simpa [slack] using h
  | succ m ih =>
    unfold slack
    cases c : Nat.ble (R*2^(m+1)) (2^80)
    · rw [cond_f]; exact ih
    · rw [cond_t]; exact Nat.le_of_ble_eq_true c

theorem slackOf_ok (R : Nat) (h : R ≤ 2^80) : R*2^(slackOf R) ≤ 2^80 := by
  unfold slackOf
  cases c : Nat.beq R 0
  · rw [cond_f]; exact slack_ok R 80 h
  · rw [Nat.eq_of_beq_eq_true c]; simp

/-- **What a series in packed form proves.** `L` lists the exact coefficients of Horner's scheme. -/
theorem packed_sound {R n : Nat} {v : Near} {cs : List Int} {D : Nat} {f : Near → Bool} (hR : R ≤ 2^80)
    (ok : packed R n v cs D f = true) : ∃ (s : Nat) (p L K : List Int), R*2^s ≤ 2^80 ∧ 0 < D ∧ (∀ c ∈ cs, c.natAbs ≤ D) ∧
      p = squeeze s 0 v.p ∧ mass (sizes p) + ((v.e + v.p.length : Nat) : Int) ≤ ((2^99 : Nat) : Int) ∧
      L = climbL p (weigh 0 cs) [] ∧ Under (L.drop n) K ∧
      f ⟨stretch s 0 (divP (D*2^(100*cs.length)) (scaleP ((2^200 : Nat) : Int) (firsts n L))),
        n + (mass K).toNat*2^200/(D*2^(100*cs.length)) + 1 + 4*(v.e + v.p.length)⟩ = true := by
  have len (s i : Nat) (l : List Int) : (squeeze s i l).length = l.length := by
    induction l generalizing i with
    | nil => rfl
    | cons a l ih => simp [squeeze, ih]
  unfold packed fits at ok
  simp only [forceNat_eq, forceInts_eq, forceInt_eq, climbing_eq, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, len] at ok
  obtain ⟨⟨⟨D0, small⟩, all⟩, fit, ok⟩ := ok
  have sR := slackOf_ok R hR
  generalize slackOf R = s at *
  obtain ⟨p, hp⟩ : ∃ p, p = squeeze s 0 v.p := ⟨_, rfl⟩
  rw [← hp] at fit ok
  obtain ⟨h, hh⟩ : ∃ h : Nat, h = 2^(100*cs.length) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; exact Nat.pow_pos (by decide)
  rw [← hh] at ok
  have two : ((2*h : Nat) : Int) = 2*(h : Int) := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = climbL p (weigh 0 cs) [] := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = climbL (sizes p) (sizes (weigh 0 cs)) [] := ⟨_, rfl⟩
  have under : Under L K := by
    rw [hL, hK]; exact under_climbL (under_sizes p) _ (show Under [] [] from trivial)
  have w1 : climb (eval p ((2*h : Nat) : Int)) (weigh 0 cs) 0 = eval L ((2*h : Nat) : Int) := by rw [hL, eval_climbL]; rfl
  have w2 : climb (eval (sizes p) ((2*h : Nat) : Int)) (sizes (weigh 0 cs)) 0 = eval K ((2*h : Nat) : Int) := by
    rw [hK, eval_climbL]; rfl
  rw [w1, w2] at ok
  -- The digits are below `h`.
  have big : mass K < (h : Int) := by
    have N0 := under_pos (under_sizes p)
    have b := climb_size N0 (by omega) cs 0 (Int.le_refl 0) (S := 0) (by simp)
    have e : mass K = climb (mass (sizes p)) (weigh 0 (sizes cs)) 0 := by
      rw [hK, ← sizes_weigh]; exact eval_climbL _ _ _ 1
    rw [← e, Int.zero_add, Nat.zero_add, ← hh] at b
    have c := Int.mul_lt_mul_of_pos_right small (show (0:Int) < (h : Int) by omega)
    exact Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt b c) (by omega)
  have digits : ∀ a ∈ L, (a.natAbs : Int) < (h : Int) := fun a ha => Int.lt_of_le_of_lt (under_all under a ha) big
  have K0 := under_pos under
  have d := mass_drop under n
  rw [peel_eq (by omega) two n L digits, drop_digits under (by omega) n, mass_digits (under_drop under n) (by omega),
    Near.hold, forceInts_eq, forceNat_eq] at ok
  refine ⟨s, p, L, K.drop n, sR, D0, fun c hc => ?_, hp, fit, hL, under_drop under n, ?_⟩
  · exact Nat.le_of_ble_eq_true (List.all_eq_true.mp all c hc)
  · rw [← hh]; exact ok

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

/-- `ln 2` in units of `2^-100`. -/
def ln2N : Nat := 878668439483319573618263538048

/-- The exponential is `2^k` times the result. The series has `d` terms. The exponent is reduced by a multiple of
`ln2/64`, and the table `2^(j/64)` gives the rest. -/
noncomputable def Near.exp (R n d : Nat) (t : Near) (f : Near → Int → Bool) : Bool :=
  forceInt ((128*t.p.headD 0 + ln2N)/((2*ln2N : Nat) : Int)) fun j =>
  Near.hold ⟨addP t.p [-(j*ln2N/64)], t.e + j.natAbs/32 + 2⟩ fun v =>
  forceNat (norm R v.p + v.e) fun s => Nat.ble s (2^100) &&
  horner R n v d 1 fun w =>
  forceNat (w.e + s^(d+1)*2/(2^(100*d)*fact (d+1)) + 1) fun e =>
  forceNat (entry (j%64).toNat) fun T =>
  Near.hold ⟨divP (2^100) (scaleP T w.p), e*T/2^100 + (norm R w.p + e)/2^100 + 2 + w.p.length⟩ fun w =>
  forceInt (j/64) fun k => f w k

/-! Cells. -/

/-- The inputs `s/2^g` for `lo ≤ s < hi`, in cells of radius `H/2^80`; cell `c` has the centre `(2*c+1)*H/2^80`. The
separation from the midpoints is `rel/2^80` times the value. Polynomials have `n` coefficients. `skip` lists `s - lo` for
the inputs that are closer. Cells are tested in one step each (`one`), or in blocks of `2^k`. -/
structure Span where
  g : Nat
  lo : Int
  hi : Int
  H : Nat
  c0 : Int
  count : Nat
  rel : Nat
  n : Nat
  k : Nat
  t : Nat
  one : Bool
  skip : List Nat

def Span.step (r : Span) : Nat := 2^(80-r.g)

/-- The first input of cell `c`, and the end of the cell. -/
def Span.first (r : Span) (c : Int) : Int := max r.lo (ceilDiv (2*c*r.H) r.step)
def Span.last (r : Span) (c : Int) : Int := min r.hi (ceilDiv (2*(c+1)*r.H) r.step)

/-- From a radius and a centre (in units of `2^-80`): a value and an exponent `k`; the function is `2^k` times the
value. -/
abbrev Make := Nat → Int → (Near → Int → Bool) → Bool

/-- The coefficients in units of `2^-(100+80*m)`, for an argument in units of `2^-80`. -/
def lift : Nat → List Int → List Int
  | _, [] => []
  | m, a::l => a*((2^(80*m) : Nat) : Int) :: lift (m-1) l

/-- A trial for the binade of `L`. It is checked afterwards. -/
def level (L : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => cond (Nat.ble ((2^26-1)*2^(m+1)) (2^26*L)) (m+1) (level L m)

/-- Midpoints in the binade `2^v` of a value (in units of `2^-100`) are the odd multiples of `2^expo`, in units of
`2^-(100+80*n)`. -/
def expo (n v : Nat) (k : Int) : Int := max ((v:Int) - 24) (-50 - k) + 80*n

/-- The inputs of cell `c` are far from the midpoints of binade `v`. -/
noncomputable def Span.at (r : Span) (clear : Cell → Bool) (z a b : Int) (q : List Int) (D : Nat) (k : Int) (v : Nat) : Bool :=
  forceInt (expo r.n v k) fun e => decide ((r.t : Int) ≤ e) &&
  clear (Cell.mk (a - r.lo).toNat (b - a).toNat 1 r.step (r.step*a - z) q (e.toNat - r.t) D)

/-- The values of a cell lie in one binade or in two. -/
noncomputable def Span.body (r : Span) (clear : Cell → Bool) (c : Int) (m : Near) (k : Int) : Bool :=
  forceInt ((2*c+1)*r.H) fun z => forceInt (r.first c) fun a => forceInt (r.last c) fun b =>
  Nat.ble m.p.length r.n &&
  forceNat (r.H*norm r.H m.p.tail/2^80 + 1 + m.e) fun s =>
  forceNat ((m.p.headD 0).toNat - s) fun L => forceNat ((m.p.headD 0).toNat + s) fun U =>
  forceNat (level L 110) fun v =>
  Nat.ble ((2^26-1)*2^v) (2^26*L) && Nat.ble (2^26*U) ((2^26+1)*2^(v+2)) &&
  forceInts (lift r.n m.p) fun q => forceNat ((m.e+1)*2^(80*r.n) + U*r.rel*2^(80*(r.n-1))) fun D =>
  r.at clear z a b q D k v && (Nat.ble (2^26*U) ((2^26+1)*2^(v+1)) || r.at clear z a b q D k (v+1))

noncomputable def Span.test (r : Span) (mk : Make) (clear : Cell → Bool) (i : Nat) : Bool :=
  forceInt (r.c0 + i) fun c => forceInt ((2*c+1)*r.H) fun z => mk r.H z fun m k => r.body clear c m k

noncomputable def each (test : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | i, n+1 => test i && forceNat (Nat.succ i) fun i => each test i n

theorem each_sound {test : Nat → Bool} {i n : Nat} (h : each test i n = true) {j : Nat} (lo : i ≤ j)
    (hi : j < i+n) : test j = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [each, forceNat_eq, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · exact ih h.2 lt (by omega)
    · exact h.1

theorem each_append {test : Nat → Bool} {i n m : Nat} (h : each test i n = true) (g : each test (i+n) m = true) :
    each test i (n+m) = true := by
  induction n generalizing i with
  | zero => simpa using g
  | succ n ih =>
    simp only [each, forceNat_eq, Bool.and_eq_true] at h
    rw [Nat.succ_add]
    simp only [each, forceNat_eq, Bool.and_eq_true]
    exact ⟨h.1, ih h.2 (by rwa [show i + (n+1) = i.succ + n by omega] at g)⟩

/-- The cells `i, ..., i+n-1` of a span. -/
noncomputable def Span.part (r : Span) (mk : Make) (i n : Nat) : Bool :=
  cond r.one
    (powers (wide r.k r.t r.n) r.n r.k fun S => each (r.test mk (Cell.clearOnce S r.k r.t r.n r.skip)) i n)
    (forceMoments (moments (width r.k r.t) r.k) fun m => each (r.test mk (Cell.clear m r.k r.t r.skip)) i n)

/-- Joins two parts. The equations keep the elaborator from evaluating a part. -/
theorem Span.join {r : Span} {mk : Make} {i n j m k : Nat} (h : r.part mk i n = true) (g : r.part mk j m = true)
    (ej : j = i+n) (ek : k = n+m) : r.part mk i k = true := by
  subst ej ek
  unfold Span.part at *
  cases o : r.one
  · rw [o] at h g
    simp only [Bool.cond_false, forceMoments_eq] at *
    exact each_append h g
  · rw [o] at h g
    simp only [Bool.cond_true, powers_eq] at *
    exact each_append h g

/-- The cells cover the span, and the sizes are sane. -/
def Span.sound (r : Span) : Bool :=
  decide (2*r.c0*r.H ≤ r.step*r.lo) && decide (r.step*(r.hi-1) < 2*(r.c0+r.count)*r.H) && decide (0 < r.H) &&
  decide (r.g ≤ 80) && decide (r.rel ≤ 2^53) && decide (0 < r.n) && decide (r.H ≤ 2^79)

/-- What a test of a cell means for one input. -/
def Clear (r : Span) (clear : Cell → Bool) : Prop := ∀ x : Cell, clear x = true → ∀ n < x.size,
  x.start + n ∉ r.skip → ∀ z : Int, z % 2 = 1 → x.D ≤ (x.a*eval x.p (x.c*n + x.s) - z*2^(x.v+r.t)).natAbs

/-- **What the sweep of a span proves.** -/
theorem Span.clear {r : Span} {mk : Make} (ok : r.sound = true) (h : r.part mk 0 r.count = true) {s : Int}
    (lo : r.lo ≤ s) (hi : s < r.hi) : ∃ (c : Int) (clear : Cell → Bool), 2*c*r.H ≤ r.step*s ∧
      r.step*s < 2*(c+1)*r.H ∧ r.first c ≤ s ∧ s < r.last c ∧ Clear r clear ∧
      mk r.H ((2*c+1)*r.H) (fun m k => r.body clear c m k) = true := by
  simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨first, last⟩, H0⟩, -⟩, -⟩, -⟩, -⟩ := ok
  have pos : 0 < r.step := Nat.pow_pos (by decide)
  have L0 : (0:Int) < 2*r.H := by omega
  let c := r.step*s/(2*r.H)
  have c1 : 2*c*r.H ≤ r.step*s := by
    have := Int.ediv_mul_le (r.step*s) (show (2*r.H:Int) ≠ 0 by omega)
    have e : 2*c*r.H = c*(2*r.H) := by grind
    rw [e]; exact this
  have c2 : r.step*s < 2*(c+1)*r.H := by
    have := Int.lt_ediv_add_one_mul_self (r.step*s) L0
    have e : 2*(c+1)*r.H = (c+1)*(2*r.H) := by grind
    rw [e]; exact this
  have S0 : (0:Int) ≤ r.step := by omega
  have up := Int.mul_le_mul_of_nonneg_left lo S0
  have dn := Int.mul_le_mul_of_nonneg_left (show s ≤ r.hi-1 by omega) S0
  have i1 : r.c0 ≤ c := by
    apply Int.not_lt.mp; intro lt
    have := Int.mul_le_mul_of_nonneg_right (show c+1 ≤ r.c0 by omega) (Int.le_of_lt L0)
    have e : 2*(c+1)*r.H = (c+1)*(2*r.H) := by grind
    have e' : 2*r.c0*r.H = r.c0*(2*r.H) := by grind
    omega
  have i2 : c < r.c0+r.count := by
    apply Int.not_le.mp; intro ge
    have := Int.mul_le_mul_of_nonneg_right ge (Int.le_of_lt L0)
    have e : 2*c*r.H = c*(2*r.H) := by grind
    have e' : 2*(r.c0+r.count)*r.H = (r.c0+r.count)*(2*r.H) := by grind
    omega
  generalize c = c at *
  have a1 : r.first c ≤ s := Int.max_le.mpr ⟨lo, ceilDiv_le pos c1⟩
  have b1 : s < r.last c := Int.lt_min.mpr ⟨hi, lt_ceilDiv pos c2⟩
  unfold Span.part at h
  cases o : r.one
  · rw [o] at h
    simp only [Bool.cond_false, forceMoments_eq] at h
    have t := each_sound h (Nat.zero_le (c - r.c0).toNat) (by omega)
    simp only [Span.test, forceInt_eq, show r.c0 + ((c - r.c0).toNat : Int) = c by omega] at t
    exact ⟨c, _, c1, c2, a1, b1, fun x hx n hn hs z hz => Cell.clear_sound (moments_of _ _) hx hn hs hz, t⟩
  · rw [o] at h
    simp only [Bool.cond_true, powers_eq] at h
    have t := each_sound h (Nat.zero_le (c - r.c0).toNat) (by omega)
    simp only [Span.test, forceInt_eq, show r.c0 + ((c - r.c0).toNat : Int) = c by omega] at t
    exact ⟨c, _, c1, c2, a1, b1, fun x hx n hn hs z hz => Cell.clearOnce_sound hx hn hs hz, t⟩

/-- The separation at one input, for one binade. -/
theorem Span.at_sound {r : Span} {clear : Cell → Bool} (sound : Clear r clear) {c a b s k : Int} {q : List Int} {D v : Nat}
    (h : r.at clear ((2*c+1)*r.H) a b q D k v = true) (a0 : r.lo ≤ a) (a1 : a ≤ s) (b1 : s < b)
    (soft : (s - r.lo).toNat ∉ r.skip) : (r.t : Int) ≤ expo r.n v k ∧ ∀ z : Int, z % 2 = 1 →
      D ≤ (eval q (r.step*s - (2*c+1)*r.H) - z*2^(expo r.n v k).toNat).natAbs := by
  simp only [Span.at, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht, h⟩ := h
  refine ⟨ht, fun z hz => ?_⟩
  have key := sound _ h (s - a).toNat (by dsimp only; omega)
    (by dsimp only; rwa [show (a - r.lo).toNat + (s - a).toNat = (s - r.lo).toNat by omega]) z hz
  dsimp only at key
  have arg : (r.step:Int)*((s - a).toNat : Nat) + (r.step*a - (2*c+1)*r.H) = r.step*s - (2*c+1)*r.H := by
    rw [show (((s - a).toNat : Nat) : Int) = s - a by omega, Int.mul_sub]; omega
  rwa [arg, Int.one_mul, Nat.sub_add_cancel (by omega)] at key

/-! Single inputs. -/

/-- The value `2^k*m` lies between the midpoints next to `y`. -/
def within (m : Near) (k : Int) (y : Nat) : Bool :=
  let h := m.p.headD 0
  let a := (-(k+50)).toNat
  let b := (k+50).toNat
  Nat.ble m.p.length 1 && Nat.ble y 0x7f800000 &&
  (Nat.beq y 0 || decide (((mid (y-1)*2^a : Nat) : Int) < (h - m.e)*((2^b : Nat) : Int))) &&
  decide ((h + m.e)*((2^b : Nat) : Int) < ((mid y*2^a : Nat) : Int))

/-- The function rounds to `y` at `s/2^g`. -/
noncomputable def pointIs (mk : Make) (g : Nat) (s : Int) (y : Nat) : Bool :=
  Nat.ble g 80 && forceInt (s*((2^(80-g) : Nat) : Int)) fun z => mk 0 z fun m k => within m k y

/-- The C function `f` is right at `s/2^g`, or `s/2^g` is in the table of hard cases. -/
noncomputable def pointOk (mk : Make) (hard : List W) (f : W → (Nat → Bool) → Bool) (g : Nat) (s : Int) : Bool :=
  forceWord (wordOf g s) fun x => hard.contains x || f x fun y => pointIs mk g s y

/-- The points `i, ..., i+n-1` of a list. A block of a sweep may pass the end `hi`. -/
noncomputable def pointRange (mk : Make) (hard : List W) (f : W → (Nat → Bool) → Bool) (g : Nat) (lo hi : Int)
    (skip : List Nat) (i n : Nat) : Bool :=
  ((skip.drop i).take n).all fun j => decide (hi ≤ lo + (j : Int)) || pointOk mk hard f g (lo + (j : Int))

noncomputable abbrev Span.points (r : Span) (mk : Make) (hard : List W) (f : W → (Nat → Bool) → Bool) (i n : Nat) : Bool :=
  pointRange mk hard f r.g r.lo r.hi r.skip i n

theorem pointRange_join {mk : Make} {hard : List W} {f : W → (Nat → Bool) → Bool} {g : Nat} {lo hi : Int} {skip : List Nat}
    {i n j p k : Nat} (h : pointRange mk hard f g lo hi skip i n = true) (h' : pointRange mk hard f g lo hi skip j p = true)
    (ej : j = i+n) (ek : k = n+p) : pointRange mk hard f g lo hi skip i k = true := by
  subst ej ek
  unfold pointRange at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

theorem of_pointRange {mk : Make} {hard : List W} {f : W → (Nat → Bool) → Bool} {g : Nat} {lo hi : Int} {skip : List Nat}
    (h : pointRange mk hard f g lo hi skip 0 skip.length = true) {s : Int} (hs : (s - lo).toNat ∈ skip) (h1 : lo ≤ s)
    (h2 : s < hi) : pointOk mk hard f g s = true := by
  unfold pointRange at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, decide_eq_true_eq, show lo + ((s - lo).toNat : Int) = s by omega] at h
  exact h.resolve_left (by omega)

end AsIf.Sigmoid1
