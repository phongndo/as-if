import AsIf.MathCore.Expm1Grid

/-!
A sweep of `2/(e^x + e^-x)` over the inputs. At the distance `y` from the centre `z` of a cell the value is
`2*e^-z / (e^y + r*e^-y)` with `r = e^-2z`. Long division gives a polynomial for the quotient, together
with a bound for what is left. The midpoints of the results are tested against that polynomial.
-/

namespace AsIf.Sech
open Packed Poly Sweep Cell MathCore EFT EFT.Lane Grid Hyp
open AsIf.Exp (LN ceilDiv ceilDiv_le lt_ceilDiv taylor units offset inCell wordOf cellOf gapOf)
open AsIf.Exp2 (entry)

/-! Long division of polynomials, lowest coefficient first. -/

/-- `r - q*d`. -/
def less (q : Int) : List Int → List Int → List Int
  | a::r, b::d => (a - q*b) :: less q r d
  | [], b::d => (-(q*b)) :: less q [] d
  | r, [] => r

theorem eval_less (q : Int) (r d : List Int) (Y : Int) : eval (less q r d) Y = eval r Y - q*eval d Y := by
  induction d generalizing r with
  | nil => cases r <;> simp [less, eval]
  | cons b d ih =>
    cases r with
    | nil => simp only [less, eval, ih]; grind
    | cons a r => simp only [less, eval, ih]; grind

/-- A bound for the polynomial at arguments up to `H`. -/
def size (H : Nat) : List Int → Nat
  | [] => 0
  | a::l => a.natAbs + H*size H l

theorem eval_size {H : Nat} {Y : Int} (h : Y.natAbs ≤ H) (l : List Int) : (eval l Y).natAbs ≤ size H l := by
  induction l with
  | nil => simp [eval, size]
  | cons a l ih =>
    have := Int.natAbs_add_le a (Y*eval l Y)
    rw [Int.natAbs_mul] at this
    have := Nat.mul_le_mul h ih
    simp only [eval, size]; omega

/-- `n` coefficients of `r/(b + Y*d)`, and a bound for `r - q*(b + Y*d)`. -/
def divide (b : Int) (d : List Int) (H : Nat) : Nat → List Int → List Int × Nat
  | 0, r => ([], size H r)
  | n+1, r =>
    let q := r.headD 0/b
    let s := divide b d H n (less q r.tail d)
    (q::s.1, (r.headD 0 - q*b).natAbs + H*s.2)

theorem divide_sound {b : Int} {d : List Int} {H : Nat} {Y : Int} (h : Y.natAbs ≤ H) (n : Nat) (r : List Int) :
    (eval r Y - eval (divide b d H n r).1 Y*eval (b::d) Y).natAbs ≤ (divide b d H n r).2 := by
  induction n generalizing r with
  | zero =>
    simp only [divide, eval, Int.zero_mul, Int.sub_zero]
    exact eval_size h r
  | succ n ih =>
    have head : eval r Y = r.headD 0 + Y*eval r.tail Y := by cases r <;> simp [eval]
    have ih := ih (less (r.headD 0/b) r.tail d)
    rw [eval_less] at ih
    simp only [divide]
    generalize divide b d H n (less (r.headD 0/b) r.tail d) = s at *
    generalize r.headD 0/b = q at *
    have e : eval r Y - eval (q::s.1) Y*eval (b::d) Y =
        (r.headD 0 - q*b) + Y*(eval r.tail Y - q*eval d Y - eval s.1 Y*eval (b::d) Y) := by
      rw [head]; simp only [eval]; grind
    rw [e]
    have a := Int.natAbs_add_le (r.headD 0 - q*b) (Y*(eval r.tail Y - q*eval d Y - eval s.1 Y*eval (b::d) Y))
    rw [Int.natAbs_mul] at a
    have := Nat.mul_le_mul h ih
    omega

noncomputable def lessI {α : Type} (q : Int) : List Int → List Int → (List Int → α) → α
  | a::r, b::d, f => forceInt (a - q*b) fun c => lessI q r d fun l => f (c::l)
  | [], b::d, f => forceInt (-(q*b)) fun c => lessI q [] d fun l => f (c::l)
  | r, [], f => f r

theorem lessI_eq {α : Type} (q : Int) (r d : List Int) (f : List Int → α) : lessI q r d f = f (less q r d) := by
  induction d generalizing r f with
  | nil => cases r <;> rfl
  | cons b d ih => cases r <;> simp only [lessI, less, forceInt_eq, ih]

noncomputable def divideI {α : Type} (b : Int) (d : List Int) (H : Nat) : Nat → List Int → (List Int → Nat → α) → α
  | 0, r, f => forceNat (size H r) fun e => f [] e
  | n+1, r, f => forceInt (r.headD 0/b) fun q => forceNat (r.headD 0 - q*b).natAbs fun a =>
    lessI q r.tail d fun r => divideI b d H n r fun l e => forceNat (a + H*e) fun e => f (q::l) e

theorem divideI_eq {α : Type} (b : Int) (d : List Int) (H n : Nat) (r : List Int) (f : List Int → Nat → α) :
    divideI b d H n r f = f (divide b d H n r).1 (divide b d H n r).2 := by
  induction n generalizing r f with
  | zero => simp only [divideI, divide, forceNat_eq]
  | succ n ih => simp only [divideI, divide, forceNat_eq, forceInt_eq, lessI_eq, ih]

/-! Cells. -/

/-- `2*e^-z * 2^(c/32)` for the centre `z` of cell `c`, in units of `2^-100`. -/
def root (c : Int) : Nat := entry (63 - 2*(c%32).toNat)

/-- `e^-2z` in units of `2^-100`. -/
def rho (c : Int) : Nat := root c*root c/2^(102 + 2*(c/32).toNat)

/-- `e^y + r*e^-y` in units of `2^-548`. -/
def den (R : Nat) : List Int :=
  match taylor with
  | [t0, t1, t2, t3, t4, t5] => [(((2^100 : Nat) : Int) + R)*t0, (((2^100 : Nat) : Int) - R)*t1,
      (((2^100 : Nat) : Int) + R)*t2, (((2^100 : Nat) : Int) - R)*t3, (((2^100 : Nat) : Int) + R)*t4,
      (((2^100 : Nat) : Int) - R)*t5]
  | _ => []

theorem eval_den (R : Nat) (Y : Int) :
    eval (den R) Y = ((2^100 : Nat) : Int)*eval taylor Y + R*eval taylor (-Y) := by
  simp only [den, taylor, eval]
  generalize ((2^100 : Nat) : Int) = N
  generalize (281474976710656*2^400 : Int) = t0
  generalize (281474976710656*2^320 : Int) = t1
  generalize (140737488355328*2^240 : Int) = t2
  generalize (46912496118443*2^160 : Int) = t3
  generalize (11728124029611*2^80 : Int) = t4
  generalize (R : Int) = r
  grind

/-- The inputs `s/2^g` for `lo ≤ s < hi`, with results between `2^K` and `2^(K+1)`. For `free` runs each cell
has its own binade. The separation from the midpoints is `r1/2^50` times the value. The quotient has `n`
coefficients. The other fields are those of `Exp.Run`. -/
structure Span where
  g : Nat
  lo : Int
  hi : Int
  free : Bool
  K : Int
  c0 : Int
  count : Nat
  r1 : Nat
  n : Nat
  k : Nat
  t : Nat
  one : Bool
  skip : List Nat

def Span.step (r : Span) : Nat := 2^(80-r.g)

def Span.binade (r : Span) (c : Int) : Int := cond r.free (-(c/32)) r.K

/-- The midpoints are the odd multiples of `2^expo`, in units of `2^-(100+80*n)` of the value times `2^(c/32)`. -/
def Span.expo (r : Span) (c : Int) : Nat := (gapOf (r.binade c) - 448 + r.binade c + c/32 + 80*r.n : Int).toNat

/-- The first input of cell `c`, and the end of the cell. -/
def Span.first (r : Span) (c : Int) : Int := max r.lo (ceilDiv (2*c*LN) r.step)
def Span.last (r : Span) (c : Int) : Int := min r.hi (ceilDiv (2*(c+1)*LN) r.step)

/-- One cell: the quotient `q` is close enough, and no input comes near a midpoint. -/
noncomputable def Span.test (r : Span) (clear : Cell → Bool) (i : Nat) : Bool :=
  forceInt (r.c0 + i) fun c => forceNat (root c) fun A => forceNat (rho c) fun R =>
  forceNat (r.expo c) fun e => forceInt (r.first c) fun a => forceInt (r.last c) fun b =>
  forceNat (2^(548 + 80*r.n)) fun N =>
  forceInts (den R) fun d => divideI (d.headD 0) d.tail LN r.n [(N : Int)] fun q x =>
  Nat.ble (x*2^(41 + r.n)) N && Nat.ble r.t e && clear (Cell.mk (a - r.lo).toNat (b - a).toNat A r.step
    (r.step*a - (2*c+1)*LN) q (e - r.t) (A*((q.headD 0).toNat*r.r1/2^50)))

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
noncomputable def Span.part (r : Span) (i n : Nat) : Bool :=
  cond r.one
    (powers (wide r.k r.t r.n) r.n r.k fun S => each (r.test (Cell.clearOnce S r.k r.t r.n r.skip)) i n)
    (forceMoments (moments (width r.k r.t) r.k) fun m => each (r.test (Cell.clear m r.k r.t r.skip)) i n)

/-- Joins two parts. The equations keep the elaborator from evaluating a part. -/
theorem Span.join {r : Span} {i n j m k : Nat} (h : r.part i n = true) (g : r.part j m = true)
    (ej : j = i+n) (ek : k = n+m) : r.part i k = true := by
  subst ej ek
  unfold Span.part at *
  cases o : r.one
  · rw [o] at h g
    simp only [Bool.cond_false, forceMoments_eq] at *
    exact each_append h g
  · rw [o] at h g
    simp only [Bool.cond_true, powers_eq] at *
    exact each_append h g

/-- The cells cover the span. -/
def Span.sound (r : Span) : Bool :=
  decide (2*r.c0*LN ≤ r.step*r.lo) && decide (r.step*(r.hi-1) < 2*(r.c0+r.count)*LN)

/-- `q` is close to `1/den`. -/
def Close (n : Nat) (R : Nat) (q : List Int) : Prop := ∀ Y : Int, Y.natAbs ≤ LN →
  (((2^(548 + 80*n) : Nat) : Int) - eval q Y*eval (den R) Y).natAbs*2^(41 + n) ≤ 2^(548 + 80*n)

/-- What the test of one cell proves about its polynomial. -/
def Span.Tested (r : Span) (c : Int) (q : List Int) : Prop := Close r.n (rho c) q ∧
  ∀ n < (r.last c - r.first c).toNat, (r.first c - r.lo).toNat + n ∉ r.skip → ∀ z : Int, z % 2 = 1 →
    root c*((q.headD 0).toNat*r.r1/2^50) ≤ ((root c : Int)*eval q (r.step*n +
      (r.step*r.first c - (2*c+1)*LN)) - z*2^r.expo c).natAbs

theorem Span.test_sound {r : Span} {clear : Cell → Bool} (sound : ∀ x : Cell, clear x = true → ∀ n < x.size,
      x.start + n ∉ r.skip → ∀ z : Int, z % 2 = 1 → x.D ≤ (x.a*eval x.p (x.c*n + x.s) - z*2^(x.v+r.t)).natAbs)
    {i : Nat} (h : r.test clear i = true) {c : Int} (hc : r.c0 + i = c) :
    ∃ q : List Int, r.Tested c q := by
  simp only [Span.test, forceNat_eq, forceInt_eq, forceInts_eq, divideI_eq, hc, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨small, ht⟩, ok⟩ := h
  refine ⟨(divide ((den (rho c)).headD 0) (den (rho c)).tail LN r.n [((2^(548 + 80*r.n) : Nat) : Int)]).1,
    fun Y hY => ?_, fun n hn hs z hz => ?_⟩
  · have s := divide_sound (b := (den (rho c)).headD 0) (d := (den (rho c)).tail) hY r.n
      [((2^(548 + 80*r.n) : Nat) : Int)]
    have e : (den (rho c)).headD 0 :: (den (rho c)).tail = den (rho c) := rfl
    rw [e, show eval [((2^(548 + 80*r.n) : Nat) : Int)] Y = ((2^(548 + 80*r.n) : Nat) : Int) by
      simp [eval]] at s
    exact Nat.le_trans (Nat.mul_le_mul_right _ s) small
  · have := sound _ ok n hn hs z hz
    dsimp only at this
    rwa [Nat.sub_add_cancel ht] at this

/-- **What the sweep of a span proves.** -/
theorem Span.clear {r : Span} (ok : r.sound = true) (h : r.part 0 r.count = true) {s : Int}
    (lo : r.lo ≤ s) (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) :
    ∃ (c : Int) (q : List Int), 2*c*LN ≤ r.step*s ∧ r.step*s < 2*(c+1)*LN ∧
      Close r.n (rho c) q ∧
      ∀ z : Int, z % 2 = 1 → root c*((q.headD 0).toNat*r.r1/2^50) ≤
        ((root c : Int)*eval q (r.step*s - (2*c+1)*LN) - z*2^r.expo c).natAbs := by
  simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨first, last⟩ := ok
  have pos : 0 < r.step := Nat.pow_pos (by decide)
  have L0 : (0:Int) < 2*LN := by decide
  let c := r.step*s/(2*LN)
  have c1 : 2*c*LN ≤ r.step*s := by
    have := Int.ediv_mul_le (r.step*s) (show (2*LN:Int) ≠ 0 by omega)
    have e : 2*c*LN = c*(2*LN) := by grind
    rw [e]; exact this
  have c2 : r.step*s < 2*(c+1)*LN := by
    have := Int.lt_ediv_add_one_mul_self (r.step*s) L0
    have e : 2*(c+1)*LN = (c+1)*(2*LN) := by grind
    rw [e]; exact this
  have S0 : (0:Int) ≤ r.step := by omega
  have up := Int.mul_le_mul_of_nonneg_left lo S0
  have dn := Int.mul_le_mul_of_nonneg_left (show s ≤ r.hi-1 by omega) S0
  have i1 : r.c0 ≤ c := by
    apply Int.not_lt.mp; intro lt
    have := Int.mul_le_mul_of_nonneg_right (show c+1 ≤ r.c0 by omega) (Int.le_of_lt L0)
    have e : 2*(c+1)*LN = (c+1)*(2*LN) := by grind
    have e' : 2*r.c0*LN = r.c0*(2*LN) := by grind
    omega
  have i2 : c < r.c0+r.count := by
    apply Int.not_le.mp; intro ge
    have := Int.mul_le_mul_of_nonneg_right ge (Int.le_of_lt L0)
    have e : 2*c*LN = c*(2*LN) := by grind
    have e' : 2*(r.c0+r.count)*LN = (r.c0+r.count)*(2*LN) := by grind
    omega
  generalize c = c at *
  have a1 : r.first c ≤ s := Int.max_le.mpr ⟨lo, ceilDiv_le pos c1⟩
  have b1 : s < r.last c := Int.lt_min.mpr ⟨hi, lt_ceilDiv pos c2⟩
  have a0 : r.lo ≤ r.first c := Int.le_max_left _ _
  have key : ∃ q : List Int, r.Tested c q := by
    unfold Span.part at h
    cases o : r.one
    · rw [o] at h
      simp only [Bool.cond_false, forceMoments_eq] at h
      exact Span.test_sound (c := c) (i := (c - r.c0).toNat) (fun x hx n hn hs z hz => Cell.clear_sound
        (moments_of _ _) hx hn hs hz) (each_sound h (Nat.zero_le _) (by omega)) (by omega)
    · rw [o] at h
      simp only [Bool.cond_true, powers_eq] at h
      exact Span.test_sound (c := c) (i := (c - r.c0).toNat) (fun x hx n hn hs z hz => Cell.clearOnce_sound
        hx hn hs hz) (each_sound h (Nat.zero_le _) (by omega)) (by omega)
  obtain ⟨q, small, key⟩ := key
  refine ⟨c, q, c1, c2, small, fun z hz => ?_⟩
  have key := key (s - r.first c).toNat (by omega)
    (by rwa [show (r.first c - r.lo).toNat + (s - r.first c).toNat = (s - r.lo).toNat by omega]) z hz
  have arg : (r.step:Int)*((s - r.first c).toNat : Nat) + (r.step*r.first c - (2*c+1)*LN) =
      r.step*s - (2*c+1)*LN := by
    rw [show (((s - r.first c).toNat : Nat) : Int) = s - r.first c by omega, Int.mul_sub]; omega
  rwa [arg] at key

/-! Single inputs. -/

/-- `2/(e^x + e^-x)` at `x = s/2^g` rounds to `y`. -/
def over (g : Nat) (s : Int) (y : Nat) : Bool :=
  let c := cellOf (2^100) g s
  let P := Mix.precise ⟨1, 1, 0⟩ g s c
  let d := Mix.slack ⟨1, 1, 0⟩ c
  decide (g ≤ 60) && inCell (offset (2^100) g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  decide (y ≤ 0x7f800000) && (decide (y = 0) || decide ((mid (y-1) : Int)*(P + d) < units 2107)) &&
  decide (units 2107 < (mid y : Int)*(P - d))

/-- The facts about a span that need no sweep. For `free` runs see `Span.binade`. -/
def Span.ok (r : Span) : Bool := r.sound && decide (r.g ≤ 60) &&
  (r.free || (Mix.sits ⟨1, 1, 0⟩ r.g r.lo (-r.K) && Mix.sits ⟨1, 1, 0⟩ r.g (r.hi-1) (-r.K)))

noncomputable def pointOk (hard : List W) (f : W → (W → Bool) → Bool) (g : Nat) (s : Int) : Bool :=
  forceWord (wordOf g s) fun x => hard.contains x || f x fun y => over g s y.toNat

/-- The points `i, ..., i+n-1` of a list. A block of a sweep may pass the end `hi`. -/
noncomputable def pointRange (hard : List W) (f : W → (W → Bool) → Bool) (g : Nat) (lo hi : Int) (skip : List Nat)
    (i n : Nat) : Bool :=
  ((skip.drop i).take n).all fun j => decide (hi ≤ lo + (j : Int)) || pointOk hard f g (lo + (j : Int))

noncomputable abbrev Span.points (r : Span) (hard : List W) (f : W → (W → Bool) → Bool) (i n : Nat) : Bool :=
  pointRange hard f r.g r.lo r.hi r.skip i n

theorem pointRange_join {hard : List W} {f : W → (W → Bool) → Bool} {g : Nat} {lo hi : Int} {skip : List Nat}
    {i n j p k : Nat} (h : pointRange hard f g lo hi skip i n = true) (h' : pointRange hard f g lo hi skip j p = true)
    (ej : j = i+n) (ek : k = n+p) : pointRange hard f g lo hi skip i k = true := by
  subst ej ek
  unfold pointRange at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

theorem of_pointRange {hard : List W} {f : W → (W → Bool) → Bool} {g : Nat} {lo hi : Int} {skip : List Nat}
    (h : pointRange hard f g lo hi skip 0 skip.length = true) {s : Int} (hs : (s - lo).toNat ∈ skip) (h1 : lo ≤ s)
    (h2 : s < hi) : pointOk hard f g s = true := by
  unfold pointRange at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, decide_eq_true_eq, show lo + ((s - lo).toNat : Int) = s by omega] at h
  exact h.resolve_left (by omega)

end AsIf.Sech
