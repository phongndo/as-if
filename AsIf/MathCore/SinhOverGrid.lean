import AsIf.MathCore.SechGrid

/-!
A sweep of quotients. `sinh x/x`, `tanh x`, `tanh x/x` and `1/(e^x + e^-x + 2)` are quotients of two polynomials
in every cell and near 0. Long division gives one polynomial, with a bound for what is left, and the
rounding midpoints are tested against it. A `Kind` describes one function.
-/

namespace AsIf.Quot
open Packed Poly Sweep Cell MathCore EFT EFT.Lane Grid Hyp
open AsIf.Exp (LN ceilDiv ceilDiv_le lt_ceilDiv taylor units offset inCell wordOf cellOf gapOf)
open AsIf.Exp2 (entry)
open AsIf.Sech (less size eval_size divide divide_sound divideI divideI_eq each each_sound each_append)

/-! One piece. -/

/-- The inputs `start + m` for `m < size`, with the value `root*num(Y)/den(Y)` at `Y = c*m + s`, `|Y| ≤ H`.
The rounding midpoints are the odd multiples of `2^expo`, and `floor` is a lower bound for `num`. -/
structure Piece where
  start : Nat
  size : Nat
  root : Nat
  c : Nat
  s : Int
  H : Nat
  num : List Int
  den : List Int
  floor : Nat
  expo : Nat

/-- The quotient with `n` coefficients leaves less than `2^-p` of `num`, and no input comes near a midpoint:
the separation is `r1/2^50` of the largest value of the piece. -/
noncomputable def Piece.test (clear : Cell → Bool) (n p r1 t : Nat) (x : Piece) : Bool :=
  forceNat x.size fun m => forceNat x.root fun A => forceNat x.c fun c => forceInt x.s fun s =>
  forceNat x.H fun H => forceNat x.expo fun e => forceInts x.den fun d => forceInts x.num fun N =>
  Nat.ble s.natAbs H && Nat.ble (c*(m-1) + s).natAbs H && Nat.ble t e &&
  divideI (d.headD 0) d.tail H n N fun q rest => Nat.ble (rest*2^p) x.floor &&
    clear (Cell.mk x.start m A c s q (e - t) (A*(Sech.size H q*r1/2^50 + 1)))

/-- What a piece proves about one input: `Q` stands for the quotient. -/
def Piece.Clear (x : Piece) (p r1 : Nat) (Y : Int) : Prop := ∃ Q : Int,
  (eval x.num Y - Q*eval x.den Y).natAbs*2^p ≤ x.floor ∧
  ∀ z : Int, z % 2 = 1 → x.root*Q.natAbs*r1 ≤ 2^50*((x.root : Int)*Q - z*2^x.expo).natAbs

theorem Piece.test_sound {clear : Cell → Bool} {skip : List Nat} {n p r1 t : Nat} {x : Piece}
    (sound : ∀ y : Cell, clear y = true → ∀ m < y.size, y.start + m ∉ skip → ∀ z : Int, z % 2 = 1 →
      y.D ≤ (y.a*eval y.p (y.c*m + y.s) - z*2^(y.v+t)).natAbs) (hd : x.den ≠ [])
    (h : x.test clear n p r1 t = true) {m : Nat} (hm : m < x.size) (hs : x.start + m ∉ skip) :
    x.Clear p r1 (x.c*m + x.s) := by
  simp only [Piece.test, forceNat_eq, forceInt_eq, forceInts_eq, divideI_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, ht⟩, small, ok⟩ := h
  have hY : ((x.c : Int)*m + x.s).natAbs ≤ x.H := by
    have a : x.c*m ≤ x.c*(x.size-1) := Nat.mul_le_mul_left _ (by omega)
    have b : ((x.c : Int)*m) = (x.c*m : Nat) := by push_cast; rfl
    have c : ((x.c : Int)*((x.size : Int) - 1)) = (x.c*(x.size-1) : Nat) := by
      rw [show (x.size : Int) - 1 = ((x.size - 1 : Nat) : Int) by omega]; exact (Int.natCast_mul _ _).symm
    rw [c] at h2; rw [b]
    clear b c
    generalize x.c*(x.size-1) = T at a h2
    generalize x.c*m = S at a ⊢
    omega
  have e : x.den.headD 0 :: x.den.tail = x.den := by
    cases h : x.den with
    | nil => exact absurd h hd
    | cons a l => rfl
  have s := divide_sound (b := x.den.headD 0) (d := x.den.tail) hY n x.num
  rw [e] at s
  refine ⟨eval (divide (x.den.headD 0) x.den.tail x.H n x.num).1 (x.c*m + x.s),
    Nat.le_trans (Nat.mul_le_mul_right _ s) small, fun z hz => ?_⟩
  have f := sound _ ok m hm hs z hz
  dsimp only at f
  rw [Nat.sub_add_cancel ht] at f
  have b := eval_size hY (divide (x.den.headD 0) x.den.tail x.H n x.num).1
  generalize eval (divide (x.den.headD 0) x.den.tail x.H n x.num).1 (x.c*m + x.s) = Q at *
  generalize Sech.size x.H (divide (x.den.headD 0) x.den.tail x.H n x.num).1 = S at *
  generalize ((x.root : Int)*Q - z*2^x.expo).natAbs = d at *
  have c := Nat.lt_mul_div_succ (S*r1) (show 0 < 2^50 by decide)
  calc x.root*Q.natAbs*r1 ≤ x.root*(2^50*(S*r1/2^50 + 1)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ b) (Nat.le_of_lt c))
    _ = 2^50*(x.root*(S*r1/2^50 + 1)) := by rw [Nat.mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ f

/-! A family of pieces with common lanes. -/

/-- `n` coefficients for each quotient, its precision `p`, the separation `r1`, and the lanes. -/
structure Lanes where
  n : Nat
  p : Nat
  r1 : Nat
  k : Nat
  t : Nat
  one : Bool

/-- The pieces `i, ..., i+n-1`. -/
noncomputable def Lanes.part (r : Lanes) (f : Nat → Piece) (skip : List Nat) (i n : Nat) : Bool :=
  cond r.one
    (powers (wide r.k r.t r.n) r.n r.k fun S => each (fun j => (f j).test (Cell.clearOnce S r.k r.t r.n skip) r.n r.p r.r1 r.t) i n)
    (forceMoments (moments (width r.k r.t) r.k) fun m => each (fun j => (f j).test (Cell.clear m r.k r.t skip) r.n r.p r.r1 r.t) i n)

/-- Joins two parts. The equations keep the elaborator from evaluating a part. -/
theorem Lanes.join {r : Lanes} {f : Nat → Piece} {skip : List Nat} {i n j m k : Nat} (h : r.part f skip i n = true)
    (g : r.part f skip j m = true) (ej : j = i+n) (ek : k = n+m) : r.part f skip i k = true := by
  subst ej ek
  unfold Lanes.part at *
  cases o : r.one
  · rw [o] at h g
    simp only [Bool.cond_false, forceMoments_eq] at *
    exact each_append h g
  · rw [o] at h g
    simp only [Bool.cond_true, powers_eq] at *
    exact each_append h g

theorem Lanes.part_sound {r : Lanes} {f : Nat → Piece} {skip : List Nat} {i n j : Nat} (h : r.part f skip i n = true)
    (lo : i ≤ j) (hi : j < i+n) (hd : (f j).den ≠ []) {m : Nat} (hm : m < (f j).size) (hs : (f j).start + m ∉ skip) :
    (f j).Clear r.p r.r1 ((f j).c*m + (f j).s) := by
  unfold Lanes.part at h
  cases o : r.one
  · rw [o] at h
    simp only [Bool.cond_false, forceMoments_eq] at h
    exact Piece.test_sound (fun y hy m hm hs z hz => Cell.clear_sound (moments_of _ _) hy hm hs hz) hd
      (each_sound h lo hi) hm hs
  · rw [o] at h
    simp only [Bool.cond_true, powers_eq] at h
    exact Piece.test_sound (fun y hy m hm hs z hz => Cell.clearOnce_sound hy hm hs hz) hd (each_sound h lo hi) hm hs

/-! Functions. -/

/-- A function `F`. In cell `c` it is `2^up * root/2^100 * num/den`, with polynomials in the distance from the
centre in units of `2^-80`; near 0 it is `pnum/pden`, polynomials in `s = x*2^g`. The floors are lower bounds of the
numerators, for a patch on all `s ≥ lo`. `mix g s m w` is positive at `x = s/2^g` exactly when `m/2^w < F x`. -/
structure Kind where
  num : Int → List Int
  den : Int → List Int
  root : Int → Nat
  up : Int → Int
  floor : Int → Nat
  pnum : Nat → List Int
  pden : Nat → List Int
  pfloor : Nat → Int → Nat
  mix : Nat → Int → Int → Nat → Mix

/-- The inputs `s/2^g` for `lo ≤ s < hi`, with values between `2^K` and `2^(K+1)`. For `free` runs each cell has
its own binade `free c`. -/
structure Span extends Lanes where
  g : Nat
  lo : Int
  hi : Int
  K : Int
  c0 : Int
  count : Nat
  skip : List Nat

def Span.step (r : Span) : Nat := 2^(80-r.g)

/-- The first input of cell `c`, and the end of the cell. -/
def Span.first (r : Span) (c : Int) : Int := max r.lo (ceilDiv (2*c*LN) r.step)
def Span.last (r : Span) (c : Int) : Int := min r.hi (ceilDiv (2*(c+1)*LN) r.step)

def Span.piece (r : Span) (f : Kind) (c : Int) : Piece :=
  { start := (r.first c - r.lo).toNat, size := (r.last c - r.first c).toNat, root := f.root c, c := r.step,
    s := r.step*r.first c - (2*c+1)*LN, H := LN, num := (f.num c).map (·*2^(80*r.n)), den := f.den c,
    floor := f.floor c*2^(80*r.n), expo := (gapOf r.K - 448 + r.K - f.up c + 80*r.n : Int).toNat }

noncomputable def Span.part (r : Span) (f : Kind) (i n : Nat) : Bool :=
  r.toLanes.part (fun j => r.piece f (r.c0 + j)) r.skip i n

/-- The cells cover the span, and the midpoints are whole numbers of units. -/
def Span.sound (r : Span) (f : Kind) : Bool :=
  decide (2*r.c0*LN ≤ r.step*r.lo) && decide (r.step*(r.hi-1) < 2*(r.c0+r.count)*LN) &&
  (List.range r.count).all fun j => decide (0 ≤ (gapOf r.K - 448 + r.K - f.up (r.c0 + j) + 80*r.n : Int))

theorem eval_scale (l : List Int) (a Y : Int) : eval (l.map (·*a)) Y = eval l Y*a := by
  induction l with
  | nil => simp [eval]
  | cons b l ih => simp only [List.map_cons, eval, ih]; grind

/-- **What the sweep of a span proves.** -/
theorem Span.clear {r : Span} {f : Kind} (ok : r.sound f = true) (h : r.part f 0 r.count = true)
    (hd : ∀ c, f.den c ≠ []) {s : Int} (lo : r.lo ≤ s) (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) :
    ∃ c : Int, 2*c*LN ≤ r.step*s ∧ r.step*s < 2*(c+1)*LN ∧
      0 ≤ (gapOf r.K - 448 + r.K - f.up c + 80*r.n : Int) ∧ (r.piece f c).Clear r.p r.r1 (r.step*s - (2*c+1)*LN) := by
  simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨first, last⟩, whole⟩ := ok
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
  have ci : r.c0 + ((c - r.c0).toNat : Nat) = c := by omega
  have w := of_decide_eq_true (List.all_eq_true.mp whole (c - r.c0).toNat (List.mem_range.mpr (by omega)))
  rw [ci] at w
  refine ⟨c, c1, c2, w, ?_⟩
  have a1 : r.first c ≤ s := Int.max_le.mpr ⟨lo, ceilDiv_le pos c1⟩
  have b1 : s < r.last c := Int.lt_min.mpr ⟨hi, lt_ceilDiv pos c2⟩
  have a0 : r.lo ≤ r.first c := Int.le_max_left _ _
  have key := Lanes.part_sound (j := (c - r.c0).toNat) (m := (s - r.first c).toNat) h (Nat.zero_le _) (by omega)
    (by rw [ci]; exact hd c)
    (by rw [ci]; show _ < (r.last c - r.first c).toNat; omega)
    (by rw [ci]; show (r.first c - r.lo).toNat + _ ∉ _
        rwa [show (r.first c - r.lo).toNat + (s - r.first c).toNat = (s - r.lo).toNat by omega])
  rw [ci] at key
  have arg : ((r.piece f c).c : Int)*((s - r.first c).toNat : Nat) + (r.piece f c).s = r.step*s - (2*c+1)*LN := by
    show (r.step:Int)*((s - r.first c).toNat : Nat) + (r.step*r.first c - (2*c+1)*LN) = _
    rw [show (((s - r.first c).toNat : Nat) : Int) = s - r.first c by omega, Int.mul_sub]; omega
  rwa [arg] at key

/-- The inputs `s/2^g` near 0, with one polynomial. -/
structure Patch extends Lanes where
  g : Nat
  lo : Int
  hi : Int
  K : Int
  skip : List Nat

def Patch.piece (r : Patch) (f : Kind) : Piece :=
  { start := 0, size := (r.hi - r.lo).toNat, root := 1, c := 1, s := r.lo, H := 2^24,
    num := (f.pnum r.g).map (·*2^(24*r.n + 64)), den := f.pden r.g, floor := f.pfloor r.g r.lo*2^(24*r.n + 64),
    expo := (24*r.n + 40 + r.K : Int).toNat }

noncomputable def Patch.swept (r : Patch) (f : Kind) : Bool := r.toLanes.part (fun _ => r.piece f) r.skip 0 1

/-- **What the sweep of a patch proves.** -/
theorem Patch.clear {r : Patch} {f : Kind} (h : r.swept f = true) (hd : f.pden r.g ≠ []) {s : Int} (lo : r.lo ≤ s)
    (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) : (r.piece f).Clear r.p r.r1 s := by
  have key := Lanes.part_sound (j := 0) (m := (s - r.lo).toNat) h (Nat.zero_le _) (by omega) hd
    (show _ < (r.hi - r.lo).toNat by omega) (by show 0 + _ ∉ _; rwa [Nat.zero_add])
  have arg : ((r.piece f).c : Int)*((s - r.lo).toNat : Nat) + (r.piece f).s = s := by
    show ((1 : Nat) : Int)*((s - r.lo).toNat : Nat) + r.lo = s
    omega
  rwa [arg] at key

/-! Single inputs. -/

def neg (m : Mix) : Mix := ⟨-m.a, -m.b, -m.c⟩

/-- Both mixes are positive at `s/2^g`. -/
noncomputable def positive (m m' : Mix) (g : Nat) (s : Int) : Bool :=
  forceInt (cellOf (2^100) g s) fun c =>
  decide (g ≤ 60) && inCell (offset (2^100) g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  forceInt (Exp.precise (2^100) g s c*((2^(256 + c/32).toNat : Nat) : Int)) fun u =>
  forceInt (Exp.precise (2^100) g (-s) (-c-1)*((2^(256 + (-c-1)/32).toNat : Nat) : Int)) fun v =>
  decide (m.slack c < m.a*u + m.b*v + m.c*units 1956) && decide (m'.slack c < m'.a*u + m'.b*v + m'.c*units 1956)

theorem positive_iff {m m' : Mix} {g : Nat} {s : Int} (h : positive m m' g s = true) : ∃ c : Int, g ≤ 60 ∧
    inCell (offset (2^100) g s c) = true ∧ -256 ≤ c/32 ∧ c/32 ≤ 255 ∧ m.slack c < m.precise g s c ∧
    m'.slack c < m'.precise g s c := by
  simp only [positive, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := h
  exact ⟨_, h1, h2, h3, h4, h5, h6⟩

/-- `F` at `s/2^g` rounds to `y`. -/
noncomputable def Kind.right (f : Kind) (g : Nat) (s : Int) (y : Nat) : Bool :=
  Nat.ble y 0x7f800000 && positive (cond (Nat.beq y 0) ⟨1, 0, 0⟩ (f.mix g s (mid (y-1)) 150)) (neg (f.mix g s (mid y) 150)) g s

/-- `F` at `s/2^g` lies between `2^K` and `2^(K+1)`, up to `2^-27`. -/
noncomputable def Kind.sits (f : Kind) (K : Int) (g : Nat) (s : Int) : Bool :=
  decide (-160 ≤ K) && positive (f.mix g s ((2^27 - 1)*2^(160 + K).toNat) 187)
    (neg (f.mix g s ((2^27 + 1)*2^(160 + K).toNat) 186)) g s

/-- The facts about a span or a patch that need no sweep. -/
noncomputable def Span.ok (r : Span) (f : Kind) : Bool := r.sound f && f.sits r.K r.g r.lo && f.sits r.K r.g (r.hi-1)
noncomputable def Patch.ok (r : Patch) (f : Kind) : Bool :=
  decide (-40 ≤ r.K) && f.sits r.K r.g r.lo && f.sits r.K r.g (r.hi-1)

noncomputable def pointOk (f : Kind) (hard : List W) (e : W → (W → Bool) → Bool) (g : Nat) (s : Int) : Bool :=
  forceWord (wordOf g s) fun x => hard.contains x || e x fun y => f.right g s y.toNat

/-- The points `i, ..., i+n-1` of a list. A block of a sweep may pass the end `hi`. -/
noncomputable def pointRange (f : Kind) (hard : List W) (e : W → (W → Bool) → Bool) (g : Nat) (lo hi : Int)
    (skip : List Nat) (i n : Nat) : Bool :=
  ((skip.drop i).take n).all fun j => decide (hi ≤ lo + (j : Int)) || pointOk f hard e g (lo + (j : Int))

noncomputable abbrev Span.points (r : Span) (f : Kind) (hard : List W) (e : W → (W → Bool) → Bool) (i n : Nat) : Bool :=
  pointRange f hard e r.g r.lo r.hi r.skip i n
noncomputable abbrev Patch.points (r : Patch) (f : Kind) (hard : List W) (e : W → (W → Bool) → Bool) (i n : Nat) : Bool :=
  pointRange f hard e r.g r.lo r.hi r.skip i n

theorem pointRange_join {f : Kind} {hard : List W} {e : W → (W → Bool) → Bool} {g : Nat} {lo hi : Int} {skip : List Nat}
    {i n j p k : Nat} (h : pointRange f hard e g lo hi skip i n = true) (h' : pointRange f hard e g lo hi skip j p = true)
    (ej : j = i+n) (ek : k = n+p) : pointRange f hard e g lo hi skip i k = true := by
  subst ej ek
  unfold pointRange at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

theorem of_pointRange {f : Kind} {hard : List W} {e : W → (W → Bool) → Bool} {g : Nat} {lo hi : Int} {skip : List Nat}
    (h : pointRange f hard e g lo hi skip 0 skip.length = true) {s : Int} (hs : (s - lo).toNat ∈ skip) (h1 : lo ≤ s)
    (h2 : s < hi) : pointOk f hard e g s = true := by
  unfold pointRange at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, decide_eq_true_eq, show lo + ((s - lo).toNat : Int) = s by omega] at h
  exact h.resolve_left (by omega)

/-! The functions. -/

/-- `e^z*2^-(c/32)` for the centre `z` of cell `c`, in units of `2^-100`. -/
def grow (c : Int) : Nat := entry (2*(c%32).toNat+1)

/-- `a*e^y + b*e^-y` for integers `a`, `b`, in units of `2^-448`. -/
def pairOf (a b : Int) : List Int :=
  match taylor with
  | [t0, t1, t2, t3, t4, t5] => [(a+b)*t0, (a-b)*t1, (a+b)*t2, (a-b)*t3, (a+b)*t4, (a-b)*t5]
  | _ => []

theorem eval_pairOf (a b Y : Int) : eval (pairOf a b) Y = a*eval taylor Y + b*eval taylor (-Y) := by
  simp only [pairOf, taylor, eval]
  generalize (281474976710656*2^400 : Int) = t0
  generalize (281474976710656*2^320 : Int) = t1
  generalize (140737488355328*2^240 : Int) = t2
  generalize (46912496118443*2^160 : Int) = t3
  generalize (11728124029611*2^80 : Int) = t4
  grind

/-- `p*(z + Y)`. -/
def times (z : Int) (p : List Int) : List Int := blend 1 (p.map (·*z) ++ [0]) (0 :: p)

/-- `e^y - e^-2z*e^-y` in units of `2^-548`. -/
def minus (c : Int) : List Int := pairOf ((2^100 : Nat) : Int) (-(Sech.rho c : Int))
/-- `e^y + e^-2z*e^-y`. -/
def plus (c : Int) : List Int := pairOf ((2^100 : Nat) : Int) (Sech.rho c : Int)

/-- `sinh x/x`. -/
def sinhOver : Kind where
  num := minus
  den c := [(2*c+1)*LN, 1].map (·*2^469)
  root := grow
  up c := c/32
  floor _ := 2^546
  pnum g := (Mix.series ⟨1, -1, 0⟩ g 0 inverse).tail
  pden g := [2^(101 + 13*g)]
  pfloor g _ := 2^(100 + 13*g)
  mix g s m w := ⟨((2^(w+g) : Nat) : Int), -((2^(w+g) : Nat) : Int), -(2*m*s)⟩

end AsIf.Quot
