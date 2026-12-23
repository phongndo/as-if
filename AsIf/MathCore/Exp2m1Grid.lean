import AsIf.MathCore.Expm1Grid

/-!
The input line of `b^x - 1` for a base `b` with `ln b = rate/2^100`, up to 1/2^100. For an input
`s/2^g` the exponent is `X = s/2^g * ln b`.

A span is a range of inputs with values in one binade, cut into the cells of
`AsIf.MathCore.ExpGrid`. A patch is a range near 0 with one Maclaurin polynomial. Below some scale
all binades of the input share one line: `|b^x - 1|*2^g` is `m*ln b`, up to `(m*ln b)^2/2^(g+1)`.
-/

namespace AsIf.Power
open Packed Poly Sweep Cell MathCore EFT EFT.Lane Grid Hyp
open AsIf.Exp (LN ceilDiv ceilDiv_le lt_ceilDiv units precise offset inCell cellOf wordOf)
open AsIf.Exp2 (entry)

/-! Spans. -/

/-- The inputs `s/2^g` for `lo ≤ s < hi`, with values between `2^K` and `2^(K+1)`. One unit of `s`
is `step/2^80` of the exponent. The separation from the midpoints is `(r1*e^X + r2)/2^50`. The
other fields are those of `Exp.Run`. -/
structure Span where
  mix : Mix
  g : Nat
  step : Nat
  lo : Int
  hi : Int
  K : Int
  c0 : Int
  count : Nat
  r1 : Nat
  r2 : Nat
  k : Nat
  t : Nat
  one : Bool
  skip : List Nat

/-- The separation in cell `c`, in units of `2^-612`. -/
def Span.gap (r : Span) (c : Int) : Nat :=
  (entry (2*(c%32).toNat+1)*2^(64 + c/32).toNat*r.r1 + 2^164*r.r2)*2^398

def Span.cell (r : Span) (i : Nat) : Cell :=
  let c := r.c0 + i
  let a := max r.lo (ceilDiv (2*c*LN) r.step)
  let b := min r.hi (ceilDiv (2*(c+1)*LN) r.step)
  { start := (a - r.lo).toNat, size := (b - a).toNat, a := 1, c := r.step,
    s := r.step*a - (2*c+1)*LN, p := r.mix.line c, v := (588 + r.K).toNat - r.t, D := r.gap c }

/-- The cells `i, ..., i+n-1` of a span. -/
noncomputable def Span.part (r : Span) (i n : Nat) : Bool :=
  cond r.one
    (powers (wide r.k r.t 6) 6 r.k fun S => every (Cell.clearOnce S r.k r.t 6 r.skip) r.cell i n)
    (forceMoments (moments (width r.k r.t) r.k) fun m => every (Cell.clear m r.k r.t r.skip) r.cell i n)

/-- Joins two parts. The equations keep the elaborator from evaluating a part. -/
theorem Span.join {r : Span} {i n j m k : Nat} (h : r.part i n = true) (g : r.part j m = true)
    (ej : j = i+n) (ek : k = n+m) : r.part i k = true := by
  subst ej ek
  unfold Span.part at *
  cases o : r.one
  · rw [o] at h g
    simp only [Bool.cond_false, forceMoments_eq] at *
    exact every_append h g
  · rw [o] at h g
    simp only [Bool.cond_true, powers_eq] at *
    exact every_append h g

/-- The cells cover the span. -/
def Span.sound (r : Span) : Bool :=
  decide (0 < r.step) && decide (2*r.c0*LN ≤ r.step*r.lo) &&
  decide (r.step*(r.hi-1) < 2*(r.c0+r.count)*LN) && decide ((r.t : Int) ≤ 588 + r.K)

theorem Span.part_sound {r : Span} {i n j : Nat} (h : r.part i n = true) (lo : i ≤ j) (hi : j < i+n)
    {m : Nat} (hm : m < (r.cell j).size) (hs : (r.cell j).start + m ∉ r.skip) {z : Int}
    (hz : z % 2 = 1) : (r.cell j).D ≤ ((r.cell j).a * eval (r.cell j).p ((r.cell j).c*m + (r.cell j).s) -
      z*2^((r.cell j).v+r.t)).natAbs := by
  unfold Span.part at h
  cases o : r.one
  · rw [o] at h
    simp only [Bool.cond_false, forceMoments_eq] at h
    exact Cell.clear_sound (moments_of _ _) (every_sound h lo hi) hm hs hz
  · rw [o] at h
    simp only [Bool.cond_true, powers_eq] at h
    exact Cell.clearOnce_sound (every_sound h lo hi) hm hs hz

/-- **What the sweep of a span proves.** -/
theorem Span.clear {r : Span} (ok : r.sound = true) (h : r.part 0 r.count = true) {s : Int}
    (lo : r.lo ≤ s) (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) :
    ∃ c : Int, 2*c*LN ≤ r.step*s ∧ r.step*s < 2*(c+1)*LN ∧ ∀ z : Int, z % 2 = 1 →
      r.gap c ≤ (eval (r.mix.line c) (r.step*s - (2*c+1)*LN) - z*2^(588 + r.K).toNat).natAbs := by
  simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pos, first⟩, last⟩, ht⟩ := ok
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
  refine ⟨c, c1, c2, fun z hz => ?_⟩
  generalize c = c at *
  have ci : r.c0 + ((c - r.c0).toNat : Nat) = c := by omega
  have a1 : max r.lo (ceilDiv (2*c*LN) r.step) ≤ s := Int.max_le.mpr ⟨lo, ceilDiv_le pos c1⟩
  have b1 : s < min r.hi (ceilDiv (2*(c+1)*LN) r.step) := Int.lt_min.mpr ⟨hi, lt_ceilDiv pos c2⟩
  have a0 : r.lo ≤ max r.lo (ceilDiv (2*c*LN) r.step) := Int.le_max_left _ _
  have start : (r.cell (c - r.c0).toNat).start = (max r.lo (ceilDiv (2*c*LN) r.step) - r.lo).toNat := by
    simp only [Span.cell, ci]
  have size : (r.cell (c - r.c0).toNat).size = (min r.hi (ceilDiv (2*(c+1)*LN) r.step) -
      max r.lo (ceilDiv (2*c*LN) r.step)).toNat := by simp only [Span.cell, ci]
  have shift : (r.cell (c - r.c0).toNat).s = r.step*(max r.lo (ceilDiv (2*c*LN) r.step)) - (2*c+1)*LN := by
    simp only [Span.cell, ci]
  have scale : (r.cell (c - r.c0).toNat).v = (588 + r.K).toNat - r.t := rfl
  have lead : (r.cell (c - r.c0).toNat).a = 1 := rfl
  have dist : (r.cell (c - r.c0).toNat).D = r.gap c := by simp only [Span.cell, ci]
  have poly : (r.cell (c - r.c0).toNat).p = r.mix.line c := by simp only [Span.cell, ci]
  have cc : (r.cell (c - r.c0).toNat).c = r.step := rfl
  have key := Span.part_sound h (j := (c - r.c0).toNat) (Nat.zero_le _) (by omega)
    (m := (s - max r.lo (ceilDiv (2*c*LN) r.step)).toNat) (z := z)
  rw [start, size, shift, scale, lead, dist, poly, cc, Int.one_mul] at key
  generalize max r.lo (ceilDiv (2*c*LN) r.step) = a at *
  generalize min r.hi (ceilDiv (2*(c+1)*LN) r.step) = b at *
  have key := key (by omega) (by rwa [show (a - r.lo).toNat + (s - a).toNat = (s - r.lo).toNat by omega]) hz
  have arg : (r.step:Int)*((s-a).toNat : Nat) + (r.step*a - (2*c+1)*LN) = r.step*s - (2*c+1)*LN := by
    rw [show (((s-a).toNat : Nat) : Int) = s - a by omega, Int.mul_sub]; omega
  rw [arg, show (588 + r.K).toNat - r.t + r.t = (588 + r.K).toNat by omega] at key
  exact key

/-! Patches. -/

/-- The inputs `s/2^g` for `lo ≤ s < hi`, with values between `2^K` and `2^(K+1)`. The exponent is
`mul*s/2^h`. The separation from the midpoints is `rel*2^K/2^50`. -/
structure Patch where
  mix : Mix
  g : Nat
  h : Nat
  mul : Nat
  lo : Int
  hi : Int
  K : Int
  rel : Nat
  k : Nat
  t : Nat
  skip : List Nat

/-- The value at `s` in units of `2^-(100+14*h)`. -/
def Patch.cell (r : Patch) : Cell :=
  { start := 0, size := (r.hi - r.lo).toNat, a := 1, c := r.mul, s := r.mul*r.lo,
    p := r.mix.series r.h 0 inverse, v := (76 + 14*r.h + r.K).toNat - r.t,
    D := r.rel*2^(50 + 14*r.h + r.K).toNat }

noncomputable def Patch.swept (r : Patch) : Bool :=
  forceMoments (moments (width r.k r.t) r.k) fun m => r.cell.clear m r.k r.t r.skip

def Patch.sound (r : Patch) : Bool := decide ((r.t : Int) ≤ 76 + 14*r.h + r.K)

/-- **What the sweep of a patch proves.** -/
theorem Patch.clear {r : Patch} (ok : r.sound = true) (h : r.swept = true) {s : Int} (lo : r.lo ≤ s)
    (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) {z : Int} (hz : z % 2 = 1) :
    r.rel*2^(50 + 14*r.h + r.K).toNat ≤
      (eval (r.mix.series r.h 0 inverse) (r.mul*s) - z*2^(76 + 14*r.h + r.K).toNat).natAbs := by
  have ok := of_decide_eq_true ok
  unfold Patch.swept at h
  rw [forceMoments_eq] at h
  have key := Cell.clear_sound (moments_of _ _) h (n := (s - r.lo).toNat)
    (show _ < (r.hi - r.lo).toNat by omega)
    (by rw [show r.cell.start = 0 from rfl, Nat.zero_add]; exact soft) hz
  have e : (r.mul:Int)*((s - r.lo).toNat : Nat) + r.mul*r.lo = r.mul*s := by
    rw [show (((s - r.lo).toNat : Nat) : Int) = s - r.lo by omega, Int.mul_sub]; omega
  rw [show r.cell.c = r.mul from rfl, show r.cell.s = r.mul*r.lo from rfl, e, show r.cell.a = 1 from rfl,
    Int.one_mul, show r.cell.v + r.t = (76 + 14*r.h + r.K).toNat by
      show (76 + 14*r.h + r.K).toNat - r.t + r.t = _
      omega] at key
  exact key

/-! Lines. -/

/-- The numbers `mul*m` for `lo ≤ m < hi`: they are at least `D` from the odd multiples of `2^h`. -/
structure Line where
  mul : Nat
  lo : Nat
  hi : Nat
  h : Nat
  D : Nat
  k : Nat
  t : Nat
  skip : List Nat

def Line.cell (r : Line) : Cell :=
  { start := 0, size := r.hi - r.lo, a := 1, c := 1, s := r.lo, p := [0, (r.mul : Int), 0, 0], v := r.h - r.t, D := r.D }

noncomputable def Line.swept (r : Line) : Bool :=
  forceMoments (moments (width r.k r.t) r.k) fun m => r.cell.clear m r.k r.t r.skip

/-- **What the sweep of a line proves.** -/
theorem Line.clear {r : Line} (ok : r.t ≤ r.h) (h : r.swept = true) {m : Nat} (lo : r.lo ≤ m)
    (hi : m < r.hi) (soft : m - r.lo ∉ r.skip) {z : Int} (hz : z % 2 = 1) :
    r.D ≤ ((r.mul*m : Nat) - z*2^r.h).natAbs := by
  unfold Line.swept at h
  rw [forceMoments_eq] at h
  have key := Cell.clear_sound (moments_of _ _) h (n := m - r.lo)
    (show _ < r.hi - r.lo by omega)
    (by rw [show r.cell.start = 0 from rfl, Nat.zero_add]; exact soft) hz
  have e : (1:Int)*((m - r.lo : Nat) : Int) + r.lo = m := by omega
  rw [show r.cell.c = 1 from rfl, show r.cell.s = r.lo from rfl, e, show r.cell.a = 1 from rfl, Int.one_mul,
    show r.cell.v + r.t = r.h by show r.h - r.t + r.t = r.h; omega,
    show r.cell.p = [0, (r.mul : Int), 0, 0] from rfl] at key
  simp only [eval, Int.mul_zero, Int.zero_add, Int.add_zero] at key
  rw [show r.cell.D = r.D from rfl, Int.mul_comm] at key
  rw [Int.natCast_mul]
  exact key

/-! One line for many binades. For `|x| = m/2^g` let `a = mul*m`, so that `|b^x - 1|*2^g` is
`a ± a^2/2^(101+g)` in units of `2^-100`, up to the cubic term. -/

/-- This number is at least `D` from the odd multiples of `2^h`. -/
def apart (a h g D : Nat) (neg : Bool) : Bool :=
  let v := cond neg (a*2^(101+g) - a*a) (a*2^(101+g) + a*a) % 2^(h+102+g)
  Nat.ble (v + D*2^(101+g)) (2^(h+101+g)) || Nat.ble (2^(h+101+g) + D*2^(101+g)) v

/-- The same for `a` itself. -/
def bare (a h D : Nat) : Bool :=
  let v := a % 2^(h+1)
  Nat.ble (v + D) (2^h) || Nat.ble (2^h + D) v

/-- The code of the input `±m/2^g`. -/
def key (g m : Nat) (neg : Bool) : Nat := (2*g + neg.toNat)*2^24 + m

/-- `x` is in a list. -/
noncomputable def among (x : Nat) (l : List Nat) : Bool := l.any (Nat.beq x)

/-- A number `m` that the sweep of the line `r` skips. For the scales from `g0` to `g1` the check includes the
quadratic term, and the separation is `D`. From `g1` on one check with the separation `E` serves
all scales up to `top`. The list `exc` names the inputs that fail. -/
noncomputable def Line.settled (r : Line) (g0 g1 top D E : Nat) (exc : List Nat) (n : Nat) : Bool :=
  forceNat (r.lo + n) fun m => Nat.ble r.hi m || forceNat (r.mul*m) fun a =>
    ((List.range (g1-g0)).all fun i => forceNat (g0+i) fun g => [false, true].all fun neg =>
      apart a r.h g D neg || forceNat (key g m neg) (among · exc)) &&
    (bare a r.h E || (List.range (top-g1)).all fun i => [false, true].all fun neg =>
      forceNat (key (g1+i) m neg) (among · exc))

/-! What these checks prove. -/

theorem far_mod {v N D : Nat} (ok : (Nat.ble (v % (2*N) + D) N || Nat.ble (N + D) (v % (2*N))) = true)
    {z : Int} (hz : z % 2 = 1) : D ≤ ((v:Int) - z*N).natAbs := by
  simp only [Bool.or_eq_true, Nat.ble_eq] at ok
  have e := Nat.div_add_mod v (2*N)
  rcases Nat.eq_zero_or_pos N with n | n
  · subst n; simp at ok ⊢; omega
  have b : v % (2*N) < 2*N := Nat.mod_lt _ (by omega)
  generalize v % (2*N) = r at *
  generalize v / (2*N) = q at *
  obtain ⟨w, rfl⟩ : ∃ w, z = 2*w+1 := ⟨z/2, by omega⟩
  have k : (v:Int) - (2*w+1)*N = 2*(((q:Int) - w)*N) + r - N := by
    have e : ((2*N*q + r : Nat) : Int) = v := by exact_mod_cast e
    push_cast at e
    rw [← e]; grind
  rw [k]
  rcases Int.lt_trichotomy ((q:Int) - w) 0 with h | h | h
  · have := Int.mul_le_mul_of_nonneg_right (show (q:Int) - w ≤ -1 by omega) (Int.natCast_nonneg N)
    omega
  · rw [h]; omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (q:Int) - w by omega) (Int.natCast_nonneg N)
    omega

theorem bare_sound {a h D : Nat} (ok : bare a h D = true) {z : Int} (hz : z % 2 = 1) :
    D ≤ ((a:Int) - z*((2^h : Nat) : Int)).natAbs := by
  unfold bare at ok
  dsimp only at ok
  rw [Nat.pow_succ, Nat.mul_comm] at ok
  exact far_mod ok hz

/-- `a ± a^2/2^(101+g)`, in units of `2^-(201+g)`. -/
def bent (a g : Nat) (neg : Bool) : Int :=
  a*((2^(101+g) : Nat) : Int) + cond neg (-((a*a : Nat) : Int)) ((a*a : Nat) : Int)

theorem apart_sound {a h g D : Nat} {neg : Bool} (ok : apart a h g D neg = true) (fit : a ≤ 2^(101+g))
    {z : Int} (hz : z % 2 = 1) :
    D*2^(101+g) ≤ (bent a g neg - z*((2^(h+101+g) : Nat) : Int)).natAbs := by
  unfold apart at ok
  dsimp only at ok
  rw [show h+102+g = (h+101+g)+1 by omega, Nat.pow_succ (m := h+101+g), Nat.mul_comm (2^(h+101+g)) 2] at ok
  have k := far_mod ok hz
  have sq := Nat.mul_le_mul_left a fit
  have e : ((cond neg (a*2^(101+g) - a*a) (a*2^(101+g) + a*a) : Nat) : Int) = bent a g neg := by
    unfold bent
    cases neg
    · rw [cond_f, cond_f]; push_cast; rfl
    · rw [cond_t, cond_t, Int.ofNat_sub sq]; push_cast; omega
  rwa [e] at k

theorem among_iff {x : Nat} {l : List Nat} : among x l = true ↔ x ∈ l := by
  unfold among
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, h, e⟩; rwa [Nat.beq_eq.mp e]
  · exact fun h => ⟨x, h, Nat.beq_eq.mpr rfl⟩

/-- A distance between numbers survives the quadratic term. -/
theorem bend {a g h R D : Nat} {neg : Bool} {z : Int} (far : R ≤ ((a:Int) - z*((2^h : Nat) : Int)).natAbs)
    (room : a*a + D*2^(101+g) ≤ R*2^(101+g)) :
    D*2^(101+g) ≤ (bent a g neg - z*((2^(h+101+g) : Nat) : Int)).natAbs := by
  have e : bent a g neg - z*((2^(h+101+g) : Nat) : Int) = ((a:Int) - z*((2^h : Nat) : Int))*((2^(101+g) : Nat) : Int) +
      cond neg (-((a*a : Nat) : Int)) ((a*a : Nat) : Int) := by
    unfold bent
    rw [show h+101+g = h+(101+g) by omega, Nat.pow_add 2 h]
    generalize 2^(101+g) = S
    generalize 2^h = H
    generalize a*a = q
    push_cast
    grind
  have m := Nat.mul_le_mul_right (2^(101+g)) far
  rw [show ((a:Int) - z*((2^h : Nat) : Int)).natAbs*2^(101+g) =
    (((a:Int) - z*((2^h : Nat) : Int))*((2^(101+g) : Nat) : Int)).natAbs by rw [Int.natAbs_mul]; rfl] at m
  rw [e]
  generalize ((a:Int) - z*((2^h : Nat) : Int))*((2^(101+g) : Nat) : Int) = T at *
  generalize D*2^(101+g) = A at *
  generalize R*2^(101+g) = B at *
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem room_mono {q D R g g' : Nat} (le : g ≤ g') (h : q + D*2^(101+g) ≤ R*2^(101+g)) :
    q + D*2^(101+g') ≤ R*2^(101+g') := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← Nat.add_assoc, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have p : 0 < 2^d := Nat.pow_pos (by decide)
  have a := Nat.mul_le_mul_right (2^d) h
  rw [Nat.add_mul] at a
  have := Nat.le_mul_of_pos_right q p
  omega

/-- **What the sweep of a line proves**, for both signs and all scales from `g0` to `top`: the number `a = mul*m`,
moved by its quadratic term, is far from the odd multiples of `2^h`, unless the input is in the list `exc`. -/
theorem Line.far {r : Line} {g0 g1 top D E E' : Nat} {exc : List Nat} (ok : r.t ≤ r.h) (swept : r.swept = true)
    (listed : r.skip.all (r.settled g0 g1 top D E exc) = true)
    (b0 : (r.mul*r.hi)*(r.mul*r.hi) + D*2^(101+g0) ≤ r.D*2^(101+g0))
    (b1 : (r.mul*r.hi)*(r.mul*r.hi) + E'*2^(101+g1) ≤ E*2^(101+g1)) (le : E' ≤ D)
    (fit : r.mul*r.hi ≤ 2^(101+g0)) {m g : Nat} {neg : Bool} (lo : r.lo ≤ m) (hi : m < r.hi) (h0 : g0 ≤ g)
    (ht : g < top) (soft : key g m neg ∉ exc) {z : Int} (hz : z % 2 = 1) :
    (if g < g1 then D else E')*2^(101+g) ≤
      (bent (r.mul*m) g neg - z*((2^(r.h+101+g) : Nat) : Int)).natAbs := by
  have am := Nat.mul_le_mul_left r.mul (Nat.le_of_lt hi)
  have aa := Nat.mul_le_mul am am
  by_cases s : m - r.lo ∈ r.skip
  · have k := List.all_eq_true.mp listed _ s
    unfold Line.settled at k
    simp only [forceNat_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
      among_iff, show r.lo + (m - r.lo) = m by omega] at k
    have k := k.resolve_left (by omega)
    by_cases c : g < g1
    · rw [ite_eq_left c]
      have k := (k.1 (g-g0) (by omega) neg (by cases neg <;> simp)).resolve_right
        (by rw [show g0 + (g-g0) = g by omega]; exact soft)
      rw [show g0 + (g-g0) = g by omega] at k
      exact apart_sound k (Nat.le_trans am (Nat.le_trans fit (Nat.pow_le_pow_right (by decide) (by omega)))) hz
    · rw [ite_eq_right c]
      have k := k.2.resolve_right fun k => soft (by
        have := k (g-g1) (by omega) neg (by cases neg <;> simp)
        rwa [show g1 + (g-g1) = g by omega] at this)
      exact bend (bare_sound k hz) (Nat.le_trans (Nat.add_le_add_right aa _) (room_mono (by omega) b1))
  · have k := Line.clear ok swept lo hi s hz
    have e : ((r.mul*m : Nat) : Int) - z*2^r.h = ((r.mul*m : Nat) : Int) - z*((2^r.h : Nat) : Int) := by push_cast; rfl
    rw [e] at k
    have a := bend (neg := neg) k (Nat.le_trans (Nat.add_le_add_right aa _) (room_mono h0 b0))
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) a
    split <;> omega

/-! Single inputs. -/

/-- A mix at the exponent `s/2^g*ln b`, in units of `2^-1956/10!`. -/
def value (base : Nat) (m : Mix) (g : Nat) (s c : Int) : Int :=
  m.a*(precise base g s c*((2^(256 + c/32).toNat : Nat) : Int)) +
  m.b*(precise base g (-s) (-c-1)*((2^(256 + (-c-1)/32).toNat : Nat) : Int)) + m.c*units 1956

/-- The value of the mix at `s/2^g` rounds to `y`. -/
def between (base : Nat) (m : Mix) (g : Nat) (s : Int) (y : Nat) : Bool :=
  let c := cellOf base g s
  let P := value base m g s c
  let d := m.slack c
  decide (g ≤ 60) && inCell (offset base g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  decide (0 < y) && decide (y ≤ 0x7f800000) &&
  decide ((mid (y-1) : Int)*units 1806 + d < P) && decide (P + d < (mid y : Int)*units 1806)

/-- The value of the mix at `s/2^g` lies between `2^K` and `2^(K+1)`, up to `2^-28`. -/
def sits (base : Nat) (m : Mix) (g : Nat) (s K : Int) : Bool :=
  let c := cellOf base g s
  let P := value base m g s c
  let d := m.slack c
  decide (g ≤ 60) && inCell (offset base g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  decide (-125 ≤ K) && decide (units (1928+K).toNat*((2^28-1 : Nat) : Int) + d ≤ P) &&
  decide (P + d ≤ units (1929+K).toNat*((2^28+1 : Nat) : Int))

/-- The same as `between` for a small exponent, by the Maclaurin polynomial, whose error is relative to the exponent.
The value is in units of `2^-(1500+14*g)`. -/
def betweenNear (base : Nat) (m : Mix) (g : Nat) (s : Int) (y : Nat) : Bool :=
  let P := eval (m.series (g+100) 0 inverse) (base*s)
  let d : Int := ((2^(1515 + 11*g) + 2^(1425 + 13*g) : Nat) : Int)
  decide (26 ≤ g) && decide (s.natAbs ≤ 2^24) && decide (0 < y) && decide (y ≤ 0x7f800000) &&
  decide ((mid (y-1) : Int)*((2^(1350 + 14*g) : Nat) : Int) + d < P) &&
  decide (P + d < (mid y : Int)*((2^(1350 + 14*g) : Nat) : Int))

/-- A single input that is not in the table of hard cases. `f` computes the function, and `ok` compares. -/
noncomputable def pointOk (ok : Nat → Int → Nat → Bool) (hard : List W) (f : W → (W → Bool) → Bool) (g : Nat)
    (s : Int) : Bool :=
  forceWord (wordOf g s) fun x => hard.contains x || f x fun y => ok g s (y.toNat % 2^31)

/-- The points `i, ..., i+n-1` of a list. A block of a sweep may pass the end `hi`. -/
noncomputable def pointRange (ok : Nat → Int → Nat → Bool) (hard : List W) (f : W → (W → Bool) → Bool) (g : Nat)
    (lo hi : Int) (skip : List Nat) (i n : Nat) : Bool :=
  ((skip.drop i).take n).all fun j =>
    decide (hi ≤ lo + (j : Int)) || pointOk ok hard f g (lo + (j : Int))

theorem pointRange_join {ok : Nat → Int → Nat → Bool} {hard : List W} {f : W → (W → Bool) → Bool} {g : Nat}
    {lo hi : Int} {skip : List Nat} {i n j p k : Nat} (h : pointRange ok hard f g lo hi skip i n = true)
    (h' : pointRange ok hard f g lo hi skip j p = true) (ej : j = i+n) (ek : k = n+p) :
    pointRange ok hard f g lo hi skip i k = true := by
  subst ej ek
  unfold pointRange at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

theorem of_pointRange {ok : Nat → Int → Nat → Bool} {hard : List W} {f : W → (W → Bool) → Bool} {g : Nat}
    {lo hi : Int} {skip : List Nat} (h : pointRange ok hard f g lo hi skip 0 skip.length = true) {s : Int}
    (hs : (s - lo).toNat ∈ skip) (h1 : lo ≤ s) (h2 : s < hi) : pointOk ok hard f g s = true := by
  unfold pointRange at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, decide_eq_true_eq, show lo + ((s - lo).toNat : Int) = s by omega] at h
  exact h.resolve_left (by omega)

/-- The inputs of a list `exc`, coded by `key`. -/
noncomputable def keysOk (ok : Nat → Int → Nat → Bool) (hard : List W) (f : W → (W → Bool) → Bool)
    (exc : List Nat) : Bool :=
  exc.all fun k => forceNat (k % 2^24) fun m =>
    pointOk ok hard f (k/2^25) (cond (Nat.beq (k/2^24%2) 1) (-(m:Int)) m)

theorem of_keys {ok : Nat → Int → Nat → Bool} {hard : List W} {f : W → (W → Bool) → Bool} {exc : List Nat}
    (h : keysOk ok hard f exc = true) {g m : Nat} {neg : Bool} (hm : m < 2^24) (mem : key g m neg ∈ exc) :
    pointOk ok hard f g (cond neg (-(m:Int)) m) = true := by
  have k := List.all_eq_true.mp h _ mem
  rw [forceNat_eq] at k
  have n : neg.toNat ≤ 1 := by cases neg <;> decide
  have e1 : key g m neg % 2^24 = m := by unfold key; omega
  have e2 : key g m neg / 2^25 = g := by unfold key; omega
  have e3 : key g m neg / 2^24 % 2 = neg.toNat := by unfold key; omega
  rw [e1, e2, e3] at k
  cases neg <;> exact k

end AsIf.Power
