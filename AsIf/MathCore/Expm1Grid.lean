import AsIf.MathCore.ExpPoints

/-!
The input line of `expm1`, `sinh` and `cosh`. All three are `a*e^x + b*e^-x + c`, up to a factor 2.
A span is a range of inputs `s/2^g` with values in one binade, cut into the cells of
`AsIf.MathCore.ExpGrid`. A patch is a range near 0 with one Maclaurin polynomial.
-/

namespace AsIf.Hyp
open Packed Poly Sweep Cell Program MathCore EFT EFT.Lane Grid
open AsIf.Exp (LN ceilDiv ceilDiv_le lt_ceilDiv taylor precise units offset inCell wordOf cellOf)
open AsIf.Exp2 (entry)

/-- `a*e^x + b*e^-x + c`. -/
structure Mix where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

/-! Spans. -/

/-- The weight of a power of `e^±x` in cell `c`, in units of `2^-164`. -/
def weight (c : Int) : Int := (entry (2*(c%32).toNat+1) : Int)*((2^(64 + c/32).toNat : Nat) : Int)

/-- A mix in cell `c`, as a polynomial in the distance from the centre in units of `2^-80`. The
value is in units of `2^-612`. The input `-x` lies in cell `-c-1`, at the opposite distance. -/
def Mix.line (m : Mix) (c : Int) : List Int :=
  let u := m.a*weight c
  let w := m.b*weight (-c-1)
  match taylor with
  | [t0, t1, t2, t3, t4, t5] =>
    [(u+w)*t0 + m.c*((2^612 : Nat) : Int), (u-w)*t1, (u+w)*t2, (u-w)*t3, (u+w)*t4, (u-w)*t5]
  | _ => []

theorem Mix.eval_line (m : Mix) (c Y : Int) : eval (m.line c) Y =
    m.a*weight c*eval taylor Y + m.b*weight (-c-1)*eval taylor (-Y) + m.c*((2^612 : Nat) : Int) := by
  simp only [Mix.line, taylor, eval]
  generalize ((2^612 : Nat) : Int) = N
  generalize (281474976710656*2^400 : Int) = t0
  generalize (281474976710656*2^320 : Int) = t1
  generalize (140737488355328*2^240 : Int) = t2
  generalize (46912496118443*2^160 : Int) = t3
  generalize (11728124029611*2^80 : Int) = t4
  generalize weight c = u
  generalize weight (-c-1) = w
  grind

/-- The inputs `s/2^g` for `lo ≤ s < hi`, with values between `2^K` and `2^(K+1)`. The separation
from the midpoints is `(r1*e^x + r2)/2^50`. The other fields are those of `Exp.Run`. -/
structure Span where
  mix : Mix
  g : Nat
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

def Span.step (r : Span) : Nat := 2^(80-r.g)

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
  decide (2*r.c0*LN ≤ r.step*r.lo) && decide (r.step*(r.hi-1) < 2*(r.c0+r.count)*LN) &&
  decide ((r.t : Int) ≤ 588 + r.K)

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
  obtain ⟨⟨first, last⟩, ht⟩ := ok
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

/-- `1/i!` in units of `2^-100`, rounded. -/
def inverse : List Nat := [1267650600228229401496703205376, 1267650600228229401496703205376,
  633825300114114700748351602688, 211275100038038233582783867563, 52818775009509558395695966891,
  10563755001901911679139193378, 1760625833650318613189865563, 251517976235759801884266509,
  31439747029469975235533314, 3493305225496663915059257, 349330522549666391505926,
  31757320231787853773266, 2646443352648987814439, 203572565588383678034, 14540897542027405574]

/-- The coefficient of `x^i/i!`. -/
def Mix.sign (m : Mix) (i : Nat) : Int := bif i == 0 then m.a+m.b+m.c else bif i%2 == 0 then m.a+m.b else m.a-m.b

/-- The Maclaurin polynomial of a mix, for `s = x*2^g`, in units of `2^-(100+14*g)`. -/
def Mix.series (m : Mix) (g : Nat) : Nat → List Nat → List Int
  | _, [] => []
  | i, f::l => m.sign i*((f*2^(g*l.length) : Nat) : Int) :: m.series g (i+1) l

/-- The inputs `s/2^g` for `lo ≤ s < hi`, with values between `2^K` and `2^(K+1)`. The separation
from the midpoints is `rel*X^d/2^50` for `|x| ≤ X = 2^(24-g)`. -/
structure Patch where
  mix : Mix
  g : Nat
  lo : Int
  hi : Int
  K : Int
  rel : Nat
  d : Nat
  k : Nat
  t : Nat
  skip : List Nat

def Patch.cell (r : Patch) : Cell :=
  { start := 0, size := (r.hi - r.lo).toNat, a := 1, c := 1, s := r.lo, p := r.mix.series r.g 0 inverse,
    v := (76 + 14*r.g + r.K).toNat - r.t, D := r.rel*2^(50 + 24*r.d + (14-r.d)*r.g) }

noncomputable def Patch.swept (r : Patch) : Bool :=
  forceMoments (moments (width r.k r.t) r.k) fun m => r.cell.clear m r.k r.t r.skip

def Patch.sound (r : Patch) : Bool := decide ((r.t : Int) ≤ 76 + 14*r.g + r.K)

/-- **What the sweep of a patch proves.** -/
theorem Patch.clear {r : Patch} (ok : r.sound = true) (h : r.swept = true) {s : Int} (lo : r.lo ≤ s)
    (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) {z : Int} (hz : z % 2 = 1) :
    r.rel*2^(50 + 24*r.d + (14-r.d)*r.g) ≤
      (eval (r.mix.series r.g 0 inverse) s - z*2^(76 + 14*r.g + r.K).toNat).natAbs := by
  have ok := of_decide_eq_true ok
  unfold Patch.swept at h
  rw [forceMoments_eq] at h
  have key := Cell.clear_sound (moments_of _ _) h (n := (s - r.lo).toNat)
    (show _ < (r.hi - r.lo).toNat by omega)
    (by rw [show r.cell.start = 0 from rfl, Nat.zero_add]; exact soft) hz
  have e : (1:Int)*((s - r.lo).toNat : Nat) + r.lo = s := by omega
  rw [show r.cell.c = 1 from rfl, show r.cell.s = r.lo from rfl, e, show r.cell.a = 1 from rfl, Int.one_mul,
    show r.cell.v + r.t = (76 + 14*r.g + r.K).toNat by
      show (76 + 14*r.g + r.K).toNat - r.t + r.t = _
      omega] at key
  exact key

/-! Single inputs. -/

/-- A mix at `s/2^g`, in units of `2^-1956/10!`. -/
def Mix.precise (m : Mix) (g : Nat) (s c : Int) : Int :=
  m.a*(Exp.precise (2^100) g s c*((2^(256 + c/32).toNat : Nat) : Int)) +
  m.b*(Exp.precise (2^100) g (-s) (-c-1)*((2^(256 + (-c-1)/32).toNat : Nat) : Int)) + m.c*units 1956

/-- The error allowed for it. -/
def Mix.slack (m : Mix) (c : Int) : Int :=
  units 1615*((m.a.natAbs*2^(256 + c/32).toNat + m.b.natAbs*2^(256 + (-c-1)/32).toNat : Nat) : Int)

/-- The value of the mix at `s/2^g` is `den` times a number that rounds to `y`. -/
def between (m : Mix) (den g : Nat) (s : Int) (y : Nat) : Bool :=
  let c := cellOf (2^100) g s
  let P := m.precise g s c
  let d := m.slack c
  decide (g ≤ 60) && inCell (offset (2^100) g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  decide (0 < y) && decide (y ≤ 0x7f800000) &&
  decide ((mid (y-1) : Int)*(den*units 1806) + d < P) && decide (P + d < (mid y : Int)*(den*units 1806))

/-- The value of the mix at `s/2^g` lies between `2^K` and `2^(K+1)`, up to `2^-28`. -/
def Mix.sits (m : Mix) (g : Nat) (s K : Int) : Bool :=
  let c := cellOf (2^100) g s
  let P := m.precise g s c
  let d := m.slack c
  decide (g ≤ 60) && inCell (offset (2^100) g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  decide (-125 ≤ K) && decide (units (1928+K).toNat*((2^28-1 : Nat) : Int) + d ≤ P) &&
  decide (P + d ≤ units (1929+K).toNat*((2^28+1 : Nat) : Int))

/-- The facts about a patch that need no sweep. -/
def Patch.ok (r : Patch) : Bool :=
  r.sound && decide (r.d ≤ 14) && r.mix.sits r.g r.lo r.K && r.mix.sits r.g (r.hi-1) r.K
def Span.ok (r : Span) : Bool := r.sound && r.mix.sits r.g r.lo r.K && r.mix.sits r.g (r.hi-1) r.K

/-- A skipped input that is not in the table of hard cases. `f` computes the function. -/
noncomputable def pointOk (m : Mix) (den : Nat) (hard : List W) (f : W → (W → Bool) → Bool) (g : Nat)
    (s : Int) : Bool :=
  forceWord (wordOf g s) fun x => hard.contains x || f x fun y => between m den g s (y.toNat % 2^31)

/-- The points `i, ..., i+n-1` of a list. A block of a sweep may pass the end `hi`. -/
noncomputable def pointRange (m : Mix) (den : Nat) (hard : List W) (f : W → (W → Bool) → Bool) (g : Nat)
    (lo hi : Int) (skip : List Nat) (i n : Nat) : Bool :=
  ((skip.drop i).take n).all fun j =>
    decide (hi ≤ lo + (j : Int)) || pointOk m den hard f g (lo + (j : Int))

noncomputable abbrev Patch.points (r : Patch) (den : Nat) (hard : List W) (f : W → (W → Bool) → Bool)
    (i n : Nat) : Bool := pointRange r.mix den hard f r.g r.lo r.hi r.skip i n
noncomputable abbrev Span.points (r : Span) (den : Nat) (hard : List W) (f : W → (W → Bool) → Bool)
    (i n : Nat) : Bool := pointRange r.mix den hard f r.g r.lo r.hi r.skip i n

theorem pointRange_join {m : Mix} {den : Nat} {hard : List W} {f : W → (W → Bool) → Bool} {g : Nat}
    {lo hi : Int} {skip : List Nat} {i n j p k : Nat} (h : pointRange m den hard f g lo hi skip i n = true)
    (h' : pointRange m den hard f g lo hi skip j p = true) (ej : j = i+n) (ek : k = n+p) :
    pointRange m den hard f g lo hi skip i k = true := by
  subst ej ek
  unfold pointRange at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

theorem of_pointRange {m : Mix} {den : Nat} {hard : List W} {f : W → (W → Bool) → Bool} {g : Nat}
    {lo hi : Int} {skip : List Nat} (h : pointRange m den hard f g lo hi skip 0 skip.length = true) {s : Int}
    (hs : (s - lo).toNat ∈ skip) (h1 : lo ≤ s) (h2 : s < hi) : pointOk m den hard f g s = true := by
  unfold pointRange at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, decide_eq_true_eq, show lo + ((s - lo).toNat : Int) = s by omega] at h
  exact h.resolve_left (by omega)

/-- The list `l` of ranges covers `lo ≤ s < hi`. -/
def covers : List (Int × Int) → Int → Int → Bool
  | [], lo, hi => decide (hi ≤ lo)
  | (a, b)::l, lo, hi => decide (a ≤ lo) && covers l (max lo b) hi

theorem covers_sound {α : Type} {f : α → Int × Int} {l : List α} {lo hi s : Int}
    (h : covers (l.map f) lo hi = true) (h1 : lo ≤ s) (h2 : s < hi) :
    ∃ r ∈ l, (f r).1 ≤ s ∧ s < (f r).2 := by
  induction l generalizing lo with
  | nil => simp only [List.map_nil, covers, decide_eq_true_eq] at h; omega
  | cons r l ih =>
    simp only [List.map_cons, covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases lt : s < (f r).2
    · exact ⟨r, List.mem_cons_self, by omega, lt⟩
    · obtain ⟨r', mem, a, b⟩ := ih h.2 (by omega)
      exact ⟨r', List.mem_cons_of_mem _ mem, a, b⟩

end AsIf.Hyp
