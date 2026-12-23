import AsIf.MathCore.LambertWTies

/-!
A run is a walk with the size of its midpoints and the tolerance that this size needs. The runs together
contain every rounding midpoint next to a result of `lambert_w0f` for an input that reaches the loop.
-/

namespace AsIf.Lam
open MathCore Grid

/-- A walk over midpoints `(2*s+1)/2^(g+1)` of size at most `(1 - 2^-19)*2^e`. -/
structure Run where
  e : Nat
  g : Nat
  w : Walk

/-- Twice a bound of the midpoints from above, in whole numbers. -/
def Run.top2 (u : Run) : Nat := cond (decide (0 < u.w.lo)) (min (2^(u.e+1)) 169) 0

/-- The error of the last iterate, carried over to the input: relative, in units of `2^-48/10^5`. -/
def Run.tol (u : Run) : Nat := (231 + 50*2^u.e)*10002 + 160505*(2 + u.top2)

def Run.ok (u : Run) : Bool :=
  u.w.sound && decide (u.g ≤ 49) && Nat.beq u.w.h (2^(79-u.g)) && decide (u.e ≤ 7) &&
  decide (4*(10112*u.tol + 813*10^6) ≤ u.w.rel*10^9) &&
  cond (decide (0 < u.w.lo))
    (decide ((2*u.w.hi-1)*2^19 ≤ (2^19-1)*2^(u.g+1+u.e)) && decide (2*u.w.hi ≤ 169*2^u.g))
    (decide (u.e = 0) && decide (-2^24 ≤ u.w.lo) && decide (24 ≤ u.g))

structure Run.Proved (u : Run) : Prop where
  ok : u.ok = true
  sweep : u.w.part 0 u.w.count = true
  items : ∃ l : List Item, u.w.skip = l.map Item.n ∧ u.w.items exempt l 0 l.length = true

/-- One or two neighbouring runs contain the places from `lo` to `hi`. -/
def covers (l : List Run) (g : Nat) (lo hi : Int) : Bool :=
  match l.filter fun u => Nat.beq u.g g && (decide (0 < u.w.lo) == decide (0 < lo)) with
  | [a] => decide (a.w.lo ≤ lo) && decide (hi ≤ a.w.hi)
  | [a, b] => decide (a.w.lo ≤ lo) && decide (b.w.lo ≤ a.w.hi) && decide (hi ≤ b.w.hi)
  | _ => false

theorem covers_sound {l : List Run} {g : Nat} {lo hi s : Int} (h : covers l g lo hi = true) (h1 : lo ≤ s)
    (h2 : s < hi) : ∃ u ∈ l, u.g = g ∧ u.w.lo ≤ s ∧ s < u.w.hi := by
  unfold covers at h
  have mem : ∀ u ∈ l.filter (fun u => Nat.beq u.g g && (decide (0 < u.w.lo) == decide (0 < lo))), u ∈ l ∧ u.g = g := by
    intro u hu
    have := List.mem_filter.mp hu
    simp only [Bool.and_eq_true, Nat.beq_eq] at this
    exact ⟨this.1, this.2.1⟩
  generalize l.filter (fun u => Nat.beq u.g g && (decide (0 < u.w.lo) == decide (0 < lo))) = f at h mem
  match f, h, mem with
  | [a], h, mem =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨m, e⟩ := mem a (by simp)
    exact ⟨a, m, e, by omega, by omega⟩
  | [a, b], h, mem =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases c : s < a.w.hi
    · obtain ⟨m, e⟩ := mem a (by simp)
      exact ⟨a, m, e, by omega, c⟩
    · obtain ⟨m, e⟩ := mem b (by simp)
      exact ⟨b, m, e, by omega, by omega⟩

/-- All midpoints: `2^-26` to `84.5` for positive results, `2^-26` to `1` for negative ones. -/
def coverAll (l : List Run) : Bool := (List.range 33).all fun i =>
  covers l (i+17) (2^23) (cond (Nat.beq i 0) 11075584 (2^24)) && (Nat.blt i 7 || covers l (i+17) (-2^24) (-2^23))

theorem coverAll_sound {l : List Run} (h : coverAll l = true) {g M : Nat} (g1 : 17 ≤ g) (g2 : g ≤ 49)
    (M1 : 2^23 ≤ M) (M2 : M < 2^24) :
    ((g = 17 → M < 11075584) → ∃ u ∈ l, u.g = g ∧ u.w.lo ≤ M ∧ (M:Int) < u.w.hi) ∧
    (24 ≤ g → ∃ u ∈ l, u.g = g ∧ u.w.lo ≤ -(M:Int)-1 ∧ -(M:Int)-1 < u.w.hi) := by
  have a := List.all_eq_true.mp h (g-17) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at a
  rw [show g - 17 + 17 = g by omega] at a
  constructor
  · intro top
    refine covers_sound a.1 (by omega) ?_
    cases c : Nat.beq (g-17) 0 with
    | true =>
      have := top (by have := Nat.eq_of_beq_eq_true c; omega)
      rw [cond_t]; omega
    | false => rw [cond_f]; omega
  · intro low
    exact covers_sound (a.2.resolve_left (by omega)) (by omega) (by omega)

/-- The negative results of the table lie above `-1`. -/
theorem hard_small : (hardPairs.all fun p => Nat.blt p.2.toNat (2^31 + 0x3f800000)) = true := by decide +kernel

end AsIf.Lam
