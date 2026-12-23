import AsIf.MathCore.AsinhLog
import AsIf.MathCore.Expm1Grid

/-!
The inverse hyperbolic sine and cosine, checked from the side of the results. For a rounding midpoint
`t = s/2^g` of the result, twice the input is near `e^t - e^-t` or `e^t + e^-t`, and the inputs of one binade
are multiples of `2^w/2^h`. The sweeps of `AsIf.MathCore.Expm1Grid` keep these mixes away from odd multiples of a
power of two, so one more step is added to them.
-/

namespace AsIf.Asinh
open Packed Poly Sweep Cell MathCore EFT EFT.Lane Grid
open Hyp (Mix Span Patch)
open AsIf.Exp (units offset inCell cellOf)

set_option maxRecDepth 10000

/-- `2^h*(e^t + σ*e^-t) + 2^w`. Where `e^t + σ*e^-t` is twice a multiple `N*2^w/2^h`, this is
`(2*N+1)*2^w`. -/
def mix (σ : Int) (h w : Nat) : Mix := ⟨2^h, σ*2^h, 2^w⟩

/-- One sweep of the midpoints: a patch for results up to 1/4, else a span. `σ` is 0 where `e^-t` is negligible.
`rate` is the separation in units of `2^-50` of `e^t`, or of a power of `2^24/2^g`. -/
structure Part where
  σ : Int
  h : Nat
  w : Nat
  rate : Nat
  sweep : Patch ⊕ Span

variable (p : Part)

def Part.g : Nat := match p.sweep with | .inl r => r.g | .inr r => r.g
def Part.lo : Int := match p.sweep with | .inl r => r.lo | .inr r => r.lo
def Part.hi : Int := match p.sweep with | .inl r => r.hi | .inr r => r.hi
def Part.skip : List Nat := match p.sweep with | .inl r => r.skip | .inr r => r.skip
def Part.mix : Mix := Asinh.mix p.σ p.h p.w

noncomputable def Part.swept : Bool :=
  match p.sweep with | .inl r => r.swept | .inr r => r.part 0 r.count

/-- The fields of the sweep. -/
def Part.sound : Bool :=
  match p.sweep with
  | .inl r => r.sound && decide (r.mix = p.mix) && decide (r.K = 24 + p.w) && decide (r.rel = p.rate*2^p.h) &&
      Nat.ble r.d 14 && decide (r.hi ≤ 2^(r.g-2)) && Nat.ble 2 r.g
  | .inr r => r.sound && decide (r.mix = p.mix) && decide (r.K = 24 + p.w) && decide (r.r1 = p.rate*2^p.h) &&
      decide (r.r2 = p.rate*2^p.h) && (decide (p.σ = 0) || decide (r.hi ≤ 40*2^r.g))

/-- The inputs near the first midpoint are at least `2^23` steps of their grid, up to 1/4. -/
noncomputable def Part.starts : Bool :=
  forceInt (cellOf (2^100) p.g p.lo) fun c =>
  inCell (offset (2^100) p.g p.lo c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  forceInt (p.mix.precise p.g p.lo c) fun P =>
    decide (units (1954+p.w)*(2^26+3) + p.mix.slack c ≤ P)

/-- The inputs near the last midpoint are at most `2^25` steps of their grid. -/
noncomputable def Part.stops : Bool :=
  forceInt (cellOf (2^100) p.g p.hi) fun c =>
  inCell (offset (2^100) p.g p.hi c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  forceInt (p.mix.precise p.g p.hi c) fun P => decide (P + p.mix.slack c ≤ units (1982+p.w))

/-- The facts that need no sweep. -/
noncomputable def Part.ok : Bool :=
  p.sound && Nat.ble p.σ.natAbs 1 && Nat.ble p.g 60 && Nat.ble p.h 35 && Nat.ble p.w 104 &&
  decide (0 ≤ p.lo) && decide (p.lo < p.hi) && decide (p.hi ≤ 2^(p.g+7)) && p.starts && p.stops

/-- The separation of a span exceeds the error `(48*t+135)/2^50` of the logarithm branches, and `e^-t` is only
left out for `t ≥ 20`. -/
def Part.loose : Bool :=
  match p.sweep with
  | .inl _ => false
  | .inr r => decide (1013*(48*r.hi + 140*2^r.g) ≤ 1000*(p.rate*2^r.g)) && Nat.ble p.h 26 &&
      (decide (p.σ ≠ 0) || decide (20*2^r.g ≤ r.lo))

/-! The words near the listed midpoints. -/

/-- The word with the value `V/2^149`, if there is one. The caller compares its value. -/
noncomputable def wordOf (V : Int) : W := BitVec.ofNat 32 (roundOnce (V.natAbs*2^149))

noncomputable def goodAt (good : W → Bool) (V : Int) : Bool :=
  forceInt V fun V => forceWord (wordOf V) fun x => decide (val x = V) && decide (finite x) && good x

theorem goodAt_sound {good : W → Bool} {V : Int} (h : goodAt good V = true) {x : W} (fx : finite x)
    (e : val x = V) (ne : V ≠ 0) : good x = true := by
  simp only [goodAt, forceInt_eq, forceWord_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨v, f⟩, g⟩ := h
  rwa [word_eq fx f (e.trans v.symm) (by rwa [e])]

/-- The input next to the midpoint `s`: `P` is near `(2*N+1)*2^w` in the units of the mix. -/
noncomputable def Part.goodNear (good : W → Bool) (s : Int) : Bool :=
  forceInt (cellOf (2^100) p.g s) fun c =>
  inCell (offset (2^100) p.g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  forceInt (p.mix.precise p.g s c) fun P => decide (p.mix.slack c*4 ≤ units (1956+p.w)) &&
    goodAt good (P/units (1957+p.w)*((2^(p.w+149-p.h) : Nat) : Int))

/-- The listed odd midpoints, the pieces `i, ..., i+n-1`. -/
noncomputable def Part.hits (good : W → Bool) (i n : Nat) : Bool :=
  ((p.skip.drop i).take n).all fun j => decide ((p.lo + (j : Int)) % 2 = 0) ||
    decide (p.hi ≤ p.lo + (j : Int)) || p.goodNear good (p.lo + (j : Int))

theorem Part.hits_join {p : Part} {good : W → Bool} {i n j m k : Nat} (h : p.hits good i n = true)
    (h' : p.hits good j m = true) (ej : j = i+n) (ek : k = n+m) : p.hits good i k = true := by
  subst ej ek
  unfold Part.hits at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

/-- All listed midpoints. -/
noncomputable def Part.right (good : W → Bool) : Bool := p.hits good 0 p.skip.length

theorem Part.of_hits {p : Part} {good : W → Bool} (h : p.right good = true) {s : Int}
    (hs : (s - p.lo).toNat ∈ p.skip) (lo : p.lo ≤ s) (hi : s < p.hi) (odd : s % 2 = 1) :
    p.goodNear good s = true := by
  unfold Part.right Part.hits at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    show p.lo + ((s - p.lo).toNat : Int) = s by omega] at h
  rcases h with (h | h) | h
  · omega
  · omega
  · exact h

/-! The result `y` of the input `x`: twice `x` lies between the mixes at the midpoints next to `y`. -/

/-- The midpoint after a normal word `i`, as `s/2^g` with a small `s`. -/
def numerator (i : Nat) : Nat := 2^24 + 2*(i%2^23) + 1
def scaleOf (i : Nat) : Nat := 151 - i/2^23

theorem mid_split {i : Nat} (lo : 2^23 ≤ i) (h : i < 2^23*151) : mid i*2^scaleOf i = numerator i*2^150 := by
  unfold mid numerator scaleOf
  have a := value_fields lo
  have b : value F.n (i+1) = (2^23 + i%2^23 + 1)*2^(i/2^23-1) := by
    by_cases d : i%2^23 + 1 < 2^23
    · rw [value_fields (by omega), show (i+1)/2^23 = i/2^23 by omega, show (i+1)%2^23 = i%2^23+1 by omega]
      rfl
    · rw [value_fields (by omega), show (i+1)/2^23-1 = (i/2^23-1)+1 by omega, show (i+1)%2^23 = 0 by omega,
        Nat.pow_succ]
      have : 2^23 + i%2^23 + 1 = 2*2^23 := by omega
      rw [this, Nat.mul_assoc 2, Nat.mul_comm 2, Nat.mul_assoc]
      rfl
  have c : 2^(i/2^23-1)*2^(151 - i/2^23) = 2^150 := by rw [← Nat.pow_add]; congr 1; omega
  rw [a, b, ← Nat.add_mul, Nat.mul_assoc, c]
  congr 1
  omega

/-- `e^t + σ*e^-t` at the midpoint `i`, against `2*x`. -/
noncomputable def side (σ : Int) (above : Bool) (i : Nat) (X : Int) : Bool :=
  Nat.ble (2^23) i && Nat.blt i (2^23*151) &&
  forceNat (scaleOf i) fun g => forceNat (numerator i) fun s => forceInt (cellOf (2^100) g s) fun c =>
  Nat.ble g 60 && inCell (offset (2^100) g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255) &&
  Nat.ble s (2^(g+7)) &&
  forceInt (Mix.precise ⟨1, σ, 0⟩ g s c) fun P => forceInt (Mix.slack ⟨1, σ, 0⟩ c) fun d =>
    cond above (decide (X*units 1808 + d < P)) (decide (P + d < X*units 1808))

noncomputable def between (σ : Int) (x y : W) : Bool :=
  forceNat y.toNat fun i => forceInt (val x) fun X =>
    Nat.blt i 0x7f800000 && side σ false (i-1) X && side σ true i X

/-- The parts of a list with the scale `g` cover `a ≤ z < b`. -/
def covered (parts : List Part) (g : Nat) (a b : Int) : Bool :=
  Hyp.covers ((parts.filter (·.g == g)).map fun p => (p.lo, p.hi)) a b

end AsIf.Asinh
