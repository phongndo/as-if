import AsIf.MathCore.InvsoftplusPoint
import AsIf.MathCore.Sigmoid1Table

/-!
A walk over the midpoints of a function that is about `log x` for small `x`, for any inverse of the function. It is the walk of
`invsoftplusf` with the inverse, the arithmetic and the table as parameters. The inputs are below 1/4, the results negative.
-/

namespace AsIf.Logit
open MathCore EFT EFT.Lane Grid Sigmoid1
open AsIf.Sweep (forceNat forceNat_eq)
open Invsoftplus (Walk beside apart codeOf)

/-- What a walk needs. `inv` makes the inverse, from the numbers of terms of a cell, of its exponential and of its logarithm. `hard`
lists the inputs of the table, `out` evaluates the arithmetic, and `loss` bounds its error in each binade, in units of `2^-48`. -/
structure Job where
  inv : Nat → Nat → Nat → Make
  hard : List W
  out : W → (W → Bool) → Bool
  loss : Nat → Nat

/-- The inverse at `t = s/2^g - 2^-(g+1)`, the midpoint below the result `s/2^g < 0`, plus half a unit `2^u` of the last place
of the inputs. So the inputs of one binade lie at its midpoints. -/
noncomputable def backAt (inv : Nat → Nat → Nat → Make) (g : Nat) (u : Int) (n d l : Nat) : Make := fun R z f =>
  inv n d l R (z - ((2^(79-g) : Nat) : Int)) fun m k =>
    decide (0 ≤ u + 100 - k) && Near.add m (const ((2^(u + 100 - k).toNat : Nat) : Int)) fun m => f m k

/-- The inverse at the midpoint below `s/2^g`, on its own. -/
noncomputable def Job.at (J : Job) (g : Nat) (s : Int) (f : Near → Int → Bool) : Bool :=
  Nat.ble g 79 && forceInt (s*((2^(80-g) : Nat) : Int) - ((2^(79-g) : Nat) : Int)) fun z => J.inv 1 12 14 0 z f

/-- The C function is right at the input `x` next to a skipped midpoint, or `x` is in the table. -/
noncomputable def Job.besideOk (J : Job) (g : Nat) (s : Int) (x : W) : Bool :=
  forceNat (codeOf g s) fun c => J.at g s fun m k =>
    cond (J.hard.contains x) (beside m k x c c || beside m k x (c+1) c)
      (J.out x fun y => Nat.ble (2^31) y.toNat && beside m k x (y.toNat % 2^31) c)

/-- No input is next to the skipped midpoint. `x` is one of the neighbours. -/
noncomputable def Job.gapOk (J : Job) (g : Nat) (s : Int) (x : W) : Bool :=
  J.at g s fun m k => apart m k (x - 1#32) x || apart m k x (x + 1#32)

/-- The skipped midpoints of a walk. -/
noncomputable def Job.settled (J : Job) (w : Walk) (i n : Nat) : Bool :=
  (((w.r.skip.zip w.words).drop i).take n).all fun p => decide (w.r.hi ≤ w.r.lo + (p.1 : Int)) ||
    (J.besideOk w.r.g (w.r.lo + (p.1 : Int)) p.2 || J.gapOk w.r.g (w.r.lo + (p.1 : Int)) p.2)

theorem settled_join {J : Job} {w : Walk} {i n j p k : Nat} (h : J.settled w i n = true) (h' : J.settled w j p = true)
    (ej : j = i+n) (ek : k = n+p) : J.settled w i k = true := by
  subst ej ek
  unfold Job.settled at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

/-- The inverse at the midpoint above the code `c`, `t = -cut c`, is on the given side of `v` units, by a part `1/q`. -/
noncomputable def Job.edgeAt (J : Job) (q : Nat) (c : Nat) (v : Nat) (over : Bool) : Bool :=
  forceNat (150 - c/2^23) fun g => Nat.ble (2^23) c && Nat.ble (c/2^23) 149 &&
  J.at g (-((2^23 + c%2^23 : Nat) : Int)) fun m k =>
    let h := m.p.headD 0
    let w := ((v*2^200 : Nat) : Int)
    Nat.ble m.p.length 1 && decide (0 ≤ k + 249) &&
    cond over (decide (w*(q+1) ≤ (h - m.e)*((2^(k+249).toNat : Nat) : Int)*q))
      (decide ((h + m.e)*((2^(k+249).toNat : Nat) : Int)*(q+1) ≤ w*q))

/-- The result `-y` is right at an input `x` with `v` units. -/
noncomputable def Job.backIs (J : Job) (v c : Nat) : Bool := J.edgeAt (2^60) c v false && J.edgeAt (2^60) (c-1) v true

/-- The lower end of binade `i`, in units of `2^-149`. The subnormal numbers belong to the first binade. -/
def floorOf (i : Nat) : Nat := cond (Nat.beq i 0) 1 (2^(i+23))

/-- The parameters that the error bounds rely on. -/
def Job.fits (J : Job) (w : Walk) : Bool :=
  w.r.sound && Nat.ble w.r.g 79 && Nat.ble (J.loss (w.u + 150).toNat*2^32*1001) (w.r.rel*1000) && Nat.ble w.r.skip.length w.words.length

/-- All facts about a walk. `edges` lists the first codes of a result whose upper midpoint belongs to inputs below binade `i`. `n`,
`d` and `l` are the numbers of terms in the cells of a walk. -/
structure Job.Done (J : Job) (edges : List Nat) (walks : List (Walk × Nat × Nat)) : Prop where
  codes : ∀ i < 125, 0x3f800001 ≤ edges.getD i 0 ∧ edges.getD i 0 ≤ 0x43000000
  loss : ∀ i < 124, 0 < J.loss i ∧ J.loss i ≤ 2^13
  below : ((List.range 125).all fun i => J.edgeAt (2^30) (edges.getD i 0) (floorOf i) false) = true
  above : ((List.range 125).all fun i => J.edgeAt (2^30) (edges.getD i 0 - 1) (floorOf i) true) = true
  cover : ((List.range 124).all fun i =>
    coverOk ((walks.filter fun w => w.1.u == (i : Int) - 150).map (·.1.r)) true (edges.getD (i+1) 0) (edges.getD i 0)) = true
  fit : (walks.all fun w => J.fits w.1) = true
  swept : ∀ w ∈ walks, w.1.r.part (backAt J.inv w.1.r.g w.1.u w.1.r.n w.2.1 w.2.2) 0 w.1.r.count = true ∧
    J.settled w.1 0 w.1.r.skip.length = true

end AsIf.Logit
