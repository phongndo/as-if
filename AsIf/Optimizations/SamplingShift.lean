import AsIf.Float.FixedGap
import AsIf.Optimizations.SamplingPair
import AsIf.Optimizations.ScaleRNE
import AsIf.Optimizations.ActivationBoundary

/-!
Two finite binary32 scores, the as-if sampling parameters and two
instances related by a common translation. Exact softmax only depends
on the score difference. The implementation can change the nucleus
even when both log2 arguments have also moved by a common amount.
-/
namespace AsIf.Sampling.Shift
open Format (binary32)
open Grid IEEE754 Pair CDF

def temperature : Nat := 0x3f4ccccd
def nucleusP : Nat := 0x3f666666
def minP : Nat := 0x3d4ccccd
def logits (b : Bool) : Scores :=
  if b then (0x411c1fe6, 0x41000009) else (0x411c1fe5, 0x41000008)
def argument (x : Nat) := mul (mul x (divRN one temperature)) 0x3fb8aa3b
def gap (s : Scores) := units s.1 - units s.2

theorem translation :
    units (logits true).1 = units (logits false).1 + 2^129 ∧
    units (logits true).2 = units (logits false).2 + 2^129 ∧
    gap (logits false) = 1843165 * 2^129 ∧
    gap (logits true) = gap (logits false) := by decide +kernel

/-- Both the exact stored temperature and its intended decimal value.
The real-valued reference uses the strict-cell semantics for exp
defined via rational Euler sequences in ActivationBoundary. -/
def ideal (b decimal : Bool) : ExpExpr.Expr :=
  let num := if decimal then 5 * gap (logits b) else gap (logits b)
  let den := if decimal then 4 * 2^149 else units temperature
  .inverse (.plus (.rat 1 1) (.inverse (.exp num den)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem ideal_rounds_below (b decimal : Bool) :
    ActivationBoundary.magnitude false binary32 (ideal b decimal) (nucleusP-1) := by
  apply ActivationBoundary.sound (by decide : 0 < 2^96) (k := 42)
  cases b <;> cases decimal <;> decide +kernel

/-- Specialization to finite nonnegative t+1/2 and exact small
nonnegative integral nf. The rejected cases make the domain explicit. -/
def term (x : Nat) : Option (Nat × Nat) :=
  let t := argument x
  let y := add t half
  let n := units y / 2^149
  if y < binary32.inf ∧ n ≤ 2^24 then
    let nf := Grid.round binary32 1 (n * 2^149)
    some (n, poly (fsub binary32 .rn 0x7fc00000 t nf))
  else none

def coefficients (z : Scores) : Option Scores := do
  let (a,u) ← term z.1
  let (b,v) ← term z.2
  let e := max a b
  pure (ScaleRNE.word u (e-a), ScaleRNE.word v (e-b))

set_option maxRecDepth 8192 in
theorem same_gap_again :
    gap (argument (logits true).1, argument (logits true).2) =
    gap (argument (logits false).1, argument (logits false).2) ∧
    gap (argument (logits false).1, argument (logits false).2) = 1661953 * 2^130 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem leaves :
    coefficients (logits false) = some (0x3f4197f8,0x3dac1557) ∧
    coefficients (logits true) = some (0x3f419808,0x3dac1566) := by
  decide +kernel

def probability (b : Bool) : Option Scores :=
  (coefficients (logits b)).map fun s => normalized s.1 s.2

def direct (b : Bool) : Option Nat :=
  (coefficients (logits b)).map fun s =>
    divRN s.1 (add (padded s.1) (padded s.2))

set_option maxRecDepth 8192 in
theorem normalization :
    probability false = some (nucleusP, 0x3dccccd7) ∧
    probability true = some (nucleusP-1, 0x3dccccd7) ∧
    direct false = some (nucleusP-1) ∧ direct true = some (nucleusP-1) := by
  unfold probability direct
  rw [leaves.1,leaves.2]
  decide +kernel

/-- Two nonnegative probabilities, K ≥ 2. Top-K sorts first,
Min-P filters the second, Top-P truncates after the first when
the prefix is at least P. All arithmetic compares raw words of
nonnegative finite binary32 numbers. -/
def pick (p : Scores) (k : Nat) : Nat :=
  let id := if p.2 > p.1 then 1 else 0
  let (a,b) := if p.2 > p.1 then (p.2,p.1) else p
  let acc := add 0 a
  if b < mul minP a ∨ nucleusP ≤ acc then id
  else if target (add acc b) k < acc then id else 1-id

def choice (b : Bool) (k : Nat) := (probability b).map fun p => pick p k

theorem decisions (k : Nat) :
    choice false k = some 0 ∧
    choice true k = some (if k < 15099493 then 0 else 1) := by
  have e : target one k < nucleusP-1 ↔ k < 15099493 := by
    rw [exact_cut (by decide : 0 < units one)
      (by decide : nucleusP-1 < binary32.inf)]
    rw [show cut one (nucleusP-1) = 15099493 by decide +kernel]
  unfold choice
  rw [normalization.1,normalization.2.1]
  simp only [Option.map,pick,show ¬ 0x3dccccd7 > nucleusP by decide,
    show ¬ 0x3dccccd7 > nucleusP-1 by decide, ↓reduceIte,
    show add 0 nucleusP = nucleusP by decide +kernel,
    show add 0 (nucleusP-1) = nucleusP-1 by decide +kernel,
    show ¬ 0x3dccccd7 < mul minP (nucleusP-1) by decide +kernel,
    show ¬ nucleusP ≤ nucleusP-1 by decide, Nat.le_refl, or_true, or_self,
    show add (nucleusP-1) 0x3dccccd7 = one by decide +kernel, e]
  trivial

theorem counter :
    choice false (philoxUniform24 7 0 0) = some 0 ∧
    choice true (philoxUniform24 7 0 0) = some 1 := by
  rw [show philoxUniform24 7 0 0 = 16015482 by decide +kernel]
  exact decisions 16015482


/-- Earlier in the same binade, even replacing reciprocal multiplication
by direct division fails to respect this translation. -/
def other (b : Bool) : Scores :=
  if b then (0x411c1fde,0x41000001) else (0x411c1fdd,0x41000000)

def quotient (s : Scores) : Nat := divRN s.1 (add (padded s.1) (padded s.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem division_flip :
    gap (other false) = gap (logits false) ∧
    gap (other true) = gap (logits false) ∧
    units (other true).1 = units (other false).1 + 2^129 ∧
    units (other true).2 = units (other false).2 + 2^129 ∧
    (coefficients (other false)).map quotient = some (nucleusP-1) ∧
    (coefficients (other true)).map quotient = some nucleusP := by
  decide +kernel

def delta : Int := 1843165 * 2^129
def start : Nat := 0x3f60fee8
def stop : Nat := 0x418e0fef
def boundary : Nat := 0x41800000

/-- The loop over larger magnitudes covers precisely this half-open
interval. The strict upper endpoint is not the nearest-even encoding
of gap + 16. That sum is a midpoint and its lower neighbor is valid. -/
theorem dominant_codes {i : Nat} (hi : i < binary32.inf) :
    (EFT.Fits binary32 ((units i : Int)-delta) ∧
      ((units i : Int)-delta).natAbs ≤ units i) ↔ start ≤ i ∧ i < stop := by
  have ha : EFT.Fits binary32 (units i : Int) := ⟨i,hi,Int.natAbs_natCast _ |>.symm⟩
  have e := FixedGap.interval (j := boundary) (d := delta) ha (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [Int.natAbs_natCast] at e
  rw [e]
  have inc {x y : Nat} (h : x < y) : units x < units y := increasing binary32.nt h
  have low : delta = 2 * (units start : Int) := by decide +kernel
  have up : (units (stop-1) : Int) < delta + units boundary ∧
      delta + units boundary < (units stop : Int) := by decide +kernel
  change (delta ≤ 2 * (units i : Int) ∧
    (units i : Int) < delta + units boundary) ↔ _
  have left : i < start ↔ units i < units start := by
    refine ⟨inc,fun h => Nat.lt_of_not_ge fun ge => ?_⟩
    rcases Nat.eq_or_lt_of_le ge with eq|lt
    · rw [eq] at h
      omega
    · have := inc lt
      omega
  have right : i < stop ↔ units i ≤ units (stop-1) := by
    have endp : 0 < stop := by decide
    constructor
    · intro lt
      rcases Nat.eq_or_lt_of_le (show i ≤ stop-1 by omega) with eq|h
      · exact Nat.le_of_eq (congrArg units eq)
      exact Nat.le_of_lt (inc h)
    · intro le
      apply Nat.lt_of_not_ge
      intro ge
      have := inc (show stop-1 < i by omega)
      omega
  by_cases h : i < stop
  · omega
  · have u : units stop ≤ units i := by
      rcases Nat.eq_or_lt_of_le (show stop ≤ i by omega) with eq|lt
      · exact Nat.le_of_eq (congrArg units eq)
      exact Nat.le_of_lt (inc lt)
    omega

/-- Every finite signed pair with the specified difference is on
one of the two explicitly enumerated branches. Zeros here denote
numerical values. The harness supplies both encodings separately. -/
theorem cover {x y : Int} (hx : EFT.Fits binary32 x) (hy : EFT.Fits binary32 y)
    (h : x-y=delta) :
    ∃ i, start ≤ i ∧ i < stop ∧
      ((x = (units i : Int) ∧ y = x-delta) ∨
       (y = -(units i : Int) ∧ x = y+delta)) := by
  obtain ⟨i,fin,valid,le,which⟩ := FixedGap.orient hx hy (by decide +kernel : 0 < delta) h
  rw [Int.natAbs_natCast] at le
  have limits := (dominant_codes fin).mp ⟨valid,le⟩
  refine ⟨i,limits.1,limits.2,?_⟩
  unfold units
  omega

end AsIf.Sampling.Shift
