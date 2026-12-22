import AsIf.MathCore.SinhSteps
import AsIf.MathCore.Expm1Grid
import AsIf.MathCore.ExpGridRuns

/-!
`sinh` and `cosh` from 18 on, where both functions return `e^x/2`. The sweeps of `e^x` from `expf`
serve again, with one more run up to the overflow. The points they skip are checked for both.
-/

namespace AsIf.Hyp
open MathCore EFT EFT.Lane Grid Alg
open AsIf.Exp (wordOf Run)

/-- The inputs from 88.72 on, where `e^x` is above `2^128`, up to the overflow of both functions. -/
def topRun : Run := ⟨17, 11629080, 11719933, 2^63, 4096, 32, 2764, 12, 80, true, [
    13942, 30712, 40021, 43875, 49788, 51137, 66342, 71444, 82439]⟩

/-- The magnitudes from 18 on in the tables of hard cases. The two tables agree there. -/
def topHard : List W := [0x41902323#32, 0x41cbf87b#32, 0x41f77c01#32, 0x426c57df#32, 0x4288942b#32,
  0x428a94c5#32, 0x429675e7#32]

/-- `y` is the rounded value of `sinh` and of `cosh` at `s/2^g`. -/
def bothBetween (g : Nat) (s : Int) (y : Nat) : Bool := between ⟨1, -1, 0⟩ 2 g s y && between ⟨1, 1, 0⟩ 2 g s y

noncomputable def topOk (g : Nat) (s : Int) : Bool :=
  forceWord (wordOf g s) fun x => topHard.contains x || topF x fun y => bothBetween g s y.toNat

/-- The points `i, ..., i+n-1` that a run skips, from the input `a/2^g` on. -/
noncomputable def topRange (r : Run) (a : Int) (i n : Nat) : Bool :=
  ((r.skip.drop i).take n).all fun j =>
    decide (r.hi ≤ r.lo + (j : Int)) || decide (r.lo + (j : Int) < a) || topOk r.g (r.lo + (j : Int))

theorem topRange_join {r : Run} {a : Int} {i n j p k : Nat} (h : topRange r a i n = true)
    (h' : topRange r a j p = true) (ej : j = i+n) (ek : k = n+p) : topRange r a i k = true := by
  subst ej ek
  unfold topRange at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

/-- **What a point check proves.** -/
theorem of_topRange {r : Run} {a : Int} (h : topRange r a 0 r.skip.length = true) {s : Int}
    (hs : (s - r.lo).toNat ∈ r.skip) (h1 : r.lo ≤ s) (h2 : s < r.hi) (h3 : a ≤ s) {x : W}
    (hx : wordOf r.g s = x) (soft : x ∉ topHard) : bothBetween r.g s (top x).toNat = true := by
  unfold topRange at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    show r.lo + ((s - r.lo).toNat : Int) = s by omega] at h
  have h := h.resolve_left (by omega)
  unfold topOk at h
  rw [forceWord_eq, hx, Bool.or_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  exact topF_sound h

end AsIf.Hyp
