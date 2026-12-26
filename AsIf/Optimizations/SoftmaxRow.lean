import AsIf.Optimizations.SoftmaxScan
import AsIf.Optimizations.SoftmaxReciprocalGuard

/-!
The input is just a row of binary32 logits. The reference computes every
serially normalized probability and finds the first maximum. The candidate
discovers the first peak, tests the peak-only certificate, then inspects
gaps on a refusal. An ambiguous pair never needs the denominator.
-/

namespace AsIf.SoftmaxArgmax.Row

open MathCore EFT.Lane Scan Observation

variable {xs : List W} {x y p : W}

private theorem pair_zero (a b : W) : first [a,b] = 0 ↔ flt a b = false := by
  have self : flt a a = false := by simp [flt, Ordered.ordLt]
  simp [first, List.findIdx_cons, self]

/-- Pair decisions agree even when the two normalizations round individual
probabilities differently. Either sign of a tied zero is a valid pivot. -/
theorem pair (law : AntitoneExp) (h : Peak [x,y] p) :
    winner [x,y] p = (direct x y).toNat ∧
    search [x,y] p 0 = (direct x y).toNat := by
  have ⟨fx,lx⟩ := h.2 x (by simp)
  have ⟨fy,ly⟩ := h.2 y (by simp)
  obtain ⟨le,lt⟩ := PeakTest.bounds law h
  have narrow := Reciprocal.index_bound h
  have cut := direct_iff fx fy
  by_cases eq : val x = val p
  · have k : first [x,y] = 0 := by
      rw [peak_first h]
      simp [peakPosition, List.findIdx_cons, eq]
    have zero : direct x y = false := Bool.eq_false_iff.mpr (mt cut.mp (by omega))
    rw [zero, Bool.toNat_false]
    omega
  have py : p = y := by
    have mem := h.1
    simp at mem
    exact mem.resolve_left fun e => eq (congrArg val e.symm)
  subst y
  have w := weights_le law h (show x ∈ [x,p] by simp)
  have separated : (direct x p = true ↔ weight p x ≠ one) := by
    rw [cut, Ne, peaks_tie law fx fy lx, Nat.not_le, above_cut fx fy]
    omega
  have test : winner [x,p] p = 0 ↔ direct x p ≠ true := by
    rw [winner, normalized, List.map_cons, List.map_cons, List.map_nil, Prefix.double w,
      weight_self fy, pair_zero, Bool.eq_false_iff]
    exact not_congr ((two_words w).1.trans separated.symm)
  have same : search [x,p] p 0 = 0 ↔ ¬ direct x p = true := by
    rw [separated, Ne, peaks_tie law fx fy lx]
    simp [search, List.findIdx_cons, cutoff]
  change first [x,p] < 2 at lt
  cases b : direct x p <;> simp [b] at test same ⊢ <;> omega

inductive Normalization where
  | divide
  | reciprocal

def reference (op : Normalization) (xs : List W) (p : W) :=
  match op with
  | .divide => winner xs p
  | .reciprocal => Reciprocal.serialWinner xs p

def fallback (op : Normalization) (xs : List W) (p : W) :=
  match xs with
  | [a,b] => (direct a b).toNat
  | _ => match op with
    | .divide => choose xs p
    | .reciprocal => search xs p 0

theorem fallback_correct (law : AntitoneExp) (h : Peak xs p) (op : Normalization) :
    fallback op xs p = reference op xs p := by
  unfold fallback
  split
  · obtain ⟨a,b⟩ := pair law h
    cases op
    · exact a.symm
    · exact b.symm.trans (Reciprocal.serial_index law h).symm
  · cases op
    · exact choose_correct law h
    · exact (Reciprocal.serial_index law h).symm

def evaluate (op : Normalization) (xs : List W) : Option Nat := do
  let b ← scan xs
  let certificate := match op with
    | .divide => PeakTest.guard b.count b.index b.word
    | .reciprocal => Reciprocal.guard b.index b.word
  return finish certificate (fun _ => fallback op xs b.word)

theorem evaluated (law : AntitoneExp) (op : Normalization) {b : Best}
    (s : scan xs = some b) :
    evaluate op xs = some (reference op xs b.word) := by
  have ok := correct s
  have actual : PeakTest.Rows b.count b.index b.word xs := ⟨ok.size.symm, ok.peak, ok.index⟩
  simp [evaluate, s, fallback_correct law ok.peak]
  cases op
  · exact (PeakTest.exact_guard law actual).finish_eq actual
  · exact (Reciprocal.exact_guard law actual).finish_eq actual

/-- Every nonempty finite input succeeds. The returned index is the earliest
maximum of the reference using the actual first maximizing logit. -/
theorem complete (law : AntitoneExp) (op : Normalization)
    (ne : xs ≠ []) (fin : ∀ a ∈ xs, finite a) :
    ∃ p, Peak xs p ∧ xs[first xs]? = some p ∧
      evaluate op xs = some (reference op xs p) := by
  obtain ⟨b,s⟩ := accepts.mpr ⟨ne,fin⟩
  have ok := correct s
  exact ⟨b.word, ok.peak, by rw [ok.index, ok.actual], evaluated law op s⟩

theorem accepts_iff (op : Normalization) :
    (∃ i, evaluate op xs = some i) ↔ xs ≠ [] ∧ ∀ x ∈ xs, finite x := by
  rw [← Scan.accepts]
  cases s : scan xs <;> simp [evaluate, s]

end AsIf.SoftmaxArgmax.Row
