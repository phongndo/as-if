import AsIf.Optimizations.SoftmaxSharp

/-!
Exact domain of the peak-only optimization. A refusal comes with a
whole interval of possible answers, all at one common denominator.
The caller has a finite, nonempty row and knows one of its peak words.
-/

namespace AsIf.SoftmaxArgmax.PeakTest

open Grid MathCore EFT.Lane Observation

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {p : W} {xs : List W} {n k : Nat}

theorem bounds (law : AntitoneExp) (h : Peak xs p) :
    winner xs p ≤ first xs ∧ first xs < xs.length := by
  rw [winner, first_eq_search law h (serial_bounds law h).1, peak_first h]
  constructor
  · apply List.findIdx_le_findIdx
    intro a ha eq
    change decide (val a = val p) = true at eq
    apply decide_eq_true
    rw [gap_exact (h.2 a ha).1 h.finite_peak, of_decide_eq_true eq, Int.sub_self,
      show round F 1 (0 : Int).natAbs = 0 by decide +kernel]
    exact Nat.zero_le _
  · exact List.findIdx_lt_length_of_exists ⟨p, h.1, by simp⟩

private theorem loses {a b : W} (lt : flt a b = true) : first [a,b] ≠ 0 := by
  simp [first, List.findIdx_cons, lt]

private theorem two_safe (law : AntitoneExp) (h : Peak xs p) (len : xs.length = 2)
    (pos : 0 < first xs) (safe : ¬ Inner p) : winner xs p = first xs := by
  have pair : ∃ x y, xs = [x,y] := ⟨_, _, List.eq_getElem_of_length_eq_two xs len⟩
  obtain ⟨x, y, rfl⟩ := pair
  have strict : val x < val p := by
    have le := (h.2 x (by simp)).2
    rw [peak_first h, peakPosition, List.findIdx_cons] at pos
    split at pos
    · omega
    · rename_i no
      have ne := mt decide_eq_true no
      omega
  have eq : p = y := by
    have mem := h.1
    simp at mem
    exact mem.resolve_left (fun e => Int.ne_of_lt strict (congrArg val e.symm))
  subst y
  have hx := (h.2 x (by simp)).1
  have hp := h.finite_peak
  have outside : val p ≤ -(value F.n 0x3f000000 : Int) ∨
      (value F.n 0x3f000000 : Int) < val p := by
    rw [show value F.n 0x3f000000 = 2^148 by decide +kernel]
    unfold Inner at safe
    omega
  have diff := peak_distance strict outside
  rw [show spacing F.n 0x3f000000 = 2^125 by decide +kernel] at diff
  have neq : weight p x ≠ one := by
    rw [Ne, peaks_tie law hx hp (Int.le_of_lt strict), Nat.not_le, above_cut hx hp]
    omega
  have w := weights_le law h (by simp : x ∈ [x,p])
  have up := bounds law h
  have impossible : winner [x,p] p ≠ 0 := by
    rw [winner, normalized, List.map_cons, List.map_cons, List.map_nil, Prefix.double w,
      weight_self hp]
    exact loses ((two_words w).1.mpr neq)
  have : [x,p].length = 2 := rfl
  omega

/-- Use only one bit test on the sign and an integer comparison on the
word, once n and the first occurrence k are known. -/
def guard (n k : Nat) (p : W) : Option Nat :=
  if k = 0 then some 0
  else if n = 2 then
    if (0x3f000000 < p.toNat ∧ p.toNat < 0x80000000) ∨ 0xbf000000 ≤ p.toNat
    then some k else none
  else if coarse p then some k else none

def Ambiguous (n k : Nat) (p : W) := 0 < k ∧ (Inner p ∨ (3 ≤ n ∧ Outer p))

private theorem half_iff (p : W) :
    ((0x3f000000 < p.toNat ∧ p.toNat < 0x80000000) ∨ 0xbf000000 ≤ p.toNat) ↔ ¬ Inner p := by
  have hi := value_le (i := 0x3f000000) (j := p.toNat % 2^31)
  have lo := value_le (i := p.toNat % 2^31) (j := 0x3f000000)
  have ub := p.isLt
  rw [show value F.n 0x3f000000 = 2^148 by decide +kernel] at hi lo
  rw [Inner, val_signed]
  split <;> omega

theorem refuses (valid : k < n) : guard n k p = none ↔ Ambiguous n k p := by
  simp only [guard, half_iff, coarse_iff,
    show value F.n one.toNat = 2^149 by decide +kernel, Ambiguous, Inner, Outer]
  split
  · simp_all
  split
  · split <;> simp only [reduceCtorEq, eq_self, true_iff, false_iff] <;> omega
  · split <;> simp only [reduceCtorEq, eq_self, true_iff, false_iff] <;> omega

def Rows (n k : Nat) (p : W) (xs : List W) :=
  xs.length = n ∧ Peak xs p ∧ first xs = k

theorem accepted (law : AntitoneExp) {i : Nat} (hit : guard n k p = some i) :
    Forces (Rows n k p) (fun xs => winner xs p) i := by
  rintro ys ⟨length, peak, index⟩
  change winner ys p = i
  have range := bounds law peak
  unfold guard at hit
  split at hit
  · have := Option.some.inj hit
    omega
  split at hit
  · split at hit
    · rename_i two test
      have ok := two_safe law peak (length.trans two) (by omega) ((half_iff p).mp test)
      exact ok.trans (index.trans (Option.some.inj hit))
    · contradiction
  · split at hit
    · exact (serial_peak law peak ‹coarse p = true›).trans (index.trans (Option.some.inj hit))
    · contradiction

theorem all_answers (law : AntitoneExp) (hp : finite p) (valid : k < n)
    (reject : guard n k p = none) :
    0 < k ∧ ∃ d, ∀ i ≤ k, Example p d n k i := by
  obtain ⟨pos, inner | ⟨len, outer⟩⟩ := (refuses valid).mp reject
  · exact ⟨pos, 0x40000000, fun _ le => inner_family law hp inner (by omega) pos valid le⟩
  · exact ⟨pos, 0x403ffffe, fun _ le => outer_family law hp outer len pos valid le⟩

/-- Sharp acceptance in the common observation contract. The supplied
row rules out an empty completion set. -/
theorem exact_guard (law : AntitoneExp) (actual : Rows n k p xs) :
    Exact (Rows n k p) (fun ys => winner ys p) (guard n k p) := by
  intro a
  refine ⟨fun h => accepted law h, ?_⟩
  intro forced
  cases g : guard n k p with
  | some i =>
    have result := accepted law g xs actual
    rw [← result, forced xs actual]
  | none =>
    have valid := (bounds law actual.2.1).2
    rw [actual.1, actual.2.2] at valid
    obtain ⟨pos, d, ex⟩ := all_answers law actual.2.1.finite_peak valid g
    obtain ⟨u, lu, pu, iu, _, wu⟩ := ex 0 (Nat.zero_le _)
    obtain ⟨v, lv, pv, iv, _, wv⟩ := ex k (Nat.le_refl _)
    have hu : winner u p = a := forced u ⟨lu, pu, iu⟩
    have hv : winner v p = a := forced v ⟨lv, pv, iv⟩
    omega

/-- Resolve only refusals by inspecting gaps and if needed the sum. -/
def decideRow (xs : List W) (p : W) :=
  finish (guard xs.length (first xs) p) (fun _ => choose xs p)

theorem decideRow_correct (law : AntitoneExp) (h : Peak xs p) :
    decideRow xs p = winner xs p := by
  have actual : Rows xs.length (first xs) p xs := ⟨rfl, h, rfl⟩
  rw [decideRow, choose_correct law h]
  exact (exact_guard law actual).finish_eq actual

end AsIf.SoftmaxArgmax.PeakTest
