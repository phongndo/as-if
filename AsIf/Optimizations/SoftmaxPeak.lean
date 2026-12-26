import AsIf.Optimizations.SoftmaxSearch
import AsIf.Optimizations.SoftmaxTree

/-!
A large peak alone can certify the original argmax. The threshold is
asymmetric at powers of two because only the spacing *below* the peak
matters. All comparisons of logits use their numerical values.
-/

namespace AsIf.SoftmaxArgmax

open Grid MathCore EFT.Lane

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {x p d : W} {r : Nat} {xs : List W}

private theorem room {i j : Nat} (outside : value F.n r < value F.n j)
    (lt : value F.n i < value F.n j) : value F.n i + spacing F.n r ≤ value F.n j := by
  have hr : r < j := Nat.lt_of_not_ge fun h => Nat.not_le_of_lt outside (value_le.mpr h)
  have hi : i < j := Nat.lt_of_not_ge fun h => Nat.not_le_of_lt lt (value_le.mpr h)
  have h := Nat.add_le_add (value_le.mpr (show i ≤ j-1 by omega))
    (EFT.spacing_mono (n := F.n) (show r ≤ j-1 by omega))
  rwa [← step F.nt, Nat.sub_add_cancel (by omega : 1 ≤ j)] at h

/-- Outside (-R,R] every predecessor is at least the spacing at R away. -/
theorem peak_distance (lt : val x < val p)
    (outside : val p ≤ -(value F.n r : Int) ∨ (value F.n r : Int) < val p) :
    spacing F.n r ≤ (val x - val p).natAbs := by
  have px := (val_code x).1
  have pp := (val_code p).1
  let i := x.toNat % 2^31
  let j := p.toNat % 2^31
  change (val x).natAbs = value F.n i at px
  change (val p).natAbs = value F.n j at pp
  rcases outside with low | high
  · have h := room (r := r) (i := j) (j := i) (by omega) (by omega)
    omega
  by_cases neg : val x < 0
  · have zero : value F.n 0 = 0 := by decide
    have h := room (r := r) (i := 0) (j := j) (by omega) (by omega)
    omega
  · have h := room (r := r) (i := i) (j := j) (by omega) (by omega)
    omega

def peakPosition (xs : List W) (p : W) := xs.findIdx fun x => decide (val x = val p)

theorem peak_first (h : Peak xs p) : first xs = peakPosition xs p := by
  apply find_same
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_eq]
  have af := (h.2 a ha).1
  constructor
  · intro all
    have no := all p h.1
    have le := (h.2 a ha).2
    apply Classical.byContradiction
    intro diff
    have less := (flt_iff af h.finite_peak).mpr (by omega)
    simp [less] at no
  · intro eq b hb
    have lb := (h.2 b hb).2
    have ne := mt (flt_iff af (h.2 b hb).1).mp (by omega)
    simp [Bool.eq_false_iff.mpr ne]

theorem search_peak (h : Peak xs p) {j : Nat}
    (outside : val p ≤ -(value F.n r : Int) ∨ (value F.n r : Int) < val p)
    (step_size : cutoff j < round F 1 (spacing F.n r)) :
    search xs p j = first xs := by
  rw [peak_first h]
  apply find_same
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, gap_exact (h.2 a ha).1 h.finite_peak]
  constructor
  · intro small
    have le := (h.2 a ha).2
    apply Classical.byContradiction
    intro ne
    have delta := peak_distance (x := a) (by omega) outside
    have lower := round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left 1 delta)
    exact Nat.not_le_of_lt step_size (Nat.le_trans lower small)
  · intro eq
    rw [eq, Int.sub_self, show round F 1 (0 : Int).natAbs = 0 by decide +kernel]
    exact Nat.zero_le _

/-- Inspect just the peak's word. At +1 the predecessor is closer than
at −1. The peak is known to be finite. -/
def coarse (p : W) :=
  decide ((0x3f800000 < p.toNat ∧ p.toNat < 0x80000000) ∨ 0xbf800000 ≤ p.toNat)

theorem coarse_iff (p : W) :
    coarse p = true ↔
      val p ≤ -(value F.n one.toNat : Int) ∨ (value F.n one.toNat : Int) < val p := by
  have hi := value_le (i := one.toNat) (j := p.toNat % 2^31)
  have lo := value_le (i := p.toNat % 2^31) (j := one.toNat)
  have ub := p.isLt
  have big : value F.n one.toNat = 2^149 := by decide +kernel
  have code : one.toNat = 0x3f800000 := rfl
  rw [coarse, decide_eq_true_eq, val_signed]
  split <;> omega

theorem first_of_peak (law : AntitoneExp) (h : Peak xs p) (hd : Denominator d)
    (small : d.toNat ≤ 0x7e800000) (large : coarse p) :
    first (normalized xs p d) = first xs := by
  rw [first_eq_search law h hd, short_tag small]
  apply search_peak h ((coarse_iff p).mp large)
  cases (fdiv prevOne d == fdiv one d) <;> decide +kernel

/-- No length restriction for a serial sum. -/
theorem serial_peak (law : AntitoneExp) (h : Peak xs p) (large : coarse p) :
    winner xs p = first xs := by
  obtain ⟨hd, cap_d⟩ := serial_bounds law h
  exact first_of_peak law h hd (Nat.le_trans cap_d (by decide : cap ≤ 0x7e800000)) large

theorem tree_denominator (law : AntitoneExp) (h : Peak xs p)
    (reduction : Tree (xs.map (weight p)) d) (size : xs.length ≤ 2^64) :
    Denominator d ∧ d.toNat ≤ 0x7e800000 := by
  apply tree_bounds reduction _ (List.mem_map.mpr ⟨p, h.1, weight_self h.finite_peak⟩)
    (by simpa using size)
  intro w hw
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
  exact weights_le law h ha

/-- Arbitrary parenthesizations, retaining all inputs. -/
theorem tree_peak (law : AntitoneExp) (h : Peak xs p)
    (reduction : Tree (xs.map (weight p)) d) (size : xs.length ≤ 2^64) (large : coarse p) :
    first (normalized xs p d) = first xs := by
  obtain ⟨hd, small⟩ := tree_denominator law h reduction size
  exact first_of_peak law h hd small large

/-- Even a subnormal peak probability suffices outside the wider
interval (-4,4]. The premise is in units of 2^-149. -/
theorem any_peak (law : AntitoneExp) (h : Peak xs p) (hd : Denominator d)
    (large : val p ≤ -(2^151 : Int) ∨ (2^151 : Int) < val p) :
    first (normalized xs p d) = first xs := by
  rw [first_eq_search law h hd]
  apply search_peak (r := 0x40800000) h
  · rwa [show value F.n 0x40800000 = 2^151 by decide +kernel]
  · have cuts : ∀ i : Fin 8, cutoff i.val < round F 1 (spacing F.n 0x40800000) := by
      decide +kernel
    exact cuts ⟨_, tag_bound d⟩

end AsIf.SoftmaxArgmax
