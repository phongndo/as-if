import AsIf.Optimizations.SoftmaxDecision
import AsIf.Optimizations.SoftmaxPeak

/-!
To test whether a given peak word suffices we need actual smaller logits,
not arbitrary choices of exponential weights. Work in multiples of 2^-149.
U below is the gap from one to its predecessor in these units.
-/

namespace AsIf.SoftmaxArgmax.PeakTest

open Grid MathCore EFT.Lane

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

abbrev U : Int := 2^125

/-- The two-logit failure region. -/
def Inner (p : W) := -(2^148 : Int) < val p ∧ val p ≤ 2^148

/-- The additional failure region for three or more logits. -/
def Outer (p : W) := (-(2^149 : Int) < val p ∧ val p ≤ -(2^148 : Int)) ∨
  ((2^148 : Int) < val p ∧ val p ≤ 2^149)

def Realizes (p x w : W) := finite x ∧ val x < val p ∧ weight p x = w

variable {p x : W}

private theorem scaled (a : Int) (s : Nat) (size : a.natAbs ≤ 2^24) (small : s ≤ 252) :
    ∃ x : W, finite x ∧ val x = a * 2^s := by
  obtain ⟨i, hi, eq⟩ := fits_of (x := a * 2^s) a.natAbs s (by simp [Int.natAbs_mul])
    size small
  obtain ⟨valid, value_x, _⟩ := of_code (c := i) (by rwa [F_inf] at hi)
  by_cases pos : 0 ≤ a * 2^s
  · exact ⟨_, valid, by rw [value_x, eq]; omega⟩
  · exact ⟨_, finite_neg valid, by rw [neg_val, value_x, eq]; omega⟩

private theorem within_cut (law : AntitoneExp) (hx : finite x) (hp : finite p)
    (lt : val x < val p) (j : Nat) (hj : j < 7)
    (lo : cutoff j < gap x p) (hi : gap x p ≤ cutoff (j+1)) :
    weight p x = BitVec.ofNat 32 (one.toNat - (j+1)) := by
  have h := (exp_cuts law (nonpositive_sub hx hp (Int.le_of_lt lt))).2
  have small := mt (h j (by omega)).mp (Nat.not_le_of_lt lo)
  have large := (h (j+1) (by omega)).mpr hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) one.isLt)]
  unfold weight
  have : one.toNat = 0x3f800000 := rfl
  omega

/-- The rounding cell of the wider cutoff includes the midpoint on
the right. The narrower cutoff also owns its right midpoint. -/
private theorem wide_iff (hx : finite x) (hp : finite p) :
    gap x p ≤ cutoff 1 ↔ (val x - val p).natAbs ≤ (3*2^124 + 2^101 : Int) := by
  have h := (round_correct F (by decide : 0 < 1) (val x - val p).natAbs).2
    0x33c00000 (by decide)
  rw [Above, show value F.n 0x33c00000 = 3*2^124 by decide +kernel,
    show value F.n (0x33c00000+1) = 3*2^124 + 2^102 by decide +kernel] at h
  rw [gap_exact hx hp, cutoff]
  omega

/-- In the inner region a lattice of step U/2 gives a smaller logit
that still rounds to weight one. A lattice of step U also supplies a
logit with exactly the preceding weight. Both sums with the peak round
to two. -/
theorem inner_weights (law : AntitoneExp) (hp : finite p) (inside : Inner p) :
    (∃ x, Realizes p x one) ∧ (∃ y, Realizes p y prevOne) := by
  unfold Inner at inside
  constructor
  · let q := (val p - 1) / 2^124
    obtain ⟨x, hx, eq⟩ := scaled q 124 (by unfold q; omega) (by decide)
    have lt : val x < val p := by unfold q at eq; omega
    refine ⟨x, hx, lt, (peaks_tie law hx hp (Int.le_of_lt lt)).mpr ?_⟩
    have h := above_cut hx hp
    unfold q at eq
    omega
  · let q := (val p - 2^124 - 2^100 - 1) / U
    obtain ⟨x, hx, eq⟩ := scaled q 125 (by unfold q U; omega) (by decide)
    unfold q U at eq
    have lt : val x < val p := by omega
    refine ⟨x, hx, lt, within_cut law hx hp lt 0 (by decide) ?_ ?_⟩
    · exact (above_cut hx hp).mpr (by omega)
    · exact (wide_iff hx hp).mpr (by omega)

/-- In the outer region the peak itself is an integral multiple of U. -/
private theorem lattice (inside : Outer p) :
    ∃ q : Int, val p = q * U ∧ -(2^24 : Int) < q ∧ q ≤ 2^24 := by
  let j := p.toNat % 2^31
  have mag : (val p).natAbs = value F.n j := (val_code p).1
  have hi := value_le (i := j) (j := 0x3f800000)
  have lo := value_le (i := 0x3f000000) (j := j)
  rw [show value F.n 0x3f800000 = 2^149 by decide +kernel] at hi
  rw [show value F.n 0x3f000000 = 2^148 by decide +kernel] at lo
  unfold Outer at inside
  have bounds : 0x3f000000 ≤ j ∧ j ≤ 0x3f800000 := by omega
  by_cases endpt : j = 0x3f800000
  · rw [endpt, show value F.n 0x3f800000 = 2^149 by decide +kernel] at mag
    exact ⟨2^24, by unfold U; omega, by decide, Int.le_refl _⟩
  rw [value_fields (by omega), show j / 2^23 = 126 by omega] at mag
  refine ⟨val p / U, ?_⟩
  unfold U
  omega

def before (j : Nat) : W := BitVec.ofNat 32 (one.toNat - j)

private theorem at_step (law : AntitoneExp) (hp : finite p) (hx : finite x)
    {j : Nat} (lo : 0 < j) (hi : j ≤ 7) (delta : val p - val x = j * U) :
    Realizes p x (before j) := by
  have lt : val x < val p := by unfold U at delta; omega
  have gap_eq : gap x p = round F 1 (j * 2^125) := by
    rw [gap_exact hx hp]
    congr 1
    unfold U at delta
    omega
  have limits : ∀ i : Fin 7, cutoff i.val < round F 1 ((i.val+1)*2^125) ∧
      round F 1 ((i.val+1)*2^125) ≤ cutoff (i.val+1) := by decide +kernel
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lo)
  have range := limits ⟨i, by omega⟩
  exact ⟨hx, lt, within_cut law hx hp lt i (by omega) (by rw [gap_eq]; exact range.1)
    (by rw [gap_eq]; exact range.2)⟩

/-- The spare words lie on the coarser 2U lattice even if they cross
−1. Parity selects the pair of distances. -/
theorem outer_weights (law : AntitoneExp) (hp : finite p) (inside : Outer p) :
    (∃ x, Realizes p x prevOne) ∧
    ((∃ a b, Realizes p a (before 2) ∧ Realizes p b (before 6)) ∨
     (∃ a b c, Realizes p a (before 3) ∧ Realizes p b (before 5) ∧
        Realizes p c (before 7))) := by
  obtain ⟨q, eq, lo, hi⟩ := lattice inside
  unfold U at eq
  constructor
  · obtain ⟨x, hx, xx⟩ := scaled (q-1) 125 (by omega) (by decide)
    exact ⟨x, at_step law hp hx (j := 1) (by decide) (by decide) (by unfold U; omega)⟩
  have word (i : Nat) (low : 0 < i) (high : i ≤ 7) (even : (q - i) % 2 = 0) :
      ∃ x, Realizes p x (before i) := by
    obtain ⟨x, hx, xx⟩ := scaled ((q - i)/2) 126 (by omega) (by decide)
    exact ⟨x, at_step law hp hx low high (by unfold U; omega)⟩
  by_cases parity : q % 2 = 0
  · obtain ⟨a, ha⟩ := word 2 (by decide) (by decide) (by omega)
    obtain ⟨b, hb⟩ := word 6 (by decide) (by decide) (by omega)
    exact Or.inl ⟨a,b,ha,hb⟩
  · obtain ⟨a, ha⟩ := word 3 (by decide) (by decide) (by omega)
    obtain ⟨b, hb⟩ := word 5 (by decide) (by decide) (by omega)
    obtain ⟨c, hc⟩ := word 7 (by decide) (by decide) (by omega)
    exact Or.inr ⟨a,b,c,ha,hb,hc⟩

end AsIf.SoftmaxArgmax.PeakTest
