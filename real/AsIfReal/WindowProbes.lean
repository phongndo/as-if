import AsIf.MathCore.TrigReduce
import AsIf.Semantics.Verification
import AsIfReal.WindowPair

/-!
# Three product probes certify all the used bits of the 2/π table

A probe returns the quadrant and fraction just before the sign fold.
The table may have been changed arbitrarily. Queries can choose any
normalized significand and exponent in either reducer's entry domain.
There is no claim here about observing only the final floating result.
-/

namespace AsIfReal.WindowProbes

open AsIf.Observation
open AsIf.BesselJ.Run (TT)
open AsIfReal.WindowSlack (window first_overlap last_pair)

set_option exponentiation.threshold 600

/-- Discard the ten leading and twenty-six trailing table bits. -/
def view (t : ℕ) := t / 2^26 % 2^284

def target := view TT

/-- Shift is relative to the least significant bit of the view.
For Bessel it is 254−E, for sine and cosine 286−E. -/
structure Probe where
  shift : ℕ
  width : ℕ
  m : ℤ
  shape : (width = 160 ∧ shift ≤ 124) ∨ (width = 128 ∧ 32 ≤ shift ∧ shift ≤ 144)
  normal : 2^23 ≤ m ∧ m < 2^24

def slice (v k w : ℕ) := v / 2^k % 2^w

def read (v : ℕ) (p : Probe) : ℤ :=
  let c : ℤ := slice v p.shift p.width
  if p.width = 160 then window (2^32) (2^128) c p.m else window (2^62) (2^66) c p.m

/-- Cropping the literal table commutes with every legal window extraction. -/
theorem crop (t : ℕ) (p : Probe) :
    slice (view t) p.shift p.width = slice t (26+p.shift) p.width := by
  have fit : p.shift + p.width ≤ 284 := by have := p.shape; omega
  unfold slice view
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fit), Nat.pow_add 2 p.shift,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add]

def left : Probe := ⟨0, 160, 8388735, by decide, by decide⟩
def right : Probe := ⟨0, 160, 8389114, by decide, by decide⟩
def top : Probe := ⟨124, 160, 8388609, by decide, by decide⟩

def suite := [left, right, top]

theorem sufficient {v : ℕ} (bound : v < 2^284) (ok : Verification.agrees read suite v target) :
    v = target := by
  have endBits : ((v % 2^160 : ℕ) : ℤ) = 440828605578599049658269951352912448178778888301 := by
    apply last_pair
    · exact Int.natCast_nonneg _
    · exact Int.ofNat_lt.mpr (Nat.mod_lt _ (Nat.two_pow_pos 160))
    · have row := ok left (by simp [suite])
      simp only [read, left, slice, pow_zero, Nat.div_one, ite_true] at row
      exact row
    · have row := ok right (by simp [suite])
      simp only [read, right, slice, pow_zero, Nat.div_one, ite_true] at row
      exact row
  have high : v / 2^124 < 2^160 := by omega
  have startBits : ((v / 2^124 : ℕ) : ℤ) = 221829614561187467360055761859708821373805 := by
    apply first_overlap (Int.natCast_nonneg _) (Int.ofNat_lt.mpr high)
    · omega
    · have a := ok top (by simp [suite])
      simp only [read, top, slice, ite_true, Nat.mod_eq_of_lt high] at a
      exact a
  unfold target view TT
  omega

private theorem congr_slice (v y k w : ℕ) (same : v % 2^(k+w) = y % 2^(k+w)) :
    slice v k w = slice y k w := by
  unfold slice
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add, same, Nat.pow_add,
      Nat.mod_mul_right_div_self]

/-- Without the very first window, bit 283 can change alone. -/
private theorem high_bit (p : Probe) (short : p.shift + p.width < 284) :
    read (target + 2^283) p = read target p := by
  have mul := Nat.pow_dvd_pow 2 (show p.shift+p.width ≤ 283 by omega)
  have same : (target + 2^283) % 2^(p.shift+p.width) = target % 2^(p.shift+p.width) := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd mul, Nat.add_zero, Nat.mod_mod]
  unfold read
  rw [congr_slice _ _ _ _ same]

/-- Neither adjacent value changes the first window. -/
private theorem top_fixed (p : Probe) (h : p.shift + p.width = 284) :
    read (target - 1) p = read target p ∧ read (target + 1) p = read target p := by
  have shape := p.shape
  have a : p.shift = 124 := by omega
  have b : p.width = 160 := by omega
  have less : slice (target - 1) 124 160 = slice target 124 160 := by decide +kernel
  have more : slice (target + 1) 124 160 = slice target 124 160 := by decide +kernel
  unfold read
  rw [a, b, less, more]
  exact ⟨rfl,rfl⟩

/-- A single remaining probe cannot separate both neighbors. -/
private theorem adjacent (p : Probe) :
    read (target - 1) p = read target p ∨ read (target + 1) p = read target p := by
  by_cases h : p.shift = 0
  · have shape := p.shape
    have w : p.width = 160 := by omega
    have hm := p.normal
    have smaller : ((slice (target - 1) 0 160 : ℕ) : ℤ) =
        440828605578599049658269951352912448178778888300 := by decide +kernel
    have here : ((slice target 0 160 : ℕ) : ℤ) =
        440828605578599049658269951352912448178778888301 := by decide +kernel
    have larger : ((slice (target + 1) 0 160 : ℕ) : ℤ) =
        440828605578599049658269951352912448178778888302 := by decide +kernel
    simp only [read, h, w, ite_true, smaller, here, larger, window]
    suffices s : p.m * 440828605578599049658269951352912448178778888300 / 2^32 =
          p.m * 440828605578599049658269951352912448178778888301 / 2^32 ∨
        p.m * 440828605578599049658269951352912448178778888302 / 2^32 =
          p.m * 440828605578599049658269951352912448178778888301 / 2^32 by
      rcases s with eq | eq
      · left; rw [eq]
      · right; rw [eq]
    omega
  · left
    obtain ⟨i, eq⟩ := Nat.exists_eq_succ_of_ne_zero h
    have same : (target-1) / 2 = target / 2 := by decide +kernel
    unfold read slice
    rw [eq, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul target, same]

private theorem lonely {qs : List Probe} (length : qs.length ≤ 2)
    (topSeen : ∃ q ∈ qs, q.shift + q.width = 284) :
    ∃ p, ∀ q ∈ qs, q.shift + q.width = 284 ∨ q = p := by
  match qs with
  | [] => simp at topSeen
  | [a] => exact ⟨a, by simp⟩
  | [a,b] =>
    by_cases h : a.shift + a.width = 284
    · exact ⟨b, by simp [h]⟩
    · have hb : b.shift + b.width = 284 := by simpa [h] using topSeen
      exact ⟨a, by simp [hb]⟩
  | _::_::_::_ => simp at length

theorem necessary (qs : List Probe)
    (cert : Forces (fun v => v < 2^284 ∧ Verification.agrees read qs v target) id target) :
    3 ≤ qs.length := by
  by_contra short
  by_cases seen : ∃ q ∈ qs, q.shift + q.width = 284
  · obtain ⟨p, only⟩ := lonely (by omega) seen
    rcases adjacent p with same | same
    · apply (show id (target-1) ≠ target by decide +kernel)
      apply cert _ ⟨by decide +kernel, ?_⟩
      intro q hq
      rcases only q hq with top | rfl
      · exact (top_fixed _ top).1
      · exact same
    · apply (show id (target+1) ≠ target by decide +kernel)
      apply cert _ ⟨by decide +kernel, ?_⟩
      intro q hq
      rcases only q hq with top | rfl
      · exact (top_fixed _ top).2
      · exact same
  · apply (show id (target+2^283) ≠ target by decide +kernel)
    apply cert _ ⟨by decide +kernel, ?_⟩
    intro p hp
    have miss : p.shift+p.width ≠ 284 := fun h => seen ⟨p,hp,h⟩
    exact high_bit p (by have := p.shape; omega)

/-- A verifier may choose any sequence of exponent/significand probes,
including the next query as a function of every previous answer. -/
theorem minimum (d : ℕ) :
    (∃ t, Verification.Checks read (· < 2^284) id target t ∧
      ∀ v, v < 2^284 → (Verification.path read t v).length ≤ d) ↔ 3 ≤ d := by
  rw [Verification.checks_iff read _ _ (by decide +kernel) (by
    intro v _ h
    change v = target at h
    rw [h])]
  constructor
  · rintro ⟨qs, length, cert⟩
    exact le_trans (necessary qs cert) length
  · intro h
    exact ⟨suite, h, fun _ eq => sufficient eq.1 eq.2⟩

end AsIfReal.WindowProbes
