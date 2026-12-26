import AsIfReal.FloorTotals
import AsIfReal.ReductionSlice

/-!
# The full equivalence class of the trigonometric table

View the 240 contiguous bits used by the four-limb reduction as a single
number. The last window has two tight boundaries. Even the first failing
neighbors at those boundaries pass every *earlier* window. A finite
certificate checks the two endpoints of each interval using exact sums,
without iterating through all the significands in the kernel.
-/

namespace AsIfReal.TrigClass

open AsIf.BesselJ.Run (TT)
open AsIfReal.FloorSum (total total_eq_iff)
open AsIfReal.WindowProbes (slice)

set_option exponentiation.threshold 600

def view (t : ℕ) := t / 2^58 % 2^240
def target := view TT
def first := target - 17729
def last := target + 14943

/-- Position k = 254 − E counts from the low bit of the final window. -/
structure Probe where
  k : ℕ
  m : ℕ
  pos : k ≤ 112
  normal : m ∈ Set.Ico (2^23) (2^24)

def read (v : ℕ) (p : Probe) : ℕ := p.m * slice v p.k 128 / 2^62 % 2^66

def Probe.shared (p : Probe) : WindowProbes.Probe :=
  ⟨32 + p.k, 128, p.m, Or.inr ⟨rfl, by have := p.pos; omega⟩, by
    obtain ⟨lo, hi⟩ := p.normal
    omega⟩

theorem shared_read (t : ℕ) (p : Probe) :
    (read (view t) p : ℤ) = WindowProbes.productRead t p.shared := by
  have fit : p.k + 128 ≤ 240 := by have := p.pos; omega
  have same : slice (view t) p.k 128 = slice t (26 + (32+p.k)) 128 := by
    unfold slice view
    rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fit), Nat.pow_add 2 p.k,
        Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 58 + p.k = 26 + (32+p.k) by omega]
  rw [WindowProbes.productRead_eq]
  simp only [read, WindowProbes.read, WindowProbes.crop]
  simp only [Probe.shared, same]
  unfold WindowSlack.window
  push_cast
  rfl

private def low (k : ℕ) := if k = 0 then first else first - 1
private def high (k : ℕ) := if k = 0 then last else last + 1

/-- First check the interval stays within one period before using
monotonicity. Skip the sums when shifting has removed the difference. -/
def check (a b k : ℕ) : Bool :=
  let c := a / 2^k
  let d := b / 2^k
  c / 2^128 == d / 2^128 &&
    (c == d || total (2^62) (c % 2^128) == total (2^62) (d % 2^128))

theorem checks : (List.range 113).all (fun k => check (low k) (high k) k) = true := by
  decide +kernel

/-- A separate ambiguity for a test that only looks at the outer windows. -/
theorem end_check : check target (target + 2^128) 112 = true := by decide +kernel

private theorem fits {a b v k : ℕ} (l : a ≤ v) (h : v ≤ b)
    (ok : a / 2^k / 2^128 = b / 2^k / 2^128) :
    slice a k 128 ≤ slice v k 128 ∧ slice v k 128 ≤ slice b k 128 := by
  have av : a / 2^k ≤ v / 2^k := Nat.div_le_div_right l
  have vb : v / 2^k ≤ b / 2^k := Nat.div_le_div_right h
  unfold slice
  omega

theorem check_sound {a b v w : ℕ} (p : Probe) (ok : check a b p.k = true)
    (lv : a ≤ v) (hv : v ≤ b) (lw : a ≤ w) (hw : w ≤ b) :
    read v p = read w p := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  have eq : total (2^62) (slice a p.k 128) = total (2^62) (slice b p.k 128) := by
    rcases ok.2 with same | same
    · unfold slice
      rw [same]
    · exact same
  have point := (total_eq_iff _ _ _ (by decide +kernel) le_rfl).mp eq p.m p.normal
  have inside (x) (l : a ≤ x) (h : x ≤ b) : read x p = read a p := by
    obtain ⟨lo,hi⟩ := fits l h ok.1
    have e := le_antisymm
      (le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left p.m hi)) point.ge)
      (Nat.div_le_div_right (Nat.mul_le_mul_left p.m lo))
    unfold read
    rw [e]
  exact (inside _ lv hv).trans (inside _ lw hw).symm

theorem stable {v : ℕ} (p : Probe) (l : low p.k ≤ v) (h : v ≤ high p.k) :
    read v p = read target p := by
  have ok := List.all_eq_true.mp checks p.k (List.mem_range.mpr (by have := p.pos; omega))
  apply check_sound p ok l h
  · unfold low
    split <;> decide +kernel
  · unfold high
    split <;> decide +kernel

theorem inside {v : ℕ} (l : first ≤ v) (h : v ≤ last) : read v = read target := by
  funext p
  apply stable
  · unfold low
    split <;> omega
  · unfold high
    split <;> omega

theorem neighbors (p : Probe) (h : p.k ≠ 0) :
    read (first - 1) p = read target p ∧ read (last + 1) p = read target p := by
  constructor <;> apply stable <;> simp only [low, high, h, ite_false] <;> decide +kernel

end AsIfReal.TrigClass
