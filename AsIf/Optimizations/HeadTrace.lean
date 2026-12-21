import AsIf.Optimizations.HeadWord

/-!
Nonnegative BF16 products with an exact binary32 product and a binary32
accumulator rounded after each term. Scores are stored in BF16. Below,
three terms suffice for opposite exact winners with identical observed
partial sums, even with a strict BF16 lead. Two terms cannot do this.
-/

namespace AsIf.Head.Trace
open Format Grid

/-- Raw BF16 words. Positive, normal and bounded well within the
accumulator's normal range. Inputs and weights can include positive zero. -/
def Range (a : Nat) := a = 0 ∨ (79*128 ≤ a ∧ a ≤ 0x4300)

def term (u v : Nat) := value 128 u * value 128 v

/-- Scale every product to 2^-266. There are 2^117 such units per
binary32 subnormal quantum, and 2^16 binary32 units per BF16 unit. -/
def next (acc z : Nat) := round binary32 (2^117) (2^117 * value 0x800000 acc + z)
def store (acc : Nat) := round bfloat16 (2^16) (value 0x800000 acc)
def report (z : Nat) := store (round binary32 (2^117) z)

private theorem represent {m e k : Nat} (he : 39 ≤ e) (endE : e ≤ 149)
    (hk : k ≤ 9) (lo : 0x800000 ≤ m * 2^k) (hi : m * 2^k < 0x1000000) :
    ∃ i < binary32.inf, 2^117 * value 0x800000 i = m * 2^(e+117) := by
  let i := 0x800000 * (e-k+1) + (m * 2^k - 0x800000)
  refine ⟨i, ?_, ?_⟩
  · change i < 0x7f800000
    unfold i
    omega
  have exp : i/0x800000 = e-k+1 := by unfold i; omega
  have frac : i%0x800000 = m * 2^k - 0x800000 := by unfold i; omega
  simp only [value,spacing,exp,frac, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    Nat.add_sub_of_le lo]
  rw [show e+117 = k + (e-k) + 117 by omega, Nat.pow_add, Nat.pow_add]
  ac_rfl

theorem product {u v : Nat} (hu : Range u) (hv : Range v) :
    ∃ i < binary32.inf, 2^117 * value 0x800000 i = term u v := by
  unfold term
  rcases hu with rfl|hu
  · exact ⟨0,by decide,by simp [value,spacing]⟩
  rcases hv with rfl|hv
  · exact ⟨0,by decide,by simp [value,spacing]⟩
  let m := (128+u%128)*(128+v%128)
  let e := (u/128-1)+(v/128-1)-117
  have he : 39 ≤ e := by unfold e; omega
  have hi : e ≤ 149 := by unfold e; omega
  have lo : 128*128 ≤ m := Nat.mul_le_mul (by omega) (by omega)
  have top : m ≤ 255*255 := Nat.mul_le_mul (by omega) (by omega)
  have eq : value 128 u * value 128 v = m * 2^(e+117) := by
    have hu' : u / 128 ≠ 0 := by omega
    have hv' : v / 128 ≠ 0 := by omega
    simp only [value,spacing,ite_eq_right hu',ite_eq_right hv']
    rw [show e+117=(u/128-1)+(v/128-1) by unfold e; omega, Nat.pow_add]
    unfold m
    ac_rfl
  rw [eq]
  by_cases h : m < 32768
  · exact represent (k:=9) he hi (by decide) (by omega) (by omega)
  · exact represent (k:=8) he hi (by decide) (by omega) (by omega)

theorem exact_first {u v : Nat} (hu : Range u) (hv : Range v) :
    2^117 * value 0x800000 (next 0 (term u v)) = term u v := by
  obtain ⟨i,hi,eq⟩ := product hu hv
  unfold next
  rw [← eq, show value 0x800000 0 = 0 by decide, Nat.mul_zero, Nat.zero_add]
  rw [show 0x800000 = binary32.n by rfl,
    round_exact binary32 (by decide) (Nat.le_of_lt hi)]

theorem monotone_report {z t : Nat} (h : z ≤ t) : report z ≤ report t := by
  have a := round_mono binary32 (by decide : 0 < 2^117)
    (by decide : 0 < 2^117) (Nat.mul_le_mul_left _ h)
  exact round_mono bfloat16 (by decide : 0 < 2^16) (by decide : 0 < 2^16)
    (Nat.mul_le_mul_left _ (monotone (by decide : 0 < 0x800000) a))

theorem two {u v w x a b : Nat} (hu : Range u) (hv : Range v)
    (hw : Range w) (hx : Range x)
    (h : store (next (next 0 (term u v)) a) < store (next (next 0 (term w x)) b)) :
    term u v + a < term w x + b := by
  have eq (p q z : Nat) (hp : Range p) (hq : Range q) :
      store (next (next 0 (term p q)) z) = report (term p q + z) := by
    unfold report
    change store (round binary32 (2^117) (2^117 * value 0x800000 (next 0 (term p q)) + z)) = _
    rw [exact_first hp hq]
  rw [eq _ _ _ hu hv,eq _ _ _ hw hx] at h
  exact Nat.lt_of_not_ge fun g => Nat.not_lt.mpr (monotone_report g) h


/-- The common activation vector is [9/8, 1, 1]. -/
abbrev Row := Nat × Nat × Nat
abbrev Record := Nat × Nat × Nat × Nat

def observe (row : Row) : Record :=
  let a := next 0 (term row.1 0x3f90)
  let b := next a (term row.2.1 0x3f80)
  let c := next b (term row.2.2 0x3f80)
  (a,b,c,store c)

def realScore (row : Row) :=
  term row.1 0x3f90 + term row.2.1 0x3f80 + term row.2.2 0x3f80

def high : Row := (0x3f68,0x3380,0x3380)
def low : Row := (0x3f68,0x3280,0x3280)
def lead : Row := (0x3f68,0x33c0,0x3200)

def small : Record := (0x3f828000,0x3f828000,0x3f828000,0x3f82)
def large : Record := (0x3f828000,0x3f828001,0x3f828001,0x3f83)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem three :
    observe low = small ∧ observe high = small ∧ observe lead = large ∧
    realScore low < realScore lead ∧ realScore lead < realScore high := by
  decide +kernel

/-- Row 0 leads in every observed matrix. If target = 0 there is no
hidden challenger. Otherwise only the designated row is upgraded. -/
def matrix (target i : Nat) := if i = 0 then lead else if i = target then high else low
def visible (i : Nat) := if i = 0 then large else small

theorem indistinguishable (target : Nat) : (fun i => observe (matrix target i)) = visible := by
  funext i
  simp only [matrix,visible]
  split
  · exact three.2.2.1
  · split
    · exact three.2.1
    · exact three.1

theorem leader (i : Nat) (hi : 0 < i) :
    (visible i).2.2.2 < (visible 0).2.2.2 := by
  simp only [visible,ite_eq_right (Nat.ne_of_gt hi),↓reduceIte]
  decide

theorem exact_winner {target i : Nat} (ne : i ≠ target) :
    realScore (matrix target i) < realScore (matrix target target) := by
  have ⟨lt,gt⟩ := three.2.2.2
  simp only [matrix,ite_eq_right ne, ↓reduceIte]
  by_cases ht : target = 0
  · have hi : i ≠ 0 := by omega
    rw [ite_eq_left ht,ite_eq_right hi]
    exact lt
  · rw [ite_eq_right ht]
    split
    · exact gt
    · exact Nat.lt_trans lt gt

def legal (r : Row) :=
  let valid := fun b => 86*128 ≤ b ∧ b ≤ 0x3f80
  valid r.1 ∧ valid r.2.1 ∧ valid r.2.2

theorem legal_matrix (t i : Nat) : legal (matrix t i) := by
  unfold matrix
  split
  · unfold legal; decide
  · split <;> unfold legal <;> decide

/-- Even the entire sequence of binary32 accumulator states does not
permit the removal of a single row on this family. The selector may
use any function of the common record and the fixed vocabulary size.
A selector with access to the original weights lies outside the result. -/
theorem keep_all {rows : Nat} (keep : (Nat → Record) → Nat → Prop)
    (sound : ∀ (w : Nat → Row) (t : Nat), t < rows →
      (∀ i < rows, legal (w i)) →
      (∀ i < rows, i ≠ t → realScore (w i) < realScore (w t)) →
      keep (fun i => observe (w i)) t) :
    ∀ t < rows, keep visible t := by
  intro t ht
  rw [← indistinguishable t]
  exact sound (matrix t) t ht (fun i _ => legal_matrix t i) (fun _ _ h => exact_winner h)

end AsIf.Head.Trace
