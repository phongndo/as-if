import AsIf.Float.Dyadic
import AsIf.Optimizations.Preimage

/-!
An integer implementation of the two consecutive comparison preimages.
Each stage uses one product of short significands. The root stage needs
no halfway correction. The division stage has a strict upper bound exactly
when the least significant bit of the intermediate code is one.
-/

namespace AsIf.RMS
open Grid AsIf.Dyadic Preimage

structure Layout (f : Format) where
  p : Nat
  w : Nat
  digits : f.n = 2^p
  capacity : 2*f.n * (4*f.n) ≤ 2^w

def single : Layout .binary32 := ⟨23, 64, by decide, by decide⟩
def double : Layout .binary64 := ⟨52, 128, by decide, by decide⟩

variable {f : Format}

def rootWord (n y : Nat) := mant n y * (mant n y + 1)
def divWord (n d i : Nat) := mant n d * (2 * mant n i + 1)

def rootCut (l : Layout f) (y : Nat) :=
  if f.inf ≤ y then f.inf
  else if y = f.last then f.last
  else fast l.w l.p f.last (rootWord f.n y) (2 * shift f.n y) f.q false

def divCut (l : Layout f) (d i : Nat) :=
  if f.inf ≤ i then f.inf
  else fast l.w l.p f.last (divWord f.n d i) (shift f.n d + shift f.n i)
    (f.q+1) (i.testBit 0)

def threshold (l : Layout f) (d y : Nat) := divCut l d (rootCut l y)

private theorem mant_lt {n : Nat} (hn : 0 < n) (i : Nat) : mant n i < 2*n := by
  have := Nat.mod_lt i hn
  unfold mant
  split <;> omega

theorem root_fits (l : Layout f) (y : Nat) : rootWord f.n y < 2^l.w := by
  have h := mant_lt f.nt y
  unfold rootWord
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h (by omega) (by omega)) l.capacity

theorem div_fits (l : Layout f) (d i : Nat) : divWord f.n d i < 2^l.w := by
  have h := mant_lt f.nt i
  unfold divWord
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le (mant_lt f.nt d) (by omega) (by omega)) l.capacity

theorem single_shift {i : Nat} (hi : i ≤ Format.binary32.inf) :
    shift Format.binary32.n i ≤ 254 := by
  change i ≤ 0x7f800000 at hi
  change i / 0x800000 - 1 ≤ 254
  omega

theorem double_shift {i : Nat} (hi : i ≤ Format.binary64.inf) :
    shift Format.binary64.n i ≤ 2046 := by
  change i ≤ 0x7ff0000000000000 at hi
  change i / 0x10000000000000 - 1 ≤ 2046
  omega

private theorem next {n : Nat} (hn : 0 < n) (i : Nat) :
    value n (i+1) = (mant n i + 1) * 2^shift n i := by
  rw [step hn, Nat.succ_mul]
  rfl

theorem root_product (f : Format) (y : Nat) :
    rootWord f.n y * 2^(2 * shift f.n y) = product f.n y := by
  rw [product, next f.nt, fields, Nat.mul_mul_mul_comm, Nat.two_mul, Nat.pow_add]
  rfl

theorem div_product (f : Format) (d i : Nat) :
    divWord f.n d i * 2^(shift f.n d + shift f.n i) =
      value f.n d * value f.n i + value f.n d * value f.n (i+1) := by
  rw [← Nat.mul_add, next f.nt, fields, fields, ← Nat.add_mul, Nat.mul_mul_mul_comm,
    divWord, Nat.two_mul, Nat.add_assoc, Nat.pow_add]

private theorem unique {x y last : Nat} (hx : x ≤ last) (hy : y ≤ last)
    (e : ∀ i, i ≤ last → (i ≤ x ↔ i ≤ y)) : x = y :=
  Nat.le_antisymm ((e x hx).mp (Nat.le_refl _)) ((e y hy).mpr (Nat.le_refl _))

theorem root_eq (l : Layout f) (y : Nat) : rootCut l y = RootCompare.cut f y := by
  rw [rootCut, RootCompare.cut]
  split
  · rfl
  split
  · rfl
  rw [fast_eq (root_fits l y)]
  have ⟨b, h⟩ := down_correct f.nt f.q f.last (product f.n y)
  apply unique (limited ..) b
  intro x hx
  rw [encode_iff _ _ _ _ _ (by simp) hx, h _ hx, root_product, ← l.digits]
  simp only [and_true]
  omega

private theorem div_pos (f : Format) {d : Nat} (hd : 0 < d) (i : Nat) :
    0 < divWord f.n d i := by
  have h : 0 < value f.n d := (divisor f d hd).den_pos
  rw [fields] at h
  have m : 0 < mant f.n d := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  exact Nat.mul_pos m (Nat.succ_pos _)

theorem div_eq (l : Layout f) {d : Nat} (hd : 0 < d) (i : Nat) :
    divCut l d i = cut f (divisor f d hd) i := by
  by_cases hi : f.inf ≤ i
  · simp [divCut, cut, hi]
  rw [divCut, ite_eq_right hi, fast_eq (div_fits l d i)]
  have b : cut f (divisor f d hd) i ≤ f.last := by
    rw [cut, ite_eq_right hi]
    exact (down_correct f.nt ..).1
  apply unique (limited ..) b
  intro x hx
  have := f.endpoint
  have neq : x ≠ f.inf := by omega
  rw [encode_iff _ _ _ _ _ (fun _ => div_pos f hd i) hx, div_product, ← l.digits,
    ← scale_iff f _ (by omega), scale, ite_eq_right neq, Nat.testBit_zero,
    Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  have h := (round_correct f (divisor f d hd).den_pos
    (value f.n x * 2^f.q)).2 i (by omega)
  simp only [Above, divisor, decide_eq_false_iff_not] at h ⊢
  omega

theorem threshold_eq (l : Layout f) {d : Nat} (hd : 0 < d) (y : Nat) :
    threshold l d y = pull f (rms f d hd) y := by
  rw [threshold, root_eq, div_eq l hd]
  rfl

theorem correct (l : Layout f) {x d y : Nat} (hx : x ≤ f.inf)
    (hd : 0 < d ∧ d < f.inf) (hy : y ≤ f.inf) :
    let q := if x = f.inf then f.inf else round f (value f.n d) (value f.n x * 2^f.q)
    let k := threshold l d y
    (RootCompare.sqrt f q ≤ y ↔ x ≤ k) ∧ (y < RootCompare.sqrt f q ↔ k < x) := by
  have eq := rms_correct f hx hd hy
  dsimp only at eq ⊢
  rw [search_eq f _ hy] at eq
  rw [threshold_eq l hd.1]
  exact eq

end AsIf.RMS
