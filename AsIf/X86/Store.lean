import AsIf.X86.PackedMemory

namespace AsIf.X86

/-- Store the low `size` bytes, least significant first. -/
def storeLE (m : Memory) (a x : Nat) : Nat → Memory
  | 0 => m
  | size+1 => fun i =>
    if i = a then BitVec.ofNat 8 x else storeLE m (a+1) (x/256) size i

theorem storeLE_frame (m : Memory) (a x size i : Nat) (h : i < a ∨ a+size ≤ i) :
    storeLE m a x size i = m i := by
  induction size generalizing a x with
  | zero => rfl
  | succ n step =>
    simp only [storeLE, ite_eq_right (by omega : ¬i = a)]
    exact step _ _ (by omega)

theorem readLE_storeLE (m : Memory) (a x size : Nat) (h : x < 256^size) :
    readLE (storeLE m a x size) a size = x := by
  induction size generalizing a x with
  | zero => rw [Nat.pow_zero] at h; rw [readLE]; omega
  | succ n step =>
    rw [readLE]
    have hi : readLE (storeLE m a x (n+1)) (a+1) n =
        readLE (storeLE m (a+1) (x/256) n) (a+1) n := by
      apply readLE_agree
      intro i hi _
      simp only [storeLE, ite_eq_right (by omega : ¬i = a)]
    rw [hi, step _ _ (by rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact h)]
    simp only [storeLE, ↓reduceIte, BitVec.toNat_ofNat]
    exact Nat.mod_add_div x 256

end AsIf.X86
