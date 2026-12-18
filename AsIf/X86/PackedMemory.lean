import AsIf.X86.Lanes

/-!
Byte-addressed effects of the memory forms. Permissions and no-wrap
conditions are checked separately. A masked-off lane neither reads nor
writes memory; zero masking applies on loads, merging on stores.
-/

namespace AsIf.X86

def readD (m : Memory) (a : Nat) := BitVec.ofNat 32 (readLE m a 4)

theorem readLE_agree {m t : Memory} {a n : Nat}
    (h : ∀ i, a ≤ i → i < a+n → m i = t i) :
    readLE m a n = readLE t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, h a (by omega) (by omega), ih (a := a+1) (by
      intro i lo hi; exact h i (by omega) (by omega))]

def loadD (m : Memory) (a : Nat) (k : Mask) : Zmm :=
  Zmm.ofDwords fun i => if i < 16 ∧ k i = true then readD m (a+4*i) else 0

def byteAt (x : Word) (i : Nat) : Byte :=
  BitVec.ofNat 8 (if i = 0 then x.toNat else x.toNat / 256)

def storeW (m : Memory) (a : Nat) (k : Mask) (z : Zmm) : Memory := fun j =>
  let i := (j-a)/2
  if a ≤ j ∧ i < 32 ∧ k i = true then byteAt (z i) ((j-a)%2) else m j

structure Writes (m t : Memory) (a n : Nat) (f : Nat → Nat) : Prop where
  output : ∀ i, i < n → readLE t (a+2*i) 2 = f i
  frame : ∀ j, j < a ∨ a+2*n ≤ j → t j = m j

theorem Writes.empty (m : Memory) (a : Nat) (f : Nat → Nat) : Writes m m a 0 f :=
  ⟨by intro i hi; omega, by intro _ _; rfl⟩

theorem Writes.join {m t u : Memory} {a n k : Nat} {f g : Nat → Nat}
    (l : Writes m t a n f) (r : Writes t u (a+2*n) k g)
    (h : ∀ i, i < k → g i = f (n+i)) : Writes m u a (n+k) f := by
  constructor
  · intro i hi
    by_cases left : i < n
    · rw [readLE_agree (t := t) (by intro j lo up; exact r.frame j (by omega))]
      exact l.output i left
    · have out := r.output (i-n) (by omega)
      rw [h _ (by omega), show n + (i-n) = i by omega,
        show a+2*n+2*(i-n) = a+2*i by omega] at out
      exact out
  · intro j hj
    rw [r.frame j (by omega), l.frame j (by omega)]

private theorem written_byte (m : Memory) (a : Nat) (k : Mask) (z : Zmm)
    (i : Nat) (hi : i < 32) (on : k i = true) (b : Nat) (hb : b < 2) :
    storeW m a k z (a+2*i+b) = byteAt (z i) b := by
  simp only [storeW, show (a+2*i+b-a)/2 = i by omega, show (a+2*i+b-a)%2 = b by omega,
    ite_eq_left (show a ≤ a+2*i+b ∧ i < 32 ∧ k i = true from ⟨by omega, hi, on⟩)]

theorem storeW_writes (m : Memory) (a : Nat) (k : Mask) (z : Zmm) (n : Nat)
    (hn : n ≤ 32) (hk : ∀ i, i < 32 → (k i = true ↔ i < n))
    (f : Nat → Nat) (hz : ∀ i, i < n → (z i).toNat = f i) :
    Writes m (storeW m a k z) a n f := by
  constructor
  · intro i hi
    have b := written_byte m a k z i (by omega) ((hk i (by omega)).mpr hi)
    have b0 := b 0 (by decide)
    rw [Nat.add_zero] at b0
    rw [readLE, readLE, readLE, b0, b 1 (by decide), ← hz i hi]
    have : (z i).toNat < 65536 := (z i).isLt
    simp only [byteAt, BitVec.toNat_ofNat, ite_true, Nat.one_ne_zero, ite_false]
    omega
  · intro j hj
    simp only [storeW]
    split
    · rename_i h
      have := (hk _ h.2.1).mp h.2.2
      omega
    · rfl

end AsIf.X86
