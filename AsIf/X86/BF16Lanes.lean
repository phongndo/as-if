import AsIf.Optimizations.BF16Lift
import AsIf.X86.PackedMemory

namespace AsIf.X86.BF16Lanes

open Zmm

def test (a : Zmm) := testND a (bcD 0x7f800000)
def raised (a : Zmm) := addD a a (bcD 0x800000) (test a)

def lift (a b : Zmm) : Zmm :=
  let y := cvt2 (raised b) (raised a)
  subW y y (bcW 128) (Mask.unpack (test b) (test a))

def input (a b : Zmm) (i : Nat) : DWord :=
  if i < 16 then dword a i else dword b (i-16)

private theorem test_eq (a : Zmm) {i : Nat} (hi : i < 16) :
    test a i = BF16.tiny (dword a i) := by
  simp [test, testND, bcD, dword_of, hi, BF16.tiny]

private theorem raised_eq (a : Zmm) {i : Nat} (hi : i < 16) :
    dword (raised a) i = BF16.raiseTiny (dword a i) := by
  rw [raised, addD, dword_of, test_eq _ hi, bcD, dword_of]
  rfl

theorem lift_eq (a b : Zmm) (i : Nat) (hi : i < 32) :
    (lift a b i).toNat = BF16.spec (input a b i) := by
  simp only [lift, subW, cvt2, Mask.unpack, bcW, input, decide_eq_true hi, Bool.true_and]
  split
  · rename_i lt
    rw [test_eq _ lt, raised_eq _ lt]
    exact BF16.lift_correct _
  · have lt : i-16 < 16 := by omega
    rw [test_eq _ lt, raised_eq _ lt]
    exact BF16.lift_correct _

/-- An inexpensive check *after* the hardware conversion. Both signs of
zero force a fallback, including cases which were already exact. -/
def probe (v : Zmm) := testNW v (bcW 0x7fff)

theorem probe_eq (a b : Zmm) (i : Nat) (hi : i < 32)
    (ok : probe (cvt2 b a) i = false) :
    (cvt2 b a i).toNat = BF16.spec (input a b i) := by
  have same : cvt2 b a i = neBF16 (input a b i) := by
    simp only [cvt2, input]; split <;> rfl
  rw [same, BF16.hardware]
  split
  · rename_i tiny
    have mag : (neBF16 (input a b i) &&& 0x7fff).toNat = 0 := by
      rw [BitVec.toNat_and, BF16.hardware, ite_eq_left tiny]
      change _ &&& 2^15 - 1 = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      omega
    have zero : neBF16 (input a b i) &&& 0x7fff = (0 : Word) :=
      BitVec.toNat_inj.mp mag
    simp [probe, testNW, bcW, hi, same] at ok
    exact False.elim (ok zero)
  · rfl

def output (m : Memory) (a i : Nat) := BF16.spec (readD m (a+4*i))

theorem loaded (m : Memory) (a : Nat) (lo up : Mask) (i : Nat) (hi : i < 32)
    (h : if i < 16 then lo i = true else up (i-16) = true) :
    input (loadD m a lo) (loadD m (a+64) up) i = readD m (a+4*i) := by
  simp only [input, loadD, dword_of]
  split
  · rename_i lt
    rw [ite_eq_left lt] at h
    exact ite_eq_left ⟨lt, h⟩
  · rename_i ge
    rw [ite_eq_right ge] at h
    rw [ite_eq_left (show i-16 < 16 ∧ up (i-16) = true from ⟨by omega, h⟩),
      show a+64+4*(i-16) = a+4*i by omega]

theorem store_lift (m : Memory) (a d n : Nat) (hn : n ≤ 32) (k up : Mask)
    (hk : ∀ i, i < 32 → (k i = true ↔ i < n))
    (hu : ∀ i, i < 16 → (up i = true ↔ i+16 < n)) :
    Writes m (storeW m d k (lift (loadD m a k) (loadD m (a+64) up)))
      d n (output m a) := by
  apply storeW_writes _ _ _ _ _ hn hk
  intro i hi
  rw [lift_eq _ _ _ (by omega), loaded _ _ _ _ _ (by omega), output]
  split
  · exact (hk _ (by omega)).mpr hi
  · exact (hu _ (by omega)).mpr (by omega)

def direct (m : Memory) (a : Nat) :=
  cvt2 (loadD m (a+64) Mask.all) (loadD m a Mask.all)

theorem probe_word (m : Memory) (a i : Nat) (hi : i < 32) :
    probe (direct m a) i = true ↔ (neBF16 (readD m (a+4*i))).toNat % 0x8000 = 0 := by
  have lane : direct m a i = neBF16 (readD m (a+4*i)) := by
    rw [← loaded m a Mask.all Mask.all i hi (by split <;> rfl)]
    simp only [direct, cvt2, input]
    split <;> rfl
  simp only [probe, testNW, bcW, decide_eq_true hi, Bool.true_and, beq_iff_eq, lane]
  rw [← BitVec.toNat_inj, BitVec.toNat_and,
    show (0x7fff : Word).toNat = 2^15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show 2^15 = 32768 from rfl, show (0 : Word).toNat = 0 from rfl]

theorem store_direct (m t : Memory) (a d : Nat)
    (ok : ∀ i, i < 32 → probe (direct m a) i = false) :
    Writes t (storeW t d Mask.all (direct m a)) d 32 (output m a) := by
  apply storeW_writes _ _ _ _ _ (Nat.le_refl _) (fun i h => iff_of_true rfl h)
  intro i hi
  rw [direct, probe_eq _ _ _ hi (ok i hi), loaded _ _ _ _ _ hi, output]
  split <;> rfl

theorem store_pair (m : Memory) (a d : Nat)
    (ok : Mask.orZeroD (probe (direct m a)) (probe (direct m (a+128))) = true) :
    Writes m (storeW (storeW m d Mask.all (direct m a))
      (d+64) Mask.all (direct m (a+128))) d 64 (output m a) := by
  have masks := (Mask.orZero_iff ..).mp ok
  apply Writes.join (n := 32) (k := 32) (store_direct m m a d (fun i h => (masks i h).1))
    (store_direct m _ (a+128) (d+64) (fun i h => (masks i h).2))
  intro i _
  simp only [output, show a+128+4*i = a+4*(32+i) by omega]

end AsIf.X86.BF16Lanes
