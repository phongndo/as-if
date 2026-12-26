import AsIfReal.ReductionProbes

/-!
# Coverage of the table and probe encodings

The array length retains leading zero words. The two input ranges refer to
positive binary32 words at the helper entry, before any sign handling.
-/

namespace AsIfReal.ReductionBounds

open AsIf.MathCore

set_option exponentiation.threshold 600

/-- Most significant word first, as in the reduction table. -/
def encode : List W → ℕ
  | [] => 0
  | w :: xs => 2^(32*xs.length) * w.toNat + encode xs

def decode (n t : ℕ) : List W :=
  (List.range n).map fun k => BitVec.ofNat 32 (t / 2^(32*(n-1-k)))

theorem encode_bound (xs : List W) : encode xs < 2^(32*xs.length) := by
  induction xs with
  | nil => decide
  | cons w xs ih =>
    rw [encode, List.length_cons, Nat.mul_succ, Nat.pow_add]
    calc
      _ < 2^(32*xs.length) * w.toNat + 2^(32*xs.length) := Nat.add_lt_add_left ih _
      _ = 2^(32*xs.length) * (w.toNat+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt w.isLt)

private theorem decode_succ (n t : ℕ) :
    decode (n+1) t = BitVec.ofNat 32 (t / 2^(32*n)) :: decode n (t % 2^(32*n)) := by
  simp only [decode, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.add_sub_cancel, Nat.sub_zero]
  refine congrArg (List.cons _) (List.map_congr_left fun k hk => ?_)
  have lt := List.mem_range.mp hk
  -- A suffix word fits entirely below the leading word.
  have fit : 32*(n-1-k)+32 ≤ 32*n := by omega
  change BitVec.ofNat 32 (t / 2^(32*(n-k.succ))) = _
  apply BitVec.eq_of_toNat_eq
  rw [show n-k.succ = n-1-k by omega, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    ← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 fit)]

theorem decode_encode (xs : List W) : decode xs.length (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.length_cons, encode, decode_succ, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (encode_bound xs), Nat.add_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (encode_bound xs), ih]

theorem encode_decode (n t : ℕ) : encode (decode n t) = t % 2^(32*n) := by
  induction n generalizing t with
  | zero => simp [decode, encode, Nat.mod_one]
  | succ n ih =>
    have len : ∀ z, (decode n z).length = n := by intro z; simp [decode]
    rw [decode_succ, encode, len, ih, Nat.mod_mod, BitVec.toNat_ofNat, Nat.mul_succ,
      Nat.pow_add, Nat.mod_mul, Nat.add_comm]

private theorem table_eq_decode (t : ℕ) : table t = decode 10 t := by
  unfold table decode
  refine List.map_congr_left fun k _ => ?_
  rw [show 32*(10-1-k) = 288-32*k by omega]

theorem table_encode (xs : List W) (len : xs.length = 10) : table (encode xs) = xs := by
  rw [table_eq_decode, ← len, decode_encode]

theorem table_onto (xs : List W) (len : xs.length = 10) :
    ∃ t < 2^320, table t = xs :=
  ⟨encode xs, by simpa [len] using encode_bound xs, table_encode xs len⟩

theorem encode_table (t : ℕ) : encode (table t) = t % 2^320 := by
  rw [table_eq_decode]
  exact encode_decode 10 t

end AsIfReal.ReductionBounds

namespace AsIfReal.ReductionProbes

open AsIf.MathCore
open AsIf.BesselJ.Run (mant_word)

theorem bessel_input (x : W) :
    (∃ p : WindowProbes.Probe, p.width = 160 ∧ arg p = x) ↔
      0x41000000 ≤ x.toNat ∧ x.toNat < 0x7f800000 := by
  constructor
  · rintro ⟨p, _, rfl⟩
    obtain ⟨_, _, lo, hi, _⟩ := entry p
    exact ⟨lo, hi⟩
  · rintro ⟨lo, hi⟩
    refine ⟨WindowProbes.forBessel x lo hi, rfl, BitVec.eq_of_toNat_eq ?_⟩
    simp only [arg, field, WindowProbes.forBessel, ite_true, Int.toNat_natCast,
      WindowProbes.mantissa, mant_word, BitVec.toNat_ofNat]
    omega

theorem trig_input (x : W) :
    (∃ p : TrigClass.Probe, arg p.shared = x) ↔
      0x47000000 ≤ x.toNat ∧ x.toNat < 0x7f800000 := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨shape, exp, _, hi, _⟩ := entry p.shared
    have width : p.shared.width = 128 := rfl
    unfold ReductionBounds.Entry at shape
    omega
  · rintro ⟨lo, hi⟩
    let p : TrigClass.Probe := ⟨254 - x.toNat/2^23, (WindowProbes.mantissa x).toNat,
      by omega, by rw [Set.mem_Ico, WindowProbes.mantissa, mant_word]; omega⟩
    refine ⟨p, BitVec.eq_of_toNat_eq ?_⟩
    simp only [arg, field, p, TrigClass.Probe.shared, show ¬ (128 : ℕ) = 160 by decide,
      ite_false, Int.toNat_natCast, WindowProbes.mantissa, mant_word, BitVec.toNat_ofNat]
    omega

end AsIfReal.ReductionProbes
