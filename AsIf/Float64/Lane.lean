import AsIf.Float.TwoSumOverflow

/-!
Connect the bit-vector operations used for binary64 words to the
signed integer grid. Finite results have an exact nearest-even
interpretation. A rounded zero keeps its sign bit in the word, but
the signed integer value forgets that sign.
-/

namespace AsIf.Float64
open Grid Fused EFT

set_option exponentiation.threshold 2200

abbrev F := Format.binary64
abbrev Word := BitVec 64

def finite (w : Word) := w.toNat % F.sign < F.inf
def val (w : Word) := signedVal F w.toNat
def neg (w : Word) := w ^^^ 0x8000000000000000#64

variable {a b : Word}

theorem fits (ha : finite a) : Fits F (val a) := by
  refine ⟨_,ha,?_⟩
  unfold val signedVal
  split <;> simp

theorem read_val (ha : finite a) :
    read F a.toNat = .finite (val a) (decide (F.sign ≤ a.toNat)) :=
  read_finite_eq (f := F) (b := a.toNat) a.isLt ha

private theorem neg_fields (a : Word) :
    (neg a).toNat % F.sign = a.toNat % F.sign ∧
    (F.sign ≤ (neg a).toNat ↔ a.toNat < F.sign) := by
  have hl : a.toNat < 2^64 := a.isLt
  have hr : (neg a).toNat < 2^64 := (neg a).isLt
  have e : (neg a).toNat = a.toNat ^^^ (2^63) := by
    unfold neg
    rw [BitVec.toNat_xor]
    rfl
  constructor
  · change (neg a).toNat % 2^63 = a.toNat % 2^63
    rw [e]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : i < 63
    · simp [hi,show 63 ≠ i by omega]
    · simp [hi]
  · have flip : (neg a).toNat.testBit 63 = !(a.toNat.testBit 63) := by
      rw [e,Nat.testBit_xor,Nat.testBit_two_pow]
      simp
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq] at flip
    change 2^63 ≤ (neg a).toNat ↔ a.toNat < 2^63
    by_cases h : a.toNat < 2^63
    · have hx : a.toNat / 2^63 % 2 ≠ 1 := by omega
      simp [hx] at flip
      omega
    · have hx : a.toNat / 2^63 % 2 = 1 := by omega
      simp [hx] at flip
      omega

theorem neg_val (a : Word) : val (neg a) = -val a := by
  unfold val signedVal
  simp only [(neg_fields a).1,(neg_fields a).2]
  split <;> split <;> omega

theorem finite_neg (ha : finite a) : finite (neg a) := by
  unfold finite
  rw [(neg_fields a).1]
  exact ha

theorem cancel_scale (f : Format) {d : Nat} (hd : 0 < d) (n : Nat) :
    round f d (n*d) = round f 1 n := by
  apply Nat.le_antisymm
  · exact round_mono f hd (by decide) (by rw [Nat.one_mul,Nat.mul_comm]; exact Nat.le_refl _)
  · exact round_mono f (by decide) hd (by rw [Nat.one_mul,Nat.mul_comm]; exact Nat.le_refl _)

def store (x : Int) (z : Bool) : Word :=
  BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 ((Exact.finite x z).scale F.q))

theorem stored (x : Int) (z : Bool) :
    (store x z).toNat = F.pack (negative x z) (round F 1 x.natAbs) := by
  have hp : 0 < (2^F.q : Nat) := Nat.pow_pos (by decide)
  have sign : negative (x * (↑(2^F.q : Nat) : Int)) z = negative x z := by
    change negative (x * (↑(2^1074 : Nat) : Int)) z = _
    unfold negative
    simp only [show x * (↑(2^1074 : Nat) : Int) < 0 ↔ x < 0 by omega,
      show x * (↑(2^1074 : Nat) : Int) = 0 ↔ x = 0 by omega]
  simp only [store,Exact.scale,write,magnitude,BitVec.toNat_ofNat,Int.natAbs_mul,
    Int.natAbs_natCast,sign,cancel_scale F hp]
  apply Nat.mod_eq_of_lt
  have lt : round F 1 x.natAbs < 0x8000000000000000 :=
    Nat.lt_of_le_of_lt (round_correct F (by decide) _).1 F.room
  cases negative x z <;> simp only [Format.pack,↓reduceIte,Bool.false_eq_true]
  · exact Nat.lt_trans lt (by decide)
  · change 9223372036854775808 + round F 1 x.natAbs < 18446744073709551616
    omega


structure Result (x : Int) (w : Word) : Prop where
  iff : finite w ↔ ¬ Overflow F x
  spec : finite w → RN F x (val w)

theorem Result.exact {x : Int} {w : Word} (h : Result x w) (fit : Fits F x) :
    finite w ∧ val w = x := by
  have fin := h.iff.mpr (no_overflow fit)
  exact ⟨fin,(h.spec fin).exact fit⟩

theorem packed_value {x : Int} {z : Bool} {i : Nat} {w : Word}
    (hi : i < F.sign) (enc : w.toNat = F.pack (negative x z) i)
    (hz : x = 0 → value F.n i = 0) :
    value F.n i = (val w).natAbs ∧ (0 ≤ x → 0 ≤ val w) ∧ (x ≤ 0 → val w ≤ 0) := by
  unfold val
  rw [enc,signedVal_pack F _ hi]
  refine ⟨?_,?_,?_⟩
  · split <;> simp
  · intro hx
    split
    · rename_i sign
      simp [negative] at sign
      rw [hz (by omega)]
      omega
    · omega
  · intro hx
    split
    · omega
    · rename_i sign
      simp [negative] at sign
      rw [hz (by omega)]
      omega

theorem store_result (x : Int) (z : Bool) : Result x (store x z) := by
  have le := (round_correct F (by decide : 0 < 1) x.natAbs).1
  have lt := Nat.lt_of_le_of_lt le F.room
  have fin : finite (store x z) ↔ round F 1 x.natAbs < F.inf := by
    unfold finite
    rw [stored,(Format.packed _ lt).1]
  constructor
  · rw [fin,Overflow]
    omega
  intro hw
  obtain ⟨mag,pos,neg⟩ := packed_value lt (stored x z) (by rintro rfl; decide +kernel)
  exact ⟨fin.mp hw,mag,pos,neg⟩

/-- Addition and subtraction of words. -/
def add (a b : Word) : Word := BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000
    (((read F a.toNat).add .nearest (read F b.toNat)).scale F.q))

def sub (a b : Word) : Word := add a (neg b)

theorem add_result (ha : finite a) (hb : finite b) : Result (val a + val b) (add a b) := by
  unfold add
  rw [read_val ha,read_val hb]
  exact store_result _ _

theorem sub_result (ha : finite a) (hb : finite b) : Result (val a - val b) (sub a b) := by
  rw [Int.sub_eq_add_neg,← neg_val]
  exact add_result ha (finite_neg hb)

end AsIf.Float64
