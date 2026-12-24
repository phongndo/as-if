import AsIf.X86.Micro

/-!
`popcount` in the decoder gives the number of bits 1 of a word, which is what POPCNT gives. Its five
steps work on all bytes of the word at once, so the proof takes the word apart into bytes and checks
the 256 values of one byte. `popcount_eval` is about the micro-operations of the decoder themselves.
-/

namespace AsIf.X86.Micro

open AsIf.Machine AsIf.Math64

namespace Popcount

/-- The bits of `p + 256*q` for a byte `p`. -/
theorem testBit_byte {p : Nat} (hp : p < 256) (q i : Nat) :
    (p + 256*q).testBit i = if i < 8 then p.testBit i else q.testBit (i-8) := by
  rw [show p + 256*q = 2^8*q + p by omega, Nat.testBit_two_pow_mul_add _ hp]

/-- A shift to the right by `k`, and a mask that takes from each byte only bits of that byte. -/
theorem mask_byte {p m k : Nat} (q n : Nat) (hp : p < 256) (hk : k ≤ 8) (hm : m < 2^(8-k)) :
    ((p + 256*q) >>> k) &&& (m + 256*n) = ((p >>> k) &&& m) + 256*((q >>> k) &&& n) := by
  have hm' : m < 256 :=
    Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega : 8-k ≤ 8))
  have h : (p >>> k) &&& m < 256 := Nat.lt_of_le_of_lt Nat.and_le_right hm'
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_byte h, testBit_byte hm', Nat.testBit_shiftRight, testBit_byte hp]
  by_cases hi : i < 8
  · by_cases hj : k + i < 8
    · simp [hi, hj, Nat.testBit_and, Nat.testBit_shiftRight]
    · have : m.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, this, Nat.testBit_and]
  · have hj : ¬ k + i < 8 := by omega
    simp [hi, hj, Nat.testBit_and, Nat.testBit_shiftRight, show k + i - 8 = k + (i-8) by omega]

/-- The number of bits 1 among the low `n`. -/
def ones (n x : Nat) : Nat := (List.range n).countP x.testBit

theorem ones_byte {p : Nat} (hp : p < 256) (q n : Nat) :
    ones (8+n) (p + 256*q) = ones 8 p + ones n q := by
  unfold ones
  rw [List.range_add, List.countP_append, List.countP_map]
  congr 1
  · apply List.countP_congr
    intro i hi
    rw [testBit_byte hp, ite_eq_left (List.mem_range.mp hi)]
  · apply List.countP_congr
    intro i _
    simp [testBit_byte hp, show ¬ 8 + i < 8 by omega]

/-- The first three steps on one byte. -/
def pairs (p : Nat) : Nat := p - ((p >>> 1) &&& 0x55)
def fours (p : Nat) : Nat := (pairs p &&& 0x33) + ((pairs p >>> 2) &&& 0x33)
def eight (p : Nat) : Nat := (fours p + fours p / 16) % 16

theorem byte_facts : ∀ p < 256, (p >>> 1) &&& 0x55 ≤ p ∧ pairs p < 256 ∧ fours p % 16 ≤ 4 ∧
    fours p / 16 ≤ 4 ∧ eight p = ones 8 p ∧ ones 8 p ≤ 8 := by decide +kernel

/-- The three steps on `p + 256*q`, where `p` is a byte. `q` is a word of fewer bytes, for which the
masks are `m`, `n` and `l`. -/
theorem pairs_byte {p : Nat} (q m : Nat) (hp : p < 256) (hq : (q >>> 1) &&& m ≤ q) :
    (p + 256*q) - (((p + 256*q) >>> 1) &&& (0x55 + 256*m)) =
      pairs p + 256*(q - ((q >>> 1) &&& m)) := by
  rw [mask_byte q m hp (by decide) (by decide)]
  have := (byte_facts p hp).1
  unfold pairs
  omega

theorem fours_byte {p : Nat} (q m : Nat) (hp : p < 256) :
    ((pairs p + 256*q) &&& (0x33 + 256*m)) + (((pairs p + 256*q) >>> 2) &&& (0x33 + 256*m)) =
      fours p + 256*((q &&& m) + ((q >>> 2) &&& m)) := by
  have h := (byte_facts p hp).2.1
  have z := mask_byte (k := 0) (m := 0x33) q m h (by decide) (by decide)
  simp only [Nat.shiftRight_zero] at z
  rw [mask_byte q m h (by decide) (by decide), z]
  unfold fours
  omega

theorem eight_byte {p : Nat} (q m : Nat) (hp : p < 256) (hq : q % 16 ≤ 4) :
    ((fours p + 256*q) + ((fours p + 256*q) >>> 4)) &&& (0x0f + 256*m) =
      eight p + 256*((q + (q >>> 4)) &&& m) := by
  obtain ⟨-, -, h1, h2, -, -⟩ := byte_facts p hp
  have e : (fours p + 256*q) + ((fours p + 256*q) >>> 4) =
      (fours p + fours p / 16 + 16*(q % 16)) + 256*(q + (q >>> 4)) := by
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  have z := mask_byte (k := 0) (p := fours p + fours p / 16 + 16*(q % 16)) (m := 0x0f)
    (q + (q >>> 4)) m (by omega) (by decide) (by decide)
  simp only [Nat.shiftRight_zero] at z
  have z' (n : Nat) : n &&& 0x0f = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
  rw [e, z, z']
  unfold eight
  omega

/-- Eight bytes as a word, each one the value of `f`. -/
def word (b : Nat → Nat) (f : Nat → Nat) : Nat :=
  f (b 0) + 256*(f (b 1) + 256*(f (b 2) + 256*(f (b 3) + 256*(f (b 4) + 256*(f (b 5) +
    256*(f (b 6) + 256*(f (b 7) + 256*0)))))))

/-- A mask with the same byte `m` eight times. -/
theorem same_bytes (b : Nat → Nat) (m : Nat) : word b (fun _ => m) = m * 0x0101010101010101 := by
  simp only [word]
  omega

theorem le_half (x m : Nat) : (x >>> 1) &&& m ≤ x :=
  Nat.le_trans Nat.and_le_left (Nat.shiftRight_le x 1)

/-- What the bytes are after each step. -/
theorem step_pairs {b : Nat → Nat} (h : ∀ i, b i < 256) :
    word b id - ((word b id >>> 1) &&& word b fun _ => 0x55) = word b pairs := by
  unfold word
  dsimp only [id]
  rw [pairs_byte _ _ (h 0) (le_half _ _), pairs_byte _ _ (h 1) (le_half _ _),
    pairs_byte _ _ (h 2) (le_half _ _), pairs_byte _ _ (h 3) (le_half _ _),
    pairs_byte _ _ (h 4) (le_half _ _), pairs_byte _ _ (h 5) (le_half _ _),
    pairs_byte _ _ (h 6) (le_half _ _), pairs_byte _ _ (h 7) (le_half _ _)]
  simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.sub_zero]

theorem step_fours {b : Nat → Nat} (h : ∀ i, b i < 256) :
    (word b pairs &&& word b fun _ => 0x33) + ((word b pairs >>> 2) &&& word b fun _ => 0x33) =
      word b fours := by
  unfold word
  rw [fours_byte _ _ (h 0), fours_byte _ _ (h 1), fours_byte _ _ (h 2), fours_byte _ _ (h 3),
    fours_byte _ _ (h 4), fours_byte _ _ (h 5), fours_byte _ _ (h 6), fours_byte _ _ (h 7)]
  simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.add_zero]

theorem step_eight {b : Nat → Nat} (h : ∀ i, b i < 256) :
    (word b fours + (word b fours >>> 4)) &&& (word b fun _ => 0x0f) = word b eight := by
  have low (i q : Nat) : (fours (b i) + 256*q) % 16 ≤ 4 := by
    have := (byte_facts (b i) (h i)).2.2.1
    omega
  unfold word
  rw [eight_byte _ _ (h 0) (low _ _), eight_byte _ _ (h 1) (low _ _),
    eight_byte _ _ (h 2) (low _ _), eight_byte _ _ (h 3) (low _ _),
    eight_byte _ _ (h 4) (low _ _), eight_byte _ _ (h 5) (low _ _),
    eight_byte _ _ (h 6) (low _ _), eight_byte _ _ (h 7) (by decide)]
  simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.add_zero]

theorem steps {b : Nat → Nat} (h : ∀ i, b i < 256) :
    word b id - ((word b id >>> 1) &&& 0x5555555555555555) = word b pairs ∧
    (word b pairs &&& 0x3333333333333333) + ((word b pairs >>> 2) &&& 0x3333333333333333) =
      word b fours ∧
    (word b fours + (word b fours >>> 4)) &&& 0x0f0f0f0f0f0f0f0f = word b eight := by
  have s := step_pairs h
  have t := step_fours h
  have u := step_eight h
  rw [same_bytes] at s t u
  exact ⟨s, t, u⟩

/-- The product with 0x0101010101010101 has the sum of eight small bytes in its highest byte: the
other bytes are sums of fewer of them, and the rest is above 64 bits. -/
theorem sum_eight (a b c d e f g h : Nat) (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) (hd : d ≤ 8)
    (he : e ≤ 8) (hf : f ≤ 8) (hg : g ≤ 8) (hh : h ≤ 8) :
    (a + 256*(b + 256*(c + 256*(d + 256*(e + 256*(f + 256*(g + 256*h))))))) *
      0x0101010101010101 % 2^64 / 2^56 = a+b+c+d+e+f+g+h := by
  let low := a + 256*((a+b) + 256*((a+b+c) + 256*((a+b+c+d) + 256*((a+b+c+d+e) +
    256*((a+b+c+d+e+f) + 256*(a+b+c+d+e+f+g))))))
  let high := (b+c+d+e+f+g+h) + 256*((c+d+e+f+g+h) + 256*((d+e+f+g+h) + 256*((e+f+g+h) +
    256*((f+g+h) + 256*((g+h) + 256*h)))))
  have p : (a + 256*(b + 256*(c + 256*(d + 256*(e + 256*(f + 256*(g + 256*h))))))) *
      0x0101010101010101 = 2^64 * high + (2^56 * (a+b+c+d+e+f+g+h) + low) := by
    simp only [low, high]
    omega
  have r : low < 2^56 := by
    simp only [low]
    omega
  rw [p, Nat.mul_add_mod]
  clear p
  generalize low = l at *
  omega

theorem sum_bytes {b : Nat → Nat} (h : ∀ i, b i < 256) :
    word b eight * 0x0101010101010101 % 2^64 / 2^56 = ones 64 (word b id) := by
  have e (i : Nat) : eight (b i) = ones 8 (b i) := (byte_facts (b i) (h i)).2.2.2.2.1
  have l (i : Nat) : eight (b i) ≤ 8 := e i ▸ (byte_facts (b i) (h i)).2.2.2.2.2
  have s := sum_eight _ _ _ _ _ _ _ _ (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7)
  refine (show _ = _ by simp only [word, Nat.mul_zero, Nat.add_zero]).trans (s.trans ?_)
  rw [show (64 : Nat) = 8+(8+(8+(8+(8+(8+(8+(8+0))))))) from rfl]
  simp only [word, id]
  rw [ones_byte (h 0), ones_byte (h 1), ones_byte (h 2), ones_byte (h 3), ones_byte (h 4),
    ones_byte (h 5), ones_byte (h 6), ones_byte (h 7), show ones 0 0 = 0 from rfl]
  simp only [e, Nat.add_zero, Nat.add_assoc]

end Popcount

open Popcount in
/-- The formulas of the five steps give the number of bits 1. For 32 bits the upper half is zero. -/
theorem popcount_word (x : W64) :
    let a := x - ((x >>> 1) &&& 0x5555555555555555#64)
    let b := (a &&& 0x3333333333333333#64) + ((a >>> 2) &&& 0x3333333333333333#64)
    let c := (b + (b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f#64
    (c * 0x0101010101010101#64) >>> 56 = BitVec.ofNat 64 ((List.range 64).countP x.getLsbD) := by
  let v (i : Nat) : Nat := x.toNat / 256^i % 256
  have hv (i : Nat) : v i < 256 := Nat.mod_lt _ (by decide)
  have hx : x.toNat = word v id := by
    have := x.isLt
    simp only [word, v, id]
    omega
  obtain ⟨s1, s2, s3⟩ := steps hv
  have lt (f : Nat → Nat) (hf : ∀ i, f (v i) < 256) : word v f < 2^64 := by
    have := hf 0; have := hf 1; have := hf 2; have := hf 3
    have := hf 4; have := hf 5; have := hf 6; have := hf 7
    unfold word
    omega
  have facts (i : Nat) := byte_facts (v i) (hv i)
  have hf : word v fours < 2^64 := lt _ fun i => by have := facts i; omega
  have hf4 : word v fours + word v fours >>> 4 < 2^64 := by
    have := facts 0; have := facts 1; have := facts 2; have := facts 3
    have := facts 4; have := facts 5; have := facts 6; have := facts 7
    simp only [Nat.shiftRight_eq_div_pow]
    unfold word
    omega
  intro a b c
  have ha : a.toNat = word v pairs := by
    have l : ((x >>> 1) &&& 0x5555555555555555#64).toNat ≤ x.toNat := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
      exact Nat.le_trans Nat.and_le_left (Nat.shiftRight_le _ 1)
    rw [BitVec.toNat_sub_of_le l, BitVec.toNat_and, BitVec.toNat_ushiftRight, hx, ← s1]
    rfl
  have hb : b.toNat = word v fours := by
    rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight, ha]
    exact (congrArg (· % 2^64) s2).trans (Nat.mod_eq_of_lt hf)
  have hc : c.toNat = word v eight := by
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ushiftRight, hb, Nat.mod_eq_of_lt hf4]
    exact s3
  have hn : (List.range 64).countP x.getLsbD = ones 64 (word v id) := by rw [← hx]; rfl
  have h := sum_bytes hv
  have l : word v eight * 0x0101010101010101 % 2^64 / 2^56 < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  have r : (BitVec.ofNat 64 (ones 64 (word v id))).toNat = ones 64 (word v id) := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (h ▸ l)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hc, hn, r, Nat.shiftRight_eq_div_pow]
  exact h

/-- The micro-operations `popcount e` put the number of bits 1 of `e` into `t0` and change nothing
else. -/
theorem popcount_eval (E : Env) (s : State) (e : Exp) :
    execAll E (popcount e) s =
      some (s.put t0 (BitVec.ofNat 64 ((List.range 64).countP (e.eval E s).getLsbD))) := by
  have twice (a b : W64) : (s.put t0 a).put t0 b = s.put t0 b := by
    simp only [State.put]
    congr 1
    funext r
    cases Nat.beq r t0 <;> rfl
  have set (v : W64) (f : Exp) (l : List Micro) : execAll E (.set t0 f :: l) (s.put t0 v) =
      execAll E l (s.put t0 (f.eval E (s.put t0 v))) := by
    rw [← twice v (f.eval E (s.put t0 v))]
    rfl
  rw [← popcount_word]
  unfold popcount
  rw [show execAll E (.set t0 e :: _) s = execAll E _ (s.put t0 (e.eval E s)) from rfl,
    set, set, set, set]
  rfl

end AsIf.X86.Micro
