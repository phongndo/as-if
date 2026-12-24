import AsIf.Machine.Word
import AsIf.Float64.Codes

/-!
Bounds for the words that a program computes, by interval arithmetic that the kernel evaluates.
`Un.range`, `Bi.range` and `Tr.range` take what is known about the operands (`Abs`) and give what is
known about the result. An interval of binary64 numbers has signed codes as its ends, so it says
that a word is no NaN, and if both ends are finite, that it is no infinity.

The ends of a result come from exact integers. The codes next to them are guessed and then compared,
so nothing depends on the guess.
-/

namespace AsIf.Machine

open AsIf.Math64 Grid Format

set_option exponentiation.threshold 4000

/-! ### Codes with a sign -/

namespace Range

/-- The code without the sign, negative for a negative number. Both zeros have the key 0. -/
def key (w : W64) : Int :=
  cond (Nat.ble (2^63) w.toNat) (-((w.toNat % 2^63 : Nat) : Int)) ((w.toNat % 2^63 : Nat) : Int)

/-- The number with the code `i`, in units of `2^-1074`. -/
def mag (i : Nat) : Nat :=
  cond (Nat.beq (i / 2^52) 0) i ((2^52 + i % 2^52) * 2^(i / 2^52 - 1))

/-- The number with the key `k`. -/
def num : Int → Int
  | .ofNat n => .ofNat (mag n)
  | .negSucc n => .neg (.ofNat (mag (n+1)))

/-- The key of the infinity. -/
def top : Int := 0x7ff0000000000000

theorem mag_eq (i : Nat) : mag i = value Float64.F.n i := by
  unfold mag value spacing
  change _ = ((if i / 2^52 = 0 then 0 else 2^52) + i % 2^52) * 2^(i / 2^52 - 1)
  cases h : Nat.beq (i / 2^52) 0 with
  | true =>
    have h := Nat.eq_of_beq_eq_true h
    have := Nat.div_add_mod i (2^52)
    rw [h] at this ⊢
    simp only [Bool.cond_true, ↓reduceIte]
    omega
  | false =>
    have h := Nat.ne_of_beq_eq_false h
    simp only [h, Bool.cond_false, ↓reduceIte]

theorem mag_lt {i j : Nat} (h : i < j) : mag i < mag j := by
  rw [mag_eq, mag_eq]
  exact increasing Float64.F.nt h

theorem mag_zero : mag 0 = 0 := by decide +kernel

theorem num_eq (k : Int) : num k = if k < 0 then -(mag k.natAbs : Int) else mag k.natAbs := by
  cases k with
  | ofNat n => rfl
  | negSucc n => rw [ite_eq_left (Int.negSucc_lt_zero n)]; rfl

theorem num_nat (n : Nat) : num n = mag n := rfl

theorem num_neg (k : Int) : num (-k) = -num k := by
  rcases Int.lt_trichotomy k 0 with h | rfl | h
  · rw [num_eq, num_eq, ite_eq_right (by omega), ite_eq_left h, Int.natAbs_neg, Int.neg_neg]
  · decide +kernel
  · rw [num_eq, num_eq, ite_eq_left (by omega), ite_eq_right (by omega), Int.natAbs_neg]

theorem num_lt {k l : Int} (h : k < l) : num k < num l := by
  have pos {n : Nat} (h : 0 < n) : 0 < mag n := by
    have := mag_lt h
    rwa [mag_zero] at this
  rw [num_eq, num_eq]
  split <;> split
  · have := mag_lt (show l.natAbs < k.natAbs by omega)
    omega
  · have := pos (show 0 < k.natAbs by omega)
    omega
  · omega
  · have := mag_lt (show k.natAbs < l.natAbs by omega)
    omega

theorem num_le {k l : Int} : num k ≤ num l ↔ k ≤ l := by
  constructor
  · intro h
    exact Int.not_lt.mp fun g => by have := num_lt g; omega
  · intro h
    rcases Int.lt_or_eq_of_le h with g | rfl
    · exact Int.le_of_lt (num_lt g)
    · exact Int.le_refl _

variable {w : W64}

theorem key_eq (w : W64) : key w = if 2^63 ≤ w.toNat then -((w.toNat % 2^63 : Nat) : Int)
    else ((w.toNat % 2^63 : Nat) : Int) := by
  unfold key
  cases h : Nat.ble (2^63) w.toNat with
  | true => rw [ite_eq_left (Nat.ble_eq.mp h)]; rfl
  | false => rw [ite_eq_right (fun g => by rw [Nat.ble_eq.mpr g] at h; cases h)]; rfl

theorem key_abs (w : W64) : (key w).natAbs = w.toNat % 2^63 := by
  rw [key_eq]; split <;> omega

theorem val_key (w : W64) : Float64.val w = num (key w) := by
  unfold Float64.val EFT.signedVal
  change (if 2^63 ≤ w.toNat then -(value Float64.F.n (w.toNat % 2^63) : Int)
    else (value Float64.F.n (w.toNat % 2^63) : Int)) = _
  rw [← mag_eq, key_eq]
  split
  · rw [num_neg]; rfl
  · rfl

/-- No NaN is the same as a key between those of the infinities. -/
theorem nan_iff : isNaN64 w = false ↔ -top ≤ key w ∧ key w ≤ top := by
  have := key_abs w
  unfold isNaN64
  rw [decide_eq_false_iff_not]
  change ¬ 0x7ff0000000000000 < w.toNat % 2^63 ↔ -0x7ff0000000000000 ≤ _ ∧ _ ≤ 0x7ff0000000000000
  omega

theorem finite_iff : Float64.finite w ↔ -top < key w ∧ key w < top := by
  have := key_abs w
  change w.toNat % 2^63 < 0x7ff0000000000000 ↔
    (-0x7ff0000000000000 : Int) < key w ∧ key w < (0x7ff0000000000000 : Int)
  omega

theorem key_pack {s : Bool} {m : Nat} (h : w.toNat = Float64.F.pack s m) (hm : m ≤ Float64.F.inf) :
    key w = if s then -(m : Int) else m := by
  change m ≤ 0x7ff0000000000000 at hm
  have e : w.toNat = if s then 2^63 + m else m := h
  rw [key_eq]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at e ⊢ <;> rw [e] <;> split <;> omega

/-! ### One rounding -/

/-- `w` is the number `z/d`, in units of `2^-1074`, after one rounding. -/
def Rounds (z : Int) (d : Nat) (w : W64) : Prop :=
  0 < d ∧ ∃ s, w.toNat = Float64.F.pack (Fused.negative z s) (round Float64.F d z.natAbs)

theorem round_ge {d n i : Nat} (hd : 0 < d) (hi : i ≤ 0x7ff0000000000000) (h : mag i * d ≤ n) :
    i ≤ round Float64.F d n := by
  rw [← round_exact Float64.F hd hi, ← mag_eq]
  exact round_mono _ hd hd (Nat.mul_le_mul_left _ (by rwa [Nat.mul_comm]))

theorem round_le {d n i : Nat} (hd : 0 < d) (hi : i ≤ 0x7ff0000000000000) (h : n ≤ mag i * d) :
    round Float64.F d n ≤ i := by
  rw [← round_exact Float64.F hd hi, ← mag_eq]
  exact round_mono _ hd hd (Nat.mul_le_mul_left _ (by rwa [Nat.mul_comm d]))

theorem Rounds.low {z : Int} {d : Nat} (h : Rounds z d w) {k : Int} (hk : k ≤ top)
    (le : num k * d ≤ z) : k ≤ key w := by
  obtain ⟨hd, s, h⟩ := h
  have b := (round_correct Float64.F hd z.natAbs).1
  rw [key_pack h b]
  rw [num_eq] at le
  change k ≤ 0x7ff0000000000000 at hk
  by_cases k0 : k < 0
  · rw [ite_eq_left k0, Int.neg_mul, ← Int.natCast_mul] at le
    have := round_le (n := z.natAbs) hd (i := k.natAbs)
    split
    · rename_i neg
      by_cases big : k.natAbs ≤ 0x7ff0000000000000
      · by_cases z0 : z < 0
        · have := this big (by omega)
          omega
        · simp only [Fused.negative, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at neg
          have := this big (by omega)
          omega
      · change _ ≤ 0x7ff0000000000000 at b
        omega
    · omega
  · rw [ite_eq_right k0, ← Int.natCast_mul] at le
    have := round_ge (n := z.natAbs) hd (i := k.natAbs) (by omega) (by omega)
    split
    · rename_i neg
      simp only [Fused.negative, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at neg
      have z0 : z = 0 := by omega
      subst z0
      have := round_le (n := 0) (i := 0) hd (by decide) (Nat.zero_le _)
      simp only [Int.natAbs_zero] at *
      omega
    · omega

theorem Rounds.high {z : Int} {d : Nat} (h : Rounds z d w) {k : Int} (hk : -top ≤ k)
    (le : z ≤ num k * d) : key w ≤ k := by
  obtain ⟨hd, s, h⟩ := h
  have b := (round_correct Float64.F hd z.natAbs).1
  rw [key_pack h b]
  rw [num_eq] at le
  change -0x7ff0000000000000 ≤ k at hk
  change _ ≤ 0x7ff0000000000000 at b
  by_cases k0 : k < 0
  · rw [ite_eq_left k0, Int.neg_mul, ← Int.natCast_mul] at le
    have := round_ge (n := z.natAbs) hd (i := k.natAbs) (by omega) (by omega)
    split
    · omega
    · rename_i neg
      simp only [Fused.negative, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at neg
      have z0 : z = 0 := by omega
      subst z0
      have := round_le (n := 0) (i := 0) hd (by decide) (Nat.zero_le _)
      simp only [Int.natAbs_zero] at *
      omega
  · rw [ite_eq_right k0, ← Int.natCast_mul] at le
    split
    · omega
    · rename_i neg
      simp only [Fused.negative, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at neg
      by_cases big : k.natAbs ≤ 0x7ff0000000000000
      · have := round_le (n := z.natAbs) hd big (by omega)
        omega
      · omega

theorem Rounds.nan {z : Int} {d : Nat} (h : Rounds z d w) : -top ≤ key w ∧ key w ≤ top := by
  obtain ⟨hd, s, h⟩ := h
  have b := (round_correct Float64.F hd z.natAbs).1
  rw [key_pack h b]
  change _ ≤ 0x7ff0000000000000 at b
  change -0x7ff0000000000000 ≤ _ ∧ _ ≤ 0x7ff0000000000000
  split <;> omega

/-! ### Operations as roundings -/

theorem store_rounds (x : Int) (z : Bool) : Rounds x 1 (Float64.store x z) :=
  ⟨by decide, z, Float64.stored x z⟩

theorem write_rounds (x : Int) (z : Bool) : Rounds x (2^1074)
    (BitVec.ofNat 64 (Fused.write Float64.F .nearest 0x7ff8000000000000 (.finite x z))) :=
  ⟨Nat.pow_pos (by decide), z, Float64.write_code x z⟩

variable {a b c : W64}

theorem dadd_rounds (ha : Float64.finite a) (hb : Float64.finite b) :
    Rounds (Float64.val a + Float64.val b) 1 (dadd a b) := by
  unfold dadd Float64.add
  rw [Float64.read_val ha, Float64.read_val hb]
  exact store_rounds _ _

theorem dsub_rounds (ha : Float64.finite a) (hb : Float64.finite b) :
    Rounds (Float64.val a - Float64.val b) 1 (dsub a b) := by
  rw [Int.sub_eq_add_neg, ← Float64.neg_val]
  exact dadd_rounds ha (Float64.finite_neg hb)

theorem dmul_rounds (ha : Float64.finite a) (hb : Float64.finite b) :
    Rounds (Float64.val a * Float64.val b) (2^1074) (dmul a b) := by
  unfold dmul Float64.mul
  rw [Float64.read_val ha, Float64.read_val hb]
  exact write_rounds _ _

theorem dfma_rounds (ha : Float64.finite a) (hb : Float64.finite b) (hc : Float64.finite c) :
    Rounds (Float64.val a * Float64.val b + Float64.val c * (2^1074 : Nat)) (2^1074)
      (dfma a b c) := by
  unfold dfma Float64.fused
  rw [Float64.read_val ha, Float64.read_val hb, Float64.read_val hc]
  exact write_rounds _ _

theorem ddiv_rounds (ha : Float64.finite a) (hb : Float64.finite b) (pos : 0 < Float64.val b) :
    Rounds (Float64.val a * (2^1074 : Nat)) (Float64.val b).toNat (ddiv a b) := by
  have sb : ¬ 2^63 ≤ b.toNat := fun h => by
    unfold Float64.val EFT.signedVal at pos
    rw [show Float64.F.sign = 2^63 from rfl, ite_eq_left h] at pos
    omega
  have eb : (Float64.val b).toNat = value Float64.F.n (b.toNat % Float64.F.sign) := by
    unfold Float64.val EFT.signedVal
    rw [show Float64.F.sign = 2^63 from rfl, ite_eq_right sb]
    exact Int.toNat_natCast _
  have ea : (Float64.val a * ((2^1074 : Nat) : Int)).natAbs =
      value Float64.F.n (a.toNat % Float64.F.sign) * 2^Float64.F.q := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    congr 1
    unfold Float64.val EFT.signedVal
    dsimp only
    split <;> omega
  obtain ⟨h, p⟩ := Float64.div_code ha hb (by omega)
  refine ⟨by omega, decide (2^63 ≤ a.toNat), ?_⟩
  rw [eb, ea]
  refine h.trans ?_
  have f : decide (Float64.F.sign ≤ b.toNat) = false := decide_eq_false sb
  rw [f, Bool.xor_false]
  congr 1
  have e : Float64.val a = if 2^63 ≤ a.toNat then -(value Float64.F.n (a.toNat % 2^63) : Int)
      else (value Float64.F.n (a.toNat % 2^63) : Int) := rfl
  have pp : (0 : Int) < (2^1074 : Nat) := by decide +kernel
  generalize ((2^1074 : Nat) : Int) = S at pp
  have sg : ∀ v : Int, (v * S < 0 ↔ v < 0) ∧ (v * S = 0 ↔ v = 0) := fun v => by
    refine ⟨⟨fun h => Int.not_le.mp fun g => ?_, fun h => Int.mul_neg_of_neg_of_pos h pp⟩, ?_⟩
    · have := Int.mul_nonneg g (Int.le_of_lt pp)
      omega
    · rw [Int.mul_eq_zero]
      omega
  unfold Fused.negative
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sg]
  change 2^63 ≤ a.toNat ↔ _
  split at e <;> omega

/-- The conversion of an integer, and the functions that round to one. -/
theorem integer_rounds (n : Int) (z : Bool) : Rounds (n * 2^1074) 1 (dofInteger n z) :=
  store_rounds _ _

theorem dintegral_rounds {f : Int → Int} (ha : Float64.finite a) :
    Rounds (f (Float64.val a) * 2^1074) 1 (dintegral f a) := by
  unfold dintegral
  have ha : a.toNat % binary64.sign < binary64.inf := ha
  rw [ite_eq_left ha]
  exact integer_rounds _ _

/-! ### Arithmetic for the kernel

Every number is reduced to a literal before it is used again. -/

def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | n+1 => f (Nat.succ n)

def forceInt {α : Type} (n : Int) (f : Int → α) : α :=
  match n with
  | .ofNat n => force n fun n => f (.ofNat n)
  | .negSucc n => force n fun n => f (.negSucc n)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

theorem forceInt_eq {α : Type} (n : Int) (f : Int → α) : forceInt n f = f n := by
  cases n <;> simp only [forceInt, force_eq]

def leb : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

theorem leb_iff {a b : Int} : leb a b = true ↔ a ≤ b := by
  cases a <;> cases b <;>
    simp only [leb, Nat.ble_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true,
      true_iff, false_iff] <;> omega

theorem leb_not {a b : Int} : leb a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, leb_iff]; omega

theorem ble_not {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq]; omega

def least (a b : Int) : Int := cond (leb a b) a b
def most (a b : Int) : Int := cond (leb a b) b a

theorem least_le (a b : Int) : least a b ≤ a ∧ least a b ≤ b := by
  unfold least
  cases h : leb a b with
  | true => exact ⟨Int.le_refl _, leb_iff.mp h⟩
  | false => exact ⟨Int.le_of_lt (leb_not.mp h), Int.le_refl _⟩

theorem le_most (a b : Int) : a ≤ most a b ∧ b ≤ most a b := by
  unfold most
  cases h : leb a b with
  | true => exact ⟨leb_iff.mp h, Int.le_refl _⟩
  | false => exact ⟨Int.le_refl _, Int.le_of_lt (leb_not.mp h)⟩

theorem most_le {a b c : Int} (ha : a ≤ c) (hb : b ≤ c) : most a b ≤ c := by
  unfold most
  cases leb a b
  · exact ha
  · exact hb

/-! ### The code next to a number -/

/-- The largest code of a number that is at most `n`. Nothing depends on this. -/
def below (n : Nat) : Nat :=
  force n fun n => force n.log2 fun l =>
    cond (Nat.blt l 52) n
      (cond (Nat.blt 2097 l) 0x7ff0000000000000 ((l - 51) * 2^52 + n / 2^(l-52) % 2^52))

/-- The same from above. -/
def above (n : Nat) : Nat :=
  force n fun n => force (below n) fun c =>
    cond (Nat.ble n (mag c) || Nat.ble 0x7ff0000000000000 c) c (c+1)

/-- A key whose number may be just below `z/d` and `z/e`, for `d ≤ e`. -/
def guess (z : Int) (d e : Nat) : Int :=
  match z with
  | .ofNat n => .ofNat (below (n / e))
  | .negSucc n => .neg (.ofNat (above ((n + d) / d)))

/-- A key whose number is at most `z/d` and `z/e`. -/
def low (z : Int) (d e : Nat) : Int :=
  forceInt z fun z => forceInt (guess z d e) fun k =>
  cond (leb (-top) k && leb k top && leb (num k * d) z && leb (num k * e) z) k (-top)

/-- A key whose number is at least `z/d` and `z/e`. -/
def high (z : Int) (d e : Nat) : Int := -low (-z) d e

theorem low_spec (z : Int) (d e : Nat) : (-top ≤ low z d e ∧ low z d e ≤ top) ∧
    (low z d e = -top ∨ num (low z d e) * d ≤ z ∧ num (low z d e) * e ≤ z) := by
  unfold low
  rw [forceInt_eq, forceInt_eq]
  generalize guess z d e = k
  cases h : (leb (-top) k && leb k top && leb (num k * d) z && leb (num k * e) z) with
  | true =>
    simp only [Bool.and_eq_true, leb_iff] at h
    exact ⟨⟨h.1.1.1, h.1.1.2⟩, .inr ⟨h.1.2, h.2⟩⟩
  | false => exact ⟨by rw [Bool.cond_false]; decide, .inl rfl⟩

theorem linear {x z : Int} {d e m : Nat} (h1 : x * d ≤ z) (h2 : x * e ≤ z) (hd : d ≤ m)
    (he : m ≤ e) : x * m ≤ z := by
  rcases Int.le_total 0 x with h | h
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr he) h) h2
  · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left h (Int.ofNat_le.mpr hd)) h1

theorem low_key {z z0 : Int} {d e m : Nat} (h : Rounds z m w) (le : z0 ≤ z) (hd : d ≤ m)
    (he : m ≤ e) : low z0 d e ≤ key w := by
  obtain ⟨⟨_, t⟩, h' | ⟨h1, h2⟩⟩ := low_spec z0 d e
  · rw [h']; exact h.nan.1
  · exact h.low t (Int.le_trans (linear h1 h2 hd he) le)

theorem high_key {z z1 : Int} {d e m : Nat} (h : Rounds z m w) (le : z ≤ z1) (hd : d ≤ m)
    (he : m ≤ e) : key w ≤ high z1 d e := by
  unfold high
  obtain ⟨⟨_, t⟩, h' | ⟨h1, h2⟩⟩ := low_spec (-z1) d e
  · rw [h', Int.neg_neg]; exact h.nan.2
  · refine h.high (by omega) ?_
    rw [num_neg, Int.neg_mul]
    have := linear h1 h2 hd he
    omega

/-! ### What is known about a word -/

/-- An interval for a word or for its lower half. -/
inductive Abs where
  | any
  /-- The integer `z` modulo `2^64`, for some `a ≤ z ≤ b`. -/
  | word (a b : Int)
  /-- The integer `z * 2^c` modulo `2^64`, for some `a ≤ z ≤ b`. -/
  | step (c : Nat) (a b : Int)
  /-- The lower half is the integer `z` modulo `2^32`, for some `a ≤ z ≤ b`. -/
  | half (a b : Int)
  /-- No NaN, and the key is between `a` and `b`. -/
  | num (a b : Int)
  /-- The lower half is a binary32 number or an infinity. -/
  | single
  deriving DecidableEq, Repr

def Abs.Has : Abs → W64 → Prop
  | .any, _ => True
  | .word a b, w => ∃ z, a ≤ z ∧ z ≤ b ∧ w = BitVec.ofInt 64 z
  | .step c a b, w => ∃ z, a ≤ z ∧ z ≤ b ∧ w = BitVec.ofInt 64 (z * 2^c)
  | .half a b, w => ∃ z, a ≤ z ∧ z ≤ b ∧ lo w = BitVec.ofInt 32 z
  | .num a b, w => isNaN64 w = false ∧ a ≤ key w ∧ key w ≤ b
  | .single, w => isNaN32 (lo w) = false

/-- `z/m` for `z0 ≤ z ≤ z1` and `d ≤ m ≤ e`, rounded. -/
def box (z0 z1 : Int) (d e : Nat) : Abs :=
  forceInt (low z0 d e) fun a => forceInt (high z1 d e) fun b => .num a b

theorem box_has {z z0 z1 : Int} {d e m : Nat} (h : Rounds z m w) (h0 : z0 ≤ z) (h1 : z ≤ z1)
    (hd : d ≤ m) (he : m ≤ e) : (box z0 z1 d e).Has w := by
  unfold box
  rw [forceInt_eq, forceInt_eq]
  exact ⟨nan_iff.mpr h.nan, low_key h h0 hd he, high_key h h1 hd he⟩

/-- An interval of integers, for the word (`full`) or for its lower half. -/
structure Ints where
  full : Bool
  a : Int
  b : Int

def Ints.Has (v : Ints) (w : W64) : Prop :=
  ∃ z, v.a ≤ z ∧ z ≤ v.b ∧ (v.full = true → w = BitVec.ofInt 64 z) ∧ lo w = BitVec.ofInt 32 z

def Ints.abs (v : Ints) : Abs :=
  forceInt v.a fun a => forceInt v.b fun b => cond v.full (.word a b) (.half a b)

def Abs.ints : Abs → Ints
  | .word a b => ⟨true, a, b⟩
  | .step c a b => ⟨true, a * 2^c, b * 2^c⟩
  | .half a b => ⟨false, a, b⟩
  | .num a b => cond (leb a 0) ⟨true, 0, 2^64-1⟩ ⟨true, a, b⟩
  | .any | .single => ⟨true, 0, 2^64-1⟩

theorem lo_ofInt (z : Int) : lo (BitVec.ofInt 64 z) = BitVec.ofInt 32 z := by
  unfold lo
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem ofInt_toNat (w : W64) : w = BitVec.ofInt 64 w.toNat := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Ints.Has.of_full {a b z : Int} (h0 : a ≤ z) (h1 : z ≤ b) (h : w = BitVec.ofInt 64 z) :
    (Ints.mk true a b).Has w :=
  ⟨z, h0, h1, fun _ => h, by rw [h, lo_ofInt]⟩

theorem Ints.Has.of_any (w : W64) : (Ints.mk true 0 (2^64-1)).Has w :=
  .of_full (z := w.toNat) (by omega) (by have := w.isLt; omega) (ofInt_toNat w)

theorem Ints.abs_has {v : Ints} (h : v.Has w) : v.abs.Has w := by
  obtain ⟨z, h0, h1, f, l⟩ := h
  unfold Ints.abs
  rw [forceInt_eq, forceInt_eq]
  cases e : v.full with
  | true => exact ⟨z, h0, h1, f e⟩
  | false => exact ⟨z, h0, h1, l⟩

theorem Abs.Has.ints {A : Abs} (h : A.Has w) : A.ints.Has w := by
  cases A with
  | word a b => obtain ⟨z, h0, h1, h⟩ := h; exact .of_full h0 h1 h
  | step c a b =>
    obtain ⟨z, h0, h1, h⟩ := h
    have p : (0:Int) ≤ 2^c := Int.pow_nonneg (by decide)
    exact .of_full (Int.mul_le_mul_of_nonneg_right h0 p) (Int.mul_le_mul_of_nonneg_right h1 p) h
  | half a b => obtain ⟨z, h0, h1, h⟩ := h; exact ⟨z, h0, h1, nofun, h⟩
  | num a b =>
    unfold Abs.ints
    dsimp only
    cases e : leb a 0 with
    | true => exact .of_any w
    | false =>
      have p := leb_not.mp e
      obtain ⟨_, h0, h1⟩ := h
      have k := key_eq w
      refine .of_full h0 h1 ?_
      rw [show key w = w.toNat by have := w.isLt; split at k <;> omega]
      exact ofInt_toNat w
  | any | single => exact .of_any w

/-- Bounds for the low `k` bits as a natural number. -/
def Ints.nats (v : Ints) (k : Nat) : Nat × Nat :=
  force (2^k) fun m => cond ((v.full || Nat.ble k 32) && leb (v.b / m) (v.a / m))
    ((v.a % m).toNat, (v.b % m).toNat) (0, m - 1)

/-- Bounds for the low `k` bits as a signed integer. -/
def Ints.signed (v : Ints) (k : Nat) : Int × Int :=
  force (2^(k-1)) fun h => forceInt ((v.a + h) / (2*h : Nat)) fun q =>
    cond ((v.full || Nat.ble k 32) && leb ((v.b + h) / (2*h : Nat)) q)
      (v.a - q * (2*h : Nat), v.b - q * (2*h : Nat)) (-h, h - 1)

theorem Ints.Has.low {v : Ints} {k : Nat} (h : v.Has w) (hk : k ≤ 64)
    (f : (v.full || Nat.ble k 32) = true) :
    ∃ z, v.a ≤ z ∧ z ≤ v.b ∧ w.setWidth k = BitVec.ofInt k z := by
  obtain ⟨z, h0, h1, hf, hl⟩ := h
  refine ⟨z, h0, h1, ?_⟩
  rw [Bool.or_eq_true, Nat.ble_eq] at f
  have cut {n : Nat} (hn : k ≤ n) : (BitVec.ofInt n z).setWidth k = BitVec.ofInt k z := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have p := Nat.two_pow_pos n
    have q := Nat.two_pow_pos k
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.emod_emod_of_dvd _ (by
      rw [show n = k + (n-k) by omega, Nat.pow_add]
      exact Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))
  rcases f with f | f
  · rw [hf f, cut hk]
  · rw [show w.setWidth k = (lo w).setWidth k by unfold lo; rw [BitVec.setWidth_setWidth_of_le _ f],
      hl, cut f]

theorem Ints.Has.nats {v : Ints} {k : Nat} (h : v.Has w) (hk : k ≤ 64) :
    (v.nats k).1 ≤ w.toNat % 2^k ∧ w.toNat % 2^k ≤ (v.nats k).2 := by
  have p := Nat.two_pow_pos k
  unfold Ints.nats
  rw [force_eq]
  cases e : ((v.full || Nat.ble k 32) && leb (v.b / (2^k : Nat)) (v.a / (2^k : Nat))) with
  | false =>
    have := Nat.mod_lt w.toNat p
    exact ⟨Nat.zero_le _, by rw [Bool.cond_false]; omega⟩
  | true =>
    rw [Bool.and_eq_true, leb_iff] at e
    obtain ⟨z, h0, h1, hz⟩ := h.low hk e.1
    have t := congrArg BitVec.toNat hz
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt] at t
    rw [t, Bool.cond_true]
    have P : (0:Int) < (2^k : Nat) := by omega
    generalize ((2^k : Nat) : Int) = m at *
    have d0 := Int.ediv_le_ediv P h0
    have d1 := Int.ediv_le_ediv P h1
    have ez := Int.emod_add_mul_ediv z m
    have ea := Int.emod_add_mul_ediv v.a m
    have eb := Int.emod_add_mul_ediv v.b m
    rw [show v.b / m = z / m by omega] at eb
    rw [show v.a / m = z / m by omega] at ea
    exact ⟨Int.toNat_le_toNat (by omega), Int.toNat_le_toNat (by omega)⟩

theorem bmod_eq {z : Int} {h : Nat} (p : 0 < h) :
    z.bmod (2*h) = z - (z + h) / (2*h : Nat) * (2*h : Nat) := by
  have P : (0:Int) < (2*h : Nat) := by omega
  have e := Int.emod_add_mul_ediv (z + h) (2*h : Nat)
  have r0 := Int.emod_nonneg (z + h) (show ((2*h : Nat) : Int) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (z + h) P
  rw [Int.mul_comm] at e
  generalize (z + h) % (2*h : Nat) = r at *
  generalize (z + h) / (2*h : Nat) = q at *
  have zm : z % (2*h : Nat) = (r - h) % (2*h : Nat) := by
    rw [show z = r - h + q * (2*h : Nat) by omega, Int.add_mul_emod_self_right]
  rw [Int.bmod_def, zm]
  rcases Int.lt_or_le r h with g | g
  · have : (r - h) % (2*h : Nat) = r - h + (2*h : Nat) := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this, ite_eq_right (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left (by omega)]
    omega

theorem Ints.Has.signed {v : Ints} {k : Nat} (h : v.Has w) (k0 : 0 < k) (hk : k ≤ 64) :
    (v.signed k).1 ≤ (w.setWidth k).toInt ∧ (w.setWidth k).toInt ≤ (v.signed k).2 := by
  have p := Nat.two_pow_pos (k-1)
  have two : 2^k = 2 * 2^(k-1) := by
    rw [show k = k-1+1 by omega, Nat.pow_succ, Nat.mul_comm]; rfl
  unfold Ints.signed
  rw [force_eq, forceInt_eq]
  cases e : ((v.full || Nat.ble k 32) && leb ((v.b + (2^(k-1) : Nat)) / (2 * 2^(k-1) : Nat))
      ((v.a + (2^(k-1) : Nat)) / (2 * 2^(k-1) : Nat))) with
  | false =>
    have := BitVec.le_toInt (w.setWidth k)
    have := BitVec.toInt_lt (x := w.setWidth k)
    have c : ((2^(k-1) : Nat) : Int) = 2^(k-1) := by rw [Int.natCast_pow]; rfl
    rw [Bool.cond_false, c]
    exact ⟨by omega, by omega⟩
  | true =>
    rw [Bool.and_eq_true, leb_iff] at e
    obtain ⟨z, h0, h1, hz⟩ := h.low hk e.1
    rw [hz, BitVec.toInt_ofInt, Bool.cond_true, two, bmod_eq p]
    have P : (0:Int) < (2 * 2^(k-1) : Nat) := by omega
    have d0 := Int.ediv_le_ediv P (show v.a + (2^(k-1) : Nat) ≤ z + (2^(k-1) : Nat) by omega)
    have d1 := Int.ediv_le_ediv P (show z + (2^(k-1) : Nat) ≤ v.b + (2^(k-1) : Nat) by omega)
    rw [show (z + (2^(k-1) : Nat)) / (2 * 2^(k-1) : Nat) =
      (v.a + (2^(k-1) : Nat)) / (2 * 2^(k-1) : Nat) by omega]
    exact ⟨by omega, by omega⟩

/-- Bounds for the key, if the word is no NaN. -/
def Abs.nums : Abs → Option (Int × Int)
  | .num a b => some (a, b)
  | .any | .half _ _ | .single => none
  | A => match A.ints.nats 64 with
    | (a, b) => cond (Nat.ble b 0x7ff0000000000000) (some (a, b))
      (cond (Nat.ble 0x8000000000000000 a && Nat.ble b 0xfff0000000000000)
        (some (0x8000000000000000 - b, 0x8000000000000000 - a)) none)

theorem Abs.Has.nums {A : Abs} (h : A.Has w) {a b : Int} (e : A.nums = some (a, b)) :
    isNaN64 w = false ∧ a ≤ key w ∧ key w ≤ b := by
  have words : (match A.ints.nats 64 with
    | (a, b) => cond (Nat.ble b 0x7ff0000000000000) (some ((a : Int), (b : Int)))
      (cond (Nat.ble 0x8000000000000000 a && Nat.ble b 0xfff0000000000000)
        (some (0x8000000000000000 - b, 0x8000000000000000 - a)) none)) = some (a, b) →
      isNaN64 w = false ∧ a ≤ key w ∧ key w ≤ b := by
    intro e
    have := h.ints.nats (Nat.le_refl 64)
    have lt := w.isLt
    rw [Nat.mod_eq_of_lt lt] at this
    generalize A.ints.nats 64 = p at e this
    have k := key_eq w
    rw [nan_iff]
    change (-0x7ff0000000000000 ≤ key w ∧ key w ≤ 0x7ff0000000000000) ∧ _
    dsimp only at e
    cases c : Nat.ble p.2 0x7ff0000000000000 with
    | true =>
      rw [c, Bool.cond_true] at e
      cases e
      have c := Nat.ble_eq.mp c
      split at k <;> omega
    | false =>
      rw [c, Bool.cond_false] at e
      cases d : (Nat.ble 0x8000000000000000 p.1 && Nat.ble p.2 0xfff0000000000000) with
      | true =>
        rw [d, Bool.cond_true] at e
        cases e
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at d
        split at k <;> omega
      | false => rw [d] at e; cases e
  cases A with
  | num c d => cases e; exact h
  | any | half | single => cases e
  | word c d => exact words e
  | step c d => exact words e

/-- The same if the word is finite. -/
def Abs.inner (A : Abs) : Option (Int × Int) :=
  match A.nums with
  | some (a, b) => cond (leb (1 - top) a && leb b (top - 1)) (some (a, b)) none
  | none => none

theorem Abs.Has.inner {A : Abs} (h : A.Has w) {a b : Int} (e : A.inner = some (a, b)) :
    Float64.finite w ∧ Range.num a ≤ Float64.val w ∧ Float64.val w ≤ Range.num b := by
  unfold Abs.inner at e
  split at e
  · rename_i c d f
    cases g : (leb (1 - top) c && leb d (top - 1)) with
    | true =>
      rw [g] at e
      cases e
      rw [Bool.and_eq_true, leb_iff, leb_iff] at g
      obtain ⟨_, h0, h1⟩ := h.nums f
      rw [finite_iff, val_key, num_le, num_le]
      omega
    | false => rw [g] at e; cases e
  · cases e

/-! ### Rules for the operations -/

/-- The least and the largest product of numbers from two intervals. -/
def corners (a b c d : Int) : Int × Int :=
  forceInt (a*c) fun p => forceInt (a*d) fun q => forceInt (b*c) fun r => forceInt (b*d) fun s =>
    (least (least p q) (least r s), most (most p q) (most r s))

theorem corners_spec {a b c d x y : Int} (h0 : a ≤ x) (h1 : x ≤ b) (h2 : c ≤ y) (h3 : y ≤ d) :
    (corners a b c d).1 ≤ x*y ∧ x*y ≤ (corners a b c d).2 := by
  unfold corners
  simp only [forceInt_eq]
  have side (u : Int) : (u*c ≤ u*y ∧ u*y ≤ u*d) ∨ (u*d ≤ u*y ∧ u*y ≤ u*c) := by
    rcases Int.le_total 0 u with h | h
    · exact .inl ⟨Int.mul_le_mul_of_nonneg_left h2 h, Int.mul_le_mul_of_nonneg_left h3 h⟩
    · exact .inr ⟨Int.mul_le_mul_of_nonpos_left h h3, Int.mul_le_mul_of_nonpos_left h h2⟩
  have mid : (a*y ≤ x*y ∧ x*y ≤ b*y) ∨ (b*y ≤ x*y ∧ x*y ≤ a*y) := by
    rcases Int.le_total 0 y with h | h
    · exact .inl ⟨Int.mul_le_mul_of_nonneg_right h0 h, Int.mul_le_mul_of_nonneg_right h1 h⟩
    · exact .inr ⟨Int.mul_le_mul_of_nonpos_right h1 h, Int.mul_le_mul_of_nonpos_right h0 h⟩
  have sa := side a
  have sb := side b
  have l1 := least_le (a*c) (a*d)
  have l2 := least_le (b*c) (b*d)
  have l3 := least_le (least (a*c) (a*d)) (least (b*c) (b*d))
  have m1 := le_most (a*c) (a*d)
  have m2 := le_most (b*c) (b*d)
  have m3 := le_most (most (a*c) (a*d)) (most (b*c) (b*d))
  omega

/-- A function of one finite operand. -/
def on (A : Abs) (f : Int → Int → Abs) : Abs :=
  match A.inner with
  | some (a, b) => f a b
  | none => .any

theorem on_has {A : Abs} {f : Int → Int → Abs} {r : W64} (h : A.Has w)
    (k : ∀ a b, Float64.finite w → num a ≤ Float64.val w → Float64.val w ≤ num b → (f a b).Has r) :
    (on A f).Has r := by
  unfold on
  split
  · rename_i a b e
    obtain ⟨g, h0, h1⟩ := h.inner e
    exact k a b g h0 h1
  · trivial

def addRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  box (num a + num c) (num b + num d) 1 1

theorem addRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (addRange A B).Has (dadd a b) :=
  on_has ha fun _ _ fa _ _ => on_has hb fun _ _ fb _ _ =>
    box_has (dadd_rounds fa fb) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)

def subRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  box (num a - num d) (num b - num c) 1 1

theorem subRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (subRange A B).Has (dsub a b) :=
  on_has ha fun _ _ fa _ _ => on_has hb fun _ _ fb _ _ =>
    box_has (dsub_rounds fa fb) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)

def mulRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  match corners (num a) (num b) (num c) (num d) with
  | (l, h) => box l h (2^1074) (2^1074)

theorem mulRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (mulRange A B).Has (dmul a b) :=
  on_has ha fun _ _ fa a0 a1 => on_has hb fun _ _ fb b0 b1 =>
    have h := corners_spec a0 a1 b0 b1
    box_has (dmul_rounds fa fb) h.1 h.2 (Nat.le_refl _) (Nat.le_refl _)

def fmaRange (A B C : Abs) : Abs := on A fun a b => on B fun c d => on C fun e f =>
  match corners (num a) (num b) (num c) (num d) with
  | (l, h) => box (l + num e * (2^1074 : Nat)) (h + num f * (2^1074 : Nat)) (2^1074) (2^1074)

theorem fmaRange_has {A B C : Abs} (ha : A.Has a) (hb : B.Has b) (hc : C.Has c) :
    (fmaRange A B C).Has (dfma a b c) :=
  on_has ha fun _ _ fa a0 a1 => on_has hb fun _ _ fb b0 b1 => on_has hc fun _ _ fc c0 c1 => by
    have h := corners_spec a0 a1 b0 b1
    have p : (0:Int) ≤ (2^1074 : Nat) := Int.natCast_nonneg _
    have l := Int.mul_le_mul_of_nonneg_right c0 p
    have u := Int.mul_le_mul_of_nonneg_right c1 p
    exact box_has (dfma_rounds fa fb fc) (Int.add_le_add h.1 l) (Int.add_le_add h.2 u)
      (Nat.le_refl _) (Nat.le_refl _)

/-- A quotient, for a positive divisor. -/
def divRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  cond (leb c 0) .any
    (box (num a * (2^1074 : Nat)) (num b * (2^1074 : Nat)) (num c).toNat (num d).toNat)

theorem divRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (divRange A B).Has (ddiv a b) :=
  on_has ha fun _ _ fa a0 a1 => on_has hb fun c _ fb b0 b1 => by
    cases e : leb c 0 with
    | true => trivial
    | false =>
      have c0 := num_lt (leb_not.mp e)
      rw [show num 0 = 0 by decide +kernel] at c0
      have p : (0:Int) ≤ (2^1074 : Nat) := Int.natCast_nonneg _
      exact box_has (ddiv_rounds fa fb (by omega)) (Int.mul_le_mul_of_nonneg_right a0 p)
        (Int.mul_le_mul_of_nonneg_right a1 p) (Int.toNat_le_toNat b0) (Int.toNat_le_toNat b1)

/-! Square roots -/

/-- About the square root of `n`. Nothing depends on this. -/
def nearRoot (n : Nat) : Nat :=
  let next (x : Nat) (f : Nat → Nat) : Nat := force ((x + n/x) / 2) f
  force (2^(n.log2/2 + 1)) fun x => next x fun x => next x fun x => next x fun x =>
    next x fun x => next x fun x => next x fun x => x

def rootRange (A : Abs) : Abs := on A fun a b =>
  force (mag a.toNat * 2^1074) fun m => force (mag b.toNat * 2^1074) fun n =>
  force (nearRoot m) fun x => force (nearRoot n) fun y =>
  force (below (m / x)) fun p => force (above y) fun q =>
  cond (leb 0 a && Nat.ble (mag p * mag p) m && Nat.ble n (mag q * mag q))
    (.num p q) .any

theorem rootRange_has {A : Abs} (ha : A.Has a) : (rootRange A).Has (dsqrt a) :=
  on_has ha fun l h fa a0 a1 => by
    simp only [force_eq]
    generalize below (_ / _) = p
    generalize above _ = q
    cases e : (leb 0 l && Nat.ble (mag p * mag p) (mag l.toNat * 2^1074) &&
      Nat.ble (mag h.toNat * 2^1074) (mag q * mag q)) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true, leb_iff, Nat.ble_eq] at e
      obtain ⟨⟨l0, hp⟩, hq⟩ := e
      rw [val_key, num_le] at a0 a1
      have ka := key_eq a
      have lt := a.isLt
      by_cases z : key a = 0
      · have r : dsqrt a = a := Float64.sqrt_zero (by
          change a.toNat % 2^63 = 0
          split at ka <;> omega)
        have l1 : l = 0 := by omega
        subst l1
        have p0 : mag p = 0 := by
          rw [show mag (Int.toNat 0) = 0 from mag_zero, Nat.zero_mul] at hp
          exact Nat.eq_zero_of_not_pos fun g => by have := Nat.mul_pos g g; omega
        have p1 : p = 0 := Nat.eq_zero_of_not_pos fun g => by
          have := mag_lt g
          rw [mag_zero] at this
          omega
        subst p1
        rw [r]
        refine ⟨?_, ?_, ?_⟩
        · rw [nan_iff, z]; decide
        · rw [z]; exact Int.le_refl _
        · rw [z]; exact Int.natCast_nonneg _
      · have ea : key a = a.toNat := by split at ka <;> omega
        have inf := (finite_iff.mp fa).2
        rw [ea] at inf a0 a1
        have inf : a.toNat < 0x7ff0000000000000 := Int.ofNat_lt.mp inf
        obtain ⟨r, cuts, small⟩ := Float64.sqrt_code (a := a) inf (by omega)
        rw [← r] at cuts
        change (dsqrt a).toNat < 0x7ff0000000000000 at small
        change Grid.RootRNE Float64.F.n Float64.F.q a.toNat (dsqrt a).toNat at cuts
        have kr : key (dsqrt a) = (dsqrt a).toNat := by
          have := key_eq (dsqrt a)
          split at this <;> omega
        have mono {i j : Nat} (h : i ≤ j) : mag i ≤ mag j := by
          rcases Nat.lt_or_eq_of_le h with g | rfl
          · exact Nat.le_of_lt (mag_lt g)
          · exact Nat.le_refl _
        have ra : radicand Float64.F.n Float64.F.q a.toNat = mag a.toNat * 2^1074 := by
          rw [mag_eq]; rfl
        have pr (i : Nat) : product Float64.F.n i = mag i * mag (i+1) := by
          rw [mag_eq, mag_eq]; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [nan_iff, kr]
          change (-0x7ff0000000000000 : Int) ≤ _ ∧ _ ≤ (0x7ff0000000000000 : Int)
          omega
        · rw [kr]
          refine Int.ofNat_le.mpr (Nat.not_lt.mp fun g => ?_)
          have h := (Grid.root_lt Float64.F.precision cuts _).mp (Nat.lt_succ_self _)
          rw [ra, pr] at h
          have h2 := Nat.mul_le_mul_right (2^1074) (mono (show l.toNat ≤ a.toNat by omega))
          have h3 := mono (show (dsqrt a).toNat + 1 ≤ p by omega)
          have h4 := mag_lt (Nat.lt_succ_self (dsqrt a).toNat)
          have h5 := Nat.mul_le_mul h3 h3
          have h6 := Nat.mul_lt_mul_of_pos_right h4
            (show 0 < mag ((dsqrt a).toNat + 1) from Nat.lt_of_le_of_lt (Nat.zero_le _) h4)
          simp only [Nat.succ_eq_add_one] at h6
          omega
        · rw [kr]
          refine Int.ofNat_le.mpr (Nat.not_lt.mp fun g => ?_)
          have h := (Grid.root_iff Float64.F.precision).mp cuts _ |>.mp g
          rw [ra, pr] at h
          have h2 := Nat.mul_le_mul_right (2^1074) (mono (show a.toNat ≤ Int.toNat ‹_› by omega))
          have h3 := Nat.mul_le_mul_left (mag q) (Nat.le_of_lt (mag_lt (Nat.lt_succ_self q)))
          simp only [Nat.succ_eq_add_one] at h3
          omega

/-! Functions that round to an integer -/

def wholeRange (f : Int → Int) (A : Abs) : Abs := on A fun a b =>
  forceInt (f (num a)) fun x => forceInt (f (num b)) fun y => box (x * 2^1074) (y * 2^1074) 1 1

theorem wholeRange_has {A : Abs} {f : Int → Int} (mono : ∀ x y, x ≤ y → f x ≤ f y)
    (ha : A.Has a) : (wholeRange f A).Has (dintegral f a) :=
  on_has ha fun _ _ fa a0 a1 => by
    simp only [forceInt_eq]
    have p : (0:Int) ≤ 2^1074 := Int.pow_nonneg (by decide)
    exact box_has (dintegral_rounds fa) (Int.mul_le_mul_of_nonneg_right (mono _ _ a0) p)
      (Int.mul_le_mul_of_nonneg_right (mono _ _ a1) p) (Nat.le_refl _) (Nat.le_refl _)

/-- Twice the distance to the nearest integer is at most the divisor. -/
theorem nearestInt_near {x : Int} {d : Nat} (hd : 0 < d) :
    2*(d * nearestInt x d) ≤ 2*x + d ∧ 2*x ≤ 2*(d * nearestInt x d) + d := by
  have e := Int.mul_ediv_add_emod x d
  have r0 := Int.emod_nonneg x (show (d:Int) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos x (show (0:Int) < d by omega)
  unfold nearestInt
  dsimp only
  split
  · rw [Int.mul_add, Int.mul_one]; omega
  · omega

theorem nearestInt_mono {d : Nat} (hd : 0 < d) (x y : Int) (h : x ≤ y) :
    nearestInt x d ≤ nearestInt y d := by
  refine Int.not_lt.mp fun g => ?_
  have hx := (nearestInt_near (x := x) hd).1
  have hy := (nearestInt_near (x := y) hd).2
  have m := Int.mul_le_mul_of_nonneg_left (show nearestInt y d + 1 ≤ nearestInt x d by omega)
    (show (0:Int) ≤ d by omega)
  rw [Int.mul_add, Int.mul_one] at m
  have : x = y := by omega
  subst this
  omega

theorem two1074 : (0:Int) < 2^1074 := by decide +kernel

theorem drint_mono (x y : Int) (h : x ≤ y) : nearestInt x (2^1074) ≤ nearestInt y (2^1074) :=
  nearestInt_mono (Nat.pow_pos (by decide)) x y h

theorem dfloor_mono (x y : Int) (h : x ≤ y) : x / 2^1074 ≤ y / 2^1074 :=
  Int.ediv_le_ediv two1074 h

theorem dceil_mono (x y : Int) (h : x ≤ y) : -((-x) / 2^1074) ≤ -((-y) / 2^1074) :=
  Int.neg_le_neg (Int.ediv_le_ediv two1074 (Int.neg_le_neg h))

theorem dtrunc_mono (x y : Int) (h : x ≤ y) : x.tdiv (2^1074) ≤ y.tdiv (2^1074) :=
  Int.tdiv_le_tdiv two1074 h

/-! Conversions to an integer -/

/-- Truncation to a signed integer of 64 or 32 bits, if it fits. -/
def cutRange (w : Nat) (A : Abs) : Abs := on A fun a b =>
  forceInt ((num a).tdiv (2^1074)) fun x => forceInt ((num b).tdiv (2^1074)) fun y =>
  cond (Nat.beq w 64 && leb (-2^63) x && leb y (2^63-1)) (.word x y)
    (cond (Nat.beq w 32 && leb (-2^31) x && leb y (2^31-1))
      (cond (leb 0 x) (.word x y) (.half x y)) .any)

/-- The conversion is defined in C, so all machines agree on it. -/
def Cuts (w : Nat) (a : W64) : Prop :=
  Float64.finite a ∧ -2^(w-1) ≤ truncD a ∧ truncD a < 2^(w-1)

theorem Cuts.onX {n : Nat} (h : Cuts n a) :
    (Un.d2iX n).eval a = (BitVec.ofInt n (truncD a)).setWidth 64 := by
  obtain ⟨f, h0, h1⟩ := h
  have f : finiteD a = true := decide_eq_true f
  have g : fits n (truncD a) = true := by
    unfold fits
    rw [decide_eq_true h0, decide_eq_true h1]; rfl
  unfold Un.eval toX
  dsimp only
  rw [f, g]
  rfl

theorem Cuts.onA {n : Nat} (h : Cuts n a) :
    (Un.d2iA n).eval a = (BitVec.ofInt n (truncD a)).setWidth 64 := by
  obtain ⟨f, h0, h1⟩ := h
  have i : isNaN64 a = false := by
    unfold Float64.finite at f
    change a.toNat % 2^63 < 0x7ff0000000000000 at f
    exact decide_eq_false (by omega)
  have f : finiteD a = true := decide_eq_true f
  have g : fits n (truncD a) = true := by
    unfold fits
    rw [decide_eq_true h0, decide_eq_true h1]; rfl
  unfold Un.eval toA
  dsimp only
  rw [f, g, i]
  rfl

/-- With the C conversions of the Lean sources. -/
theorem Cuts.i64 (h : Cuts 64 a) :
    (Un.d2iX 64).eval a = d2i64 a ∧ (Un.d2iA 64).eval a = d2i64 a := by
  rw [h.onX, h.onA, BitVec.setWidth_eq]
  exact ⟨rfl, rfl⟩

theorem Cuts.i32 (h : Cuts 32 a) :
    (Un.d2iX 32).eval a = up (d2i32 a) ∧ (Un.d2iA 32).eval a = up (d2i32 a) := by
  rw [h.onX, h.onA]
  exact ⟨rfl, rfl⟩

theorem ofInt_small {n : Int} (h0 : 0 ≤ n) (h1 : n < 2^32) :
    (BitVec.ofInt 32 n).setWidth 64 = BitVec.ofInt 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

theorem cutRange_has {n : Nat} {A : Abs} {r : W64} (ha : A.Has a)
    (hr : Cuts n a → r = (BitVec.ofInt n (truncD a)).setWidth 64) : (cutRange n A).Has r :=
  on_has ha fun x y fa a0 a1 => by
    simp only [forceInt_eq]
    have t0 := dtrunc_mono _ _ a0
    have t1 := dtrunc_mono _ _ a1
    change _ ≤ truncD a at t0
    change truncD a ≤ _ at t1
    generalize (num x).tdiv (2^1074) = u at *
    generalize (num y).tdiv (2^1074) = v at *
    cases e : (Nat.beq n 64 && leb (-2^63) u && leb v (2^63-1)) with
    | true =>
      simp only [Bool.and_eq_true, leb_iff, Nat.beq_eq] at e
      obtain ⟨⟨rfl, h0⟩, h1⟩ := e
      have h := hr ⟨fa, by change (-2^63 : Int) ≤ _; omega, by change _ < (2^63 : Int); omega⟩
      rw [BitVec.setWidth_eq] at h
      exact ⟨truncD a, t0, t1, h⟩
    | false =>
      rw [Bool.cond_false]
      cases e : (Nat.beq n 32 && leb (-2^31) u && leb v (2^31-1)) with
      | false => trivial
      | true =>
        simp only [Bool.and_eq_true, leb_iff, Nat.beq_eq] at e
        obtain ⟨⟨rfl, h0⟩, h1⟩ := e
        have h := hr ⟨fa, by change (-2^31 : Int) ≤ _; omega, by change _ < (2^31 : Int); omega⟩
        rw [Bool.cond_true]
        cases e : leb 0 u with
        | true =>
          rw [leb_iff] at e
          exact ⟨truncD a, t0, t1, by rw [h, ofInt_small (by omega) (by omega)]⟩
        | false =>
          refine ⟨truncD a, t0, t1, ?_⟩
          rw [h]
          unfold lo
          rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- The exact conversion of a signed integer in the low `w` bits. -/
def ofSigned (w : Nat) (A : Abs) : Abs := cond (Nat.beq w 0 || Nat.ble 65 w) .any
  (match A.ints.signed w with
    | (x, y) => box (x * 2^1074) (y * 2^1074) 1 1)

theorem ofSigned_has {n : Nat} {A : Abs} (ha : A.Has a) :
    (ofSigned n A).Has ((Un.i2d n).eval a) := by
  unfold ofSigned
  cases e : (Nat.beq n 0 || Nat.ble 65 n) with
  | true => trivial
  | false =>
    rw [Bool.or_eq_false_iff, ble_not] at e
    have n0 := Nat.ne_of_beq_eq_false e.1
    have h := ha.ints.signed (k := n) (by omega) (by omega)
    have p : (0:Int) ≤ 2^1074 := Int.pow_nonneg (by decide)
    exact box_has (integer_rounds _ _) (Int.mul_le_mul_of_nonneg_right h.1 p)
      (Int.mul_le_mul_of_nonneg_right h.2 p) (Nat.le_refl _) (Nat.le_refl _)

def ofUnsigned (w : Nat) (A : Abs) : Abs := cond (Nat.ble 65 w) .any
  (match A.ints.nats w with
    | (x, y) => box (x * 2^1074) (y * 2^1074) 1 1)

theorem ofUnsigned_has {n : Nat} {A : Abs} (ha : A.Has a) :
    (ofUnsigned n A).Has ((Un.u2d n).eval a) := by
  unfold ofUnsigned
  cases e : Nat.ble 65 n with
  | true => trivial
  | false =>
    have e := ble_not.mp e
    have h := ha.ints.nats (k := n) (by omega)
    rw [← BitVec.toNat_setWidth] at h
    have r := integer_rounds ((a.setWidth n).toNat : Int) false
    have h0 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h.1) (Int.le_of_lt two1074)
    have h1 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h.2) (Int.le_of_lt two1074)
    rw [Bool.cond_false]
    exact box_has r h0 h1 (Nat.le_refl _) (Nat.le_refl _)

end Range
end AsIf.Machine
