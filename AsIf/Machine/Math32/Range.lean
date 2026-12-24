import AsIf.Machine.Range
import AsIf.Machine.Math32.Span
import AsIf.Machine.Math32.Float
import AsIf.Float.Exact32
import AsIf.Float64.Codes

/-!
Interval arithmetic for binary32 numbers. An interval has signed codes as its ends (`Abs.num a b`),
so it says that a word is no NaN, and if both ends are finite, that it is no infinity. The kernel
evaluates the rules, as for binary64 in `AsIf/Machine/Range.lean`, whose arithmetic is used here.

`Abs.span` and `hull` go from an interval to a set of words (`Span`) and back.
-/

namespace AsIf.Machine

open AsIf.MathCore Grid Format

namespace Range32

open Range (force forceInt force_eq forceInt_eq leb leb_iff leb_not corners corners_spec linear)

/-! ### The code of a quotient and of a square root -/

section
open EFT EFT.Lane

/-- The code of the rounded value of `x` units of `2^-298`. -/
theorem write_code (x : Int) (z : Bool) :
    (BitVec.ofNat 32 (Fused.write F .nearest 0x7fc00000 (.finite x z))).toNat =
      F.pack (Fused.negative x z) (round F (Product.scale F) x.natAbs) := by
  have bound : Fused.write F .nearest 0x7fc00000 (.finite x z) < 2^32 :=
    Fused.write_bound (f := F) (by decide) _ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  rfl

/-- A finite value is zero exactly for a zero code. -/
theorem val_zero_iff (a : Word) : val a = 0 ↔ a.toNat % F.sign = 0 := by
  have z : value F.n 0 = 0 := by simp [value]
  have p : 0 < a.toNat % F.sign → 0 < value F.n (a.toNat % F.sign) := fun h => by
    simpa [value] using increasing F.nt h
  unfold val EFT.signedVal
  dsimp only
  generalize a.toNat % F.sign = i at *
  constructor
  · intro h
    apply Nat.eq_zero_of_not_pos
    intro n
    have := p n
    split at h <;> omega
  · rintro rfl
    rw [z]
    split <;> rfl

theorem div_code {a b : Word} (ha : finite a) (hb : finite b) (nb : val b ≠ 0) :
    (Real32.div a b).toNat = F.pack (decide (F.sign ≤ a.toNat) ^^ decide (F.sign ≤ b.toNat))
      (round F (value F.n (b.toNat % F.sign)) (value F.n (a.toNat % F.sign) * 2^F.q)) ∧
    0 < value F.n (b.toNat % F.sign) := by
  have nz := mt (val_zero_iff b).mpr nb
  have pos : 0 < value F.n (b.toNat % F.sign) := by
    simpa [value] using increasing F.nt (Nat.pos_of_ne_zero nz)
  refine ⟨?_, pos⟩
  have bound := (round_correct F pos (value F.n (a.toNat % F.sign) * 2^F.q)).1
  have room := F.room
  have two : F.sign + F.sign = 2^32 := by decide
  have ha : a.toNat % F.sign < F.inf := ha
  have hb : b.toNat % F.sign < F.inf := hb
  have e : Division.divide F 0x7fc00000 a.toNat b.toNat =
      F.pack (decide (F.sign ≤ a.toNat) ^^ decide (F.sign ≤ b.toNat))
        (round F (value F.n (b.toNat % F.sign)) (value F.n (a.toNat % F.sign) * 2^F.q)) := by
    unfold Division.divide
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold Real32.div
  rw [BitVec.toNat_ofNat, e, Nat.mod_eq_of_lt]
  unfold Format.pack
  split <;> omega

theorem sqrt_code {a : Word} (ha : a.toNat < F.inf) (na : a.toNat ≠ 0) :
    (sqrtf a).toNat = root F.n F.q a.toNat F.last ∧
      RootRNE F.n F.q a.toNat (root F.n F.q a.toNat F.last) ∧ (sqrtf a).toNat < F.inf := by
  have e := F.endpoint
  obtain ⟨bound, cuts⟩ := root_correct (q := F.q) (last := F.last) F.precision
    (show a.toNat ≤ F.last by omega) (by rw [e]; exact F.one)
  have room := F.room
  have two : F.sign < 2^32 := by decide
  have c : (sqrtf a).toNat = root F.n F.q a.toNat F.last := by
    unfold sqrtf
    rw [BitVec.toNat_ofNat, Float64.fsqrt_code ha na, Nat.mod_eq_of_lt (by omega)]
  exact ⟨c, cuts, by omega⟩

theorem sqrt_zero {a : Word} (ha : a.toNat % F.sign = 0) : sqrtf a = a := by
  apply BitVec.eq_of_toNat_eq
  have := F.pos
  have lt := a.isLt
  unfold sqrtf IEEE754.fsqrt
  dsimp only
  rw [ha, ite_eq_right (by omega), ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

end

/-! ### Codes with a sign -/


/-- The code without the sign, negative for a negative number. Both zeros have the key 0. -/
def key (w : W) : Int :=
  cond (Nat.ble (2^31) w.toNat) (-((w.toNat % 2^31 : Nat) : Int)) ((w.toNat % 2^31 : Nat) : Int)

/-- The number with the code `i`, in units of `2^-149`. -/
def mag (i : Nat) : Nat :=
  cond (Nat.beq (i / 2^23) 0) i ((2^23 + i % 2^23) * 2^(i / 2^23 - 1))

/-- The number with the key `k`. -/
def num : Int → Int
  | .ofNat n => .ofNat (mag n)
  | .negSucc n => .neg (.ofNat (mag (n+1)))

/-- The key of the infinity. -/
def top : Int := 0x7f800000

theorem mag_eq (i : Nat) : mag i = value EFT.Lane.F.n i := by
  unfold mag value spacing
  change _ = ((if i / 2^23 = 0 then 0 else 2^23) + i % 2^23) * 2^(i / 2^23 - 1)
  cases h : Nat.beq (i / 2^23) 0 with
  | true =>
    have h := Nat.eq_of_beq_eq_true h
    have := Nat.div_add_mod i (2^23)
    rw [h] at this ⊢
    simp only [Bool.cond_true, ↓reduceIte]
    omega
  | false =>
    have h := Nat.ne_of_beq_eq_false h
    simp only [h, Bool.cond_false, ↓reduceIte]

theorem mag_lt {i j : Nat} (h : i < j) : mag i < mag j := by
  rw [mag_eq, mag_eq]
  exact increasing EFT.Lane.F.nt h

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

variable {w : W}

theorem key_eq (w : W) : key w = if 2^31 ≤ w.toNat then -((w.toNat % 2^31 : Nat) : Int)
    else ((w.toNat % 2^31 : Nat) : Int) := by
  unfold key
  cases h : Nat.ble (2^31) w.toNat with
  | true => rw [ite_eq_left (Nat.ble_eq.mp h)]; rfl
  | false => rw [ite_eq_right (fun g => by rw [Nat.ble_eq.mpr g] at h; cases h)]; rfl

theorem key_abs (w : W) : (key w).natAbs = w.toNat % 2^31 := by
  rw [key_eq]; split <;> omega

theorem val_key (w : W) : EFT.Lane.val w = num (key w) := by
  unfold EFT.Lane.val EFT.signedVal
  change (if 2^31 ≤ w.toNat then -(value EFT.Lane.F.n (w.toNat % 2^31) : Int)
    else (value EFT.Lane.F.n (w.toNat % 2^31) : Int)) = _
  rw [← mag_eq, key_eq]
  split
  · rw [num_neg]; rfl
  · rfl

/-- No NaN is the same as a key between those of the infinities. -/
theorem nan_iff : isNaN32 w = false ↔ -top ≤ key w ∧ key w ≤ top := by
  have := key_abs w
  unfold isNaN32
  rw [decide_eq_false_iff_not]
  change ¬ 0x7f800000 < w.toNat % 2^31 ↔ -0x7f800000 ≤ _ ∧ _ ≤ 0x7f800000
  omega

theorem finite_iff : EFT.Lane.finite w ↔ -top < key w ∧ key w < top := by
  have := key_abs w
  change w.toNat % 2^31 < 0x7f800000 ↔
    (-0x7f800000 : Int) < key w ∧ key w < (0x7f800000 : Int)
  omega

theorem key_pack {s : Bool} {m : Nat} (h : w.toNat = EFT.Lane.F.pack s m)
    (hm : m ≤ EFT.Lane.F.inf) :
    key w = if s then -(m : Int) else m := by
  change m ≤ 0x7f800000 at hm
  have e : w.toNat = if s then 2^31 + m else m := h
  rw [key_eq]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at e ⊢ <;> rw [e] <;> split <;> omega

/-! ### One rounding -/

/-- `w` is the number `z/d`, in units of `2^-149`, after one rounding. -/
def Rounds (z : Int) (d : Nat) (w : W) : Prop :=
  0 < d ∧ ∃ s, w.toNat = EFT.Lane.F.pack (Fused.negative z s) (round EFT.Lane.F d z.natAbs)

theorem round_ge {d n i : Nat} (hd : 0 < d) (hi : i ≤ 0x7f800000) (h : mag i * d ≤ n) :
    i ≤ round EFT.Lane.F d n := by
  rw [← round_exact EFT.Lane.F hd hi, ← mag_eq]
  exact round_mono _ hd hd (Nat.mul_le_mul_left _ (by rwa [Nat.mul_comm]))

theorem round_le {d n i : Nat} (hd : 0 < d) (hi : i ≤ 0x7f800000) (h : n ≤ mag i * d) :
    round EFT.Lane.F d n ≤ i := by
  rw [← round_exact EFT.Lane.F hd hi, ← mag_eq]
  exact round_mono _ hd hd (Nat.mul_le_mul_left _ (by rwa [Nat.mul_comm d]))

theorem Rounds.low {z : Int} {d : Nat} (h : Rounds z d w) {k : Int} (hk : k ≤ top)
    (le : num k * d ≤ z) : k ≤ key w := by
  obtain ⟨hd, s, h⟩ := h
  have b := (round_correct EFT.Lane.F hd z.natAbs).1
  rw [key_pack h b]
  rw [num_eq] at le
  change k ≤ 0x7f800000 at hk
  by_cases k0 : k < 0
  · rw [ite_eq_left k0, Int.neg_mul, ← Int.natCast_mul] at le
    have := round_le (n := z.natAbs) hd (i := k.natAbs)
    split
    · rename_i neg
      by_cases big : k.natAbs ≤ 0x7f800000
      · by_cases z0 : z < 0
        · have := this big (by omega)
          omega
        · simp only [Fused.negative, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at neg
          have := this big (by omega)
          omega
      · change _ ≤ 0x7f800000 at b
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
  have b := (round_correct EFT.Lane.F hd z.natAbs).1
  rw [key_pack h b]
  rw [num_eq] at le
  change -0x7f800000 ≤ k at hk
  change _ ≤ 0x7f800000 at b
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
      by_cases big : k.natAbs ≤ 0x7f800000
      · have := round_le (n := z.natAbs) hd big (by omega)
        omega
      · omega

theorem Rounds.nan {z : Int} {d : Nat} (h : Rounds z d w) : -top ≤ key w ∧ key w ≤ top := by
  obtain ⟨hd, s, h⟩ := h
  have b := (round_correct EFT.Lane.F hd z.natAbs).1
  rw [key_pack h b]
  change _ ≤ 0x7f800000 at b
  change -0x7f800000 ≤ _ ∧ _ ≤ 0x7f800000
  split <;> omega

/-! ### Operations as roundings -/

theorem store_rounds (x : Int) (z : Bool) : Rounds x 1 (EFT.Lane.store x z) :=
  ⟨by decide, z, EFT.Lane.stored x z⟩

theorem write_rounds (x : Int) (z : Bool) : Rounds x (2^149)
    (BitVec.ofNat 32 (Fused.write EFT.Lane.F .nearest 0x7fc00000 (.finite x z))) :=
  ⟨Nat.pow_pos (by decide), z, write_code x z⟩

variable {a b c : W}

theorem fadd_rounds (ha : EFT.Lane.finite a) (hb : EFT.Lane.finite b) :
    Rounds (EFT.Lane.val a + EFT.Lane.val b) 1 (fadd a b) := by
  unfold fadd EFT.Lane.add
  rw [EFT.Lane.read_val ha, EFT.Lane.read_val hb]
  exact store_rounds _ _

theorem fsub_rounds (ha : EFT.Lane.finite a) (hb : EFT.Lane.finite b) :
    Rounds (EFT.Lane.val a - EFT.Lane.val b) 1 (fsub a b) := by
  rw [Int.sub_eq_add_neg, ← EFT.Lane.neg_val]
  exact fadd_rounds ha (EFT.Lane.finite_neg hb)

theorem fmul_rounds (ha : EFT.Lane.finite a) (hb : EFT.Lane.finite b) :
    Rounds (EFT.Lane.val a * EFT.Lane.val b) (2^149) (fmul a b) := by
  unfold fmul EFT.Lane.mul
  rw [EFT.Lane.read_val ha, EFT.Lane.read_val hb]
  exact write_rounds _ _

theorem fmaf_rounds (ha : EFT.Lane.finite a) (hb : EFT.Lane.finite b) (hc : EFT.Lane.finite c) :
    Rounds (EFT.Lane.val a * EFT.Lane.val b + EFT.Lane.val c * (2^149 : Nat)) (2^149)
      (fmaf a b c) := by
  unfold fmaf EFT.Lane.fused
  rw [EFT.Lane.read_val ha, EFT.Lane.read_val hb, EFT.Lane.read_val hc]
  exact write_rounds _ _

theorem fdiv_rounds (ha : EFT.Lane.finite a) (hb : EFT.Lane.finite b) (pos : 0 < EFT.Lane.val b) :
    Rounds (EFT.Lane.val a * (2^149 : Nat)) (EFT.Lane.val b).toNat (fdiv a b) := by
  have sb : ¬ 2^31 ≤ b.toNat := fun h => by
    unfold EFT.Lane.val EFT.signedVal at pos
    rw [show EFT.Lane.F.sign = 2^31 from rfl, ite_eq_left h] at pos
    omega
  have eb : (EFT.Lane.val b).toNat = value EFT.Lane.F.n (b.toNat % EFT.Lane.F.sign) := by
    unfold EFT.Lane.val EFT.signedVal
    rw [show EFT.Lane.F.sign = 2^31 from rfl, ite_eq_right sb]
    exact Int.toNat_natCast _
  have ea : (EFT.Lane.val a * ((2^149 : Nat) : Int)).natAbs =
      value EFT.Lane.F.n (a.toNat % EFT.Lane.F.sign) * 2^EFT.Lane.F.q := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    congr 1
    unfold EFT.Lane.val EFT.signedVal
    dsimp only
    split <;> omega
  obtain ⟨h, p⟩ := div_code ha hb (by omega)
  refine ⟨by omega, decide (2^31 ≤ a.toNat), ?_⟩
  rw [eb, ea]
  refine h.trans ?_
  have f : decide (EFT.Lane.F.sign ≤ b.toNat) = false := decide_eq_false sb
  rw [f, Bool.xor_false]
  congr 1
  have e : EFT.Lane.val a = if 2^31 ≤ a.toNat then -(value EFT.Lane.F.n (a.toNat % 2^31) : Int)
      else (value EFT.Lane.F.n (a.toNat % 2^31) : Int) := rfl
  have pp : (0 : Int) < (2^149 : Nat) := by decide +kernel
  generalize ((2^149 : Nat) : Int) = S at pp
  have sg : ∀ v : Int, (v * S < 0 ↔ v < 0) ∧ (v * S = 0 ↔ v = 0) := fun v => by
    refine ⟨⟨fun h => Int.not_le.mp fun g => ?_, fun h => Int.mul_neg_of_neg_of_pos h pp⟩, ?_⟩
    · have := Int.mul_nonneg g (Int.le_of_lt pp)
      omega
    · rw [Int.mul_eq_zero]
      omega
  unfold Fused.negative
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sg]
  change 2^31 ≤ a.toNat ↔ _
  split at e <;> omega

/-- The conversion of an integer, and the functions that round to one. -/
theorem integer_rounds (n : Int) (z : Bool) : Rounds (n * 2^149) 1 (ofInteger n z) :=
  store_rounds _ _

theorem integral_rounds {f : Int → Int} (ha : EFT.Lane.finite a) :
    Rounds (f (EFT.Lane.val a) * 2^149) 1 (integral f a) := by
  unfold integral
  have ha : a.toNat % EFT.Lane.F.sign < EFT.Lane.F.inf := ha
  rw [ite_eq_left ha]
  exact integer_rounds _ _

/-! ### The code next to a number -/

/-- The largest code of a number that is at most `n`. Nothing depends on this. -/
def below (n : Nat) : Nat :=
  force n fun n => force n.log2 fun l =>
    cond (Nat.blt l 23) n
      (cond (Nat.blt 276 l) 0x7f800000 ((l - 22) * 2^23 + n / 2^(l-23) % 2^23))

/-- The same from above. -/
def above (n : Nat) : Nat :=
  force n fun n => force (below n) fun c =>
    cond (Nat.ble n (mag c) || Nat.ble 0x7f800000 c) c (c+1)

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

/-! ### Intervals -/

/-- What is known about a word: nothing, or that it is no NaN and its key is between two numbers. -/
inductive Abs where
  | any
  | num (a b : Int)
  deriving DecidableEq, Repr

def Abs.Has : Abs → W → Prop
  | .any, _ => True
  | .num a b, w => isNaN32 w = false ∧ a ≤ key w ∧ key w ≤ b

/-- `z/m` for `z0 ≤ z ≤ z1` and `d ≤ m ≤ e`, rounded. -/
def box (z0 z1 : Int) (d e : Nat) : Abs :=
  forceInt (low z0 d e) fun a => forceInt (high z1 d e) fun b => .num a b

theorem box_has {z z0 z1 : Int} {d e m : Nat} (h : Rounds z m w) (h0 : z0 ≤ z) (h1 : z ≤ z1)
    (hd : d ≤ m) (he : m ≤ e) : (box z0 z1 d e).Has w := by
  unfold box
  rw [forceInt_eq, forceInt_eq]
  exact ⟨nan_iff.mpr h.nan, low_key h h0 hd he, high_key h h1 hd he⟩

/-- The ends if the word is finite. -/
def Abs.inner : Abs → Option (Int × Int)
  | .num a b => cond (leb (1 - top) a && leb b (top - 1)) (some (a, b)) none
  | .any => none

theorem Abs.Has.inner {A : Abs} (h : A.Has w) {a b : Int} (e : A.inner = some (a, b)) :
    EFT.Lane.finite w ∧ Range32.num a ≤ EFT.Lane.val w ∧ EFT.Lane.val w ≤ Range32.num b := by
  cases A with
  | any => cases e
  | num c d =>
    change cond (leb (1 - top) c && leb d (top - 1)) (some (c, d)) none = _ at e
    cases g : (leb (1 - top) c && leb d (top - 1)) with
    | true =>
      rw [g] at e
      cases e
      rw [Bool.and_eq_true, leb_iff, leb_iff] at g
      obtain ⟨_, h0, h1⟩ := h
      rw [finite_iff, val_key, num_le, num_le]
      omega
    | false => rw [g] at e; cases e

/-- A function of one finite operand. -/
def on (A : Abs) (f : Int → Int → Abs) : Abs :=
  match A.inner with
  | some (a, b) => f a b
  | none => .any

theorem on_has {A : Abs} {f : Int → Int → Abs} {r : W} (h : A.Has w)
    (k : ∀ a b, EFT.Lane.finite w → num a ≤ EFT.Lane.val w → EFT.Lane.val w ≤ num b →
      (f a b).Has r) :
    (on A f).Has r := by
  unfold on
  split
  · rename_i a b e
    obtain ⟨g, h0, h1⟩ := h.inner e
    exact k a b g h0 h1
  · trivial

def addRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  box (num a + num c) (num b + num d) 1 1

theorem addRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (addRange A B).Has (fadd a b) :=
  on_has ha fun _ _ fa _ _ => on_has hb fun _ _ fb _ _ =>
    box_has (fadd_rounds fa fb) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)

def subRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  box (num a - num d) (num b - num c) 1 1

theorem subRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (subRange A B).Has (fsub a b) :=
  on_has ha fun _ _ fa _ _ => on_has hb fun _ _ fb _ _ =>
    box_has (fsub_rounds fa fb) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)

def mulRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  match corners (num a) (num b) (num c) (num d) with
  | (l, h) => box l h (2^149) (2^149)

theorem mulRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (mulRange A B).Has (fmul a b) :=
  on_has ha fun _ _ fa a0 a1 => on_has hb fun _ _ fb b0 b1 =>
    have h := corners_spec a0 a1 b0 b1
    box_has (fmul_rounds fa fb) h.1 h.2 (Nat.le_refl _) (Nat.le_refl _)

def fmaRange (A B C : Abs) : Abs := on A fun a b => on B fun c d => on C fun e f =>
  match corners (num a) (num b) (num c) (num d) with
  | (l, h) => box (l + num e * (2^149 : Nat)) (h + num f * (2^149 : Nat)) (2^149) (2^149)

theorem fmaRange_has {A B C : Abs} (ha : A.Has a) (hb : B.Has b) (hc : C.Has c) :
    (fmaRange A B C).Has (fmaf a b c) :=
  on_has ha fun _ _ fa a0 a1 => on_has hb fun _ _ fb b0 b1 => on_has hc fun _ _ fc c0 c1 => by
    have h := corners_spec a0 a1 b0 b1
    have p : (0:Int) ≤ (2^149 : Nat) := Int.natCast_nonneg _
    have l := Int.mul_le_mul_of_nonneg_right c0 p
    have u := Int.mul_le_mul_of_nonneg_right c1 p
    exact box_has (fmaf_rounds fa fb fc) (Int.add_le_add h.1 l) (Int.add_le_add h.2 u)
      (Nat.le_refl _) (Nat.le_refl _)

/-- A quotient, for a positive divisor. -/
def divRange (A B : Abs) : Abs := on A fun a b => on B fun c d =>
  cond (leb c 0) .any
    (box (num a * (2^149 : Nat)) (num b * (2^149 : Nat)) (num c).toNat (num d).toNat)

theorem divRange_has {A B : Abs} (ha : A.Has a) (hb : B.Has b) : (divRange A B).Has (fdiv a b) :=
  on_has ha fun _ _ fa a0 a1 => on_has hb fun c _ fb b0 b1 => by
    cases e : leb c 0 with
    | true => trivial
    | false =>
      have c0 := num_lt (leb_not.mp e)
      rw [show num 0 = 0 by decide +kernel] at c0
      have p : (0:Int) ≤ (2^149 : Nat) := Int.natCast_nonneg _
      exact box_has (fdiv_rounds fa fb (by omega)) (Int.mul_le_mul_of_nonneg_right a0 p)
        (Int.mul_le_mul_of_nonneg_right a1 p) (Int.toNat_le_toNat b0) (Int.toNat_le_toNat b1)

/-! Square roots -/

def rootRange (A : Abs) : Abs := on A fun a b =>
  force (mag a.toNat * 2^149) fun m => force (mag b.toNat * 2^149) fun n =>
  force (Range.nearRoot m) fun x => force (Range.nearRoot n) fun y =>
  force (below (m / x)) fun p => force (above y) fun q =>
  cond (leb 0 a && Nat.ble (mag p * mag p) m && Nat.ble n (mag q * mag q))
    (.num p q) .any

theorem rootRange_has {A : Abs} (ha : A.Has a) : (rootRange A).Has (sqrtf a) :=
  on_has ha fun l h fa a0 a1 => by
    simp only [force_eq]
    generalize below (_ / _) = p
    generalize above _ = q
    cases e : (leb 0 l && Nat.ble (mag p * mag p) (mag l.toNat * 2^149) &&
      Nat.ble (mag h.toNat * 2^149) (mag q * mag q)) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true, leb_iff, Nat.ble_eq] at e
      obtain ⟨⟨l0, hp⟩, hq⟩ := e
      rw [val_key, num_le] at a0 a1
      have ka := key_eq a
      have lt := a.isLt
      by_cases z : key a = 0
      · have r : sqrtf a = a := sqrt_zero (by
          change a.toNat % 2^31 = 0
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
        have inf : a.toNat < 0x7f800000 := Int.ofNat_lt.mp inf
        obtain ⟨r, cuts, small⟩ := sqrt_code (a := a) inf (by omega)
        rw [← r] at cuts
        change (sqrtf a).toNat < 0x7f800000 at small
        change Grid.RootRNE EFT.Lane.F.n EFT.Lane.F.q a.toNat (sqrtf a).toNat at cuts
        have kr : key (sqrtf a) = (sqrtf a).toNat := by
          have := key_eq (sqrtf a)
          split at this <;> omega
        have mono {i j : Nat} (h : i ≤ j) : mag i ≤ mag j := by
          rcases Nat.lt_or_eq_of_le h with g | rfl
          · exact Nat.le_of_lt (mag_lt g)
          · exact Nat.le_refl _
        have ra : radicand EFT.Lane.F.n EFT.Lane.F.q a.toNat = mag a.toNat * 2^149 := by
          rw [mag_eq]; rfl
        have pr (i : Nat) : product EFT.Lane.F.n i = mag i * mag (i+1) := by
          rw [mag_eq, mag_eq]; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [nan_iff, kr]
          change (-0x7f800000 : Int) ≤ _ ∧ _ ≤ (0x7f800000 : Int)
          omega
        · rw [kr]
          refine Int.ofNat_le.mpr (Nat.not_lt.mp fun g => ?_)
          have h := (Grid.root_lt EFT.Lane.F.precision cuts _).mp (Nat.lt_succ_self _)
          rw [ra, pr] at h
          have h2 := Nat.mul_le_mul_right (2^149) (mono (show l.toNat ≤ a.toNat by omega))
          have h3 := mono (show (sqrtf a).toNat + 1 ≤ p by omega)
          have h4 := mag_lt (Nat.lt_succ_self (sqrtf a).toNat)
          have h5 := Nat.mul_le_mul h3 h3
          have h6 := Nat.mul_lt_mul_of_pos_right h4
            (show 0 < mag ((sqrtf a).toNat + 1) from Nat.lt_of_le_of_lt (Nat.zero_le _) h4)
          simp only [Nat.succ_eq_add_one] at h6
          omega
        · rw [kr]
          refine Int.ofNat_le.mpr (Nat.not_lt.mp fun g => ?_)
          have h := (Grid.root_iff EFT.Lane.F.precision).mp cuts _ |>.mp g
          rw [ra, pr] at h
          have h2 := Nat.mul_le_mul_right (2^149) (mono (show a.toNat ≤ Int.toNat ‹_› by omega))
          have h3 := Nat.mul_le_mul_left (mag q) (Nat.le_of_lt (mag_lt (Nat.lt_succ_self q)))
          simp only [Nat.succ_eq_add_one] at h3
          omega

/-! Functions that round to an integer -/

def wholeRange (f : Int → Int) (A : Abs) : Abs := on A fun a b =>
  forceInt (f (num a)) fun x => forceInt (f (num b)) fun y => box (x * 2^149) (y * 2^149) 1 1

theorem wholeRange_has {A : Abs} {f : Int → Int} (mono : ∀ x y, x ≤ y → f x ≤ f y)
    (ha : A.Has a) : (wholeRange f A).Has (integral f a) :=
  on_has ha fun _ _ fa a0 a1 => by
    simp only [forceInt_eq]
    have p : (0:Int) ≤ 2^149 := Int.pow_nonneg (by decide)
    exact box_has (integral_rounds fa) (Int.mul_le_mul_of_nonneg_right (mono _ _ a0) p)
      (Int.mul_le_mul_of_nonneg_right (mono _ _ a1) p) (Nat.le_refl _) (Nat.le_refl _)

theorem two149 : (0:Int) < 2^149 := by decide +kernel

theorem rintf_mono (x y : Int) (h : x ≤ y) : nearestInt x (2^149) ≤ nearestInt y (2^149) :=
  Range.nearestInt_mono (Nat.pow_pos (by decide)) x y h

theorem floorf_mono (x y : Int) (h : x ≤ y) : x / 2^149 ≤ y / 2^149 :=
  Int.ediv_le_ediv two149 h

theorem sceil_mono (x y : Int) (h : x ≤ y) : -((-x) / 2^149) ≤ -((-y) / 2^149) :=
  Int.neg_le_neg (Int.ediv_le_ediv two149 (Int.neg_le_neg h))

theorem trunc_mono (x y : Int) (h : x ≤ y) : x.tdiv (2^149) ≤ y.tdiv (2^149) :=
  Int.tdiv_le_tdiv two149 h


def negRange : Abs → Abs
  | .num x y => .num (-y) (-x)
  | .any => .any

theorem negRange_has {A : Abs} (ha : A.Has a) : (negRange A).Has (fneg a) := by
  cases A with
  | any => trivial
  | num x y =>
    obtain ⟨n, h0, h1⟩ := ha
    have e : (fneg a).toNat = a.toNat ^^^ 2^31 := BitVec.toNat_xor ..
    have lt := a.isLt
    have l := (fneg a).isLt
    have z : 2^31 ≤ (fneg a).toNat ↔ ¬ 2^31 ≤ a.toNat := EFT.Lane.neg_zero_iff a
    have m : (fneg a).toNat % 2^31 = a.toNat % 2^31 := by
      rw [e, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
    have k : key (fneg a) = -key a := by
      rw [key_eq, key_eq, m]
      split <;> split <;> omega
    have n := nan_iff.mp n
    refine ⟨nan_iff.mpr ?_, ?_, ?_⟩ <;> rw [k] <;> omega

/-! ### Intervals and sets of words -/

/-- An interval that has both. -/
def Abs.join : Abs → Abs → Abs
  | .num a b, .num c d => .num (Range.least a c) (Range.most b d)
  | _, _ => .any

theorem join_left {A B : Abs} (h : A.Has a) : (A.join B).Has a := by
  cases A <;> cases B <;> try trivial
  exact ⟨h.1, Int.le_trans (Range.least_le _ _).1 h.2.1, Int.le_trans h.2.2 (Range.le_most _ _).1⟩
theorem join_right {A B : Abs} (h : B.Has a) : (A.join B).Has a := by
  cases A <;> cases B <;> try trivial
  exact ⟨h.1, Int.le_trans (Range.least_le _ _).2 h.2.1, Int.le_trans h.2.2 (Range.le_most _ _).2⟩

theorem cond_range {A B : Abs} {p : Bool} (ha : A.Has a) (hb : B.Has b) :
    (A.join B).Has (cond p a b) := by
  cases p
  · exact join_right hb
  · exact join_left ha

/-- The interval of the words from `a` to `b`. -/
def one (a b : Nat) : Abs :=
  cond (Nat.ble b 0x7f800000) (.num a b)
    (cond (Nat.ble 0x80000000 a && Nat.ble b 0xff800000)
      (.num (0x80000000 - (b : Int)) (0x80000000 - (a : Int))) .any)

def hull : Span → Abs
  | [] => .any
  | [(a, b)] => one a b
  | (a, b)::l => (one a b).join (hull l)

theorem one_has {m n : Nat} (h0 : m ≤ a.toNat) (h1 : a.toNat ≤ n) : (one m n).Has a := by
  have t : top = 0x7f800000 := rfl
  have k := key_eq a
  have lt := a.isLt
  unfold one
  cases c : Nat.ble n 0x7f800000 with
  | true =>
    have c := Nat.ble_eq.mp c
    rw [ite_eq_right (by omega)] at k
    refine ⟨nan_iff.mpr ?_, ?_, ?_⟩ <;> omega
  | false => cases d : (Nat.ble 0x80000000 m && Nat.ble n 0xff800000) with
    | false => trivial
    | true =>
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at d
      rw [ite_eq_left (by omega)] at k
      refine ⟨nan_iff.mpr ?_, ?_, ?_⟩ <;> omega

theorem hull_has : ∀ {S : Span}, Span.Is a S → (hull S).Has a
  | [], _ => trivial
  | [(m, n)], h => by
    unfold Span.Is Span.mem Span.mem at h
    rw [Bool.or_false, Span.within_iff] at h
    exact one_has h.1 h.2
  | (m, n)::q::l, h => by
    unfold Span.Is Span.mem at h
    rw [Bool.or_eq_true, Span.within_iff] at h
    change ((one m n).join (hull (q::l))).Has a
    rcases h with h | h
    · exact join_left (one_has h.1 h.2)
    · exact join_right (hull_has h)

/-- The words with a key between `a` and `b`. -/
def Abs.span : Abs → Span
  | .any => Span.full
  | .num a b => cond (leb 1 a) [(a.toNat, b.toNat)]
    (cond (leb b (-1)) [((0x80000000 - b).toNat, (0x80000000 - a).toNat)]
      [(0, b.toNat), (0x80000000, (0x80000000 - a).toNat)])

theorem Abs.Has.span {A : Abs} (h : A.Has a) : Span.Is a A.span := by
  cases A with
  | any => exact .start a
  | num x y =>
    obtain ⟨-, h0, h1⟩ := h
    have k := key_eq a
    have lt := a.isLt
    unfold Abs.span Span.Is
    dsimp only
    cases c : leb 1 x with
    | true =>
      rw [leb_iff] at c
      rw [Bool.cond_true, Span.mem, Span.mem, Bool.or_false, Span.within_iff]
      split at k <;> omega
    | false =>
      rw [leb_not] at c
      cases d : leb y (-1) with
      | true =>
        rw [leb_iff] at d
        rw [Bool.cond_false, Bool.cond_true, Span.mem, Span.mem, Bool.or_false, Span.within_iff]
        split at k <;> omega
      | false =>
        rw [leb_not] at d
        rw [Bool.cond_false, Bool.cond_false, Span.mem, Span.mem, Span.mem, Bool.or_false,
          Bool.or_eq_true, Span.within_iff, Span.within_iff]
        split at k <;> omega

/-- The code of `-0`. -/
def minus : Nat := 0x80000000

theorem minus_eq : minus = 2^31 := by decide +kernel

/-- The interval of the absolute values. -/
def oneAbs (m n : Nat) : Abs :=
  cond (Nat.ble minus m) (one (m - minus) (n - minus)) (cond (Nat.blt n minus) (one m n) .any)

def hullAbs : Span → Abs
  | [] => .any
  | [(m, n)] => oneAbs m n
  | (m, n)::l => (oneAbs m n).join (hullAbs l)

theorem abs_toNat (a : W) : (a &&& 0x7fffffff#32).toNat = a.toNat % 2^31 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31

theorem oneAbs_at {b : W} {k m n : Nat} (z : k = 2^31) (e : b.toNat = a.toNat % 2^31)
    (h0 : m ≤ a.toNat) (h1 : a.toNat ≤ n) :
    (cond (Nat.ble k m) (one (m - k) (n - k)) (cond (Nat.blt n k) (one m n) .any)).Has b := by
  have lt := a.isLt
  cases c : Nat.ble k m with
  | true =>
    have c := Nat.ble_eq.mp c
    exact one_has (by omega) (by omega)
  | false => cases d : Nat.blt n k with
    | false => trivial
    | true =>
      have d := Nat.blt_eq.mp d
      exact one_has (by omega) (by omega)

theorem oneAbs_has {m n : Nat} (h0 : m ≤ a.toNat) (h1 : a.toNat ≤ n) :
    (oneAbs m n).Has (a &&& 0x7fffffff#32) := oneAbs_at minus_eq (abs_toNat a) h0 h1

theorem hullAbs_has : ∀ {S : Span}, Span.Is a S → (hullAbs S).Has (a &&& 0x7fffffff#32)
  | [], _ => trivial
  | [(m, n)], h => by
    unfold Span.Is Span.mem Span.mem at h
    rw [Bool.or_false, Span.within_iff] at h
    exact oneAbs_has h.1 h.2
  | (m, n)::q::l, h => by
    unfold Span.Is Span.mem at h
    rw [Bool.or_eq_true, Span.within_iff] at h
    change ((oneAbs m n).join (hullAbs (q::l))).Has _
    rcases h with h | h
    · exact join_left (oneAbs_has h.1 h.2)
    · exact join_right (hullAbs_has h)

/-- The words of the integers from `a` to `b`. -/
def ints (a b : Int) : Span :=
  cond (leb 0 a) [(a.toNat, b.toNat)]
    (cond (leb b (-1)) [((0x100000000 + a).toNat, (0x100000000 + b).toNat)]
      [(0, b.toNat), ((0x100000000 + a).toNat, 0xffffffff)])

theorem ints_is {x y : Int} (h0 : x ≤ a.toInt) (h1 : a.toInt ≤ y) : Span.Is a (ints x y) := by
  have k := BitVec.toInt_eq_toNat_cond a
  have lt := a.isLt
  unfold ints Span.Is
  cases c : leb 0 x with
  | true =>
    rw [leb_iff] at c
    rw [Bool.cond_true, Span.mem, Span.mem, Bool.or_false, Span.within_iff]
    split at k <;> omega
  | false =>
    rw [leb_not] at c
    cases d : leb y (-1) with
    | true =>
      rw [leb_iff] at d
      rw [Bool.cond_false, Bool.cond_true, Span.mem, Span.mem, Bool.or_false, Span.within_iff]
      split at k <;> omega
    | false =>
      rw [leb_not] at d
      rw [Bool.cond_false, Bool.cond_false, Span.mem, Span.mem, Span.mem, Bool.or_false,
        Bool.or_eq_true, Span.within_iff, Span.within_iff]
      split at k <;> omega

/-- A square, from the range of the absolute value. -/
theorem square_has {A : Abs} (h : A.Has (a &&& 0x7fffffff#32)) : (mulRange A A).Has (fmul a a) :=
  fmul_abs a ▸ mulRange_has h h
theorem square_fma_has {A C : Abs} (h : A.Has (a &&& 0x7fffffff#32)) (hc : C.Has c) :
    (fmaRange A A C).Has (fmaf a a c) := fmaf_abs c a ▸ fmaRange_has h h hc

/-! ### Conversions -/

/-- The conversion is defined in C, so all machines agree on it. -/
theorem toInt_range {A : Abs} (ha : A.Has a) {x y : Int} (e : A.inner = some (x, y))
    (h0 : leb (-2^31) ((num x).tdiv (2^149)) = true)
    (h1 : leb ((num y).tdiv (2^149)) (2^31-1) = true) :
    ((Un.s2iX 32).eval (up a) = up (toInt a) ∧ (Un.s2iA 32).eval (up a) = up (toInt a)) ∧
      (num x).tdiv (2^149) ≤ (toInt a).toInt ∧ (toInt a).toInt ≤ (num y).tdiv (2^149) := by
  obtain ⟨f, a0, a1⟩ := ha.inner e
  have t0 := trunc_mono _ _ a0
  have t1 := trunc_mono _ _ a1
  rw [leb_iff] at h0 h1
  generalize (num x).tdiv (2^149) = u at *
  generalize (num y).tdiv (2^149) = v at *
  have f' : finiteS a = true := decide_eq_true f
  have n : isNaN32 a = false := by
    unfold EFT.Lane.finite at f
    change a.toNat % 2^31 < 0x7f800000 at f
    exact decide_eq_false (by omega)
  have g : fits 32 (truncS a) = true := by
    unfold fits
    have l : -2^(32-1) ≤ truncS a := Int.le_trans h0 t0
    have h : truncS a < 2^(32-1) := Int.lt_of_le_of_lt (Int.le_trans t1 h1) (by decide)
    rw [decide_eq_true l, decide_eq_true h]; rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Un.eval toX
    dsimp only
    rw [lo_up, f', g]
    rfl
  · unfold Un.eval toA
    dsimp only
    rw [lo_up, f', g, n]
    rfl
  · unfold toInt
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    exact ⟨t0, t1⟩

end Range32

end AsIf.Machine
