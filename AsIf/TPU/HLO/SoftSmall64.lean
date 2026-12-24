import AsIf.TPU.HLO.SoftFused64
import AsIf.TPU.HLO.SoftFused32

/-!
The comparisons, the rounding to an integral value and the conversions of `Soft64`, which use
integers only, are those of `AsIf.Math64` for all words. A conversion to an integer also agrees
where C does not define it, since both sides take the low bits of the same integer.
-/

namespace AsIf.Math64.SoftSmall
open Grid Format Fused EFT Widen Parts Fma Soft

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x y : W64}

/-! ## Comparisons -/

theorem word_nan (h : D.inf < x.toNat % D.sign) : Ordered.word D x.toNat = 0 := Ordered.word_nan h

theorem word_fin (h : ¬ D.inf < x.toNat % D.sign) : Ordered.word D x.toNat =
    if 2^63 ≤ x.toNat then D.inf + 1 - x.toNat % 2^63 else D.inf + 1 + x.toNat % 2^63 := by
  rw [Ordered.word_of_nonnan D (show x.toNat < 2 * D.sign from x.isLt) (Nat.le_of_not_lt h)]
  unfold Ordered.signed Ordered.zero
  simp only [decide_eq_true_eq]
  rfl

theorem mag_same (x : W64) :
    (x == x &&& 0x7fffffffffffffff#64) = decide (x.toNat < 2^63) := by
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2^63 := mag_eq x
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, e]
  omega

theorem key_eq (x : W64) : (soft_key x).toNat =
    if 2^63 ≤ x.toNat then 2^63 - x.toNat % 2^63 else 2^63 + x.toNat % 2^63 := by
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2^63 := mag_eq x
  unfold soft_key
  dsimp only
  rw [mag_same]
  by_cases h : x.toNat < 2^63
  · rw [decide_eq_true h, Bool.cond_true, ite_eq_right (by omega), BitVec.toNat_add, e,
      show (0x8000000000000000#64).toNat = 2^63 from rfl]
    omega
  · rw [decide_eq_false h, Bool.cond_false, ite_eq_left (by omega), BitVec.toNat_sub, e,
      show (0x8000000000000000#64).toNat = 2^63 from rfl]
    omega

theorem ordered_eq (x y : W64) : soft_ordered x y =
    decide (¬ D.inf < x.toNat % D.sign ∧ ¬ D.inf < y.toNat % D.sign) := by
  unfold soft_ordered
  rw [nan_test, nan_test, ← Bool.decide_or, ← decide_not]
  exact decide_eq_decide.mpr not_or

theorem key_order (x y : W64) :
    (soft_ordered x y = true → 0 < Ordered.word binary64 x.toNat ∧
      ((soft_key x).toNat < (soft_key y).toNat ↔ Ordered.word binary64 x.toNat <
        Ordered.word binary64 y.toNat) ∧
      ((soft_key x).toNat = (soft_key y).toNat ↔ Ordered.word binary64 x.toNat =
        Ordered.word binary64 y.toNat)) ∧
    (soft_ordered x y = false →
      Ordered.word binary64 x.toNat = 0 ∨ Ordered.word binary64 y.toNat = 0) := by
  have inf : D.inf = 0x7ff0000000000000 := rfl
  have sign : D.sign = 2^63 := rfl
  rw [ordered_eq, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hx, hy⟩
    rw [key_eq, key_eq, show Ordered.word binary64 x.toNat = _ from word_fin hx,
      show Ordered.word binary64 y.toNat = _ from word_fin hy]
    rw [inf, sign] at hx hy
    rw [inf]
    split <;> split <;> omega
  · intro h
    by_cases hx : D.inf < x.toNat % D.sign
    · exact .inl (word_nan hx)
    · exact .inr (word_nan (by omega))

/-! ## Words and codes -/

/-- A sign bit in front of a code. -/
theorem or_word (s : Bool) {c : W64} (h : c.toNat < 2^63) :
    signBit s ||| c = BitVec.ofNat 64 (D.pack s c.toNat) := by
  have sn : D.sign = 2^63 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_or]
  unfold Format.pack
  rw [sn]
  cases s
  · change 0 ||| _ = c.toNat % 2^64
    rw [Nat.zero_or]
    omega
  · change 2^63 ||| _ = (2^63 + c.toNat) % 2^64
    have := Nat.two_pow_add_eq_or_of_lt h 1
    rw [Nat.mul_one] at this
    rw [← this]
    omega

/-- The code `k*2^p + m` has the value `m*2^k`, also for the first number of the next binade. -/
theorem value_code {p k m : Nat} (lo : k = 0 ∨ 2^p ≤ m) (hi : m ≤ 2*2^p) :
    value (2^p) (2^p*k + m) = m*2^k := by
  have pos := Nat.two_pow_pos p
  rcases Nat.lt_or_ge m (2*2^p) with lt | ge
  · exact (Dyadic.encoding pos lt lo).1
  · have e : m = 2*2^p := by omega
    have := (Dyadic.encoding (n := 2^p) (e := k+1) (m := 2^p) pos (by omega)
      (.inr (Nat.le_refl _))).1
    rw [e, show 2^p*k + 2*2^p = 2^p*(k+1) + 2^p by rw [Nat.mul_add]; omega, this, Nat.pow_succ]
    ac_rfl

/-- The value of a word with a nonzero exponent field. -/
theorem value_normal {p i : Nat} (h : 2^p ≤ i) :
    value (2^p) i = (2^p + i % 2^p) * 2^(i/2^p - 1) := by
  have pos := Nat.two_pow_pos p
  have one : 1 ≤ i/2^p := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have lt := Nat.mod_lt i pos
  have e : 2^p*(i/2^p - 1) + (2^p + i % 2^p) = i := by
    have a := Nat.div_add_mod i (2^p)
    obtain ⟨k, hk⟩ : ∃ k, i/2^p = k+1 := ⟨i/2^p - 1, by omega⟩
    rw [hk, Nat.mul_add] at a
    rw [hk, Nat.add_sub_cancel]
    omega
  have := value_code (p := p) (k := i/2^p - 1) (m := 2^p + i % 2^p) (.inr (by omega)) (by omega)
  rw [e] at this
  exact this

/-- A finite word from its sign and the number that a code stands for. -/
theorem store_code {s : Bool} {c N : Nat} (h : c ≤ D.inf) (e : value D.n c = N) :
    Float64.store (signed s N) s = BitVec.ofNat 64 (D.pack s c) := by
  apply BitVec.eq_of_toNat_eq
  have r : round D 1 N = c := by
    rw [← e, ← Nat.one_mul (value D.n c)]
    exact round_exact D Nat.one_pos h
  rw [Float64.stored, negative_signed, signed_natAbs, r, BitVec.toNat_ofNat]
  symm
  apply Nat.mod_eq_of_lt
  have := D.room
  unfold Format.pack
  rw [show D.sign = 2^63 from rfl] at this ⊢
  split <;> omega

/-! ## Quotients of a value by the unit `2^q` of the integers -/

/-- The nearest integer of a magnitude, ties to even. -/
def near (v d : Nat) : Nat := if d < 2*(v % d) ∨ (2*(v % d) = d ∧ v/d % 2 = 1) then v/d + 1 else v/d

theorem near_scale (v d : Nat) {k : Nat} (hk : 0 < k) : near (v*k) (d*k) = near v d := by
  unfold near
  rw [Nat.mul_div_mul_right _ _ hk, Nat.mul_mod_mul_right, ← Nat.mul_assoc]
  have a : d*k < 2*(v % d)*k ↔ d < 2*(v % d) := Nat.mul_lt_mul_right hk
  have b : 2*(v % d)*k = d*k ↔ 2*(v % d) = d := Nat.mul_right_cancel_iff hk
  simp only [a, b]

theorem nearestInt_signed (s : Bool) (v : Nat) {d : Nat} (hd : 0 < d) :
    MathCore.nearestInt (signed s v) d = signed s (near v d) := by
  have dm := Nat.div_add_mod v d
  have lt := Nat.mod_lt v hd
  unfold MathCore.nearestInt near
  dsimp only
  generalize v / d = q at *
  generalize v % d = r at *
  cases s
  · obtain ⟨a, b⟩ := (Int.ediv_emod_unique (a := (v : Int)) (b := (d : Int)) (q := (q : Int))
      (r := (r : Int)) (by omega)).mpr ⟨by rw [← dm]; simp [Int.add_comm], by omega, by omega⟩
    simp only [signed, Bool.false_eq_true, ↓reduceIte]
    rw [a, b]
    split <;> split <;> omega
  · simp only [signed, ↓reduceIte]
    by_cases r0 : r = 0
    · obtain ⟨a, b⟩ := (Int.ediv_emod_unique (a := -(v : Int)) (b := (d : Int)) (q := -(q : Int))
        (r := 0) (by omega)).mpr ⟨by rw [← dm, r0]; simp [Int.mul_neg], by omega, by omega⟩
      rw [a, b]
      split <;> split <;> omega
    · obtain ⟨a, b⟩ := (Int.ediv_emod_unique (a := -(v : Int)) (b := (d : Int))
        (q := -(q : Int) - 1) (r := (d : Int) - r) (by omega)).mpr
          ⟨by rw [← dm]; simp [Int.mul_neg, Int.mul_sub]; omega, by omega, by omega⟩
      rw [a, b]
      split <;> split <;> omega

/-- The significand `m` and the exponent of a code, over the unit `2^q`. -/
theorem value_unit {p q i n : Nat} (h : 2^p ≤ i) (hn : n + i/2^p = q + 1) :
    ∃ E, value (2^p) i = (2^p + i % 2^p)*2^E ∧ 2^q = 2^n*2^E ∧ i = 2^p*E + (2^p + i % 2^p) := by
  have pos := Nat.two_pow_pos p
  have one : 1 ≤ i/2^p := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  obtain ⟨E, hE⟩ : ∃ E, i/2^p = E+1 := ⟨i/2^p - 1, by omega⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [value_normal h, hE, Nat.add_sub_cancel]
  · rw [← Nat.pow_add]; congr 1; omega
  · have a := Nat.div_add_mod i (2^p)
    rw [hE, Nat.mul_add] at a
    omega

/-- The integer part of a number is its shifted significand. -/
theorem value_div {p q i n : Nat} (h : 2^p ≤ i) (hn : n + i/2^p = q + 1) :
    value (2^p) i / 2^q = (2^p + i % 2^p)/2^n := by
  obtain ⟨E, a, b, _⟩ := value_unit h hn
  rw [a, b, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos E)]

/-- A number with a large exponent is an integer. -/
theorem value_big {p q i n : Nat} (h : 2^p ≤ i) (hn : i/2^p = q + 1 + n) :
    value (2^p) i = (2^p + i % 2^p)*2^n*2^q := by
  rw [value_normal h, hn, Nat.mul_assoc, ← Nat.pow_add]
  congr 2; omega

/-- The code `i`, cut below its bit `n` and raised by `u`, is the integer `m/2^n + u`. -/
theorem value_cut {p q i n u : Nat} (h : 2^p ≤ i) (hn : n + i/2^p = q + 1) (hp : n ≤ p)
    (hu : u ≤ 1) :
    value (2^p) ((i/2^n + u)*2^n) = ((2^p + i % 2^p)/2^n + u)*2^q := by
  obtain ⟨E, _, b, c⟩ := value_unit h hn
  have lt := Nat.mod_lt i (Nat.two_pow_pos p)
  have pn := Nat.two_pow_pos n
  generalize i % 2^p = f at *
  have e : 2^p = 2^(p-n)*2^n := by rw [← Nat.pow_add]; congr 1; omega
  have lo : 2^(p-n) ≤ (2^p + f)/2^n := by rw [Nat.le_div_iff_mul_le pn]; omega
  have hi : (2^p + f)/2^n < 2*2^(p-n) := by
    rw [Nat.div_lt_iff_lt_mul pn, Nat.mul_assoc, ← e]; omega
  have di : i/2^n = 2^(p-n)*E + (2^p + f)/2^n := by
    conv => lhs; rw [c]
    rw [show 2^p*E + (2^p + f) = 2^p + f + 2^n*(2^(p-n)*E) by
      conv => lhs; rw [e]
      conv => rhs; rw [e]
      rw [Nat.add_comm]; congr 1; ac_rfl]
    rw [Nat.add_mul_div_left _ _ pn, Nat.add_comm]
  rw [di, b, show (2^(p-n)*E + (2^p + f)/2^n + u)*2^n = 2^p*E + ((2^p + f)/2^n + u)*2^n by
    rw [Nat.add_assoc, Nat.add_mul]; congr 1
    conv => rhs; rw [e]
    ac_rfl]
  have l1 := Nat.mul_le_mul_right (2^n) (show 2^(p-n) ≤ (2^p + f)/2^n + u by omega)
  have l2 := Nat.mul_le_mul_right (2^n) (show (2^p + f)/2^n + u ≤ 2*2^(p-n) by omega)
  rw [← e] at l1
  rw [Nat.mul_assoc, ← e] at l2
  rw [value_code (.inr l1) l2, Nat.mul_assoc]

/-- The step that the code makes to the nearest integer. The bits above `n` of the code and of the
significand have the same parity. -/
theorem near_step {p q i n : Nat} (h : 2^p ≤ i) (hn : n + i/2^p = q + 1) (hp : n ≤ p) (h1 : 1 ≤ n)
    (par : n < p ∨ i/2^p % 2 = 1) :
    near (value (2^p) i) (2^q) = (2^p + i % 2^p)/2^n +
      if 2^(n-1) < i % 2^n ∨ (i % 2^n = 2^(n-1) ∧ i/2^n % 2 = 1) then 1 else 0 := by
  obtain ⟨E, a, b, c⟩ := value_unit h hn
  have pn := Nat.two_pow_pos n
  have e : 2^p = 2^n*2^(p-n) := by rw [← Nat.pow_add]; congr 1; omega
  have two : 2^n = 2*2^(n-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have ex : i/2^p = E + 1 := by
    have := Nat.div_add_mod i (2^p)
    have := Nat.two_pow_pos p
    apply Nat.eq_of_mul_eq_mul_left this
    rw [Nat.mul_add]; omega
  rw [a, b, near_scale _ _ (Nat.two_pow_pos E)]
  generalize hm : 2^p + i % 2^p = m at *
  have split : i = m + 2^n*(2^(p-n)*E) := by rw [← Nat.mul_assoc, ← e]; omega
  have di : i/2^n = m/2^n + 2^(p-n)*E := by
    conv => lhs; rw [split]
    exact Nat.add_mul_div_left _ _ pn
  have mo : i % 2^n = m % 2^n := by
    conv => lhs; rw [split]
    exact Nat.add_mul_mod_self_left _ _ _
  have even : 2^(p-n)*E % 2 = 0 := by
    rcases par with par | par
    · rw [show 2^(p-n) = 2*2^(p-n-1) by rw [← Nat.pow_succ']; congr 1; omega, Nat.mul_assoc]
      exact Nat.mul_mod_right _ _
    · rw [Nat.mul_mod, show E % 2 = 0 by omega]
      simp
  rw [di, mo]
  unfold near
  generalize m % 2^n = r at *
  generalize m / 2^n = t at *
  generalize 2^(p-n)*E = w at *
  generalize 2^(n-1) = k at *
  rw [two]
  split <;> split <;> omega

/-! ## Rounding to an integral value -/

/-- An integer that is a number, with the sign of a zero. -/
theorem integer_code {s : Bool} {N c : Nat} (h : c ≤ D.inf) (e : value D.n c = N*2^1074) :
    dofInteger (signed s N) s = BitVec.ofNat 64 (D.pack s c) := by
  unfold dofInteger
  rw [← store_code h e, signed_scale, Int.natCast_pow]
  rfl

theorem integral_nan (f : Int → Int) (h : D.inf < x.toNat % D.sign) :
    dintegral f x = 0x7ff8000000000000#64 :=
  (ite_eq_right (show ¬ x.toNat % D.sign < D.inf by omega)).trans
    (ite_eq_right (show ¬ x.toNat % D.sign = D.inf by omega))

theorem integral_inf (f : Int → Int) (h : x.toNat % D.sign = D.inf) : dintegral f x = x :=
  (ite_eq_right (show ¬ x.toNat % D.sign < D.inf by omega)).trans (ite_eq_left h)

theorem rint_fin (h : x.toNat % D.sign < D.inf) : drint x =
    dofInteger (signed (sg x) (near (value D.n (x.toNat % D.sign)) (2^1074))) (sg x) := by
  unfold drint dintegral
  rw [ite_eq_left h, val_word]
  exact congrArg (dofInteger · (sg x)) (nearestInt_signed (sg x) _ (Nat.two_pow_pos 1074))

theorem and_one (x : W64) : (x &&& 1#64 != 0#64) = decide (x.toNat % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
  change ¬ x.toNat &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]
  omega

/-- The rounding step of `soft_rint`: the code is cut below its bit `n`, and raised if the rest is
more than half, or half after an odd bit. -/
theorem cut_step {i n : W64} (h1 : 1 ≤ n.toNat) (h2 : n.toNat ≤ 52) (hi : i.toNat < 2^63) :
    let q := i >>> n.toNat
    let r := i - (q <<< n.toNat)
    let half := 1#64 <<< (n - 1#64).toNat
    let t := cond (BitVec.ult half r || (r == half && (q &&& 1#64 != 0#64))) (q + 1#64) q
    (t <<< n.toNat).toNat = (i.toNat/2^n.toNat + if 2^(n.toNat-1) < i.toNat % 2^n.toNat ∨
      (i.toNat % 2^n.toNat = 2^(n.toNat-1) ∧ i.toNat/2^n.toNat % 2 = 1) then 1 else 0) *
        2^n.toNat := by
  have pn := Nat.two_pow_pos n.toNat
  have le : 2^n.toNat ≤ 2^52 := Nat.pow_le_pow_right (by decide) h2
  have dm := Nat.div_add_mod i.toNat (2^n.toNat)
  have rl := Nat.mod_lt i.toNat pn
  have hq : (i >>> n.toNat).toNat = i.toNat/2^n.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have small := Nat.div_le_self i.toNat (2^n.toNat)
  rw [Nat.mul_comm] at dm
  dsimp only
  generalize i >>> n.toNat = q at *
  have hr : (i - (q <<< n.toNat)).toNat = i.toNat % 2^n.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hq,
      Nat.mod_eq_of_lt (a := i.toNat/2^n.toNat*2^n.toNat) (by omega)]
    omega
  have hh : (1#64 <<< (n - 1#64).toNat).toNat = 2^(n.toNat-1) := by
    have p : 2^(n.toNat-1) ≤ 2^51 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, show (1#64).toNat = 1 from rfl,
      show (2^64 - 1 + n.toNat) % 2^64 = n.toNat - 1 by omega, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  generalize i - (q <<< n.toNat) = r at *
  generalize 1#64 <<< (n - 1#64).toNat = half at *
  rw [and_one, show (r == half) = decide (r.toNat = half.toNat) by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj],
    show BitVec.ult half r = decide (half.toNat < r.toNat) from BitVec.ult_eq_decide ..,
    ← Bool.decide_and, ← Bool.decide_or, hr, hh, hq]
  generalize i.toNat % 2^n.toNat = R at *
  generalize i.toNat / 2^n.toNat = Q at *
  generalize 2^(n.toNat-1) = H at *
  have cut (t : W64) (h : t.toNat ≤ Q + 1) : (t <<< n.toNat).toNat = t.toNat*2^n.toNat := by
    have := Nat.mul_le_mul_right (2^n.toNat) h
    rw [Nat.add_mul] at this
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases up : H < R ∨ (R = H ∧ Q % 2 = 1)
  · have e : (q + 1#64).toNat = Q + 1 := by
      rw [BitVec.toNat_add, hq, show (1#64).toNat = 1 from rfl]; omega
    rw [decide_eq_true up, Bool.cond_true, ite_eq_left up, cut _ (by omega), e]
  · rw [decide_eq_false up, Bool.cond_false, ite_eq_right up, cut _ (by omega), hq, Nat.add_zero]

/-- The result of `soft_rint` from its code. -/
theorem rint_word (h : x.toNat % D.sign < D.inf) {c : W64} (le : c.toNat ≤ D.inf)
    (e : value D.n c.toNat = near (value D.n (x.toNat % D.sign)) (2^1074) * 2^1074) :
    signBit (sg x) ||| c = drint x := by
  rw [rint_fin h, integer_code le e]
  exact or_word _ (Nat.lt_of_le_of_lt le D.room)

theorem near_zero {v d : Nat} (h : 2*v ≤ d) (hd : 0 < d) : near v d = 0 := by
  unfold near
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), ite_eq_right (by omega)]

theorem near_one {v d : Nat} (h : d < 2*v) (lt : v < d) : near v d = 1 := by
  unfold near
  rw [Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt, ite_eq_left (.inl h)]

theorem near_mul (v : Nat) {d : Nat} (hd : 0 < d) : near (v*d) d = v := by
  unfold near
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hd, ite_eq_right (by omega)]

/-! ## Conversions from and to integers -/

theorem significand_eq (i : W64) :
    ((i &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat = 2^52 + i.toNat % 2^52 := by
  have f := frac_eq i
  have := Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt i.toNat (Nat.two_pow_pos 52)) 1
  rw [Nat.mul_one] at this
  rw [BitVec.toNat_or, f, Nat.or_comm, this]
  rfl

/-- The low bits of an integer with a sign. `a` is true for a positive one. -/
theorem trunc_word {v : W64} {a : Bool} {V : Nat} (h : v.toNat = V/2^1074 % 2^64) :
    cond a v (0#64 - v) = BitVec.ofInt 64 ((signed (!a) V).tdiv (2^1074)) := by
  have e : (2:Int)^1074 = ((2^1074 : Nat) : Int) := (Int.natCast_pow ..).symm
  rw [e]
  generalize 2^1074 = d at *
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  cases a
  · rw [Bool.cond_false, Bool.not_false]
    simp only [signed, ↓reduceIte]
    rw [Int.neg_tdiv, ← Int.ofNat_tdiv, BitVec.toNat_sub, h, show (0#64).toNat = 0 from rfl]
    generalize V/d = q
    omega
  · rw [Bool.cond_true, Bool.not_true]
    simp only [signed, Bool.false_eq_true, ↓reduceIte]
    rw [← Int.ofNat_tdiv, h]
    generalize V/d = q
    omega

/-- The sign of a zero does not matter to a nonzero integer. -/
theorem zero_flag {s : Bool} {N : Nat} (h : N ≠ 0) (a b : Bool) :
    dofInteger (signed s N) a = dofInteger (signed s N) b := by
  have e (f : Bool) : negative (signed s N * ((2^1074 : Nat) : Int)) f = s := by
    rw [negative_scale _ (Nat.two_pow_pos _)]
    cases s <;> simp [negative, signed, h]
    omega
  have two : (2:Int)^1074 = ((2^1074 : Nat) : Int) := (Int.natCast_pow ..).symm
  unfold dofInteger
  rw [two]
  apply BitVec.eq_of_toNat_eq
  rw [Float64.stored, Float64.stored, e, e]

/-- A nonzero integer in the format, by its magnitude. -/
theorem integer_round (s : Bool) {N : Nat} (h : N ≠ 0) (f : Bool) : dofInteger (signed s N) f =
    BitVec.ofNat 64 (D.pack s (round D 1 (N*2^1074))) := by
  have two : (2:Int)^1074 = ((2^1074 : Nat) : Int) := (Int.natCast_pow ..).symm
  rw [zero_flag h f s]
  unfold dofInteger
  rw [two, ← signed_scale]
  apply BitVec.eq_of_toNat_eq
  have c := Float64.stored (signed s (N*2^1074)) s
  rw [negative_signed, signed_natAbs] at c
  have lt := (Float64.store (signed s (N*2^1074)) s).isLt
  rw [BitVec.toNat_ofNat, c]
  rw [c] at lt
  exact (Nat.mod_eq_of_lt lt).symm

/-- **`soft_integer`** of a magnitude and a sign bit. A zero has no sign. -/
theorem integer_eq (v : W64) (s : Bool) :
    soft_integer v (signBit s) = dofInteger (signed s v.toNat) false := by
  unfold soft_integer
  dsimp only
  by_cases z : v = 0#64
  · rw [z, beq_self_eq_true, Bool.cond_true,
      show signed s (0#64).toNat = signed false 0 by cases s <;> rfl,
      integer_code (c := 0) (Nat.zero_le _) (by rw [Nat.zero_mul]; decide)]
    rfl
  have v0 : v.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
  have n1 : (BitVec.setWidth 64 (clzll v)).toNat = (clzll v).toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := (clzll v).isLt; omega)
  obtain ⟨a, b, c, _⟩ := Soft32.shift_top (Nat.pos_of_ne_zero v0)
  rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false, n1, integer_round s v0]
  have top := (v <<< (clzll v).toNat).isLt
  rw [a] at top
  have he : (2261#64 - BitVec.setWidth 64 (clzll v)).toNat = 2261 - (clzll v).toNat := by
    rw [BitVec.toNat_sub, n1, show (2261#64).toNat = 2261 from rfl]; omega
  generalize 2261#64 - BitVec.setWidth 64 (clzll v) = e at he ⊢
  generalize (clzll v).toNat = n at *
  generalize v <<< n = w at *
  have hm : ((BitVec.setWidth 128 w) <<< 63).toNat = v.toNat*2^n*2^63 := by
    rw [BitVec.toNat_shiftLeft, toNat_widen, Nat.shiftLeft_eq, a]
    exact Nat.mod_eq_of_lt (by omega)
  generalize (BitVec.setWidth 128 w) <<< 63 = m at hm ⊢
  have code := round_even_eq (m := m) (e := e) (N := m.toNat*2^e.toNat) (by omega) (by omega)
    (by omega) fun j t _ => ⟨Nat.mul_lt_mul_right (Nat.two_pow_pos _),
      Nat.mul_right_cancel_iff (Nat.two_pow_pos _)⟩
  have unit : m.toNat*2^e.toNat = v.toNat*2^1074*2^1250 := by
    rw [hm, he, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      ← Nat.pow_add]
    congr 2; omega
  rw [signed_word, code, unit, ← round_scale D Nat.one_pos (Nat.two_pow_pos 1250), Nat.one_mul]

/-! ## Conversions between the formats -/

/-- The sign bit of a binary32 word at the position of binary64. -/
theorem widen_sign (x : W) :
    (BitVec.setWidth 64 (x &&& 0x80000000#32)) <<< 32 = signBit (Soft32.sg x) := by
  rw [Soft32.sign_of]
  cases Soft32.sg x <;> decide +kernel

theorem narrow_sign (x : W64) :
    BitVec.setWidth 32 ((x &&& 0x8000000000000000#64) >>> 32) = Soft32.signBit (sg x) := by
  rw [sign_of]
  cases sg x <;> decide +kernel

/-- A finite word of binary32 as a word of binary64, from the code of its value. -/
theorem widen_code {x : W} (h : x.toNat % S.sign < S.inf) {c : W64} (le : c.toNat ≤ D.inf)
    (e : value D.n c.toNat = value S.n (x.toNat % S.sign) * 2^925) :
    signBit (Soft32.sg x) ||| c = f2d x := by
  rw [or_word _ (Nat.lt_of_le_of_lt le D.room), f2d_store h, Soft32.val_word, ← signed_scale]
  exact (store_code le e).symm

/-- A finite word of binary64 as a word of binary32, from the code. -/
theorem narrow_code {x : W64} (h : x.toNat % D.sign < D.inf) {c : W}
    (e : c.toNat = round S (2^925) (value D.n (x.toNat % D.sign))) :
    Soft32.signBit (sg x) ||| c = d2f x := by
  have w : x.toNat = D.pack (sg x) (x.toNat % D.sign) := by
    conv => lhs; rw [← word_pack x]
    have := x.isLt
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    unfold Format.pack
    rw [show D.sign = 2^63 from rfl]
    split <;> omega
  rw [d2f_code w h, ← e]
  exact Soft32.signed_word _ (by rw [e]; exact Soft32.round_le (Nat.two_pow_pos _))

end AsIf.Math64.SoftSmall

namespace AsIf.Math64
open Grid Format Fused EFT Widen Parts Fma Soft SoftSmall

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **`soft_lt` is `<` of binary64**, for all pairs of words. -/
theorem soft_lt_eq (x y : W64) : soft_lt x y = dlt x y := by
  obtain ⟨a, b⟩ := key_order x y
  unfold soft_lt dlt Ordered.ordLt
  rw [show BitVec.ult (soft_key x) (soft_key y) = decide ((soft_key x).toNat < (soft_key y).toNat)
    from BitVec.ult_eq_decide ..]
  cases h : soft_ordered x y
  · have := b h
    rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
    omega
  · have := a h
    rw [Bool.true_and]
    exact decide_eq_decide.mpr (by omega)

/-- **`soft_le` is `<=` of binary64.** -/
theorem soft_le_eq (x y : W64) : soft_le x y = dle x y := by
  obtain ⟨a, b⟩ := key_order x y
  unfold soft_le dle Ordered.ordLe
  rw [show BitVec.ule (soft_key x) (soft_key y) = decide ((soft_key x).toNat ≤ (soft_key y).toNat)
    from BitVec.ule_eq_decide ..]
  cases h : soft_ordered x y
  · have := b h
    rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
    omega
  · have := a h
    rw [Bool.true_and]
    exact decide_eq_decide.mpr (by omega)

/-- **`soft_eq` is `==` of binary64.** -/
theorem soft_eq_eq (x y : W64) : soft_eq x y = deq x y := by
  obtain ⟨a, b⟩ := key_order x y
  unfold soft_eq deq Ordered.ordEq
  rw [show (soft_key x == soft_key y) = decide ((soft_key x).toNat = (soft_key y).toNat) by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj]]
  cases h : soft_ordered x y
  · have := b h
    rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
    omega
  · have := a h
    rw [Bool.true_and]
    exact decide_eq_decide.mpr (by omega)

/-- **`soft_rint` is the rounding to the nearest integral value**, ties to even, with the sign of a
zero. -/
theorem soft_rint_eq (x : W64) : soft_rint x = drint x := by
  have inf : D.inf = 0x7ff0000000000000 := rfl
  have n : D.n = 2^52 := rfl
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have unit : 0 < 2^1074 := Nat.two_pow_pos _
  unfold soft_rint
  dsimp only
  rw [nan_test, sign_of]
  by_cases nan : D.inf < x.toNat % D.sign
  · rw [decide_eq_true nan]
    exact (integral_nan _ nan).symm
  rw [decide_eq_false nan, Bool.cond_false]
  generalize x &&& 0x7fffffffffffffff#64 = i at e ⊢
  rw [show BitVec.ule 0x4330000000000000#64 i = decide (0x4330000000000000 ≤ i.toNat) from
      BitVec.ule_eq_decide ..,
    show BitVec.ule i 0x3fe0000000000000#64 = decide (i.toNat ≤ 0x3fe0000000000000) from
      BitVec.ule_eq_decide ..,
    show BitVec.ult i 0x3ff0000000000000#64 = decide (i.toNat < 0x3ff0000000000000) from
      BitVec.ult_eq_decide ..]
  by_cases big : 0x4330000000000000 ≤ i.toNat
  · rw [decide_eq_true big, Bool.cond_true]
    by_cases top : x.toNat % D.sign = D.inf
    · exact (integral_inf _ top).symm
    have fin : x.toNat % D.sign < D.inf := by omega
    have v := value_big (p := 52) (q := 1074) (i := i.toNat) (n := i.toNat/2^52 - 1075) (by omega)
      (by omega)
    rw [rint_fin fin, ← e, n, v, near_mul _ unit,
      integer_code (c := i.toNat) (by omega) (by rw [n, v]), e]
    exact (word_pack x).symm
  rw [decide_eq_false big, Bool.cond_false]
  have fin : x.toNat % D.sign < D.inf := by omega
  have half : value D.n 0x3fe0000000000000 = 2^1073 := by decide +kernel
  have one : value D.n 0x3ff0000000000000 = 2^1074 := by decide +kernel
  have two : 2^1074 = 2*2^1073 := by rw [← Nat.pow_succ']
  by_cases low : i.toNat ≤ 0x3fe0000000000000
  · have := monotone D.nt low
    rw [decide_eq_true low, Bool.cond_true, ← rint_word fin (c := 0#64) (Nat.zero_le _) (by
      rw [← e, near_zero (by omega) unit, Nat.zero_mul]; decide)]
    exact (BitVec.or_zero ..).symm
  rw [decide_eq_false low, Bool.cond_false]
  by_cases mid : i.toNat < 0x3ff0000000000000
  · have a := increasing D.nt mid
    have b := increasing D.nt (Nat.lt_of_not_le low)
    rw [decide_eq_true mid, Bool.cond_true]
    exact rint_word fin (by decide) (by
      rw [← e, near_one (by omega) (by omega), Nat.one_mul]; exact one)
  rw [decide_eq_false mid, Bool.cond_false]
  have hs : (i >>> 52).toNat = i.toNat/2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hn : (1075#64 - (i >>> 52)).toNat = 1075 - i.toNat/2^52 := by
    rw [BitVec.toNat_sub, hs, show (1075#64).toNat = 1075 from rfl]; omega
  generalize 1075#64 - (i >>> 52) = k at hn ⊢
  have cut := cut_step (i := i) (n := k) (by omega) (by omega) (by omega)
  have nh : k.toNat + i.toNat/2^52 = 1074 + 1 := by omega
  have step := near_step (p := 52) (q := 1074) (i := i.toNat) (n := k.toNat) (by omega) nh
    (by omega) (by omega) (by omega)
  have val := value_cut (p := 52) (q := 1074) (i := i.toNat) (n := k.toNat)
    (u := if 2^(k.toNat-1) < i.toNat % 2^k.toNat ∨ (i.toNat % 2^k.toNat = 2^(k.toNat-1) ∧
      i.toNat/2^k.toNat % 2 = 1) then 1 else 0) (by omega) nh (by omega) (by split <;> omega)
  dsimp only at cut ⊢
  rw [← step, ← cut] at val
  refine rint_word fin ?_ (by rw [← e]; exact val)
  have a := Nat.div_mul_le_self i.toNat (2^k.toNat)
  have b : 2^k.toNat ≤ 2^52 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [cut, Nat.add_mul]
  split <;> omega

/-- **`soft_to_i64` is the conversion to an integer**, cut toward zero. If the integer does not fit,
also for an infinity or a NaN, both sides are its low 64 bits. -/
theorem soft_to_i64_eq (x : W64) : soft_to_i64 x = d2i64 x := by
  have n : D.n = 2^52 := rfl
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2^63 := mag_eq x
  have unit : 0 < 2^1074 := Nat.two_pow_pos _
  unfold soft_to_i64 d2i64
  dsimp only
  rw [mag_same, val_word]
  have s : decide (D.sign ≤ x.toNat) = !decide (x.toNat < 2^63) := by
    rw [← decide_not]; exact decide_eq_decide.mpr Nat.not_lt.symm
  rw [s, show x.toNat % D.sign = x.toNat % 2^63 from rfl, ← e]
  have li : (x &&& 0x7fffffffffffffff#64).toNat < 2^63 := by omega
  generalize x &&& 0x7fffffffffffffff#64 = i at li ⊢
  have he : (i >>> 52).toNat = i.toNat/2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm := significand_eq i
  generalize i >>> 52 = k at *
  generalize (i &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  rw [show BitVec.ult k 1023#64 = decide (k.toNat < 1023) from BitVec.ult_eq_decide ..,
    show BitVec.ult k 1075#64 = decide (k.toNat < 1075) from BitVec.ult_eq_decide ..]
  apply trunc_word
  by_cases low : k.toNat < 1023
  · have := increasing D.nt (show i.toNat < 0x3ff0000000000000 by omega)
    rw [show value D.n 0x3ff0000000000000 = 2^1074 by decide +kernel] at this
    rw [decide_eq_true low, Bool.cond_true, Nat.div_eq_of_lt this]
    rfl
  rw [decide_eq_false low, Bool.cond_false]
  by_cases mid : k.toNat < 1075
  · have hk : (1075#64 - k).toNat = 1075 - k.toNat := by
      rw [BitVec.toNat_sub, show (1075#64).toNat = 1075 from rfl]; omega
    have small := Nat.div_le_self (2^52 + i.toNat % 2^52) (2^(1075 - k.toNat))
    rw [decide_eq_true mid, Bool.cond_true, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hk,
      hm, n, value_div (n := 1075 - k.toNat) (by omega) (by omega)]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by omega))).symm
  · have hk : (k - 1075#64).toNat = k.toNat - 1075 := by
      rw [BitVec.toNat_sub, show (1075#64).toNat = 1075 from rfl]; omega
    rw [decide_eq_false mid, Bool.cond_false, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hk, hm, n,
      value_big (q := 1074) (n := k.toNat - 1075) (by omega) (by omega), Nat.mul_div_cancel _ unit]

/-- **`soft_to_i32`** is the same for 32 bits. -/
theorem soft_to_i32_eq (x : W64) : soft_to_i32 x = d2i32 x := by
  unfold soft_to_i32
  rw [soft_to_i64_eq]
  unfold d2i64 d2i32
  generalize (Float64.val x).tdiv (2^1074) = z
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

/-- **`soft_of_u64` is the binary64 number nearest to an unsigned integer.** -/
theorem soft_of_u64_eq (v : W64) : soft_of_u64 v = u64d v := by
  have := integer_eq v false
  rw [show signed false v.toNat = (v.toNat : Int) from rfl] at this
  exact this

/-- **`soft_of_u32`** is the same for 32 bits. -/
theorem soft_of_u32_eq (v : W) : soft_of_u32 v = u32d v := by
  have := soft_of_u64_eq (BitVec.setWidth 64 v)
  have e : (BitVec.setWidth 64 v).toNat = v.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
  unfold u64d at this
  rw [e] at this
  exact this

/-- **`soft_of_i64` is the binary64 number nearest to a signed integer.** -/
theorem soft_of_i64_eq (v : W64) : soft_of_i64 v = i64d v := by
  have lv := v.isLt
  have s : D.sign = 2^63 := rfl
  unfold soft_of_i64 i64d
  dsimp only
  rw [sign_of]
  unfold sg
  rw [s]
  by_cases h : 2^63 ≤ v.toNat
  · have hv : (0#64 - v).toNat = 2^64 - v.toNat := by
      rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]; omega
    rw [decide_eq_true h, show (signBit true == 0#64) = false by decide +kernel, Bool.cond_false,
      integer_eq _ true, hv]
    have i : v.toInt = signed true (2^64 - v.toNat) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega)]
      simp only [signed, ↓reduceIte]
      omega
    rw [i]
  · rw [decide_eq_false h, show (signBit false == 0#64) = true by decide +kernel, Bool.cond_true,
      integer_eq _ false]
    have i : v.toInt = signed false v.toNat := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
      rfl
    rw [i]

/-- **`soft_of_i32`** is the same for 32 bits. -/
theorem soft_of_i32_eq (v : W) : soft_of_i32 v = i32d v := by
  unfold soft_of_i32
  rw [soft_of_i64_eq]
  unfold i64d i32d
  rw [BitVec.toInt_signExtend_of_le (by decide)]

/-- **`soft_widen` is the conversion from binary32**, which is exact. A NaN becomes
`0x7ff8000000000000`. -/
theorem soft_widen_eq (x : W) : soft_widen x = f2d x := by
  have inf : S.inf = 0x7f800000 := rfl
  have dinf : D.inf = 0x7ff0000000000000 := rfl
  have n : S.n = 2^23 := rfl
  have dn : D.n = 2^52 := rfl
  have e : (BitVec.setWidth 64 (x &&& 0x7fffffff#32)).toNat = x.toNat % S.sign := by
    rw [BitVec.toNat_setWidth, Soft32.mag_eq, show S.sign = 2^31 from rfl]; omega
  unfold soft_widen
  dsimp only
  rw [widen_sign]
  generalize BitVec.setWidth 64 (x &&& 0x7fffffff#32) = i at e ⊢
  rw [show BitVec.ult 0x7f800000#64 i = decide (0x7f800000 < i.toNat) from BitVec.ult_eq_decide ..,
    show BitVec.ule 0x800000#64 i = decide (0x800000 ≤ i.toNat) from BitVec.ule_eq_decide ..,
    show (i == 0x7f800000#64) = decide (i.toNat = 0x7f800000) by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; rfl,
    show (i == 0#64) = decide (i.toNat = 0) by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; rfl]
  by_cases nan : 0x7f800000 < i.toNat
  · unfold f2d
    rw [decide_eq_true nan, show read binary32 x.toNat = .nan from
      Soft32.read_nan (by rw [← e]; exact nan)]
    rfl
  rw [decide_eq_false nan, Bool.cond_false]
  by_cases top : i.toNat = 0x7f800000
  · unfold f2d
    rw [decide_eq_true top, Bool.cond_true,
      show read binary32 x.toNat = .infinity (Soft32.sg x) from
      Soft32.read_inf (by rw [← e]; exact top)]
    exact inf_word _
  rw [decide_eq_false top, Bool.cond_false]
  have fin : x.toNat % S.sign < S.inf := by omega
  by_cases zero : i.toNat = 0
  · rw [decide_eq_true zero, Bool.cond_true, ← widen_code fin (c := 0#64) (Nat.zero_le _) (by
      rw [← e, zero, show value S.n 0 = 0 by decide, Nat.zero_mul]; decide)]
    exact (BitVec.or_zero ..).symm
  rw [decide_eq_false zero, Bool.cond_false]
  by_cases normal : 0x800000 ≤ i.toNat
  · have hc : ((i <<< 29) + 0x3800000000000000#64).toNat = i.toNat*2^29 + 896*2^52 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        show (0x3800000000000000#64).toNat = 896*2^52 from rfl]
      omega
    rw [decide_eq_true normal, Bool.cond_true]
    refine widen_code fin (by omega) ?_
    obtain ⟨E, hE⟩ : ∃ E, i.toNat/2^23 = E+1 := ⟨i.toNat/2^23 - 1, by omega⟩
    have a := Nat.div_add_mod i.toNat (2^23)
    rw [hc, ← e, dn, n, value_normal (p := 23) (by omega), hE, Nat.add_sub_cancel,
      show i.toNat*2^29 + 896*2^52 = 2^52*(E + 896) + (2^23 + i.toNat % 2^23)*2^29 by omega,
      value_code (.inr (by omega)) (by omega), Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add,
      ← Nat.pow_add, show 29 + (E + 896) = E + 925 by omega]
  rw [decide_eq_false normal, Bool.cond_false]
  obtain ⟨_, a, b, c⟩ := Soft32.shift_top (Nat.pos_of_ne_zero zero)
  have n1 : (BitVec.setWidth 64 (clzll i)).toNat = (clzll i).toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have big : 41 ≤ (clzll i).toNat := by
    apply Nat.le_of_not_lt
    intro h
    have p : 2^(clzll i).toNat ≤ 2^40 := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul (show i.toNat ≤ 2^23 - 1 by omega) p
    omega
  have hk : (BitVec.setWidth 64 (clzll i) - 11#64).toNat = (clzll i).toNat - 11 := by
    rw [BitVec.toNat_sub, n1, show (11#64).toNat = 11 from rfl]; omega
  generalize BitVec.setWidth 64 (clzll i) - 11#64 = k at hk ⊢
  generalize (clzll i).toNat = z at *
  obtain rfl : z = k.toNat + 11 := by omega
  have lo : 2^52 ≤ i.toNat*2^k.toNat := by
    rw [Nat.pow_add, ← Nat.mul_assoc] at a; omega
  have hi : i.toNat*2^k.toNat < 2^53 := by
    calc i.toNat*2^k.toNat < 2^(64-(k.toNat+11))*2^k.toNat :=
          Nat.mul_lt_mul_of_pos_right c (Nat.two_pow_pos _)
      _ = 2^53 := by rw [← Nat.pow_add]; congr 1; omega
  have hs : (i <<< k.toNat).toNat = i.toNat*2^k.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (925#64 - k).toNat = 925 - k.toNat := by
    rw [BitVec.toNat_sub, show (925#64).toNat = 925 from rfl]; omega
  have hc : (((925#64 - k) <<< 52) + (i <<< k.toNat)).toNat =
      2^52*(925 - k.toNat) + i.toNat*2^k.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs, hb]; omega
  have low := (Dyadic.encoding (n := 2^23) (e := 0) (m := i.toNat) (by decide) (by omega)
    (.inl rfl)).1
  rw [Nat.mul_zero, Nat.zero_add] at low
  refine widen_code fin (by omega) ?_
  rw [hc, ← e, dn, n, value_code (.inr lo) (by omega), low, Nat.pow_zero, Nat.mul_one,
    Nat.mul_assoc, ← Nat.pow_add]
  congr 2; omega

/-- The rounding of `soft_narrow`. The integer `m` counts units of `2^-n`, and `b` is the exponent
of the result. -/
theorem narrow_round {m n b : W64} (h1 : 1 ≤ n.toNat) (h2 : n.toNat ≤ 54) (hm : m.toNat < 2^53)
    (hb : b.toNat ≤ 253) (fit : b.toNat = 0 ∨ 2^(n.toNat + 23) ≤ m.toNat)
    (small : m.toNat < 2^(n.toNat + 24)) :
    let q := m >>> n.toNat
    let r := m - (q <<< n.toNat)
    let half := 1#64 <<< (n - 1#64).toNat
    let c := (b <<< 23) + q
    let c := cond (BitVec.ult half r || (r == half && (q &&& 1#64 != 0#64))) (c + 1#64) c
    (BitVec.setWidth 32 c).toNat = round S (2^n.toNat) (m.toNat*2^b.toNat) := by
  have inf : S.inf = 0x7f800000 := rfl
  have pn := Nat.two_pow_pos n.toNat
  have dm := Nat.div_add_mod m.toNat (2^n.toNat)
  have rl := Nat.mod_lt m.toNat pn
  have hq : (m >>> n.toNat).toNat = m.toNat/2^n.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have q24 : m.toNat/2^n.toNat < 2^24 := by
    rw [Nat.div_lt_iff_lt_mul pn, ← Nat.pow_add, Nat.add_comm]; exact small
  have e1 : 2^(n.toNat + 23) = 2^n.toNat*2^23 := Nat.pow_add ..
  have e2 : 2^(n.toNat + 24) = 2*(2^n.toNat*2^23) := by
    rw [show n.toNat + 24 = n.toNat + 23 + 1 from rfl, Nat.pow_succ' (n := n.toNat + 23), e1]
  have two : 2^n.toNat = 2*2^(n.toNat-1) := by
    rw [← Nat.pow_succ', show (n.toNat - 1).succ = n.toNat by omega]
  -- The exact statement on the grid with `n` more bits.
  have enc := (Dyadic.encoding (n := 2^n.toNat*2^23) (e := b.toNat) (m := m.toNat)
    (Nat.mul_pos pn (by decide)) (by rw [← e2]; exact small) (by rw [← e1]; exact fit)).1
  have near := narrow_correct (n := 2^23) (d := 2^n.toNat) (by decide) pn
    (2^n.toNat*2^23*b.toNat + m.toNat)
  rw [enc] at near
  rw [round_of_nearest S pn near]
  have xd : (2^n.toNat*2^23*b.toNat + m.toNat)/2^n.toNat = 2^23*b.toNat + m.toNat/2^n.toNat := by
    rw [Nat.mul_assoc]; exact Nat.mul_add_div pn _ _
  have xm : (2^n.toNat*2^23*b.toNat + m.toNat) % 2^n.toNat = m.toNat % 2^n.toNat := by
    rw [Nat.mul_assoc]; exact Nat.mul_add_mod _ _ _
  unfold Grid.narrow
  dsimp only
  rw [xd, xm]
  clear near enc xd xm fit small e1 e2
  rw [Nat.mul_comm] at dm
  generalize m >>> n.toNat = q at *
  have hr : (m - (q <<< n.toNat)).toNat = m.toNat % 2^n.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hq,
      Nat.mod_eq_of_lt (a := m.toNat/2^n.toNat*2^n.toNat) (by omega)]
    omega
  have hh : (1#64 <<< (n - 1#64).toNat).toNat = 2^(n.toNat-1) := by
    have p : 2^(n.toNat-1) ≤ 2^53 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, show (1#64).toNat = 1 from rfl,
      show (2^64 - 1 + n.toNat) % 2^64 = n.toNat - 1 by omega, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have hc : ((b <<< 23) + q).toNat = 2^23*b.toNat + m.toNat/2^n.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hq]; omega
  generalize m - (q <<< n.toNat) = r at *
  generalize 1#64 <<< (n - 1#64).toNat = half at *
  generalize (b <<< 23) + q = c at *
  rw [and_one, show (r == half) = decide (r.toNat = half.toNat) by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj],
    show BitVec.ult half r = decide (half.toNat < r.toNat) from BitVec.ult_eq_decide ..,
    ← Bool.decide_and, ← Bool.decide_or, hr, hh, hq, BitVec.toNat_setWidth, inf]
  generalize m.toNat % 2^n.toNat = R at *
  generalize m.toNat / 2^n.toNat = Q at *
  generalize 2^(n.toNat-1) = H at *
  have le : 2^23*b.toNat + Q + 1 ≤ 0x7f800000 := by clear dm rl hr hh; omega
  by_cases up : H < R ∨ (R = H ∧ Q % 2 = 1)
  · rw [decide_eq_true up, Bool.cond_true, ite_eq_left (by omega), BitVec.toNat_add, hc,
      show (1#64).toNat = 1 from rfl]
    clear up dm rl hr hh hc hq q24 two pn hm h1 h2
    generalize 2^23*b.toNat + Q + 1 = t at *
    omega
  · rw [decide_eq_false up, Bool.cond_false, ite_eq_right (by omega), hc]
    omega

/-- **`soft_narrow` is the conversion to binary32**, one rounding to nearest even. A NaN becomes
`0x7fc00000`. -/
theorem soft_narrow_eq (x : W64) : soft_narrow x = d2f x := by
  have dinf : D.inf = 0x7ff0000000000000 := rfl
  have dn : D.n = 2^52 := rfl
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have unit : 0 < 2^925 := Nat.two_pow_pos _
  unfold soft_narrow
  dsimp only
  rw [nan_test, narrow_sign]
  by_cases nan : D.inf < x.toNat % D.sign
  · unfold d2f
    rw [decide_eq_true nan, show read binary64 x.toNat = .nan from Soft.read_nan nan]
    rfl
  rw [decide_eq_false nan, Bool.cond_false]
  generalize x &&& 0x7fffffffffffffff#64 = i at e ⊢
  have he : (i >>> 52).toNat = i.toNat/2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm := significand_eq i
  generalize i >>> 52 = k at *
  generalize (i &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  rw [show BitVec.ult k 872#64 = decide (k.toNat < 872) from BitVec.ult_eq_decide ..,
    show BitVec.ule 1151#64 k = decide (1151 ≤ k.toNat) from BitVec.ule_eq_decide ..,
    show BitVec.ult k 897#64 = decide (k.toNat < 897) from BitVec.ult_eq_decide ..]
  by_cases low : k.toNat < 872
  · -- Less than half of the smallest number.
    have fin : x.toNat % D.sign < D.inf := by omega
    have lt := increasing D.nt (show i.toNat < 872*2^52 by omega)
    have v : value D.n (872*2^52) = 2^923 := by decide +kernel
    rw [v] at lt
    have z : round S (2^925) (value D.n i.toNat) = 0 := by
      have a := (round_correct S unit (value D.n i.toNat)).2 0 S.pos
      rw [show value S.n 0 = 0 by decide, show value S.n (0+1) = 1 by decide] at a
      have two : 2^925 = 4*2^923 := by decide +kernel
      apply Nat.eq_zero_of_not_pos
      intro p
      have := a.mp p
      unfold Above at this
      omega
    rw [decide_eq_true low, Bool.cond_true, ← narrow_code fin (c := 0#32) (by rw [← e, z]; rfl)]
    exact (BitVec.or_zero ..).symm
  rw [decide_eq_false low, Bool.cond_false]
  by_cases top : 1151 ≤ k.toNat
  · rw [decide_eq_true top, Bool.cond_true]
    by_cases inf : x.toNat % D.sign = D.inf
    · unfold d2f
      rw [show read binary64 x.toNat = .infinity (sg x) from Soft.read_inf inf]
      exact Soft32.inf_word _
    have fin : x.toNat % D.sign < D.inf := by omega
    refine narrow_code fin ?_
    -- At least the first number after the largest one.
    have le := monotone D.nt (show 1151*2^52 ≤ i.toNat by omega)
    have v : value D.n (1151*2^52) = 2^925 * value S.n S.inf := by decide +kernel
    rw [v] at le
    have a := round_mono S unit unit (Nat.mul_le_mul_left (2^925) le)
    rw [round_exact S unit (Nat.le_refl _), e] at a
    exact Nat.le_antisymm a (round_correct S unit _).1
  rw [decide_eq_false top, Bool.cond_false]
  have fin : x.toNat % D.sign < D.inf := by omega
  refine narrow_code fin ?_
  have val := value_normal (p := 52) (i := i.toNat) (by omega)
  rw [← hm, ← he] at val
  obtain ⟨n, b, en, eb, h1, h2, h3, h4, h5, h6⟩ : ∃ n b : W64,
      cond (decide (k.toNat < 897)) (926#64 - k) 29#64 = n ∧
      cond (decide (k.toNat < 897)) 0#64 (k - 897#64) = b ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 54 ∧
      b.toNat ≤ 253 ∧ 29 ≤ n.toNat ∧ (b.toNat = 0 ∨ n.toNat = 29) ∧
      b.toNat + 926 = n.toNat + k.toNat := by
    by_cases c : k.toNat < 897
    · have : (926#64 - k).toNat = 926 - k.toNat := by
        rw [BitVec.toNat_sub, show (926#64).toNat = 926 from rfl]; omega
      have z : (0#64).toNat = 0 := rfl
      rw [decide_eq_true c]
      exact ⟨926#64 - k, 0#64, rfl, rfl, by omega, by omega, by omega, by omega, .inl rfl, by omega⟩
    · have : (k - 897#64).toNat = k.toNat - 897 := by
        rw [BitVec.toNat_sub, show (897#64).toNat = 897 from rfl]; omega
      have z : (29#64).toNat = 29 := rfl
      rw [decide_eq_false c]
      exact ⟨29#64, k - 897#64, rfl, rfl, by omega, by omega, by omega, by omega, .inr rfl,
        by omega⟩
  rw [en, eb, ← e, dn, val]
  have step := narrow_round (m := m) (n := n) (b := b) h1 h2 (by omega) h3
    (h5.imp id fun h => by rw [h]; omega)
    (Nat.lt_of_lt_of_le (show m.toNat < 2^53 by omega)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  refine step.trans (Soft32.round_ratio S (Nat.two_pow_pos _) unit ?_)
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    show b.toNat + 925 = k.toNat - 1 + n.toNat by omega]

end AsIf.Math64
