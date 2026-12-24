import AsIf.Machine.ArithWord
import AsIf.Machine.Math32.Table
import AsIf.Machine.Math32.Range

/-!
Bounds of words of 32 bits that a program computes with integer operations, and the equations
between words that need such a bound or that the compilers make for binary32 code: the index of a
table, the leading zeros of a subnormal number, and the sign bit that goes through a mask of four
signs.
-/

namespace AsIf.Machine

open AsIf.MathCore Sym

namespace Word32

/-! ### Bounds -/

/-- `l ≤ x ≤ h` -/
abbrev Within (l h : Nat) (x : W) : Prop := Span.Is x [(l, h)]

theorem within_iff {l h : Nat} {x : W} : Within l h x ↔ l ≤ x.toNat ∧ x.toNat ≤ h := by
  unfold Within Span.Is Span.mem Span.mem
  rw [Bool.or_false, Span.within_iff]

/-- The least and the largest word of a set. -/
def ends : Span → Nat × Nat
  | [] => (0, 0xffffffff)
  | [(a, b)] => (a, b)
  | (a, b)::l => match ends l with
    | (c, d) => (cond (Nat.ble a c) a c, cond (Nat.ble b d) d b)

theorem ends_has {x : W} : ∀ {S : Span}, Span.Is x S → Within (ends S).1 (ends S).2 x
  | [], h => by cases h
  | [(a, b)], h => h
  | (a, b)::q::l, h => by
    unfold Span.Is Span.mem at h
    rw [Bool.or_eq_true, Span.within_iff] at h
    have t : Span.Is x (q::l) → _ := ends_has (S := q::l)
    rw [within_iff] at t ⊢
    change cond (Nat.ble a (ends (q::l)).1) a (ends (q::l)).1 ≤ _ ∧
      _ ≤ cond (Nat.ble b (ends (q::l)).2) (ends (q::l)).2 b
    generalize ends (q::l) = p at *
    have u : (cond (Nat.ble a p.1) a p.1) ≤ a ∧ (cond (Nat.ble a p.1) a p.1) ≤ p.1 := by
      cases c : Nat.ble a p.1 with
      | true => exact ⟨Nat.le_refl _, Nat.ble_eq.mp c⟩
      | false =>
        have : ¬ a ≤ p.1 := fun g => by rw [Nat.ble_eq.mpr g] at c; cases c
        exact ⟨by rw [Bool.cond_false]; omega, Nat.le_refl _⟩
    have v : b ≤ (cond (Nat.ble b p.2) p.2 b) ∧ p.2 ≤ (cond (Nat.ble b p.2) p.2 b) := by
      cases c : Nat.ble b p.2 with
      | true => exact ⟨Nat.ble_eq.mp c, Nat.le_refl _⟩
      | false =>
        have : ¬ b ≤ p.2 := fun g => by rw [Nat.ble_eq.mpr g] at c; cases c
        exact ⟨Nat.le_refl _, by rw [Bool.cond_false]; omega⟩
    rcases h with h | h
    · omega
    · have := t h
      omega

variable {a b : W} {l h m n : Nat}

theorem and_within (a : W) (hm : m < 2^32) : Within 0 m (a &&& BitVec.ofNat 32 m) := by
  rw [within_iff, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
  exact ⟨Nat.zero_le _, Nat.and_le_right⟩

theorem add_within (ha : Within l h a) (hb : Within m n b) (s : h + n < 2^32) :
    Within (l + m) (h + n) (a + b) := by
  rw [within_iff] at *
  rw [BitVec.toNat_add]; omega

theorem sub_within (ha : Within l h a) (hb : Within m n b) (s : n ≤ l) :
    Within (l - n) (h - m) (a - b) := by
  rw [within_iff] at *
  have := a.isLt
  rw [BitVec.toNat_sub]; omega

theorem shr_within (ha : Within l h a) (k : Nat) : Within (l / 2^k) (h / 2^k) (a >>> k) := by
  rw [within_iff] at *
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.div_le_div_right ha.1, Nat.div_le_div_right ha.2⟩

theorem mul_within (ha : Within l h a) (c : Nat) (s : h * c < 2^32) :
    Within (l * c) (h * c) (a * BitVec.ofNat 32 c) := by
  have ⟨x, y⟩ := within_iff.mp ha
  have y := Nat.mul_le_mul_right c y
  rw [within_iff, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt y s)]
  exact ⟨Nat.mul_le_mul_right c x, y⟩

/-- An arithmetic shift of a word that is not negative. -/
theorem sar_small (ha : Within l h a) (s : h < 2^31) (k : Nat) : a.sshiftRight k = a >>> k := by
  have := (within_iff.mp ha).2
  exact BitVec.sshiftRight_eq_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))

theorem shl_within (ha : Within l h a) (k : Nat) (s : h * 2^k < 2^32) :
    Within (l * 2^k) (h * 2^k) (a <<< k) := by
  rw [within_iff] at *
  have u := Nat.mul_le_mul_right (2^k) ha.2
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt u s)]
  exact ⟨Nat.mul_le_mul_right _ ha.1, u⟩

/-- `m ||| b` is `m + b` if `b` is below the lowest bit of `m`. -/
theorem or_within (k : Nat) (hb : Within l h b) (s : h < 2^k) (d : m % 2^k = 0) (t : m + h < 2^32) :
    Within (m + l) (m + h) (BitVec.ofNat 32 m ||| b) := by
  rw [within_iff] at *
  have e : m = 2^k * (m / 2^k) := by have := Nat.div_add_mod m (2^k); omega
  have o := Nat.two_pow_add_eq_or_of_lt (Nat.lt_of_le_of_lt hb.2 s) (m / 2^k)
  rw [← e] at o
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← o]
  omega

theorem cond_within {p : Bool} (ha : Within l h a) (hb : Within m n b) :
    Within (cond (Nat.ble l m) l m) (cond (Nat.ble h n) n h) (cond p a b) := by
  have e := ends_has (x := cond p a b) (S := [(l, h), (m, n)]) (by
    cases p
    · unfold Span.Is Span.mem; rw [Bool.or_eq_true]; exact .inr hb
    · have := within_iff.mp ha
      unfold Span.Is Span.mem; rw [Bool.or_eq_true, Span.within_iff]; exact .inl this)
  exact e

theorem bit_within (p : Bool) : Within 0 1 (bit p) :=
  within_iff.mpr (by cases p <;> decide)

/-! ### Leading zeros -/

theorem clz_within (ha : Within l h a) (l0 : l ≠ 0) :
    Within (31 - h.log2) (31 - l.log2) (clz a) := by
  rw [within_iff] at *
  have mono {i j : Nat} (i0 : i ≠ 0) (h : i ≤ j) : i.log2 ≤ j.log2 :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le i0) h)
  have x := mono l0 ha.1
  have y := mono (show a.toNat ≠ 0 by omega) ha.2
  unfold clz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The instruction, for a word that is not zero. -/
theorem clz32_eq (ha : Within l h a) (l0 : l ≠ 0) : lo (clz32 (up a)) = clz a := by
  rw [within_iff] at ha
  have lt := a.isLt
  have e : (up a).toNat % 2^32 = a.toNat := by rw [toNat_up, Nat.mod_eq_of_lt lt]
  have z : Nat.beq a.toNat 0 = false := by
    cases c : Nat.beq a.toNat 0 with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true c; omega
  unfold clz32 Un.eval clz lo
  dsimp only
  rw [e, z]
  apply BitVec.eq_of_toNat_eq
  rw [Bool.cond_false, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem clz32_up (ha : Within l h a) (l0 : l ≠ 0) : clz32 (up a) = up (clz a) := by
  have s : (clz32 (up a)).toNat < 2^32 := by
    unfold clz32 Un.eval
    dsimp only
    cases Nat.beq ((up a).toNat % 2^32) 0
    · rw [Bool.cond_false, BitVec.toNat_ofNat]; omega
    · rw [Bool.cond_true]; decide
  rw [← clz32_eq ha l0]
  apply BitVec.eq_of_toNat_eq
  unfold lo
  rw [toNat_up, BitVec.toNat_setWidth, Nat.mod_eq_of_lt s]

/-! ### Signed bounds, and the conversion to a float -/

/-- `x ≤ a ≤ y` as signed numbers -/
abbrev Signed (x y : Int) (a : W) : Prop := x ≤ a.toInt ∧ a.toInt ≤ y

theorem signed_any (a : W) : Signed (-2147483648) 2147483647 a := by
  have := BitVec.toInt_eq_toNat_cond a
  have := a.isLt
  unfold Signed
  split at * <;> omega

theorem signed_of (ha : Within l h a) (s : h < 2147483648) : Signed l h a := by
  rw [within_iff] at ha
  have := BitVec.toInt_eq_toNat_cond a
  unfold Signed
  rw [ite_eq_left (by omega)] at this
  omega

theorem signed_add {x y u v : Int} (ha : Signed x y a) (hb : Signed u v b) (s : -2147483648 ≤ x + u)
    (t : y + v < 2147483648) : Signed (x + u) (y + v) (a + b) := by
  unfold Signed at *
  rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]; omega

theorem signed_sub {x y u v : Int} (ha : Signed x y a) (hb : Signed u v b) (s : -2147483648 ≤ x - v)
    (t : y - u < 2147483648) : Signed (x - v) (y - u) (a - b) := by
  unfold Signed at *
  rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]; omega

/-- The interval `p` of words, as signed numbers, is in `[x, y]`. -/
def signedIn (x y : Int) (p : Nat × Nat) : Bool :=
  (Nat.blt p.2 2147483648 && decide (x ≤ (p.1 : Int)) && decide ((p.2 : Int) ≤ y)) ||
    (Nat.ble 2147483648 p.1 && decide (x ≤ (p.1 : Int) - 4294967296) &&
      decide ((p.2 : Int) - 4294967296 ≤ y))

theorem signed_span {x y : Int} :
    ∀ {S : Span}, Span.Is a S → S.all (signedIn x y) = true → Signed x y a
  | [], h, _ => nomatch h
  | (l, h)::S, m, s => by
    rw [List.all_cons, Bool.and_eq_true] at s
    unfold Span.Is Span.mem at m
    rw [Bool.or_eq_true] at m
    rcases m with m | m
    · have s := s.1
      unfold signedIn at s
      rw [Span.within_iff] at m
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at s
      have lt := a.isLt
      have := BitVec.toInt_eq_toNat_cond a
      unfold Signed
      split at this <;> omega
    · exact signed_span m s.2

theorem Signed.wider {x u v y : Int} (h : Signed u v a) (p : x ≤ u) (q : v ≤ y) : Signed x y a :=
  ⟨Int.le_trans p h.1, Int.le_trans h.2 q⟩

/-- No overflow. -/
theorem addOver_no {x y u v : Int} {r : W} (ha : Signed x y a) (hb : Signed u v b)
    (s : -2147483648 ≤ x + u) (t : y + v < 2147483648) (e : a + b = r) : addOver a b r = false := by
  have h := signed_add ha hb s t
  have q : (a + b).toInt = a.toInt + b.toInt := by
    unfold Signed at *
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  subst e
  unfold addOver
  rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, q]
  by_cases a0 : a.toInt < 0 <;> by_cases b0 : b.toInt < 0 <;>
    by_cases c0 : a.toInt + b.toInt < 0 <;>
    simp only [a0, b0, c0, decide_true, decide_false] <;> first | rfl | omega

/-- The set of `x + c` without a carry, and with one, where `d = 2^32 - c`. -/
def up' (c : Nat) (S : Span) : Span := S.map fun p => (p.1 + c, p.2 + c)
def down (d : Nat) (S : Span) : Span := S.map fun p => (p.1 - d, p.2 - d)

theorem up_is {c : Nat} :
    ∀ {S : Span}, Span.Is a S → (S.all fun p => decide (p.2 + c < 2^32)) = true →
    Span.Is (a + BitVec.ofNat 32 c) (up' c S)
  | [], h, _ => nomatch h
  | (l, h)::S, m, s => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at s
    unfold Span.Is up' at *
    rw [List.map_cons]
    unfold Span.mem at *
    rw [Bool.or_eq_true] at *
    rcases m with m | m
    · refine .inl ?_
      rw [Span.within_iff] at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.1
      omega
    · exact .inr (up_is m s.2)

theorem down_is {c d : Nat} (e : c + d = 2^32) (z : d ≠ 0) : ∀ {S : Span}, Span.Is a S →
    (S.all fun p => decide (d ≤ p.1)) = true → Span.Is (a + BitVec.ofNat 32 c) (down d S)
  | [], h, _ => nomatch h
  | (l, h)::S, m, s => by
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at s
    unfold Span.Is down at *
    rw [List.map_cons]
    unfold Span.mem at *
    rw [Bool.or_eq_true] at *
    rcases m with m | m
    · refine .inl ?_
      rw [Span.within_iff] at *
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.1
      have := a.isLt
      omega
    · exact .inr (down_is e z m s.2)

/-- `x - c` is `x + d` with `d = 2^32 - c`. -/
theorem sub_is {c d : Nat} {S : Span} (e : c + d = 2^32) (h : Span.Is (a + BitVec.ofNat 32 d) S) :
    Span.Is (a - BitVec.ofNat 32 c) S := by
  have q : a - BitVec.ofNat 32 c = a + BitVec.ofNat 32 d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rwa [q]

theorem within_of_signed {x y : Int} (ha : Signed x y a) (s : 0 ≤ x) :
    Within x.toNat y.toNat a := by
  unfold Signed at ha
  rw [within_iff]
  have lt := a.isLt
  have := BitVec.toInt_eq_toNat_cond a
  split at this <;> omega

/-- A summand on the other side of a comparison. -/
theorem slt_sub_left {x y u v : Int} {c : W} (ha : Signed x y a) (hb : Signed u v b)
    (s : -2147483648 ≤ c.toInt - y) (t : c.toInt - x < 2147483648) (s' : -2147483648 ≤ x + u)
    (t' : y + v < 2147483648) : BitVec.slt (c - a) b = BitVec.slt c (a + b) := by
  have h : (c - a).toInt = c.toInt - a.toInt := by
    unfold Signed at *
    rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]
  have h' : (a + b).toInt = a.toInt + b.toInt := by
    unfold Signed at *
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  unfold BitVec.slt
  rw [h, h', decide_eq_decide]; omega
theorem slt_sub_right {x y u v : Int} {c : W} (ha : Signed x y a) (hb : Signed u v b)
    (s : -2147483648 ≤ c.toInt - y) (t : c.toInt - x < 2147483648) (s' : -2147483648 ≤ x + u)
    (t' : y + v < 2147483648) : BitVec.slt b (c - a) = BitVec.slt (a + b) c := by
  have h : (c - a).toInt = c.toInt - a.toInt := by
    unfold Signed at *
    rw [BitVec.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]
  have h' : (a + b).toInt = a.toInt + b.toInt := by
    unfold Signed at *
    rw [BitVec.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
  unfold BitVec.slt
  rw [h, h', decide_eq_decide]; omega

theorem bit_yes : bit true = 1#32 := rfl
theorem bit_no : bit false = 0#32 := rfl

/-! A comparison of two words, and the bounds of one of them, compare the other with a constant. -/

theorem ult_left (hb : Within l h b) (e : BitVec.ult a b = true) (s : h < 2^32) :
    BitVec.ult a (BitVec.ofNat 32 h) = true := by
  rw [within_iff] at hb
  unfold BitVec.ult at *
  rw [decide_eq_true_eq] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s]; omega
theorem ult_right (ha : Within l h a) (e : BitVec.ult a b = true) (s : l < 2^32) :
    BitVec.ult (BitVec.ofNat 32 l) b = true := by
  rw [within_iff] at ha
  unfold BitVec.ult at *
  rw [decide_eq_true_eq] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s]; omega
theorem not_ult_left (hb : Within l h b) (e : BitVec.ult a b = false) (s : l < 2^32) :
    BitVec.ult a (BitVec.ofNat 32 l) = false := by
  rw [within_iff] at hb
  unfold BitVec.ult at *
  rw [decide_eq_false_iff_not] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s]; omega
theorem not_ult_right (ha : Within l h a) (e : BitVec.ult a b = false) (s : h < 2^32) :
    BitVec.ult (BitVec.ofNat 32 h) b = false := by
  rw [within_iff] at ha
  unfold BitVec.ult at *
  rw [decide_eq_false_iff_not] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s]; omega

theorem slt_left {x y : Int} {k : W} (hb : Signed x y b) (e : BitVec.slt a b = true)
    (s : k.toInt = y) :
    BitVec.slt a k = true := by
  unfold Signed BitVec.slt at *
  rw [decide_eq_true_eq] at *; omega
theorem slt_right {x y : Int} {k : W} (ha : Signed x y a) (e : BitVec.slt a b = true)
    (s : k.toInt = x) :
    BitVec.slt k b = true := by
  unfold Signed BitVec.slt at *
  rw [decide_eq_true_eq] at *; omega
theorem not_slt_left {x y : Int} {k : W} (hb : Signed x y b) (e : BitVec.slt a b = false)
    (s : k.toInt = x) : BitVec.slt a k = false := by
  unfold Signed BitVec.slt at *
  rw [decide_eq_false_iff_not] at *; omega
theorem not_slt_right {x y : Int} {k : W} (ha : Signed x y a) (e : BitVec.slt a b = false)
    (s : k.toInt = y) : BitVec.slt k b = false := by
  unfold Signed BitVec.slt at *
  rw [decide_eq_false_iff_not] at *; omega

theorem ofInt_has {x y : Int} (ha : Signed x y a) :
    (Range32.box (x * 2^149) (y * 2^149) 1 1).Has (ofInt a) := by
  have p : (0:Int) ≤ 2^149 := Int.pow_nonneg (by decide)
  exact Range32.box_has (Range32.integer_rounds _ _) (Int.mul_le_mul_of_nonneg_right ha.1 p)
    (Int.mul_le_mul_of_nonneg_right ha.2 p) (Nat.le_refl _) (Nat.le_refl _)

theorem ofUInt_has (ha : Within l h a) :
    (Range32.box ((l : Int) * 2^149) ((h : Int) * 2^149) 1 1).Has (ofUInt a) := by
  rw [within_iff] at ha
  have p : (0:Int) ≤ 2^149 := Int.pow_nonneg (by decide)
  exact Range32.box_has (Range32.integer_rounds _ _)
    (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ha.1) p)
    (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr ha.2) p) (Nat.le_refl _) (Nat.le_refl _)

/-! ### Masks -/

theorem mask_drop (ha : Within l h a) (k : Nat) (e : m = 2^k - 1) (s : h ≤ m) :
    a &&& BitVec.ofNat 32 m = a := by
  rw [within_iff] at ha
  subst e
  have p := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  have lt := a.isLt
  by_cases c : 2^k ≤ 2^32
  · rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  · have k32 : 32 ≤ k := Nat.le_of_not_lt fun g =>
      c (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt g))
    have e : (2^k - 1) % 2^32 = 2^32 - 1 := by
      have : 2^k = 2^32 * 2^(k-32) := by rw [← Nat.pow_add]; congr 1; omega
      have := Nat.two_pow_pos (k-32)
      omega
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, e, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt lt]

theorem mask_within (ha : Within l h a) (k : Nat) (e : m = 2^k - 1) (s : h ≤ m) :
    Within l h (a &&& BitVec.ofNat 32 m) := (mask_drop ha k e s).symm ▸ ha

/-- The shifted fraction does not see the sign. -/
@[machine_simp] theorem fraction_abs (a : W) (n : Nat) :
    (a &&& 0x7fffffff#32) <<< n &&& 0x7fffff#32 = a <<< n &&& 0x7fffff#32 := by
  have t (i : Nat) (h : i < 31) : (0x7fffffff#32).getLsbD i = true := by
    have : ∀ i < 31, (0x7fffffff#32).getLsbD i = true := by decide
    exact this i h
  have f (i : Nat) (h : 23 ≤ i) (h' : i < 32) : (0x7fffff#32).getLsbD i = false := by
    have : ∀ i < 32, 23 ≤ i → (0x7fffff#32).getLsbD i = false := by decide
    exact this i h' h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and]
  by_cases h : i < 23
  · rw [t (i-n) (by omega), Bool.and_true]
  · rw [f i (by omega) hi, Bool.and_false, Bool.and_false]

@[machine_simp] theorem neg_sub32 (a b : W) : -(a - b) = b - a := by
  rw [BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]

/-! ### The place of an entry -/

theorem up_bit (a : W) (i : Nat) : (up a).getLsbD i = a.getLsbD i := by
  unfold up
  rw [BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · rw [decide_eq_true h, Bool.true_and]
  · rw [decide_eq_false h, Bool.false_and, BitVec.getLsbD_of_ge _ _ (by omega)]

theorem mult_bit {k : Nat} (d : m % 2^k = 0) (i : Nat) :
    m.testBit i = (decide (k ≤ i) && (m / 2^k).testBit (i - k)) := by
  have e : m = 2^k * (m / 2^k) := by have := Nat.div_add_mod m (2^k); omega
  rw [e, Nat.testBit_two_pow_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]

theorem place_and (a : W) (k : Nat) (d : m % 2^k = 0) :
    up (a &&& BitVec.ofNat 32 m) = up (a >>> k &&& BitVec.ofNat 32 (m / 2^k)) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, up_bit, up_bit, BitVec.getLsbD_and, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, mult_bit d i,
    decide_eq_true hi, Bool.true_and]
  by_cases g : k ≤ i
  · rw [decide_eq_true g, decide_eq_false (show ¬ i < k by omega), show k + (i - k) = i by omega]
    by_cases j : i < 32
    · rw [decide_eq_true j, decide_eq_true (show i - k < 32 by omega)]; simp
    · rw [BitVec.getLsbD_of_ge a i (by omega)]; simp
  · rw [decide_eq_false g, decide_eq_true (show i < k by omega)]; simp

theorem place_shl_and (a : W) (k : Nat) (hm : m < 2^32) (d : m % 2^k = 0) :
    up (a <<< k &&& BitVec.ofNat 32 m) = up (a &&& BitVec.ofNat 32 (m / 2^k)) <<< k := by
  rw [place_and _ k d]
  congr 2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat]
  by_cases g : k + i < 32
  · rw [decide_eq_true g, decide_eq_false (show ¬ k + i < k by omega), show k + i - k = i by omega]
    simp
  · have z : (m / 2^k).testBit i = false := by
      apply Nat.testBit_lt_two_pow
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [z]; simp

theorem place_wide (a : W) (k : Nat) (hm : m < 2^32 * 2^k) (d : m % 2^k = 0) :
    up a <<< k &&& BitVec.ofNat 64 m = up (a &&& BitVec.ofNat 32 (m / 2^k)) <<< k := by
  have b : m / 2^k < 2^32 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, up_bit, up_bit,
    BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, mult_bit d i, decide_eq_true hi]
  by_cases g : k ≤ i
  · rw [decide_eq_true g, decide_eq_false (show ¬ i < k by omega)]
    by_cases j : i - k < 32
    · rw [decide_eq_true j]; simp
    · rw [BitVec.getLsbD_of_ge a (i-k) (by omega)]; simp
  · rw [decide_eq_false g, decide_eq_true (show i < k by omega)]; simp

theorem place_shl (k : Nat) (ha : Within l h a) (s : h * 2^k < 2^32) :
    up (a <<< k) = up a <<< k := by
  rw [within_iff] at ha
  have u := Nat.mul_le_mul_right (2^k) ha.2
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_up, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

section
variable {c : Chunk} {off : Nat} {p i : W64}

theorem within_lt (h' : Within l h a) (e : Nat.blt h n = true) : a.toNat < n :=
  Nat.lt_of_le_of_lt (within_iff.mp h').2 (Nat.blt_eq.mp e)

theorem read32 {t : List W} (T : Flat32 c off n t) (e : i = up a <<< 2) (ha : Within l h a)
    (s : Nat.blt h n = true) : c.get 4 (i + BitVec.ofNat 64 off) = up (at1 t a) := by
  rw [e, T.read (by rw [toNat_up]; exact within_lt ha s), lo_up]
theorem read64 {t : List W64} (T : Flat64 c off n t) (e : i = up a <<< 3) (ha : Within l h a)
    (s : Nat.blt h n = true) : c.get 8 (i + BitVec.ofNat 64 off) = at64 t a := by
  rw [e, T.read (by rw [toNat_up]; exact within_lt ha s), lo_up]
theorem has32 {t : List W} (T : Flat32 c off n t) (e : i = up a <<< 2) (ha : Within l h a)
    (s : Nat.blt h n = true) : c.Has 4 (i + BitVec.ofNat 64 off) := by
  rw [e]; exact T.has (k := 2) rfl (by rw [toNat_up]; exact within_lt ha s)
theorem has64 {t : List W64} (T : Flat64 c off n t) (e : i = up a <<< 3) (ha : Within l h a)
    (s : Nat.blt h n = true) : c.Has 8 (i + BitVec.ofNat 64 off) := by
  rw [e]; exact T.has (k := 3) rfl (by rw [toNat_up]; exact within_lt ha s)
end

/-- A field of a word, plus a constant, without its low bits, as the compilers and as C write it. -/
theorem field_shift (a : W) (n j c k : Nat) (hj : n + j ≤ 31) (hc : c < 2^(31-n)) :
    ((a >>> n &&& BitVec.ofNat 32 (2^j - 1)) + BitVec.ofNat 32 c) >>> k =
      ((a &&& BitVec.ofNat 32 (2^(n+j) - 1)) + BitVec.ofNat 32 (c * 2^n)) >>> (n + k) := by
  have p := Nat.two_pow_pos n
  have pj := Nat.two_pow_pos j
  have e1 : 2^(n+j) = 2^n * 2^j := Nat.pow_add ..
  have e2 : 2^n * 2^(31-n) = 2^31 := by rw [← Nat.pow_add]; congr 1; omega
  have e3 : 2^(n+j) ≤ 2^31 := Nat.pow_le_pow_right (by decide) hj
  have e4 : 2^j ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have e5 : 2^(31-n) ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  have c1 : c * 2^n < 2^31 := by
    rw [← e2, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hc p
  have m1 : a.toNat / 2^n % 2^j < 2^j := Nat.mod_lt _ pj
  have m2 : a.toNat % 2^(n+j) < 2^(n+j) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have u : (a.toNat % 2^(n+j)) / 2^n = a.toNat / 2^n % 2^j := by
    rw [e1, Nat.mod_mul_right_div_self]
  have w : (a.toNat % 2^(n+j) + c * 2^n) / 2^n = a.toNat / 2^n % 2^j + c := by
    rw [Nat.add_mul_div_right _ _ p, u]
  have x1 : (a >>> n &&& BitVec.ofNat 32 (2^j - 1)).toNat = a.toNat / 2^n % 2^j := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2^j - 1) (by omega),
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have x2 : (a &&& BitVec.ofNat 32 (2^(n+j) - 1)).toNat = a.toNat % 2^(n+j) := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2^(n+j) - 1) (by omega),
      Nat.and_two_pow_sub_one_eq_mod]
  have y1 : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have y2 : (BitVec.ofNat 32 (c * 2^n)).toNat = c * 2^n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have s1 : a.toNat / 2^n % 2^j + c < 2^32 := by omega
  have s2 : a.toNat % 2^(n+j) + c * 2^n < 2^32 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, x1,
    x2,
    y1, y2, Nat.mod_eq_of_lt s1, Nat.mod_eq_of_lt s2, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.pow_add 2 n k, ← Nat.div_div_eq_div_mul, w]

/-! ### The last bits -/

/-- The same last `k` bits. -/
def Low (k : Nat) (a b : W) : Prop := a.toNat % 2^k = b.toNat % 2^k

section
variable {k : Nat} {a a' b b' c : W}

theorem Low.refl (k : Nat) (a : W) : Low k a a := rfl
theorem Low.trans (h : Low k a b) (g : Low k b c) : Low k a c := Eq.trans h g
theorem Low.congr (h : Low k a b) (e : b = c) : Low k a c := e ▸ h

theorem mod32 (hk : k ≤ 32) (n : Nat) : n % 2^32 % 2^k = n % 2^k :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)

theorem Low.add (hk : k ≤ 32) (h : Low k a a') (g : Low k b b') : Low k (a + b) (a' + b') := by
  unfold Low at *
  rw [BitVec.toNat_add, BitVec.toNat_add, mod32 hk, mod32 hk, Nat.add_mod, h, g, ← Nat.add_mod]

theorem Low.neg (hk : k ≤ 32) (h : Low k a a') : Low k (-a) (-a') := by
  have p := Nat.two_pow_pos k
  have t (x : W) : ((-x).toNat % 2^k + x.toNat % 2^k) % 2^k = 0 := by
    rw [← Nat.add_mod, ← mod32 hk, ← BitVec.toNat_add, BitVec.add_comm, BitVec.add_neg_eq_sub,
      BitVec.sub_self]
    rfl
  have u := t a
  have v := t a'
  unfold Low at *
  rw [h] at u
  have := Nat.mod_lt (-a).toNat p
  have := Nat.mod_lt (-a').toNat p
  have := Nat.mod_lt a'.toNat p
  generalize (-a).toNat % 2^k = x at *
  generalize (-a').toNat % 2^k = y at *
  generalize a'.toNat % 2^k = z at *
  have w (n : Nat) (l : n < 2 * 2^k) (e : n % 2^k = 0) : n = 0 ∨ n = 2^k := by
    rcases Nat.lt_or_ge n (2^k) with g | g
    · rw [Nat.mod_eq_of_lt g] at e; exact .inl e
    · rw [Nat.mod_eq_sub_mod g, Nat.mod_eq_of_lt (by omega)] at e; exact .inr (by omega)
  have := w _ (by omega) u
  have := w _ (by omega) v
  omega

theorem Low.sub (hk : k ≤ 32) (h : Low k a a') (g : Low k b b') : Low k (a - b) (a' - b') := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; exact h.add hk (g.neg hk)
theorem Low.and (h : Low k a a') (g : Low k b b') : Low k (a &&& b) (a' &&& b') := by
  unfold Low at *
  rw [BitVec.toNat_and, BitVec.toNat_and, Nat.and_mod_two_pow, h, g, ← Nat.and_mod_two_pow]
theorem Low.or (h : Low k a a') (g : Low k b b') : Low k (a ||| b) (a' ||| b') := by
  unfold Low at *
  rw [BitVec.toNat_or, BitVec.toNat_or, Nat.or_mod_two_pow, h, g, ← Nat.or_mod_two_pow]
theorem Low.xor (h : Low k a a') (g : Low k b b') : Low k (a ^^^ b) (a' ^^^ b') := by
  unfold Low at *
  rw [BitVec.toNat_xor, BitVec.toNat_xor, Nat.xor_mod_two_pow, h, g, ← Nat.xor_mod_two_pow]
theorem Low.shl (hk : k ≤ 32) (n : Nat) (h : Low k a a') : Low k (a <<< n) (a' <<< n) := by
  unfold Low at *
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, mod32 hk, mod32 hk, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, Nat.mul_mod, h, ← Nat.mul_mod]
theorem Low.shl_zero (hk : k ≤ 32) {n : Nat} (h : k ≤ n) (a : W) : Low k (a <<< n) 0#32 := by
  unfold Low
  rw [BitVec.toNat_shiftLeft, mod32 hk, Nat.shiftLeft_eq]
  have e : 2^n = 2^(n-k) * 2^k := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.mul_assoc, Nat.mul_mod_left]
  exact (Nat.zero_mod _).symm
theorem Low.mask_keep (hk : k ≤ 32) {m : Nat} (h : m % 2^k = 2^k - 1) (a : W) :
    Low k (a &&& BitVec.ofNat 32 m) a := by
  unfold Low
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_mod_two_pow, mod32 hk, h,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
theorem Low.mask_zero (hk : k ≤ 32) {m : Nat} (h : m % 2^k = 0) (a : W) :
    Low k (a &&& BitVec.ofNat 32 m) 0#32 := by
  unfold Low
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_mod_two_pow, mod32 hk, h, Nat.and_zero]
  rfl
theorem Low.lit (hk : k ≤ 32) (n : Nat) :
    Low k (BitVec.ofNat 32 n) (BitVec.ofNat 32 (n % 2^k)) := by
  unfold Low
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, mod32 hk, mod32 hk, Nat.mod_mod]

/-- Under a mask, and at the top of a word, only the last bits count. -/
theorem Low.masked (h : Low k a b) (hk : k ≤ 32) {m : Nat} (e : m = 2^k - 1) :
    a &&& BitVec.ofNat 32 m = b &&& BitVec.ofNat 32 m := by
  subst e
  have : 2^k ≤ 2^32 := Nat.pow_le_pow_right (by decide) hk
  have := Nat.two_pow_pos k
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  exact h
theorem Low.top (h : Low k a b) {n : Nat} (e : k + n = 32) : a <<< n = b <<< n := by
  have p (x : W) : (x <<< n).toNat = x.toNat % 2^k * 2^n := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show
      (2^32 : Nat) = 2^k * 2^n by rw [← Nat.pow_add, e],
      Nat.mul_mod_mul_right]
  apply BitVec.eq_of_toNat_eq
  rw [p, p]
  exact congrArg (· * 2^n) h

/-- A sum modulo a power of two that is a difference. -/
theorem mask_sub {l h m c d : Nat} (ha : Within l h a) (k : Nat) (hk : k ≤ 32) (e : m = 2^k - 1)
    (s : c + d = 2^k) (h0 : d ≤ l) (h1 : h < 2^k + d) :
    (a + BitVec.ofNat 32 c) &&& BitVec.ofNat 32 m = a - BitVec.ofNat 32 d := by
  subst e
  rw [within_iff] at ha
  have le : 2^k ≤ 2^32 := Nat.pow_le_pow_right (by decide) hk
  have p := Nat.two_pow_pos k
  have lt := a.isLt
  have hd : d < 2^32 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2^k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, mod32 hk,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, Nat.add_mod, mod32 hk, ← Nat.add_mod]
  rw [show a.toNat + c = a.toNat - d + 2^k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega
end

/-! ### Amounts of shifts -/

theorem amount_and (a : W64) (n : Nat) (h : n < 2^32) :
    (a &&& BitVec.ofNat 64 n).toNat = (lo a &&& BitVec.ofNat 32 n).toNat := by
  unfold lo
  rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (a := n) (b := 2^64) (by omega)]
  have : n = n % 2^32 := (Nat.mod_eq_of_lt h).symm
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases g : i < 32
  · rw [decide_eq_true g, Bool.true_and]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.and_false, Bool.and_false]
@[machine_simp] theorem amount_31 (a : W64) : (a &&& 31#64).toNat = (lo a &&& 31#32).toNat :=
  amount_and a 31 (by decide)

theorem amount_small {l h n : Nat} (ha : Within l h a) (s : h < n) : a.toNat % n = a.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (within_iff.mp ha).2 s)

/-! ### The absolute value of a set, and its exponents -/

def oneAbs (a b : Nat) : Nat × Nat :=
  cond (Nat.ble 0x80000000 a) (a - 0x80000000, b - 0x80000000)
    (cond (Nat.blt b 0x80000000) (a, b) (0, 0x7fffffff))

theorem oneAbs_in {a b n : Nat} (hn : n < 2^32) (h0 : a ≤ n) (h1 : n ≤ b) :
    (oneAbs a b).1 ≤ n % 2^31 ∧ n % 2^31 ≤ (oneAbs a b).2 := by
  unfold oneAbs
  cases c : Nat.ble 0x80000000 a with
  | true => have c := Nat.ble_eq.mp c; rw [Bool.cond_true]; dsimp only; omega
  | false => cases d : Nat.blt b 0x80000000 with
    | true => have d := Nat.blt_eq.mp d; rw [Bool.cond_false, Bool.cond_true]; dsimp only; omega
    | false => rw [Bool.cond_false, Bool.cond_false]; dsimp only; omega

def absSpan (S : Span) : Span := S.map fun p => oneAbs p.1 p.2

theorem absSpan_is {x : W} : ∀ {S : Span}, Span.Is x S → Span.Is (x &&& 0x7fffffff#32) (absSpan S)
  | [], h => by cases h
  | (a, b)::l, h => by
    unfold Span.Is Span.mem at h
    rw [Bool.or_eq_true, Span.within_iff] at h
    unfold Span.Is absSpan
    rw [List.map_cons, Span.mem, Bool.or_eq_true, Span.within_iff]
    rcases h with h | h
    · left
      rw [BitVec.toNat_and]
      change _ ≤ x.toNat &&& (2^31 - 1) ∧ x.toNat &&& (2^31 - 1) ≤ _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact oneAbs_in x.isLt h.1 h.2
    · exact .inr (absSpan_is h)

theorem exponent_within {x : W} {l h : Nat} (H : Within l h (x &&& 0x7fffffff#32)) (k : Nat)
    (hk : k < 31) : Within (l / 2^k) (h / 2^k) (x >>> k &&& BitVec.ofNat 32 (2^(31-k) - 1)) := by
  have e := Span.exponent_shr x k hk
  exact e ▸ shr_within H k

theorem and_left {l h : Nat} (ha : Within l h a) (b : W) : Within 0 h (a &&& b) := by
  rw [within_iff] at *
  rw [BitVec.toNat_and]
  exact ⟨Nat.zero_le _, Nat.le_trans Nat.and_le_left ha.2⟩

/-- A sum that wraps around is a difference. -/
theorem wrap_within {l h c d : Nat} (ha : Within l h a) (s : c + d = 2^32) (h0 : d ≤ l) :
    Within (l - d) (h - d) (a + BitVec.ofNat 32 c) := by
  rw [within_iff] at *
  have := a.isLt
  by_cases z : d = 0
  · subst z
    rw [show c = 2^32 by omega, show BitVec.ofNat 32 (2^32) = 0#32 from rfl, BitVec.add_zero]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2^32)]; omega

theorem clz_31 (a : W) : Within 0 31 (clz a) := by
  rw [within_iff]; unfold clz; rw [BitVec.toNat_ofNat]; omega

/-- The sign of a float in a wide register. -/
@[machine_simp] theorem sign_wide (u : W64) :
    lo (u >>> 31) <<< 31 = lo u &&& 0x80000000#32 := by
  have m : ∀ i < 32, (0x80000000#32).getLsbD i = decide (i = 31) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold lo
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, m i hi, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true hi,
    decide_eq_true (show i - 31 < 32 by omega)]
  by_cases g : i = 31
  · subst g; simp
  · rw [decide_eq_true (show i < 31 by omega), decide_eq_false g]; simp
@[machine_simp] theorem sign_top (a : W) : a >>> 31 <<< 31 = a &&& 0x80000000#32 := by
  have h := sign_wide (up a)
  have e : lo (up a >>> 31) = a >>> 31 := by
    apply BitVec.eq_of_toNat_eq
    unfold lo
    have := a.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, toNat_up,
      Nat.shiftRight_eq_div_pow]
    omega
  rwa [e, lo_up] at h

/-- The exponent in its place. -/
theorem exponent_top (a : W) : (a &&& 0x7f800000#32).toNat = a.toNat / 2^23 % 2^8 * 2^23 := by
  have m : ∀ i < 32, (0x7f800000#32).getLsbD i = (decide (23 ≤ i) && decide (i < 31)) := by decide
  have e : a &&& 0x7f800000#32 = (a >>> 23 &&& 255#32) <<< 23 := by
    have m' : ∀ i < 32, (255#32).getLsbD i = decide (i < 8) := by decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, m i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, m' (i - 23) (by omega), decide_eq_true hi]
    by_cases g : 23 ≤ i
    · rw [show 23 + (i - 23) = i by omega, decide_eq_true g, decide_eq_false (by omega : ¬ i < 23)]
      by_cases k : i < 31
      · rw [decide_eq_true k, decide_eq_true (by omega : i - 23 < 8)]; rfl
      · rw [decide_eq_false k, decide_eq_false (by omega : ¬ i - 23 < 8)]; simp
    · rw [decide_eq_false g, decide_eq_true (by omega : i < 23)]; simp
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,
    show (255#32).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

/-- A test of the exponent in its place. -/
theorem exponent_ult {c d : Nat} (a : W) (h : c < 2^32) (l : d * 2^23 < c + 2^23) (u : c ≤ d * 2^23)
    (s : d < 2^32) : BitVec.ult (a &&& 0x7f800000#32) (BitVec.ofNat 32 c) =
      BitVec.ult (a >>> 23 &&& 255#32) (BitVec.ofNat 32 d) := by
  unfold BitVec.ult
  rw [exponent_top, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt s,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (255#32).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, decide_eq_decide]
  omega

end Word32

/-! ### Conversions -/

section
open EFT EFT.Lane

theorem rounds_exact {z : Int} {w : W} (h : Range32.Rounds z 1 w) (f : Fits F z) :
    finite w ∧ val w = z := by
  obtain ⟨i, hi, v⟩ := f
  obtain ⟨-, s, e⟩ := h
  have x := Grid.round_exact F (d := 1) (by decide) (Nat.le_of_lt hi)
  rw [Nat.one_mul] at x
  rw [← v, x] at e
  have hi' : i < 0x7f800000 := F_inf ▸ hi
  have c : w.toNat = if Fused.negative z s then 2^31 + i else i := e
  have m : w.toNat % 2^31 = i := by rw [c]; split <;> omega
  have n : Fused.negative z s = true → z ≤ 0 := fun g => by
    unfold Fused.negative at g
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at g
    omega
  have p : Fused.negative z s = false → 0 ≤ z := fun g => by
    unfold Fused.negative at g
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at g
    omega
  obtain ⟨v0, v1, v2⟩ := val_code w
  rw [m, v] at v0
  refine ⟨by unfold finite; rw [F_sign, m]; exact hi, ?_⟩
  cases g : Fused.negative z s with
  | true =>
    have := n g
    rw [g] at c
    have := v2 (by rw [c]; exact Nat.le_add_right _ _)
    omega
  | false =>
    have := p g
    rw [g] at c
    have := v1 (by rw [c]; exact Nat.lt_trans hi' (by decide))
    omega

theorem trunc_fits {a : W} (h : finite a) : Fits F ((val a).tdiv (2^149) * 2^149) := by
  have na : ((val a).tdiv (2^149) * 2^149).natAbs = (val a).natAbs / 2^149 * 2^149 := by
    rw [Int.natAbs_mul, Int.natAbs_tdiv]; rfl
  obtain ⟨m, s, e, hm, -, hs⟩ := mantissa h
  by_cases c : 149 ≤ s
  · have d : (val a).natAbs / 2^149 * 2^149 = (val a).natAbs := by
      rw [e, show 2^s = 2^(s-149) * 2^149 by rw [← Nat.pow_add]; congr 1; omega, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact ⟨a.toNat % 2^31, by have := h; unfold finite at this; exact this,
      by rw [na, d, (val_code a).1]⟩
  · refine fits_of ((val a).natAbs / 2^149) 149 na ?_ (by decide)
    have : m * 2^s ≤ 2^24 * 2^149 :=
      Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [e]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2^149)]; exact this)

theorem struncf_val {a : W} (h : finite a) :
    finite (struncf a) ∧ val (struncf a) = (val a).tdiv (2^149) * 2^149 :=
  rounds_exact (Range32.integral_rounds (f := (·.tdiv (2^149))) h) (trunc_fits h)
end

/-- The conversions to an integer of 32 bits, as functions of the float. -/
def toIntX (a : W) : W := lo ((Un.s2iX 32).eval (up a))
def toIntA (a : W) : W := lo ((Un.s2iA 32).eval (up a))

theorem small_up {v : W64} (h : v.toNat < 2^32) : v = up (lo v) := by
  apply BitVec.eq_of_toNat_eq
  unfold lo
  rw [toNat_up, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem wide_int (n : Int) : ((BitVec.ofInt 32 n).setWidth 64 : W64).toNat < 2^32 := by
  rw [BitVec.toNat_setWidth]
  have := (BitVec.ofInt 32 n).isLt
  omega

theorem struncf_bits {a : W} (h : ¬ EFT.Lane.finite a) :
    ¬ EFT.Lane.finite (struncf a) ∧ isNaN32 (struncf a) = isNaN32 a ∧
      (isNaN32 a = false → struncf a = a) := by
  unfold struncf integral
  have h' : ¬ a.toNat % EFT.Lane.F.sign < EFT.Lane.F.inf := h
  rw [ite_eq_right h']
  split
  · exact ⟨h, rfl, fun _ => rfl⟩
  · next g =>
    have n : isNaN32 a = true := by
      unfold isNaN32
      rw [EFT.Lane.F_inf, EFT.Lane.F_sign] at h' g
      refine decide_eq_true ?_
      omega
    exact ⟨by unfold EFT.Lane.finite; decide, by rw [n]; decide, fun g => by rw [n] at g; cases g⟩

theorem trunc_again {a : W} (h : EFT.Lane.finite a) : truncS (struncf a) = truncS a := by
  unfold truncS
  rw [(struncf_val h).2, Int.mul_tdiv_cancel _ (by decide +kernel)]

/-- A conversion rounds to zero, so a rounding to zero before it changes nothing. -/
@[machine_simp] theorem toIntX_struncf (a : W) : toIntX (struncf a) = toIntX a := by
  unfold toIntX Un.eval toX
  dsimp only
  rw [lo_up, lo_up]
  by_cases h : EFT.Lane.finite a
  · have f : finiteS a = true := decide_eq_true h
    have g : finiteS (struncf a) = true := decide_eq_true (struncf_val h).1
    rw [f, g, trunc_again h]
  · have f : finiteS a = false := decide_eq_false h
    have g : finiteS (struncf a) = false := decide_eq_false (struncf_bits h).1
    rw [f, g, Bool.false_and, Bool.false_and]; rfl

@[machine_simp] theorem toIntA_struncf (a : W) : toIntA (struncf a) = toIntA a := by
  unfold toIntA Un.eval toA
  dsimp only
  rw [lo_up, lo_up]
  by_cases h : EFT.Lane.finite a
  · have f : finiteS a = true := decide_eq_true h
    have g : finiteS (struncf a) = true := decide_eq_true (struncf_val h).1
    have n (b : W) (h : EFT.Lane.finite b) : isNaN32 b = false := by
      unfold EFT.Lane.finite at h
      rw [EFT.Lane.F_sign, EFT.Lane.F_inf] at h
      exact decide_eq_false (by omega)
    rw [f, g, trunc_again h, n _ h, n _ (struncf_val h).1]; rfl
  · have f : finiteS a = false := decide_eq_false h
    obtain ⟨g, m, e⟩ := struncf_bits h
    have g : finiteS (struncf a) = false := decide_eq_false g
    rw [m]
    cases n : isNaN32 a with
    | true => rfl
    | false => rw [e n]

theorem toIntX_of {a : W} (h : (Un.s2iX 32).eval (up a) = up (toInt a)) : toIntX a = toInt a := by
  unfold toIntX; rw [h, lo_up]
theorem toIntA_of {a : W} (h : (Un.s2iA 32).eval (up a) = up (toInt a)) : toIntA a = toInt a := by
  unfold toIntA; rw [h, lo_up]

theorem s2iX_eq (v : W64) : (Un.s2iX 32).eval v = up (toIntX (lo v)) := by
  unfold toIntX
  refine (small_up ?_).trans (by unfold Un.eval; dsimp only; rw [lo_up])
  unfold Un.eval toX
  dsimp only
  cases finiteS (lo v) && fits 32 (truncS (lo v))
  · rw [Bool.cond_false]; decide
  · exact wide_int _

theorem s2iA_eq (v : W64) : (Un.s2iA 32).eval v = up (toIntA (lo v)) := by
  unfold toIntA
  have b : (up (lo v)).getLsbD 31 = v.getLsbD 31 := by
    rw [Word32.up_bit]; unfold lo; rw [BitVec.getLsbD_setWidth]; rfl
  refine (small_up ?_).trans (by unfold Un.eval; dsimp only; rw [lo_up, b])
  unfold Un.eval toA
  dsimp only
  cases isNaN32 (lo v)
  · rw [Bool.cond_false]
    cases finiteS (lo v) && fits 32 (truncS (lo v))
    · rw [Bool.cond_false]
      cases cond (finiteS (lo v)) (decide (truncS (lo v) < 0)) (v.getLsbD 31)
      · rw [Bool.cond_false]; decide
      · rw [Bool.cond_true]; decide
    · exact wide_int _
  · rw [Bool.cond_true]; decide

theorem i2s_eq (v : W64) : (Un.i2s 32).eval v = up (ofInt (lo v)) := rfl
theorem u2s_eq (v : W64) : (Un.u2s 32).eval v = up (ofUInt (lo v)) := rfl

attribute [machine_simp] s2iX_eq s2iA_eq i2s_eq u2s_eq

end AsIf.Machine
