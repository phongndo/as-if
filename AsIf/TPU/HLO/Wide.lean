import AsIf.TPU.HLO.Rules

/-!
The 128-bit operations of C on pairs of 64-bit words, high word first.

Each right side is what the function `@u128_add`, `@u64_mul_wide`, ... of a text computes, with its
operations in the same order. The statements hold for all words, so also for a shift by 64 or more
and for a divisor 0.
-/

namespace AsIf.TPU.HLO

open AsIf.Math64

/-! ## Sums and comparisons -/

theorem ult_word {w : Nat} (x y : BitVec w) : BitVec.ult x y = decide (x.toNat < y.toNat) :=
  BitVec.ult_eq_decide ..

theorem flag_toNat (p : Prop) [Decidable p] :
    (cond (decide p) 1#64 0#64).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

/-- `@u128_add` -/
theorem add_words (h l h' l' : BitVec 64) : pair h l + pair h' l' =
    pair (h + h' + cond (BitVec.ult (l + l') l) 1#64 0#64) (l + l') := by
  apply BitVec.eq_of_toNat_eq
  have := h.isLt; have := l.isLt; have := h'.isLt; have := l'.isLt
  rw [ult_word, BitVec.toNat_add, pair_toNat, pair_toNat, pair_toNat, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_add, flag_toNat]
  split <;> omega

/-- `@u128_sub` -/
theorem sub_words (h l h' l' : BitVec 64) : pair h l - pair h' l' =
    pair (h - h' - cond (BitVec.ult l l') 1#64 0#64) (l - l') := by
  apply BitVec.eq_of_toNat_eq
  have := h.isLt; have := l.isLt; have := h'.isLt; have := l'.isLt
  rw [ult_word, BitVec.toNat_sub, pair_toNat, pair_toNat, pair_toNat, BitVec.toNat_sub,
    BitVec.toNat_sub, BitVec.toNat_sub, flag_toNat]
  split <;> omega

/-- `@u128_lt` -/
theorem lt_words (h l h' l' : BitVec 64) : BitVec.ult (pair h l) (pair h' l') =
    (BitVec.ult h h' || (h == h' && BitVec.ult l l')) := by
  have := l.isLt; have := l'.isLt
  have e : (h == h') = decide (h.toNat = h'.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj]
  rw [ult_word, ult_word, ult_word, e, pair_toNat, pair_toNat, ← Bool.decide_and, ← Bool.decide_or]
  exact decide_eq_decide.mpr (by omega)

/-! ## Products -/

/-- The first result of `@u64_mul_wide`. -/
def mulHi (a b : BitVec 64) : BitVec 64 :=
  let t := (a >>> 32) * (b &&& 0xffffffff#64) +
    ((a &&& 0xffffffff#64) * (b &&& 0xffffffff#64)) >>> 32
  let v := (a &&& 0xffffffff#64) * (b >>> 32) + (t &&& 0xffffffff#64)
  (a >>> 32) * (b >>> 32) + t >>> 32 + v >>> 32

/-- The second result of `@u64_mul_wide`. -/
def mulLo (a b : BitVec 64) : BitVec 64 :=
  let t := (a >>> 32) * (b &&& 0xffffffff#64) +
    ((a &&& 0xffffffff#64) * (b &&& 0xffffffff#64)) >>> 32
  let v := (a &&& 0xffffffff#64) * (b >>> 32) + (t &&& 0xffffffff#64)
  v <<< 32 ||| ((a &&& 0xffffffff#64) * (b &&& 0xffffffff#64) &&& 0xffffffff#64)

theorem low_toNat (x : BitVec 64) : (x &&& 0xffffffff#64).toNat = x.toNat % 2^32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

theorem high_toNat (x : BitVec 64) : (x >>> 32).toNat = x.toNat / 2^32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem mul_small {a b : BitVec 64} (ha : a.toNat < 2^32) (hb : b.toNat < 2^32) :
    (a * b).toNat = a.toNat * b.toNat ∧ a.toNat * b.toNat ≤ (2^32 - 1)*(2^32 - 1) := by
  have := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  refine ⟨?_, this⟩
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt (by omega)

/-- `@u64_mul_wide` -/
theorem mul_wide (a b : BitVec 64) : pair 0#64 a * pair 0#64 b = pair (mulHi a b) (mulLo a b) := by
  apply BitVec.eq_of_toNat_eq
  have la := a.isLt; have lb := b.isLt
  rw [BitVec.toNat_mul, pair_toNat, pair_toNat, pair_toNat, show (0#64).toNat = 0 from rfl,
    Nat.zero_mul, Nat.zero_add, Nat.zero_add]
  have al := low_toNat a; have ah := high_toNat a
  have bl := low_toNat b; have bh := high_toNat b
  unfold mulHi mulLo
  dsimp only
  generalize a &&& 0xffffffff#64 = al' at *
  generalize b &&& 0xffffffff#64 = bl' at *
  generalize a >>> 32 = ah' at *
  generalize b >>> 32 = bh' at *
  have ⟨p, p'⟩ := mul_small (a := al') (b := bl') (by omega) (by omega)
  have ⟨q, q'⟩ := mul_small (a := ah') (b := bl') (by omega) (by omega)
  have ⟨r, r'⟩ := mul_small (a := al') (b := bh') (by omega) (by omega)
  have ⟨s, s'⟩ := mul_small (a := ah') (b := bh') (by omega) (by omega)
  have full : a.toNat * b.toNat = 2^64*(ah'.toNat*bh'.toNat) + 2^32*(ah'.toNat*bl'.toNat) +
      2^32*(al'.toNat*bh'.toNat) + al'.toNat*bl'.toNat := by
    have ea : a.toNat = 2^32*ah'.toNat + al'.toNat := by omega
    have eb : b.toNat = 2^32*bh'.toNat + bl'.toNat := by omega
    rw [ea, eb]
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  rw [full, Nat.mod_eq_of_lt (by omega)]
  clear full la lb al ah bl bh
  generalize al' * bl' = P at *
  generalize ah' * bl' = Q at *
  generalize al' * bh' = R at *
  generalize ah' * bh' = S at *
  rw [← p, ← q, ← r, ← s]
  have t1 := high_toNat P
  generalize P >>> 32 = P1 at *
  have t2 : (Q + P1).toNat = Q.toNat + P1.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  generalize Q + P1 = T at *
  have t3 := low_toNat T
  have t4 := high_toNat T
  generalize T &&& 0xffffffff#64 = T0 at *
  generalize T >>> 32 = T1 at *
  have t5 : (R + T0).toNat = R.toNat + T0.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  generalize R + T0 = V at *
  have t6 := high_toNat V
  have t7 := low_toNat P
  have t8 : (V <<< 32 ||| (P &&& 0xffffffff#64)).toNat = V.toNat*2^32 % 2^64 + P.toNat % 2^32 := by
    have e : V.toNat*2^32 % 2^64 = 2^32*(V.toNat % 2^32) := by omega
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, t7, e]
    exact (Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide)) _).symm
  generalize V >>> 32 = V1 at *
  rw [t8, BitVec.toNat_add, BitVec.toNat_add]
  omega

/-- `@u128_mul` -/
theorem mul_words (h l h' l' : BitVec 64) : pair h l * pair h' l' =
    pair (mulHi l l' + (h * l' + l * h')) (mulLo l l') := by
  have w := congrArg BitVec.toNat (mul_wide l l')
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, pair_toNat, pair_toNat, pair_toNat, show (0#64).toNat = 0 from rfl,
    Nat.zero_mul, Nat.zero_add, Nat.zero_add] at w
  have l1 := l.isLt; have l2 := l'.isLt
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' l1 l2) (by decide))] at w
  rw [BitVec.toNat_mul, pair_toNat, pair_toNat, pair_toNat, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_mul]
  have e : (h.toNat*2^64 + l.toNat)*(h'.toNat*2^64 + l'.toNat) = 2^128*(h.toNat*h'.toNat) +
      2^64*(h.toNat*l'.toNat) + 2^64*(l.toNat*h'.toNat) + l.toNat*l'.toNat := by
    simp only [Nat.add_mul, Nat.mul_add]
    have : (2:Nat)^128 = 2^64*2^64 := by decide
    rw [this]
    ac_rfl
  rw [e, w]
  have := (mulHi l l').isLt; have := (mulLo l l').isLt
  clear e w l1 l2
  generalize h.toNat*h'.toNat = A at *
  generalize h.toNat*l'.toNat = B at *
  generalize l.toNat*h'.toNat = C at *
  omega

/-- The carry comes from the low words, not from the high ones. -/
example : ¬ ∀ h l h' l' : BitVec 64, pair h l + pair h' l' =
    pair (h + h' + cond (BitVec.ult (h + h') h) 1#64 0#64) (l + l') :=
  fun e => absurd (e 0#64 1#64 0#64 0xffffffffffffffff#64) (by decide +kernel)

/-! ## Shifts by a word -/

/-- The two other counts of a shift by `s`. One of them is at least 64, so that its part is 0. -/
theorem counts (s : BitVec 64) :
    (s.toNat < 64 ∧ (63#64 - s).toNat = 63 - s.toNat ∧ 64 ≤ (s - 64#64).toNat) ∨
    (64 ≤ s.toNat ∧ 64 ≤ (63#64 - s).toNat ∧ (s - 64#64).toNat = s.toNat - 64) := by
  have := s.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, show (63#64).toNat = 63 from rfl,
    show (64#64).toNat = 64 from rfl]
  omega

/-- `@u128_shl` -/
theorem shl_words (h l s : BitVec 64) : pair h l <<< s.toNat =
    pair (h <<< s.toNat ||| (l >>> 1) >>> (63#64 - s).toNat ||| l <<< (s - 64#64).toNat)
      (l <<< s.toNat) := by
  have c := counts s
  generalize s.toNat = n at *
  generalize (63#64 - s).toNat = A at *
  generalize (s - 64#64).toNat = B at *
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, pair_bit]
  by_cases i64 : i < 64
  · simp [i64, hi, show i - n < 64 by omega]
  have j : i - 64 < 64 := by omega
  rcases c with ⟨n64, rfl, b⟩ | ⟨n64, a, rfl⟩
  · by_cases k : i - 64 < n
    · simp [i64, hi, j, k, show ¬ i < n by omega, show i - n < 64 by omega,
        show i - 64 < B by omega, show 1 + (63 - n + (i - 64)) = i - n by omega]
    · simp [i64, hi, j, k, show ¬ i < n by omega, show ¬ i - n < 64 by omega,
        show i - 64 < B by omega, show i - 64 - n = i - n - 64 by omega,
        BitVec.getLsbD_of_ge l (1 + (63 - n + (i - 64))) (by omega)]
  · have z := BitVec.getLsbD_of_ge l (1 + (A + (i - 64))) (by omega)
    by_cases k : i < n
    · simp [i64, j, k, z, show i - 64 < n by omega, show i - 64 < n - 64 by omega]
    · simp [i64, hi, j, k, z, show i - 64 < n by omega, show ¬ i - 64 < n - 64 by omega,
        show i - n < 64 by omega, show i - 64 - (n - 64) = i - n by omega]

/-- `@u128_shr` -/
theorem shr_words (h l s : BitVec 64) : pair h l >>> s.toNat =
    pair (h >>> s.toNat)
      (l >>> s.toNat ||| (h <<< 1) <<< (63#64 - s).toNat ||| h >>> (s - 64#64).toNat) := by
  have c := counts s
  generalize s.toNat = n at *
  generalize (63#64 - s).toNat = A at *
  generalize (s - 64#64).toNat = B at *
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, pair_bit]
  by_cases i64 : i < 64
  · rcases c with ⟨n64, rfl, b⟩ | ⟨n64, a, rfl⟩
    · have z := BitVec.getLsbD_of_ge h (B + i) (by omega)
      by_cases k : n + i < 64
      · by_cases m : i < 63 - n
        · simp [i64, k, z, m]
        · simp [i64, k, z, show i - (63 - n) = 0 by omega]
      · simp [i64, k, z, show ¬ i < 63 - n by omega, show ¬ i - (63 - n) < 1 by omega,
          show i - (63 - n) < 64 by omega, show n + i - 64 = i - (63 - n) - 1 by omega,
          BitVec.getLsbD_of_ge l (n + i) (by omega)]
    · simp [i64, show ¬ n + i < 64 by omega, show i < A by omega,
        show n + i - 64 = n - 64 + i by omega, BitVec.getLsbD_of_ge l (n + i) (by omega)]
  · simp [i64, show ¬ n + i < 64 by omega, show n + i - 64 = n + (i - 64) by omega]

/-- Without its third part the shift is wrong at 64. -/
example : ¬ ∀ h l s : BitVec 64, pair h l <<< s.toNat =
    pair (h <<< s.toNat ||| (l >>> 1) >>> (63#64 - s).toNat) (l <<< s.toNat) :=
  fun e => absurd (e 0#64 1#64 64#64) (by decide +kernel)

/-! ## The division by a 64-bit word -/

/-- The divisor that is used: 1 in place of 0. -/
def divisor (d : BitVec 64) : BitVec 64 := cond (d == 0#64) 1#64 d

/-- One step of the loop of `@u128_divide`. `s.1` has the digits that are left and, below them,
those of the quotient. `s.2` is the remainder. -/
def divideStep (e : BitVec 64) (_ : Nat) (s : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  let r := s.2 <<< 1 ||| s.1 >>> 63
  let b := BitVec.ult 0x7fffffffffffffff#64 s.2 || BitVec.ule e r
  (s.1 <<< 1 ||| cond b 1#64 0#64, cond b (r - e) r)

theorem below_or (x y : Nat) (h : y < 2) : 2*x ||| y = 2*x + y :=
  (Nat.two_pow_add_eq_or_of_lt (i := 1) h x).symm

theorem divide_step (e : BitVec 64) (k : Nat) (s : BitVec 64 × BitVec 64)
    (h : s.2.toNat < e.toNat) : ∃ c, c ≤ 1 ∧
      2*s.2.toNat + s.1.toNat/2^63 = c*e.toNat + (divideStep e k s).2.toNat ∧
      (divideStep e k s).2.toNat < e.toNat ∧
      (divideStep e k s).1.toNat = 2*(s.1.toNat % 2^63) + c := by
  obtain ⟨w, r⟩ := s
  have := w.isLt; have := r.isLt; have := e.isLt
  unfold divideStep
  dsimp only at *
  have hr : (r <<< 1 ||| w >>> 63).toNat = 2*(r.toNat % 2^63) + w.toNat/2^63 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show r.toNat*2^1 % 2^64 = 2*(r.toNat % 2^63) by omega]
    exact below_or _ _ (by omega)
  have hw (c : BitVec 64) (hc : c.toNat < 2) :
      (w <<< 1 ||| c).toNat = 2*(w.toNat % 2^63) + c.toNat := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show w.toNat*2^1 % 2^64 = 2*(w.toNat % 2^63) by omega]
    exact below_or _ _ hc
  generalize r <<< 1 ||| w >>> 63 = t at *
  rw [ult_word, BitVec.ule_eq_decide, ← Bool.decide_or,
    show (0x7fffffffffffffff#64).toNat = 2^63 - 1 from rfl]
  by_cases b : 2^63 - 1 < r.toNat ∨ e.toNat ≤ t.toNat
  · rw [decide_eq_true b, Bool.cond_true, Bool.cond_true, hw _ (by decide), BitVec.toNat_sub, hr,
      show (1#64).toNat = 1 from rfl]
    exact ⟨1, by omega, by omega, by omega, by omega⟩
  · rw [decide_eq_false b, Bool.cond_false, Bool.cond_false, hw _ (by decide), hr,
      show (0#64).toNat = 0 from rfl]
    exact ⟨0, by omega, by omega, by omega, by omega⟩

/-- After `k` steps `s.1` has `64-k` digits of `l` above `k` digits of the quotient. -/
theorem divide_loop {e : BitVec 64} {s : BitVec 64 × BitVec 64} (h : s.2.toNat < e.toNat) :
    ∀ k, k ≤ 64 → ∃ q, q < 2^k ∧
      (loop (divideStep e) k s).1.toNat = s.1.toNat % 2^(64-k) * 2^k + q ∧
      s.2.toNat*2^k + s.1.toNat/2^(64-k) = q*e.toNat + (loop (divideStep e) k s).2.toNat ∧
      (loop (divideStep e) k s).2.toNat < e.toNat := by
  intro k
  induction k with
  | zero =>
    intro _
    have := s.1.isLt
    refine ⟨0, by decide, ?_, ?_, h⟩
    · rw [show loop (divideStep e) 0 s = s from rfl, Nat.sub_zero, Nat.mod_eq_of_lt this]
      omega
    · rw [show loop (divideStep e) 0 s = s from rfl, Nat.sub_zero, Nat.div_eq_of_lt this]
      omega
  | succ k ih =>
    intro hk
    obtain ⟨q, hq, a, b, c⟩ := ih (by omega)
    obtain ⟨f, hf, r, lt, w⟩ := divide_step e k (loop (divideStep e) k s) c
    rw [show loop (divideStep e) (k+1) s = divideStep e k (loop (divideStep e) k s) from rfl]
    generalize divideStep e k (loop (divideStep e) k s) = v at *
    generalize loop (divideStep e) k s = t at *
    generalize s.1.toNat = L at *
    obtain ⟨m, hm⟩ : ∃ m, 64 - k = m + 1 := ⟨63 - k, by omega⟩
    rw [hm, Nat.mod_pow_succ] at a
    rw [hm, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at b
    rw [show 64 - (k+1) = m by omega, Nat.pow_succ]
    have e63 : 2^m*2^k = 2^63 := by rw [← Nat.pow_add]; congr 1; omega
    have um := Nat.mod_lt L (Nat.two_pow_pos m)
    have u := Nat.mul_le_mul_right (2^k) (show L % 2^m + 1 ≤ 2^m from um)
    rw [Nat.add_mul, e63, Nat.one_mul] at u
    have split : t.1.toNat = 2^63*(L/2^m % 2) + (L % 2^m*2^k + q) := by
      rw [a, ← e63, Nat.add_mul]
      have : 2^m*(L/2^m % 2)*2^k = 2^m*2^k*(L/2^m % 2) := by ac_rfl
      omega
    refine ⟨2*q + f, by omega, ?_, ?_, lt⟩
    · rw [w, ← Nat.mul_assoc]
      clear a um e63 hm b r
      generalize L % 2^m*2^k = U at *
      omega
    · rw [← Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 2 q]
      have top : t.1.toNat/2^63 = L/2^m % 2 := by
        clear a um e63 hm b r
        generalize L % 2^m*2^k = U at *
        omega
      rw [top] at r
      clear a um e63 hm split u top
      generalize q*e.toNat = X at *
      generalize f*e.toNat = Y at *
      generalize s.2.toNat*2^k = Z at *
      omega

/-- The loop of `@u128_divide`. -/
def divideLoop (h l d : BitVec 64) : BitVec 64 × BitVec 64 :=
  loop (divideStep (divisor d)) 64 (l, h % divisor d)

/-- `@u128_divide`. For a divisor 0 the remainder in Lean is the dividend, and the text has its low
word, which is all that `BitVec.setWidth 64` keeps. -/
theorem divide_words (h l d : BitVec 64) :
    udiv (pair h l) (pair 0#64 d) =
      pair (cond (d == 0#64) 0#64 (h / divisor d)) (cond (d == 0#64) 0#64 (divideLoop h l d).1) ∧
    urem (pair h l) (pair 0#64 d) =
      pair (cond (d == 0#64) h 0#64) (cond (d == 0#64) l (divideLoop h l d).2) := by
  have wide : (pair 0#64 d).toNat = d.toNat := by
    rw [pair_toNat, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  unfold udiv urem
  by_cases z : d = 0#64
  · subst z
    have zero : pair 0#64 0#64 = 0#128 := rfl
    simp only [beq_self_eq_true, Bool.cond_true, zero]
    exact ⟨BitVec.udiv_zero.trans rfl, BitVec.umod_zero⟩
  have pos : 0 < d.toNat := Nat.pos_of_ne_zero fun h => z (BitVec.eq_of_toNat_eq h)
  have e : divisor d = d := by unfold divisor; rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false]
  simp only [beq_eq_false_iff_ne.mpr z, Bool.cond_false]
  unfold divideLoop
  rw [e]
  have hr : (h % d).toNat = h.toNat % d.toNat := BitVec.toNat_umod
  have hq : (h / d).toNat = h.toNat / d.toNat := BitVec.toNat_udiv
  obtain ⟨q, _, a, b, c⟩ := divide_loop (e := d) (s := (l, h % d))
    (by rw [hr]; exact Nat.mod_lt _ pos) 64 (Nat.le_refl _)
  generalize loop (divideStep d) 64 (l, h % d) = t at *
  dsimp only at a b
  rw [Nat.sub_self, Nat.pow_zero, Nat.mod_one, Nat.zero_mul, Nat.zero_add] at a
  rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, hr] at b
  subst a
  have full : h.toNat*2^64 + l.toNat = t.2.toNat + d.toNat*(h.toNat/d.toNat*2^64 + t.1.toNat) := by
    have dm := Nat.div_add_mod h.toNat d.toNat
    have m : h.toNat*2^64 = d.toNat*(h.toNat/d.toNat*2^64) + h.toNat % d.toNat*2^64 := by
      conv => lhs; rw [← dm, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_add, Nat.mul_comm d.toNat t.1.toNat, m, Nat.add_assoc, b]
    ac_rfl
  have ⟨x, y⟩ := (Nat.div_mod_unique pos).mpr ⟨full.symm, c⟩
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, wide, pair_toNat, pair_toNat, hq, x]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, wide, pair_toNat, pair_toNat, y, show (0#64).toNat = 0 from rfl,
      Nat.zero_mul, Nat.zero_add]

/-- The step needs the test of the highest bit of the remainder, which the shift loses. -/
example : ¬ ∀ h l d : BitVec 64, d ≠ 0#64 → urem (pair h l) (pair 0#64 d) =
    pair 0#64 (loop (fun _ (s : BitVec 64 × BitVec 64) =>
      let r := s.2 <<< 1 ||| s.1 >>> 63
      let b := BitVec.ule d r
      (s.1 <<< 1 ||| cond b 1#64 0#64, cond b (r - d) r)) 64 (l, h % d)).2 :=
  fun e => absurd (e 0x8000000000000000#64 0#64 0xffffffffffffffff#64 (by decide))
    (by decide +kernel)

/-- With a divisor 0 the remainder is the dividend, not its low word. -/
example : ¬ ∀ h l d : BitVec 64, urem (pair h l) (pair 0#64 d) =
    pair 0#64 (cond (d == 0#64) l (divideLoop h l d).2) :=
  fun e => absurd (e 1#64 0#64 0#64) (by decide +kernel)

/-! ## Other functions of one word -/

/-- The sign of a 64-bit number in 128 bits. -/
theorem signed_wide (x : BitVec 64) :
    BitVec.signExtend 128 x = pair (BitVec.sshiftRight x 63) x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [pair_bit, BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  by_cases c : i < 64
  · simp [c, hi]
  · by_cases k : i = 64
    · subst k; simp [BitVec.msb_eq_getLsbD_last]
    · simp [c, hi, show ¬ 63 + (i - 64) < 64 by omega, show i - 64 < 64 by omega]

theorem signed_wide32 (x : BitVec 32) : BitVec.signExtend 128 x =
    pair (BitVec.sshiftRight (BitVec.signExtend 64 x) 63) (BitVec.signExtend 64 x) := by
  rw [← signed_wide]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide)]

/-- The lowest bit that is set in `s = 2^t*(2*m + 1)`. -/
theorem lowest {t m : Nat} (h : 2^t*(2*m + 1) < 2^64) :
    2^t*(2*m + 1) &&& (2^64 - 2^t*(2*m + 1)) = 2^t := by
  have pos := Nat.two_pow_pos t
  have e : 2^t*(2*m + 1) = 2^t*(2*m) + (2^t - 1) + 1 := by rw [Nat.mul_add]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_sub_succ (by omega), ← e, Nat.testBit_two_pow]
  rcases Nat.lt_or_ge i t with lt | ge
  · rw [Nat.testBit_two_pow_mul]
    simp [show ¬ t ≤ i by omega, show ¬ t = i by omega]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ge
  have a : (2^t*(2*m + 1)).testBit (t + j) = (2*m + 1).testBit j := by
    rw [Nat.add_comm t, ← Nat.testBit_div_two_pow, Nat.mul_div_cancel_left _ pos]
  have b : (2^t*(2*m) + (2^t - 1)).testBit (t + j) = (2*m).testBit j := by
    rw [Nat.add_comm t, ← Nat.testBit_div_two_pow, Nat.mul_add_div pos,
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [a, b]
  rcases j with _ | j
  · have : t < 64 := by
      apply Nat.lt_of_not_le
      intro c
      have := Nat.mul_le_mul (Nat.pow_le_pow_right (n := 2) (by decide) c)
        (show 1 ≤ 2*m + 1 by omega)
      omega
    simp [this, Nat.testBit_zero]
  · rw [Nat.testBit_succ, Nat.testBit_succ, show (2*m + 1)/2 = m by omega, show 2*m/2 = m by omega]
    cases m.testBit j <;> simp

/-- The first bit that is set in a word that is not 0. -/
theorem ctzll_first {x : BitVec 64} (h : x ≠ 0#64) :
    ∃ t m, t < 64 ∧ ctzll x = BitVec.ofNat 32 t ∧ x.toNat = 2^t*(2*m + 1) := by
  have pos : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  unfold ctzll
  rcases c : (List.range 64).find? x.toNat.testBit with _ | t
  · rw [List.find?_range_eq_none] at c
    refine absurd (Nat.eq_of_testBit_eq fun i => ?_) pos
    rw [Nat.zero_testBit]
    by_cases l : i < 64
    · simpa using c i l
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨bit, mem, low⟩ := List.find?_range_eq_some.mp c
  rw [List.mem_range] at mem
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at bit
  have z : x.toNat % 2^t = 0 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases l : j < t
    · simpa [l] using low j l
    · simp [l]
  refine ⟨t, x.toNat/2^t/2, mem, rfl, ?_⟩
  rw [show 2*(x.toNat/2^t/2) + 1 = x.toNat/2^t by omega]
  have := Nat.div_add_mod x.toNat (2^t)
  omega

/-- The first bit that is set, from the number of zeros above it. An argument 0 counts as 1. -/
theorem ctzll_words (x : BitVec 64) : ctzll x = BitVec.setWidth 32 (63#64 -
    zeros (cond (x == 0#64) 1#64 x &&& (0#64 - cond (x == 0#64) 1#64 x))) := by
  by_cases z : x = 0#64
  · subst z; decide +kernel
  rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false]
  obtain ⟨t, m, ht, e, v⟩ := ctzll_first z
  have lt := x.isLt
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun h => z (BitVec.eq_of_toNat_eq h)
  have low : (x &&& (0#64 - x)).toNat = 2^t := by
    rw [BitVec.toNat_and, BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.sub_lt (by decide) pos), v]
    exact lowest (by omega)
  have ne : (x &&& (0#64 - x) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    rw [h] at low
    have := Nat.two_pow_pos t
    rw [← low] at this
    exact absurd this (by decide)
  unfold zeros
  rw [ne, Bool.cond_false, low, Nat.log2_two_pow, e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (63#64).toNat = 63 from rfl]
  omega

end AsIf.TPU.HLO
