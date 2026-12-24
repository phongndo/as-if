import AsIf.TPU.HLO.Soft64
import AsIf.Math64.Fma

/-!
`soft_add`, `soft_sub`, `soft_mul` and `soft_fma` are the operations of binary64 for all words, bit by
bit, with the same word for every NaN result. The steps on integers are those of `as_if_fma_cr`.
-/

namespace AsIf.Math64.Soft
open Grid Format Fused EFT Widen Parts Fma

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x y z : W64}

/-- The sign of a word. -/
def sg (x : W64) : Bool := decide (D.sign ≤ x.toNat)

/-! ## The tests of the code -/

theorem nan_test (x : W64) :
    soft_nan (x &&& 0x7fffffffffffffff#64) = decide (D.inf < x.toNat % D.sign) := by
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  unfold soft_nan
  rw [show BitVec.ult 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) =
    decide (0x7ff0000000000000 < (x &&& 0x7fffffffffffffff#64).toNat) from BitVec.ult_eq_decide .., e]
  rfl

theorem mag_test (x c : W64) :
    (x &&& 0x7fffffffffffffff#64 == c) = decide (x.toNat % D.sign = c.toNat) := by
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, e]

theorem inf_test (x : W64) :
    (x &&& 0x7fffffffffffffff#64 == 0x7ff0000000000000#64) = decide (x.toNat % D.sign = D.inf) :=
  mag_test x _

theorem zero_test (x : W64) :
    (x &&& 0x7fffffffffffffff#64 == 0#64) = decide (x.toNat % D.sign = 0) :=
  mag_test x _

theorem sign_ne (s t : Bool) : (signBit s != signBit t) = (s ^^ t) := by
  cases s <;> cases t <;> decide +kernel

/-! ## The four kinds of words -/

theorem kinds (x : W64) : D.inf < x.toNat % D.sign ∨ x.toNat % D.sign = D.inf ∨
    x.toNat % D.sign = 0 ∨ (0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf) := by
  omega

theorem read_nan (h : D.inf < x.toNat % D.sign) : read D x.toNat = .nan := by
  unfold Fused.read
  exact ite_eq_left h

theorem read_inf (h : x.toNat % D.sign = D.inf) : read D x.toNat = .infinity (sg x) := by
  unfold Fused.read
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left h]
  rfl

theorem read_fin (h : x.toNat % D.sign < D.inf) : read D x.toNat = .finite (Float64.val x) (sg x) :=
  Float64.read_val h

theorem val_zero (h : x.toNat % D.sign = 0) : Float64.val x = 0 := by
  rw [val_word, h]
  cases decide (D.sign ≤ x.toNat) <;> simp [signed, value]

theorem read_zero (h : x.toNat % D.sign = 0) : read D x.toNat = .finite 0 (sg x) := by
  rw [read_fin (by rw [h]; exact D.pos), val_zero h]

theorem val_ne (h : 0 < x.toNat % D.sign) : Float64.val x ≠ 0 := by
  have := Division.positive D.nt h
  rw [val_word]
  cases decide (D.sign ≤ x.toNat) <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem inf_word (s : Bool) :
    signBit s ||| 0x7ff0000000000000#64 = BitVec.ofNat 64 (D.pack s D.inf) := by
  cases s <;> decide +kernel

theorem zero_word (s : Bool) : signBit s = BitVec.ofNat 64 (D.pack s 0) := by
  cases s <;> decide +kernel

theorem word_inf (h : x.toNat % D.sign = D.inf) : x = BitVec.ofNat 64 (D.pack (sg x) D.inf) := by
  have := word_pack x
  rw [h] at this
  exact this.symm

theorem word_zero (h : x.toNat % D.sign = 0) : x = signBit (sg x) := by
  have := word_pack x
  rw [h] at this
  rw [zero_word]
  exact this.symm

theorem round_zero : round D (2^1074) 0 = 0 := by
  simpa [value] using round_exact D (Nat.two_pow_pos 1074) (Nat.zero_le D.inf)

/-! ## Rounding -/

/-- `Fma.lead` with the exact condition on the exponent. -/
theorem lead {m : W128} {e : W64} {N : Nat} (h0 : 0 < m.toNat) (hm : m.toNat < 2^127)
    (lo : 126 ≤ e.toNat + m.toNat.log2) (hi : e.toNat ≤ 4246)
    (h : Sticky N (2^e.toNat) m.toNat) :
    (asif_m64_round_even (m <<< (asif_m64_zeros m - 1#64).toNat)
      (e - (asif_m64_zeros m - 1#64))).toNat = round D (2^1250) N := by
  obtain ⟨z, _⟩ := Fma.zeros_eq h0
  have l3 : m.toNat.log2 < 127 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr hm
  have l1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have l2 := Nat.lt_log2_self (n := m.toNat)
  have hn : (asif_m64_zeros m - 1#64).toNat = 126 - m.toNat.log2 := by
    rw [BitVec.toNat_sub, z, show (1#64).toNat = 1 from rfl]
    omega
  generalize asif_m64_zeros m - 1#64 = n at hn
  generalize m.toNat.log2 = l at *
  have upper : m.toNat*2^n.toNat < 2^127 := by
    calc m.toNat*2^n.toNat < 2^(l+1)*2^n.toNat := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ = 2^127 := by rw [← Nat.pow_add]; congr 1; omega
  have lower : 2^126 ≤ m.toNat*2^n.toNat := by
    calc 2^126 = 2^l*2^n.toNat := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ l1
  have hw : (m <<< n.toNat).toNat = m.toNat*2^n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have he : (e - n).toNat = e.toNat - n.toNat := by rw [BitVec.toNat_sub]; omega
  apply round_even_eq
  · rw [hw]; exact lower
  · rw [hw]; exact upper
  · omega
  · rw [hw, he]
    apply Sticky.agree _ (Nat.two_pow_pos _) upper
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact h

/-- **`soft_store`** of an exact nonzero term. `T` counts units of `2^-2148`. -/
theorem store_exact {r : Sterm} {s f : Bool} {T : Int} (es : r.s = signBit s)
    (e2 : r.e.toNat ≤ 4246) (h0 : 2^124 ≤ r.m.toNat) (hm : r.m.toNat < 2^126)
    (lo : 2 ≤ r.e.toNat) (scaled : T * ((2^176 : Nat) : Int) = signed s (size r)) :
    soft_store r = BitVec.ofNat 64 (D.pack (negative T f) (round D (2^1074) T.natAbs)) := by
  have mag : size r = T.natAbs * 2^176 := by
    rw [← signed_natAbs s (size r), ← scaled, Int.natAbs_mul, Int.natAbs_natCast]
  have pos : 0 < 2^176 := Nat.two_pow_pos _
  have sz : 0 < size r := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have log : 124 ≤ r.m.toNat.log2 := (Nat.le_log2 (by omega)).mpr h0
  have zero : r.m ≠ 0#128 := by
    intro h
    rw [h] at h0
    exact absurd h0 (by decide)
  have code : round D (2^1250) (size r) = round D (2^1074) T.natAbs := by
    rw [mag, show 2^1250 = 2^1074*2^176 by rw [← Nat.pow_add]]
    exact round_scale D (Nat.two_pow_pos _) pos _
  have sign : negative T f = s := by
    rw [← negative_scale T pos, scaled]
    cases s <;> simp [negative, signed, Nat.ne_of_gt sz]
    omega
  unfold soft_store
  dsimp only
  rw [beq_eq_false_iff_ne.mpr zero, Bool.cond_false, es, signed_word,
    lead (N := size r) (by omega) (by omega) (by omega) e2 (.inl rfl), code, sign]

/-- `soft_store` of a sum. -/
theorem store_sum {r : Sterm} {u f : Bool} {N : Nat} {T : Int} (es : r.s = signBit u)
    (e1 : 126 ≤ r.e.toNat) (e2 : r.e.toNat ≤ 4246) (hm : r.m.toNat < 2^127)
    (scaled : T * ((2^176 : Nat) : Int) = signed u N) (st : Sticky N (2^r.e.toNat) r.m.toNat)
    (flag : T = 0 → f = false) :
    soft_store r = BitVec.ofNat 64 (D.pack (negative T f) (round D (2^1074) T.natAbs)) :=
  Fma.result es e1 e2 hm scaled st flag

/-! ## Products -/

theorem sign_mul (x y : W64) :
    (x ^^^ y) &&& 0x8000000000000000#64 = signBit (sg x ^^ sg y) := sign_xor x y

/-- A magnitude of a nonzero finite word. -/
theorem mag_range (h : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf) :
    0 < (x &&& 0x7fffffffffffffff#64).toNat ∧
      (x &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 := by
  have e : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  rw [e]
  exact h

theorem val_mul (x y : W64) : Float64.val x * Float64.val y =
    signed (sg x ^^ sg y) (value D.n (x &&& 0x7fffffffffffffff#64).toNat *
      value D.n (y &&& 0x7fffffffffffffff#64).toNat) := by
  have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have ey : (y &&& 0x7fffffffffffffff#64).toNat = y.toNat % D.sign := mag_eq y
  rw [val_word, val_word, signed_mul, ex, ey]
  rfl

/-- The rounded product of nonzero finite words. -/
theorem store_product (hx : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf)
    (hy : 0 < y.toNat % D.sign ∧ y.toNat % D.sign < D.inf) (f : Bool) :
    soft_store (soft_product (x &&& 0x7fffffffffffffff#64) (y &&& 0x7fffffffffffffff#64)
      (signBit (sg x ^^ sg y))) =
      BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
        (.finite (Float64.val x * Float64.val y) f)) := by
  obtain ⟨p1, p2, _, p4, p5⟩ := product_term (s := signBit (sg x ^^ sg y)) (mag_range hx) (mag_range hy)
  refine store_exact rfl p4 p1 p2 ?_ ?_
  · unfold soft_product
    dsimp only
    rw [BitVec.toNat_add, show (52#64).toNat = 52 from rfl]
    have a := (normalize_eq (mag_range hx).1 (mag_range hx).2).2.2.1
    have b := (normalize_eq (mag_range hy).1 (mag_range hy).2).2.2.1
    rw [BitVec.toNat_add]
    omega
  · unfold soft_product
    dsimp only
    rw [p5, signed_scale _ _ (2^176), val_mul]

/-- The three tests and the number of a word, by its kind. -/
theorem facts_inf (h : x.toNat % D.sign = D.inf) : decide (D.inf < x.toNat % D.sign) = false ∧
    decide (x.toNat % D.sign = D.inf) = true ∧ decide (x.toNat % D.sign = 0) = false := by
  have := D.pos
  exact ⟨decide_eq_false (by omega), decide_eq_true h, decide_eq_false (by omega)⟩

theorem facts_zero (h : x.toNat % D.sign = 0) : decide (D.inf < x.toNat % D.sign) = false ∧
    decide (x.toNat % D.sign = D.inf) = false ∧ decide (x.toNat % D.sign = 0) = true := by
  have := D.pos
  exact ⟨decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true h⟩

theorem facts_fin (h : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf) :
    decide (D.inf < x.toNat % D.sign) = false ∧ decide (x.toNat % D.sign = D.inf) = false ∧
      decide (x.toNat % D.sign = 0) = false :=
  ⟨decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)⟩

theorem write_inf (s : Bool) : BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000 (.infinity s)) =
    BitVec.ofNat 64 (D.pack s D.inf) := rfl

theorem write_zero (s : Bool) : BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000 (.finite 0 s)) =
    signBit s := by
  rw [zero_word]
  simp only [write, negative, magnitude, Int.natAbs_zero, Int.lt_irrefl, decide_false, decide_true,
    Bool.true_and, Bool.false_or]
  rw [show round D (2^D.q) 0 = 0 from round_zero]

theorem write_nan : BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000 .nan) =
    0x7ff8000000000000#64 := rfl

theorem negative_sg (x : W64) : negative (Float64.val x) (sg x) = sg x := negative_word x
theorem negative_zero (s : Bool) : negative 0 s = s := by simp [negative]

/-- **`soft_mul` is the product of binary64.** -/
theorem soft_mul_eq (x y : W64) : soft_mul x y = dmul x y := by
  unfold soft_mul dmul Float64.mul
  dsimp only
  change _ = BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
    ((read D x.toNat).mul (read D y.toNat)))
  rw [nan_test, nan_test, inf_test, inf_test, zero_test, zero_test, sign_mul, inf_word]
  rcases kinds x with hx | hx | hx | hx
  · rw [read_nan hx, decide_eq_true hx]
    cases read D y.toNat <;> rfl
  · obtain ⟨a, b, c⟩ := facts_inf hx
    rw [read_inf hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]; rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]; rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, val_ne hy.1, ↓reduceIte, negative_sg]; rfl
  · obtain ⟨a, b, c⟩ := facts_zero hx
    rw [read_zero hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]; rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.mul, Int.zero_mul, negative_zero, write_zero]; rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, Int.zero_mul, negative_zero, negative_sg, write_zero]; rfl
  · obtain ⟨a, b, c⟩ := facts_fin hx
    rw [read_fin hx.2, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]
      simp only [Exact.mul, val_ne hx.1, ↓reduceIte, negative_sg, Bool.xor_comm (sg y)]; rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.mul, Int.mul_zero, negative_zero, negative_sg, write_zero]; rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, Bool.or_self, Bool.cond_false]
      exact store_product hx hy _

/-! ## Sums -/

theorem sign_of (x : W64) : x &&& 0x8000000000000000#64 = signBit (sg x) := sign_word x

/-- The code of a finite word times a power of two, rounded, is the word. -/
theorem write_val (hx : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf) (f : Bool) :
    BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
      (.finite (Float64.val x * ((2^1074 : Nat) : Int)) f)) = x := by
  have pos : 0 < 2^1074 := Nat.two_pow_pos _
  have s : negative (Float64.val x) f = sg x := by
    rw [← negative_sg x]
    simp [negative, val_ne hx.1]
  have r : round D (2^1074) (Float64.val x * ((2^1074 : Nat) : Int)).natAbs = x.toNat % D.sign := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, val_word, signed_natAbs, Nat.mul_comm]
    exact round_exact D pos (Nat.le_of_lt hx.2)
  simp only [write, magnitude]
  rw [negative_scale _ pos, s, show round D (2^D.q) = round D (2^1074) from rfl, r]
  exact word_pack x

/-- One number as a term of a sum. -/
theorem val_term (hx : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf) :
    let p := soft_term (x &&& 0x7fffffffffffffff#64) (signBit (sg x))
    2^124 ≤ p.m.toNat ∧ p.m.toNat < 2^126 ∧ p.m.toNat % 2^20 = 0 ∧ 126 ≤ p.e.toNat ∧
      p.e.toNat ≤ 4246 ∧ signed (sg x) (size p) =
        Float64.val x * ((2^1074 : Nat) : Int) * ((2^176 : Nat) : Int) := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := number_term (s := signBit (sg x)) (mag_range hx)
  refine ⟨q1, q2, q3, q4, q5, ?_⟩
  have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  unfold soft_term
  dsimp only
  rw [q6, signed_scale _ _ (2^176), signed_scale _ _ (2^1074), val_word, ex]
  rfl

/-- **`soft_add` is the sum of binary64.** -/
theorem soft_add_eq (x y : W64) : soft_add x y = dadd x y := by
  unfold soft_add dadd Float64.add
  dsimp only
  change _ = BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
    (((read D x.toNat).add .nearest (read D y.toNat)).scale 1074))
  rw [nan_test, nan_test, inf_test, inf_test, zero_test, zero_test, sign_of, sign_of, sign_ne]
  rcases kinds x with hx | hx | hx | hx
  · rw [read_nan hx, decide_eq_true hx]
    cases read D y.toNat <;> rfl
  · obtain ⟨a, b, c⟩ := facts_inf hx
    rw [read_inf hx, a, b]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e]
      conv => lhs; rw [word_inf hx]
      cases sg x <;> cases sg y <;> rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e]
      conv => lhs; rw [word_inf hx]
      rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e]
      conv => lhs; rw [word_inf hx]
      rfl
  · obtain ⟨a, b, c⟩ := facts_zero hx
    rw [read_zero hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e]
      conv => lhs; rw [word_inf hy]
      rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.add, Exact.scale, Int.zero_add, Int.zero_mul, reduceCtorEq, ↓reduceIte,
        negative_zero, write_zero]
      conv => lhs; rw [word_zero hx, word_zero hy]
      cases sg x <;> cases sg y <;> rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.add, Exact.scale, Int.zero_add]
      exact (write_val hy _).symm
  · obtain ⟨a, b, c⟩ := facts_fin hx
    rw [read_fin hx.2, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e]
      conv => lhs; rw [word_inf hy]
      rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.add, Exact.scale, Int.add_zero]
      exact (write_val hx _).symm
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := val_term hx
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := val_term hy
      obtain ⟨u, N, es, e1, e2, hm, eq, st⟩ :=
        sum_term (s := sg x) (t := sg y) rfl rfl p1 p2 p3 p5 q1 q2 q3 q4 q5
      rw [p6, q6, ← Int.add_mul, ← Int.add_mul] at eq
      simp only [Exact.add, Exact.scale, Bool.or_self, Bool.cond_false, reduceCtorEq, ↓reduceIte,
        negative_sg]
      refine store_sum es e1 e2 hm eq st fun t0 => ?_
      have t0 : Float64.val x + Float64.val y = 0 :=
        (Int.mul_eq_zero.mp t0).resolve_right (Int.natCast_ne_zero.mpr
          (Nat.ne_of_gt (Nat.two_pow_pos _)))
      rw [val_word, val_word] at t0
      exact signs_differ (Division.positive D.nt hx.1) (Division.positive D.nt hy.1) t0

/-- **`soft_sub` is the difference of binary64.** -/
theorem soft_sub_eq (x y : W64) : soft_sub x y = dsub x y := soft_add_eq x _

/-! ## Fused products and sums -/

/-- The third operand of `dfma` when the product is a zero with the sign `s`. -/
theorem zero_plus (s : Bool) (z : W64) :
    cond (decide (D.inf < z.toNat % D.sign)) 0x7ff8000000000000#64
      (cond (decide (z.toNat % D.sign = D.inf)) z
        (cond (decide (z.toNat % D.sign = 0)) (signBit s &&& signBit (sg z)) z)) =
      BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
        ((Exact.finite 0 s).add .nearest ((read D z.toNat).scale 1074))) := by
  rcases kinds z with hz | hz | hz | hz
  · rw [read_nan hz, decide_eq_true hz]; rfl
  · obtain ⟨a, b, c⟩ := facts_inf hz
    rw [read_inf hz, a, b]
    conv => lhs; rw [word_inf hz]
    rfl
  · obtain ⟨a, b, c⟩ := facts_zero hz
    rw [read_zero hz, a, b, c]
    simp only [Exact.add, Exact.scale, Int.zero_add, Int.zero_mul, reduceCtorEq, ↓reduceIte,
      negative_zero, write_zero]
    cases s <;> cases sg z <;> rfl
  · obtain ⟨a, b, c⟩ := facts_fin hz
    rw [read_fin hz.2, a, b, c]
    simp only [Exact.add, Exact.scale, Int.zero_add]
    exact (write_val hz _).symm

/-- The third operand of `dfma` when the product is an infinity with the sign `s`. -/
theorem inf_plus (s : Bool) (z : W64) :
    cond (decide (D.inf < z.toNat % D.sign)) 0x7ff8000000000000#64
      (cond (decide (z.toNat % D.sign = D.inf) && (s ^^ sg z)) 0x7ff8000000000000#64
        (BitVec.ofNat 64 (D.pack s D.inf))) =
      BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
        ((Exact.infinity s).add .nearest ((read D z.toNat).scale 1074))) := by
  rcases kinds z with hz | hz | hz | hz
  · rw [read_nan hz, decide_eq_true hz]; rfl
  · obtain ⟨a, b, c⟩ := facts_inf hz
    rw [read_inf hz, a, b]
    cases s <;> cases sg z <;> rfl
  · obtain ⟨a, b, c⟩ := facts_zero hz
    rw [read_zero hz, a, b]; rfl
  · obtain ⟨a, b, c⟩ := facts_fin hz
    rw [read_fin hz.2, a, b]; rfl

theorem nan_plus (e : Exact) : (Exact.nan).add .nearest e = .nan := by cases e <;> rfl

theorem cond_nan (b c : Bool) (w : W64) : cond b w (cond c w w) = w := by cases b <;> cases c <;> rfl
theorem cond_same (b : Bool) (w : W64) : cond b w w = w := by cases b <;> rfl

/-- **`soft_fma` is the fused operation of binary64**, with one rounding. -/
theorem soft_fma_eq (x y z : W64) : soft_fma x y z = dfma x y z := by
  unfold soft_fma dfma Float64.fused fma
  dsimp only
  change _ = BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000
    (((read D x.toNat).mul (read D y.toNat)).add .nearest ((read D z.toNat).scale 1074)))
  rw [nan_test, nan_test, nan_test, inf_test, inf_test, inf_test, zero_test, zero_test, zero_test,
    sign_mul, sign_of, sign_ne, inf_word]
  rcases kinds x with hx | hx | hx | hx
  · rw [read_nan hx, decide_eq_true hx, show Exact.nan.mul (read D y.toNat) = .nan by
      cases read D y.toNat <;> rfl, nan_plus]
    rfl
  · obtain ⟨a, b, c⟩ := facts_inf hx
    rw [read_inf hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy, show (Exact.infinity _).mul .nan = .nan from rfl, nan_plus]
      rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]
      exact inf_plus _ z
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f, show (Exact.infinity _).mul (.finite 0 _) = .nan from rfl, nan_plus]
      exact cond_same _ _
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, val_ne hy.1, ↓reduceIte, negative_sg]
      exact inf_plus _ z
  · obtain ⟨a, b, c⟩ := facts_zero hx
    rw [read_zero hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy, show (Exact.finite _ _).mul .nan = .nan from rfl, nan_plus]
      rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f, show (Exact.finite 0 _).mul (.infinity _) = .nan from rfl, nan_plus]
      exact cond_same _ _
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.mul, Int.zero_mul, negative_zero]
      exact zero_plus _ z
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, Int.zero_mul, negative_zero, negative_sg]
      exact zero_plus _ z
  · obtain ⟨a, b, c⟩ := facts_fin hx
    rw [read_fin hx.2, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy, show (Exact.finite _ _).mul .nan = .nan from rfl, nan_plus]
      rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]
      simp only [Exact.mul, val_ne hx.1, ↓reduceIte, negative_sg, Bool.xor_comm (sg y)]
      exact inf_plus _ z
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.mul, Int.mul_zero, negative_zero, negative_sg]
      exact zero_plus _ z
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, negative_sg]
      rcases kinds z with hz | hz | hz | hz
      · rw [read_nan hz, decide_eq_true hz]; rfl
      · obtain ⟨g, h, i⟩ := facts_inf hz
        rw [read_inf hz, g, h]
        conv => lhs; rw [word_inf hz]
        rfl
      · obtain ⟨g, h, i⟩ := facts_zero hz
        rw [read_zero hz, g, h, i]
        simp only [Exact.scale, Exact.add, Int.zero_mul, Int.add_zero, Bool.or_self, Bool.cond_false,
          Bool.cond_true]
        exact store_product hx hy _
      · obtain ⟨g, h, i⟩ := facts_fin hz
        rw [read_fin hz.2, g, h, i]
        obtain ⟨p1, p2, p3, p4, p5⟩ :=
          product_term (s := signBit (sg x ^^ sg y)) (mag_range hx) (mag_range hy)
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := val_term hz
        obtain ⟨u, N, es, e1, e2, hm, eq, st⟩ :=
          sum_term (s := sg x ^^ sg y) (t := sg z) rfl rfl p1 p2 p3 p4 q1 q2 q3 q4 q5
        rw [p5, q6, signed_scale _ _ (2^176), ← val_mul, ← Int.add_mul] at eq
        simp only [Exact.scale, Exact.add, Bool.or_self, Bool.cond_false, reduceCtorEq, ↓reduceIte]
        refine store_sum es e1 e2 hm eq st fun t0 => ?_
        rw [val_mul, val_word z, ← signed_scale] at t0
        rw [val_mul, negative_signed, negative_scale _ (Nat.two_pow_pos _), negative_sg]
        exact signs_differ (Nat.mul_pos (Division.positive D.nt (mag_range hx).1)
          (Division.positive D.nt (mag_range hy).1))
          (Nat.mul_pos (Division.positive D.nt hz.1) (Nat.two_pow_pos _)) t0

end AsIf.Math64.Soft
