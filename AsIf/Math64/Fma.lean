import AsIf.Math64.FmaRound
import AsIf.Float64.Codes

/-!
`as_if_fma_cr` is the fused multiply-add of binary64 for every triple of words. Products of 106 bits
and sums are integers with a power of two, and there is one rounding.
-/

namespace AsIf.Math64.Fma
open Grid Format Fused EFT Widen Parts

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x y z : W64}

/-- The sum of a product and a number, in units of `2^-2148`. -/
def total (x y z : W64) : Int :=
  Float64.val x * Float64.val y + Float64.val z * ((2^1074 : Nat) : Int)

/-! Words -/

theorem sign_word (x : W64) :
    x &&& 0x8000000000000000#64 = signBit (decide (D.sign ≤ x.toNat)) := by
  have := add_sign x 0#64
  rw [BitVec.add_zero] at this
  rw [this]
  cases decide (D.sign ≤ x.toNat) <;> decide +kernel

theorem sign_xor (x y : W64) : (x ^^^ y) &&& 0x8000000000000000#64 =
    signBit (decide (D.sign ≤ x.toNat) ^^ decide (D.sign ≤ y.toNat)) := by
  have : (x ^^^ y) &&& 0x8000000000000000#64 =
      (x &&& 0x8000000000000000#64) ^^^ (y &&& 0x8000000000000000#64) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases x[i] <;> cases y[i] <;> simp
  rw [this, sign_word, sign_word]
  cases decide (D.sign ≤ x.toNat) <;> cases decide (D.sign ≤ y.toNat) <;> decide +kernel

/-- A sign bit in front of a code. -/
theorem signed_word (s : Bool) (c : W64) : signBit s + c = BitVec.ofNat 64 (D.pack s c.toNat) := by
  have := add_sign (signBit s) c
  cases s
  · exact this
  · exact this

/-- The fused operation of the project on finite words. -/
theorem fused_finite (hx : Float64.finite x) (hy : Float64.finite y) (hz : Float64.finite z) :
    Float64.fused x y z = BitVec.ofNat 64 (D.pack (negative (total x y z)
      (negative (Float64.val x * Float64.val y)
        (decide (D.sign ≤ x.toNat) ^^ decide (D.sign ≤ y.toNat)) && decide (D.sign ≤ z.toNat)))
      (round D (2^1074) (total x y z).natAbs)) := by
  unfold Float64.fused fma
  rw [Float64.read_val hx, Float64.read_val hy, Float64.read_val hz]
  simp only [Exact.scale, Exact.mul, Exact.add, write, reduceCtorEq, ↓reduceIte]
  rw [show ((2^Float64.F.q : Nat) : Int) = ((2^1074 : Nat) : Int) from rfl,
    negative_scale (Float64.val z) (Nat.pow_pos (by decide)), negative_word, negative_word,
    negative_word]
  rfl

/-! The parts of a product and of a number -/

theorem special_word {i : W64} : BitVec.ule 0x7fefffffffffffff#64 (i - 1#64) = false ↔
    0 < i.toNat ∧ i.toNat < 0x7ff0000000000000 := by
  rw [← Bool.not_eq_true, special_iff]
  omega

/-- The product of two significands. -/
theorem product_term {i j s : W64} (hi : 0 < i.toNat ∧ i.toNat < 0x7ff0000000000000)
    (hj : 0 < j.toNat ∧ j.toNat < 0x7ff0000000000000) :
    let u := asif_m64_normalize i
    let v := asif_m64_normalize j
    let p := Sterm.mk ((BitVec.setWidth 128 u.m * BitVec.setWidth 128 v.m) <<< 20)
      (u.e + v.e + 52#64) s
    2^124 ≤ p.m.toNat ∧ p.m.toNat < 2^126 ∧ p.m.toNat % 2^20 = 0 ∧ p.e.toNat ≤ 4246 ∧
      size p = value D.n i.toNat * value D.n j.toNat * 2^176 := by
  obtain ⟨u1, u2, u3, u4⟩ := normalize_eq hi.1 hi.2
  obtain ⟨v1, v2, v3, v4⟩ := normalize_eq hj.1 hj.2
  dsimp only
  generalize asif_m64_normalize i = u at *
  generalize asif_m64_normalize j = v at *
  have lo := Nat.mul_le_mul u1 v1
  have hi := Nat.mul_lt_mul_of_lt_of_lt u2 v2
  have hm : ((BitVec.setWidth 128 u.m * BitVec.setWidth 128 v.m) <<< 20).toNat =
      u.m.toNat * v.m.toNat * 2^20 := by
    rw [BitVec.toNat_shiftLeft, mul_wide, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have he : (u.e + v.e + 52#64).toNat = u.e.toNat + v.e.toNat + 52 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (52#64).toNat = 52 from rfl]
    omega
  unfold size
  dsimp only
  rw [hm, he]
  refine ⟨by omega, by omega, Nat.mul_mod_left _ _, by omega, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 104)
  rw [show D.n = 2^52 from rfl,
    show value (2^52) i.toNat * value (2^52) j.toNat * 2^176 * 2^104 =
      value (2^52) i.toNat * 2^52 * (value (2^52) j.toNat * 2^52) * 2^176 by
        rw [show (2:Nat)^104 = 2^52*2^52 from rfl]; ac_rfl,
    u4, v4, Nat.pow_add, Nat.pow_add,
    show (2:Nat)^176 = 2^20*2^52*2^104 from rfl]
  ac_rfl

theorem number_units {v m e : Nat} (h : v * 2^52 = m * 2^e) :
    m * 2^72 * 2^(e + 1126) = v * 2^1074 * 2^176 := by
  have a : 2^(e + 1126) = 2^e * (2^52 * 2^1074) := by rw [← Nat.pow_add, ← Nat.pow_add]
  have b : 2^176 = 2^52 * 2^72 * 2^52 := rfl
  rw [a, b]
  generalize 2^1074 = q
  generalize 2^e = x at h ⊢
  generalize 2^52 = y at h ⊢
  generalize 2^72 = z
  calc m * z * (x * (y * q)) = m * x * (z * (y * q)) := by ac_rfl
    _ = v * q * (y * z * y) := by rw [← h]; ac_rfl

/-- The third operand in the units of the product. -/
theorem number_term {l s : W64} (hl : 0 < l.toNat ∧ l.toNat < 0x7ff0000000000000) :
    let w := asif_m64_normalize l
    let q := Sterm.mk ((BitVec.setWidth 128 w.m) <<< 72) (w.e + 0x466#64) s
    2^124 ≤ q.m.toNat ∧ q.m.toNat < 2^126 ∧ q.m.toNat % 2^20 = 0 ∧
      126 ≤ q.e.toNat ∧ q.e.toNat ≤ 4246 ∧
      size q = value D.n l.toNat * 2^1074 * 2^176 := by
  obtain ⟨u1, u2, u3, u4⟩ := normalize_eq hl.1 hl.2
  dsimp only
  generalize asif_m64_normalize l = u at *
  have hm : ((BitVec.setWidth 128 u.m) <<< 72).toNat = u.m.toNat * 2^72 := by
    rw [BitVec.toNat_shiftLeft, toNat_widen, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have he : (u.e + 0x466#64).toNat = u.e.toNat + 1126 := by
    rw [BitVec.toNat_add, show (0x466#64).toNat = 1126 from rfl]
    omega
  unfold size
  dsimp only
  rw [hm, he]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  exact number_units u4

/-! Finite operands without zeros -/

/-- Both orders of the sum. -/
theorem sum_term {p q : Sterm} {s t : Bool} (hp : p.s = signBit s) (hq : q.s = signBit t)
    (p1 : 2^124 ≤ p.m.toNat) (p2 : p.m.toNat < 2^126) (p3 : p.m.toNat % 2^20 = 0)
    (p4 : p.e.toNat ≤ 4246) (q1 : 2^124 ≤ q.m.toNat) (q2 : q.m.toNat < 2^126)
    (q3 : q.m.toNat % 2^20 = 0) (q4 : 126 ≤ q.e.toNat) (q5 : q.e.toNat ≤ 4246) :
    let r := cond (BitVec.ult p.e q.e) (asif_m64_add_odd q p) (asif_m64_add_odd p q)
    ∃ u N, r.s = signBit u ∧ 126 ≤ r.e.toNat ∧ r.e.toNat ≤ 4246 ∧ r.m.toNat < 2^127 ∧
      signed s (size p) + signed t (size q) = signed u N ∧ Sticky N (2^r.e.toNat) r.m.toNat := by
  dsimp only
  rw [show BitVec.ult p.e q.e = decide (p.e.toNat < q.e.toNat) from BitVec.ult_eq_decide ..]
  by_cases c : p.e.toNat < q.e.toNat
  · obtain ⟨u, N, a, b, d, e, f⟩ := add_odd hq hp (Nat.le_of_lt c) q1 q2 p1 p2 q3 p3
    rw [decide_eq_true c, Bool.cond_true]
    exact ⟨u, N, a, by rw [b]; exact q4, by rw [b]; exact q5, d, by rw [Int.add_comm]; exact e,
      by rw [b]; exact f⟩
  · obtain ⟨u, N, a, b, d, e, f⟩ := add_odd hp hq (Nat.le_of_not_lt c) p1 p2 q1 q2 p3 q3
    rw [decide_eq_false c, Bool.cond_false]
    exact ⟨u, N, a, by rw [b]; omega, by rw [b]; exact p4, d, e, by rw [b]; exact f⟩

theorem signed_mul (s t : Bool) (a b : Nat) :
    signed s a * signed t b = signed (s ^^ t) (a*b) := by
  cases s <;> cases t <;> simp [signed, Int.neg_mul, Int.mul_neg]

theorem signed_scale (s : Bool) (a b : Nat) : signed s (a*b) = signed s a * (b : Int) := by
  cases s <;> simp [signed, Int.neg_mul]

theorem signs_differ {s t : Bool} {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : signed s a + signed t b = 0) : (s && t) = false := by
  cases s <;> cases t <;> simp [signed] at h ⊢
  omega

/-- The rounding of a sum `T` that the integers of `r` stand for. -/
theorem result {r : Sterm} {u f : Bool} {N : Nat} {T : Int} (es : r.s = signBit u)
    (e1 : 126 ≤ r.e.toNat) (e2 : r.e.toNat ≤ 4246) (hm : r.m.toNat < 2^127)
    (scaled : T * ((2^176 : Nat) : Int) = signed u N) (st : Sticky N (2^r.e.toNat) r.m.toNat)
    (flag : T = 0 → f = false) :
    cond (r.m == 0#128) 0x0000000000000000#64
      (r.s + asif_m64_round_even (r.m <<< (asif_m64_zeros r.m - 1#64).toNat)
        (r.e - (asif_m64_zeros r.m - 1#64))) =
      BitVec.ofNat 64 (D.pack (negative T f) (round D (2^1074) T.natAbs)) := by
  have mag : N = T.natAbs * 2^176 := by
    rw [← signed_natAbs u N, ← scaled, Int.natAbs_mul, Int.natAbs_natCast]
  have pos : 0 < 2^176 := Nat.two_pow_pos _
  have sticky0 : r.m.toNat = 0 ↔ N = 0 := by
    have := Nat.two_pow_pos r.e.toNat
    constructor
    · intro h
      rw [h] at st
      rcases st with st | st
      · rw [st, Nat.zero_mul]
      · omega
    · intro h
      rw [h] at st
      rcases st with st | ⟨_, l, m, _⟩
      · rcases Nat.mul_eq_zero.mp st.symm with h | h <;> omega
      · have := Nat.mul_le_mul_right (2^r.e.toNat) (show 1 ≤ r.m.toNat by omega)
        omega
  by_cases zero : r.m = 0#128
  · have n0 : N = 0 := sticky0.mp (by rw [zero]; rfl)
    have t0 : T = 0 := by
      rw [n0] at mag
      have := Nat.mul_eq_zero.mp mag.symm
      omega
    have r0 : round D (2^1074) 0 = 0 := by
      simpa [value] using round_exact D (Nat.two_pow_pos 1074) (Nat.zero_le D.inf)
    rw [zero, flag t0, t0, beq_self_eq_true, Bool.cond_true, Int.natAbs_zero, r0]
    rfl
  · have m0 : 0 < r.m.toNat := Nat.pos_of_ne_zero fun h => zero (BitVec.eq_of_toNat_eq h)
    have n0 : N ≠ 0 := fun h => Nat.ne_of_gt m0 (sticky0.mpr h)
    have code : round D (2^1250) N = round D (2^1074) T.natAbs := by
      rw [mag, show 2^1250 = 2^1074*2^176 by rw [← Nat.pow_add]]
      exact round_scale D (Nat.two_pow_pos _) pos _
    have sign : negative T f = u := by
      rw [← negative_scale T pos, scaled]
      cases u <;> simp [negative, signed, n0]
      omega
    rw [beq_eq_false_iff_ne.mpr zero, Bool.cond_false, es, signed_word, lead m0 hm e1 e2 st, code,
      sign]

/-- The code after the special cases, with the magnitudes and the signs as arguments. -/
def main (i j l s t : W64) : W64 :=
  let u := asif_m64_normalize i
  let v := asif_m64_normalize j
  let w := asif_m64_normalize l
  let p := Sterm.mk ((BitVec.setWidth 128 u.m * BitVec.setWidth 128 v.m) <<< 20)
    (u.e + v.e + 52#64) s
  let q := Sterm.mk ((BitVec.setWidth 128 w.m) <<< 72) (w.e + 0x466#64) t
  let r := cond (BitVec.ult p.e q.e) (asif_m64_add_odd q p) (asif_m64_add_odd p q)
  cond (r.m == 0#128) 0x0000000000000000#64
    (r.s + asif_m64_round_even (r.m <<< (asif_m64_zeros r.m - 1#64).toNat)
      (r.e - (asif_m64_zeros r.m - 1#64)))

theorem main_eq {i j l : W64} {s t : Bool} {T : Int}
    (hi : 0 < i.toNat ∧ i.toNat < 0x7ff0000000000000)
    (hj : 0 < j.toNat ∧ j.toNat < 0x7ff0000000000000)
    (hl : 0 < l.toNat ∧ l.toNat < 0x7ff0000000000000)
    (tot : T = signed s (value D.n i.toNat * value D.n j.toNat) +
      signed t (value D.n l.toNat * 2^1074)) :
    main i j l (signBit s) (signBit t) =
      BitVec.ofNat 64 (D.pack (negative T (s && t)) (round D (2^1074) T.natAbs)) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := product_term (s := signBit s) hi hj
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := number_term (s := signBit t) hl
  obtain ⟨u, N, es, e1, e2, hm, eq, st⟩ :=
    sum_term (s := s) (t := t) rfl rfl p1 p2 p3 p4 q1 q2 q3 q4 q5
  rw [p5, q6, signed_scale _ _ (2^176), signed_scale _ _ (2^176), ← Int.add_mul, ← tot] at eq
  refine result es e1 e2 hm eq st fun t0 => signs_differ
    (Nat.mul_pos (Division.positive D.nt hi.1) (Division.positive D.nt hj.1))
    (Nat.mul_pos (Division.positive D.nt hl.1) (Nat.two_pow_pos 1074)) (tot.symm.trans t0)

/-- **Nonzero finite operands.** -/
theorem finite_eq (hx : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf)
    (hy : 0 < y.toNat % D.sign ∧ y.toNat % D.sign < D.inf)
    (hz : 0 < z.toNat % D.sign ∧ z.toNat % D.sign < D.inf) :
    as_if_fma_cr x y z = Float64.fused x y z := by
  have inf : D.inf = 0x7ff0000000000000 := rfl
  have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
  have ey : (y &&& 0x7fffffffffffffff#64).toNat = y.toNat % D.sign := mag_eq y
  have ez : (z &&& 0x7fffffffffffffff#64).toNat = z.toNat % D.sign := mag_eq z
  have tot : total x y z = signed (decide (D.sign ≤ x.toNat) ^^ decide (D.sign ≤ y.toNat))
      (value D.n (x.toNat % D.sign) * value D.n (y.toNat % D.sign)) +
        signed (decide (D.sign ≤ z.toNat)) (value D.n (z.toNat % D.sign) * 2^1074) := by
    unfold total
    rw [val_word x, val_word y, val_word z, signed_mul, signed_scale _ _ (2^1074)]
  rw [fused_finite hx.2 hy.2 hz.2, val_word x, val_word y, signed_mul, negative_signed]
  rw [← ex, ← ey, ← ez] at tot
  rw [← ex, inf] at hx
  rw [← ey, inf] at hy
  rw [← ez, inf] at hz
  rw [← main_eq hx hy hz tot, ← sign_xor, ← sign_word]
  have l0 : (z &&& 0x7fffffffffffffff#64 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    rw [h] at hz
    exact Nat.lt_irrefl _ hz.1
  have l1 : BitVec.ule 0x7ff0000000000000#64 (z &&& 0x7fffffffffffffff#64) = false := by
    rw [show BitVec.ule 0x7ff0000000000000#64 (z &&& 0x7fffffffffffffff#64) =
      decide (0x7ff0000000000000 ≤ (z &&& 0x7fffffffffffffff#64).toNat) from
        BitVec.ule_eq_decide .., decide_eq_false_iff_not]
    omega
  unfold as_if_fma_cr
  dsimp only
  rw [special_word.mpr hx, special_word.mpr hy, l0, l1, Bool.or_self, Bool.cond_false,
    Bool.cond_false, Bool.cond_false]
  rfl

/-! Zeros, infinities and NaNs -/

theorem add_scale (a b : Exact) (q : Nat) :
    (a.add .nearest b).scale q = (a.scale q).add .nearest (b.scale q) := by
  have p : 0 < 2^q := Nat.two_pow_pos q
  cases a <;> cases b <;> simp only [Exact.add, Exact.scale]
  · rename_i s t
    by_cases h : s = t <;> simp [h]
  · simp only [negative_scale _ p, Int.add_mul]

/-- The product of `read` words, if it is a zero, an infinity or a NaN. -/
theorem mul_special (h : (read D x.toNat).mul (read D y.toNat) = .nan ∨
    (∃ s, (read D x.toNat).mul (read D y.toNat) = .infinity s) ∨
      ∃ s, (read D x.toNat).mul (read D y.toNat) = .finite 0 s) :
    read D (dmul x y).toNat = (read D x.toNat).mul (read D y.toNat) ∧
      ((read D x.toNat).mul (read D y.toNat)).scale 1074 =
        (read D x.toNat).mul (read D y.toNat) := by
  unfold dmul Float64.mul
  rcases h with h | ⟨s, h⟩ | ⟨s, h⟩
  · rw [show read Float64.F x.toNat = read D x.toNat from rfl, h]
    exact ⟨read_nan64, rfl⟩
  · rw [show read Float64.F x.toNat = read D x.toNat from rfl, h]
    exact ⟨read_inf64 s, rfl⟩
  · rw [show read Float64.F x.toNat = read D x.toNat from rfl, h]
    constructor
    · rw [show BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000 (.finite 0 s)) =
        Float64.store 0 s by unfold Float64.store; simp only [Exact.scale, Int.zero_mul]]
      have fit : Fits D 0 := ⟨0, by decide, by simp [value]⟩
      rw [read_store s fit]
      simp [negative]
    · simp only [Exact.scale, Int.zero_mul]

/-- A product that is not a nonzero number needs no rounding, and the sum has only one. -/
theorem product_eq (h : ¬ (0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf ∧
    0 < y.toNat % D.sign ∧ y.toNat % D.sign < D.inf)) :
    dadd (dmul x y) z = Float64.fused x y z := by
  have zero {a : W64} (e : a.toNat % D.sign = 0) : Float64.val a = 0 := by
    rw [val_word, e]
    cases decide (D.sign ≤ a.toNat) <;> simp [signed, value]
  obtain ⟨r, s⟩ := mul_special (x := x) (y := y) (by
    rcases read_word x with ⟨fx, ex⟩ | ⟨_, ex | ex⟩
    · rcases read_word y with ⟨fy, ey⟩ | ⟨_, ey | ey⟩
      · change x.toNat % D.sign < D.inf at fx
        change y.toNat % D.sign < D.inf at fy
        have : x.toNat % D.sign = 0 ∨ y.toNat % D.sign = 0 := by omega
        rw [ex, ey]
        rcases this with e | e <;> rw [zero e] <;> simp [Exact.mul]
      · rw [ex, ey]; exact .inl rfl
      · rw [ex, ey]
        simp only [Exact.mul]
        split <;> simp
    · rw [ex]; left; cases read D y.toNat <;> rfl
    · rw [ex]
      cases read D y.toNat with
      | nan => exact .inl rfl
      | infinity t => exact .inr (.inl ⟨_, rfl⟩)
      | finite v z =>
        simp only [Exact.mul]
        split <;> simp)
  unfold dadd Float64.add Float64.fused fma
  rw [show read Float64.F (dmul x y).toNat = _ from r, add_scale]
  congr 3

/-- A sum with an infinity or a NaN. -/
theorem third_eq (hx : Float64.finite x) (hy : Float64.finite y) (hz : ¬ Float64.finite z) :
    dadd x z = Float64.fused x y z := by
  unfold dadd Float64.add Float64.fused fma
  rw [Float64.read_val hx, Float64.read_val hy]
  rcases read_word z with ⟨f, _⟩ | ⟨_, e | e⟩
  · exact absurd f hz
  · rw [show read Float64.F z.toNat = _ from e]; rfl
  · rw [show read Float64.F z.toNat = _ from e]; rfl

/-- A nonzero product and a zero. -/
theorem zero_eq (hx : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf)
    (hy : 0 < y.toNat % D.sign ∧ y.toNat % D.sign < D.inf) (hz : z.toNat % D.sign = 0) :
    dmul x y = Float64.fused x y z := by
  have fz : Float64.finite z := by
    change z.toNat % D.sign < D.inf
    rw [hz]
    exact D.pos
  have vz : Float64.val z = 0 := by
    rw [val_word, hz]
    cases decide (D.sign ≤ z.toNat) <;> simp [signed, value]
  have nz : Float64.val x * Float64.val y ≠ 0 := by
    have := Nat.mul_pos (Division.positive D.nt hx.1) (Division.positive D.nt hy.1)
    rw [val_word, val_word, signed_mul]
    cases decide (D.sign ≤ x.toNat) ^^ decide (D.sign ≤ y.toNat) <;> simp only [signed,
      Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [fused_finite hx.2 hy.2 fz]
  unfold total dmul Float64.mul
  rw [Float64.read_val hx.2, Float64.read_val hy.2, vz, Int.zero_mul, Int.add_zero]
  have sign (a b : Bool) : negative (Float64.val x * Float64.val y) a =
      negative (Float64.val x * Float64.val y) b := by simp [negative, nz]
  simp only [Exact.mul, write]
  rw [sign _ (negative (Float64.val x * Float64.val y)
        (decide (D.sign ≤ x.toNat) ^^ decide (D.sign ≤ y.toNat)) && decide (D.sign ≤ z.toNat))]
  rfl

/-- **Every triple of words**: the C function is the exact fused multiply-add of binary64, one
rounding of `x*y + z` to nearest even. Zeros have the sign of IEEE-754, and a NaN is
`0x7ff8000000000000`. -/
theorem eq_fused (x y z : W64) : as_if_fma_cr x y z = Float64.fused x y z := by
  have inf : D.inf = 0x7ff0000000000000 := rfl
  by_cases special : 0 < x.toNat % D.sign ∧ x.toNat % D.sign < D.inf ∧
      0 < y.toNat % D.sign ∧ y.toNat % D.sign < D.inf
  · by_cases normal : 0 < z.toNat % D.sign ∧ z.toNat % D.sign < D.inf
    · exact finite_eq ⟨special.1, special.2.1⟩ special.2.2 normal
    have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
    have ey : (y &&& 0x7fffffffffffffff#64).toNat = y.toNat % D.sign := mag_eq y
    have ez : (z &&& 0x7fffffffffffffff#64).toNat = z.toNat % D.sign := mag_eq z
    unfold as_if_fma_cr
    dsimp only
    rw [special_word.mpr ⟨by rw [ex]; exact special.1, by rw [ex, ← inf]; exact special.2.1⟩,
      special_word.mpr ⟨by rw [ey]; exact special.2.2.1, by rw [ey, ← inf]; exact special.2.2.2⟩,
      Bool.or_self, Bool.cond_false,
      show BitVec.ule 0x7ff0000000000000#64 (z &&& 0x7fffffffffffffff#64) =
        decide (D.inf ≤ z.toNat % D.sign) by rw [← ez, inf]; exact BitVec.ule_eq_decide ..]
    by_cases c : D.inf ≤ z.toNat % D.sign
    · rw [decide_eq_true c, Bool.cond_true]
      exact third_eq special.2.1 special.2.2.2 (Nat.not_lt.mpr c)
    · have z0 : z.toNat % D.sign = 0 := by omega
      have : z &&& 0x7fffffffffffffff#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [ez, z0]; rfl)
      rw [decide_eq_false c, Bool.cond_false, this, beq_self_eq_true, Bool.cond_true]
      exact zero_eq ⟨special.1, special.2.1⟩ special.2.2 z0
  · rw [← product_eq special]
    have ex : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % D.sign := mag_eq x
    have ey : (y &&& 0x7fffffffffffffff#64).toNat = y.toNat % D.sign := mag_eq y
    unfold as_if_fma_cr
    dsimp only
    have : (BitVec.ule 0x7fefffffffffffff#64 ((x &&& 0x7fffffffffffffff#64) - 1#64) ||
        BitVec.ule 0x7fefffffffffffff#64 ((y &&& 0x7fffffffffffffff#64) - 1#64)) = true := by
      rw [Bool.or_eq_true, special_iff, special_iff, ex, ey, ← inf]
      omega
    rw [this, Bool.cond_true]

end AsIf.Math64.Fma
