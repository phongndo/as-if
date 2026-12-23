import AsIf.Math64.Widen
import AsIf.Math64.Source.Fmodf
import AsIf.Optimizations.Remainder

/-!
`as_if_fmodf_cr` is the exact remainder of binary32 for every pair of words. Magnitudes are
`m * 2^i` and `n * 2^j` with integers below `2^24`, and `i ≥ j` for the larger one. The loop finds
`m * 2^(i-j)` modulo `n`, 40 bits at a time.
-/

namespace AsIf.Math64.Fmodf
open Grid Format Fused EFT Widen
open AsIf.Dyadic (mant shift)

set_option exponentiation.threshold 2200

/-! Words as numbers -/

theorem and_low (x : W) : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2^31-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem and_fraction (x : W) : (x &&& 0x7fffff#32).toNat = x.toNat % 2^23 := by
  rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The sign bit of `x` in front of a magnitude. -/
theorem or_sign (x : W) {w : Nat} (h : w < 2^31) :
    BitVec.ofNat 32 w ||| (x &&& 0x80000000#32) =
      BitVec.ofNat 32 (S.pack (decide (S.sign ≤ x.toNat)) w) := by
  have lx := x.isLt
  have high : (x &&& 0x80000000#32).toNat = 2^31 * (x.toNat / 2^31) := by
    rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2^31 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
    by_cases e : 31 = i
    · subst e; simp
    · by_cases l : 31 ≤ i
      · have : x.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lx (Nat.pow_le_pow_right (by decide)
            (show 32 ≤ i by omega)))
        simp [e, this, show i - 31 + 31 = i by omega]
      · simp [e, l]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, high, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.or_comm,
    Nat.mod_eq_of_lt (a := w) (by omega), ← Nat.two_pow_add_eq_or_of_lt h]
  unfold Format.pack
  have s : S.sign = 2^31 := rfl
  rw [s]
  by_cases c : 2^31 ≤ x.toNat
  · simp only [c, decide_true, ↓reduceIte]; omega
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem word_pack (x : W) :
    BitVec.ofNat 32 (S.pack (decide (S.sign ≤ x.toNat)) (x.toNat % S.sign)) = x := by
  have lx := x.isLt
  have s : S.sign = 2^31 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold Format.pack
  rw [s]
  by_cases c : 2^31 ≤ x.toNat
  · simp only [c, decide_true, ↓reduceIte]; omega
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-! Special operands -/

theorem divide_self {f : Format} {nan t : Nat} (h : t % f.sign = 0 ∨ f.inf ≤ t % f.sign) :
    Division.divide f nan t t = nan := by
  unfold Division.divide
  dsimp only
  rw [ite_eq_left (by omega)]

/-- `t/t` is a NaN for a zero, an infinity and a NaN. -/
theorem div_self {t : W} (h : t.toNat % S.sign = 0 ∨ S.inf ≤ t.toNat % S.sign) :
    fdiv t t = 0x7fc00000#32 := by
  unfold fdiv Real32.div
  rw [divide_self (f := S) h]

theorem write_field (e : Exact) :
    (e = .nan ∨ (∃ s, e = .infinity s) ∨ ∃ s, e = .finite 0 s) →
    let t := BitVec.ofNat 32 (write S .nearest 0x7fc00000 e)
    t.toNat % S.sign = 0 ∨ S.inf ≤ t.toNat % S.sign := by
  rintro (rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩)
  · right; decide
  · right; cases s <;> decide
  · left
    have r : round S (2^S.q) 0 = 0 := by
      simpa [value] using round_exact S (Nat.pow_pos (n := S.q) (by decide : 0 < 2))
        (Nat.zero_le S.inf)
    have n : negative 0 s = s := by simp [negative]
    simp only [write, magnitude, Int.natAbs_zero, r, n]
    cases s <;> decide

theorem quotient_nan {x y : W} (h : S.inf ≤ x.toNat % S.sign ∨ S.inf < y.toNat % S.sign ∨
    y.toNat % S.sign = 0) : fdiv (fmul x y) (fmul x y) = 0x7fc00000#32 := by
  apply div_self
  apply write_field
  have zero : y.toNat % S.sign = 0 → Lane.val y = 0 := by
    intro e
    unfold Lane.val signedVal
    change (if S.sign ≤ y.toNat then _ else _ : Int) = 0
    rw [e]
    simp [value]
  change (read S x.toNat).mul (read S y.toNat) = .nan ∨
    (∃ s, (read S x.toNat).mul (read S y.toNat) = .infinity s) ∨
      ∃ s, (read S x.toNat).mul (read S y.toNat) = .finite 0 s
  rcases read_word32 x with ⟨fx, ex⟩ | ⟨_, ex | ⟨s, ex⟩⟩
  · rcases read_word32 y with ⟨fy, ey⟩ | ⟨_, ey | ⟨t, ey⟩⟩
    · have y0 : y.toNat % S.sign = 0 := by
        change x.toNat % S.sign < S.inf at fx
        change y.toNat % S.sign < S.inf at fy
        omega
      rw [ex, ey, zero y0]
      simp [Exact.mul]
    · rw [ex, ey]; exact .inl rfl
    · rw [ex, ey]
      simp only [Exact.mul]
      split <;> simp
  · rw [ex]; left; cases read S y.toNat <;> rfl
  · rw [ex]
    cases read S y.toNat with
    | nan => exact .inl rfl
    | infinity t => exact .inr (.inl ⟨_, rfl⟩)
    | finite v z =>
      simp only [Exact.mul]
      split <;> simp

/-! The reduction -/

theorem shift_mod {m n : W64} {s : W} (hm : m.toNat < 2^24) (hs : s.toNat ≤ 40) :
    (asif_m64_shift_mod m s n).toNat = m.toNat * 2^s.toNat % n.toNat := by
  unfold asif_m64_shift_mod urem
  have : m.toNat * 2^s.toNat ≤ 2^24 * 2^40 :=
    Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right (by decide) hs)
  have lt : m.toNat * 2^s.toNat < 2^64 := by
    have := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (n := s.toNat) (by decide : 0 < 2))
    have := Nat.mul_le_mul_left (2^24) (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
    omega
  rw [BitVec.toNat_umod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt]

/-- The loop keeps the number below `2^24` and multiplies it by `2^40` modulo `n` in each step. -/
theorem reduce {m n : W64} (hm : m.toNat < 2^24) (hn : 0 < n.toNat) (ln : n.toNat ≤ 2^24)
    (t : Nat) :
    let r := loop (fun _ m => asif_m64_shift_mod m 40#32 n) t m
    r.toNat < 2^24 ∧ r.toNat % n.toNat = m.toNat * 2^(40*t) % n.toNat := by
  induction t with
  | zero => exact ⟨hm, by simp [loop]⟩
  | succ t ih =>
    obtain ⟨lt, eq⟩ := ih
    have step := shift_mod (n := n) (s := 40#32) lt (by decide)
    simp only [loop, MathCore.loop] at lt eq step ⊢
    rw [step]
    refine ⟨Nat.lt_of_lt_of_le (Nat.mod_lt _ hn) ln, ?_⟩
    rw [Nat.mod_mod, Nat.mul_mod, eq, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_add]
    rfl

/-- The remainder of two magnitudes from that of their significands. -/
theorem split_mod {m n i j : Nat} (le : j ≤ i) :
    m * 2^i % (n * 2^j) = m * 2^(i-j) % n * 2^j := by
  rw [← Nat.mul_mod_mul_right, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel le]

/-! The result -/

theorem negative_nat (v : Nat) : negative (v : Int) false = false := by simp [negative]

/-- An integer below `2^24` as a double. -/
theorem integer_store {m : W64} (h : m.toNat < 2^24) :
    read D (u64d m).toNat = .finite ((m.toNat * 2^1074 : Nat) : Int) false := by
  obtain ⟨u, hu, e⟩ := HypotExact.exact_binary64 (M := m.toNat) (E := 1074)
    (Nat.lt_trans h (by decide)) (by decide)
  have fit : Fits D ((m.toNat : Int) * 2^1074) := by
    refine ⟨u, hu, ?_⟩
    rw [e, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    rfl
  unfold u64d dofInteger
  rw [read_store _ fit]
  have n : negative ((m.toNat : Int) * 2^1074) false = false := by
    have : (0:Int) ≤ (m.toNat : Int) * 2^1074 :=
      Int.mul_nonneg (by omega) (Int.pow_nonneg (by decide))
    simp [negative]
    omega
  rw [n, Int.natCast_mul, Int.natCast_pow]
  rfl

/-- The word of a power of two. -/
theorem power_read {j : W} (h : j.toNat ≤ 253) :
    read D ((BitVec.setWidth 64 (j + 874#32)) <<< 52).toNat =
      .finite ((2^(j.toNat + 925) : Nat) : Int) false := by
  have code : ((BitVec.setWidth 64 (j + 874#32)) <<< 52).toNat =
      D.pack false (2^52 * (j.toNat + 873) + 2^52) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_add, Nat.shiftLeft_eq]
    change (j.toNat + 874) % 2^32 % 2^64 * 2^52 % 2^64 = 2^52 * (j.toNat + 873) + 2^52
    omega
  have lt : 2^52 * (j.toNat + 873) + 2^52 < D.inf := by
    change _ < 0x7ff0000000000000
    omega
  have val := (Dyadic.encoding (n := 2^52) (e := j.toNat + 873) (m := 2^52) (by decide) (by decide)
    (.inr (Nat.le_refl _))).1
  rw [read_code code lt]
  change Exact.finite (signed false (value (2^52) _)) false = _
  rw [val, ← Nat.pow_add, show 52 + (j.toNat + 873) = j.toNat + 925 by omega]
  rfl

/-- `(float)(m * 2^(j-149))`. -/
theorem scaled {m : W64} {j : W} (hm : m.toNat < 2^24) (hj : j.toNat ≤ 253) :
    d2f (dmul (u64d m) ((BitVec.setWidth 64 (j + 874#32)) <<< 52)) =
      BitVec.ofNat 32 (round S 1 (m.toNat * 2^j.toNat)) := by
  obtain ⟨u, hu, e⟩ := HypotExact.exact_binary64 (M := m.toNat) (E := j.toNat + 925)
    (Nat.lt_trans hm (by decide)) (by omega)
  have fit : Fits D ((m.toNat * 2^(j.toNat + 925) : Nat) : Int) := ⟨u, hu, by
    rw [e, Int.natAbs_natCast]⟩
  have product : dmul (u64d m) ((BitVec.setWidth 64 (j + 874#32)) <<< 52) =
      Float64.store ((m.toNat * 2^(j.toNat + 925) : Nat) : Int) false := by
    unfold dmul Float64.mul Float64.store
    rw [integer_store hm, power_read hj]
    simp only [Exact.mul, Exact.scale]
    rw [negative_nat, negative_nat, ← Int.natCast_mul, ← Int.natCast_mul]
    rw [show m.toNat * 2^1074 * 2^(j.toNat + 925) = m.toNat * 2^(j.toNat + 925) * 2^D.q from
      Nat.mul_right_comm _ _ _]
    rfl
  have code : (Float64.store ((m.toNat * 2^(j.toNat + 925) : Nat) : Int) false).toNat =
      D.pack false u := by
    rw [Float64.stored, Int.natAbs_natCast, ← e, ← Nat.one_mul (value D.n u),
      round_exact D (by decide) (Nat.le_of_lt hu), negative_nat]
  rw [product, d2f_code code hu, e, Nat.pow_add, ← Nat.mul_assoc]
  have := round_scale S (d := 1) (k := 2^925) (by decide) (Nat.pow_pos (by decide))
    (m.toNat * 2^j.toNat)
  rw [Nat.one_mul] at this
  rw [this]
  rfl

/-- The significand and the exponent that the code takes from a magnitude. -/
theorem parts {a : W} (h : a.toNat < 2^31) :
    ∃ m : W64, ∃ i : W,
      (cond ((a >>> 23) != 0#32)
        ((BitVec.setWidth 64 (a &&& 0x7fffff#32)) + 0x800000#64, (a >>> 23) - 1#32)
        (BitVec.setWidth 64 (a &&& 0x7fffff#32), a >>> 23)) = (m, i) ∧
      m.toNat = mant S.n a.toNat ∧ i.toNat = shift S.n a.toNat := by
  have hi : (a >>> 23).toNat = a.toNat / 2^23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm : (BitVec.setWidth 64 (a &&& 0x7fffff#32)).toNat = a.toNat % 2^23 := by
    rw [BitVec.toNat_setWidth, and_fraction]
    omega
  have n : S.n = 2^23 := rfl
  unfold mant shift
  rw [n]
  by_cases z : a >>> 23 = 0#32
  · have z' : a.toNat / 2^23 = 0 := by rw [← hi, z]; rfl
    refine ⟨BitVec.setWidth 64 (a &&& 0x7fffff#32), 0#32, by rw [z]; rfl, ?_, ?_⟩
    · rw [hm, ite_eq_left z', Nat.zero_add]
    · rw [z']; rfl
  · have z' : a.toNat / 2^23 ≠ 0 := by
      intro e
      apply z
      apply BitVec.eq_of_toNat_eq
      rw [hi, e]; rfl
    refine ⟨(BitVec.setWidth 64 (a &&& 0x7fffff#32)) + 0x800000#64, (a >>> 23) - 1#32,
      by rw [bne_iff_ne.mpr z, Bool.cond_true], ?_, ?_⟩
    · rw [BitVec.toNat_add, hm, ite_eq_right z', show (0x800000#64).toNat = 2^23 from rfl]
      omega
    · rw [BitVec.toNat_sub, hi, show (1#32).toNat = 1 from rfl]
      omega

/-- The code after the special cases, with the significands and exponents as arguments. -/
def main (x : W) (m n : W64) (i j : W) : W :=
  let k := i - j
  let r := loop (fun _ m => asif_m64_shift_mod m 40#32 n) (steps 0#32 (udiv k 40#32)) m
  let r := asif_m64_shift_mod r (urem k 40#32) n
  d2f (dmul (u64d r) ((BitVec.setWidth 64 (j + 874#32)) <<< 52)) ||| (x &&& 0x80000000#32)

theorem main_eq {x : W} {m n : W64} {i j : W} (hm : m.toNat < 2^24) (hn : 0 < n.toNat)
    (ln : n.toNat < 2^24) (le : j.toNat ≤ i.toNat) (hi : i.toNat ≤ 253) :
    main x m n i j = BitVec.ofNat 32 (S.pack (decide (S.sign ≤ x.toNat))
      (round S 1 (m.toNat * 2^i.toNat % (n.toNat * 2^j.toNat)))) := by
  have hk : (i - j).toNat = i.toNat - j.toNat := by rw [BitVec.toNat_sub]; omega
  have hq : (udiv (i - j) 40#32).toNat = (i.toNat - j.toNat) / 40 := by
    unfold udiv
    rw [BitVec.toNat_udiv, hk]
    rfl
  have hs : (urem (i - j) 40#32).toNat = (i.toNat - j.toNat) % 40 := by
    unfold urem
    rw [BitVec.toNat_umod, hk]
    rfl
  have count : steps 0#32 (udiv (i - j) 40#32) = (i.toNat - j.toNat) / 40 := by
    unfold steps
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hq]; omega), hq]
    simp
    omega
  obtain ⟨lt, eq⟩ := reduce hm hn (Nat.le_of_lt ln) ((i.toNat - j.toNat) / 40)
  unfold main
  dsimp only
  rw [count]
  generalize loop (fun _ m => asif_m64_shift_mod m 40#32 n) ((i.toNat - j.toNat) / 40) m = r at *
  have last := shift_mod (n := n) (s := urem (i - j) 40#32) lt (by rw [hs]; omega)
  have value : (asif_m64_shift_mod r (urem (i - j) 40#32) n).toNat =
      m.toNat * 2^(i.toNat - j.toNat) % n.toNat := by
    rw [last, hs, Nat.mul_mod, eq, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_add, Nat.div_add_mod]
  have small : (asif_m64_shift_mod r (urem (i - j) 40#32) n).toNat < 2^24 := by
    rw [value]
    exact Nat.lt_trans (Nat.mod_lt _ hn) ln
  rw [scaled small (Nat.le_trans le hi), or_sign x (Nat.lt_of_le_of_lt
    (round_correct S (by decide : 0 < 1) _).1 S.room), value, split_mod le]

/-- **Every pair of words**: the C function is the exact remainder `Remainder.fmod` of binary32. -/
theorem eq_fmod (x y : W) : as_if_fmodf_cr x y =
    BitVec.ofNat 32 (Optimizations.Remainder.fmod S 0x7fc00000 x.toNat y.toNat) := by
  have sign : S.sign = 2^31 := rfl
  have inf : S.inf = 0x7f800000 := rfl
  have ha := and_low x
  have hb := and_low y
  unfold as_if_fmodf_cr Optimizations.Remainder.fmod
  dsimp only
  generalize hA : x &&& 0x7fffffff#32 = a at *
  generalize hB : y &&& 0x7fffffff#32 = b at *
  rw [← sign] at ha hb
  have la : a.toNat < 2^31 := by rw [ha]; exact Nat.mod_lt _ (by decide)
  have lb : b.toNat < 2^31 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have ub : BitVec.ult a b = decide (a.toNat < b.toNat) := BitVec.ult_eq_decide ..
  have ui : BitVec.ule b 0x7f800000#32 = decide (b.toNat ≤ 0x7f800000) := BitVec.ule_eq_decide ..
  have uj : BitVec.ule 0x7f800000#32 a = decide (0x7f800000 ≤ a.toNat) := BitVec.ule_eq_decide ..
  have uk : BitVec.ult 0x7f800000#32 b = decide (0x7f800000 < b.toNat) := BitVec.ult_eq_decide ..
  have uz : (b == 0#32) = decide (b.toNat = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  rw [ub, ui, uj, uk, uz, ← ha, ← hb, inf]
  by_cases first : a.toNat < b.toNat ∧ b.toNat ≤ 0x7f800000
  · -- `|x| < |y|`
    rw [decide_eq_true first.1, decide_eq_true first.2, Bool.and_self, Bool.cond_true,
      ite_eq_right (by omega)]
    split
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have lt : value S.n a.toNat < value S.n b.toNat := increasing S.nt first.1
      have r := round_exact S (d := 1) (i := a.toNat) (by decide) (by rw [inf]; omega)
      rw [Nat.one_mul] at r
      rw [Nat.mod_eq_of_lt lt, r, ha, word_pack]
  have c : (decide (a.toNat < b.toNat) && decide (b.toNat ≤ 0x7f800000)) = false := by
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  rw [c, Bool.cond_false]
  by_cases second : 0x7f800000 ≤ a.toNat ∨ 0x7f800000 < b.toNat ∨ b.toNat = 0
  · have c : ((decide (0x7f800000 ≤ a.toNat) || decide (0x7f800000 < b.toNat)) ||
        decide (b.toNat = 0)) = true := by
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      omega
    rw [c, Bool.cond_true, ite_eq_left second]
    exact quotient_nan (by rw [← ha, ← hb, inf]; exact second)
  have c : ((decide (0x7f800000 ≤ a.toNat) || decide (0x7f800000 < b.toNat)) ||
      decide (b.toNat = 0)) = false := by
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  rw [c, Bool.cond_false, ite_eq_right second, ite_eq_right (by omega)]
  obtain ⟨m, i, em, vm, vi⟩ := parts la
  obtain ⟨n, j, en, vn, vj⟩ := parts lb
  rw [em, en]
  change main x m n i j = _
  have n23 : S.n = 2^23 := rfl
  have bound (c : Nat) : mant S.n c < 2^24 := by
    have := Division.mant_lt S.nt c
    rw [n23] at this ⊢
    omega
  have pos : 0 < mant S.n b.toNat := by
    have := Division.positive S.nt (Nat.pos_of_ne_zero (show b.toNat ≠ 0 by omega))
    rw [Dyadic.fields] at this
    exact Nat.pos_of_mul_pos_right this
  have order : shift S.n b.toNat ≤ shift S.n a.toNat := by
    unfold shift
    exact Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) 1
  have top : shift S.n a.toNat ≤ 253 := by
    unfold shift
    rw [n23]
    omega
  rw [main_eq (by rw [vm]; exact bound _) (by rw [vn]; exact pos) (by rw [vn]; exact bound _)
    (by rw [vi, vj]; exact order) (by rw [vi]; exact top), vm, vn, vi, vj, ← Dyadic.fields,
    ← Dyadic.fields]

/-- The remainder of two finite magnitudes is one, so the result is exact. -/
theorem remainder_code (f : Format) {a b : Nat} (ha : a < f.inf) (hb : b < f.inf) (b0 : 0 < b) :
    ∃ w < f.inf, value f.n w = value f.n a % value f.n b := by
  have pos := Division.positive f.nt b0
  by_cases le : b ≤ a
  · have m0 : 0 < mant f.n b := by
      rw [Dyadic.fields] at pos
      exact Nat.pos_of_mul_pos_right pos
    have order : shift f.n b ≤ shift f.n a := Nat.sub_le_sub_right (Nat.div_le_div_right le) 1
    have eq : value f.n a % value f.n b =
        mant f.n a * 2^(shift f.n a - shift f.n b) % mant f.n b * 2^shift f.n b := by
      rw [Dyadic.fields, Dyadic.fields, split_mod order]
    have small := Nat.lt_trans (Nat.mod_lt (mant f.n a * 2^(shift f.n a - shift f.n b)) m0)
      (Division.mant_lt f.nt b)
    have bound : value f.n a % value f.n b ≤ value f.n (f.inf - 1) :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ pos)) (monotone f.nt (by omega))
    rw [eq] at bound ⊢
    exact exists_code_of_mant f small bound
  · exact ⟨a, ha, (Nat.mod_eq_of_lt (increasing f.nt (by omega))).symm⟩

end AsIf.Math64.Fmodf
