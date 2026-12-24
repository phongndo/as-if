import AsIf.Math64.Parts
import AsIf.Math64.Fmodf
import AsIf.Math64.Source.Fmod
import AsIf.Float64.Codes

/-!
`as_if_fmod_cr` is the exact remainder of binary64 for every pair of words. Magnitudes are
`m * 2^i` and `n * 2^j` with integers below `2^53`, and `i ≥ j` for the larger one. The loop finds
`m * 2^(i-j)` modulo `n`, 64 bits at a time, and the result needs no rounding.
-/

namespace AsIf.Math64.Fmod
open Grid Format Fused EFT Widen Parts
open AsIf.Dyadic (mant shift)

set_option exponentiation.threshold 2200

/-! Special operands -/

theorem write_field (e : Exact) :
    (e = .nan ∨ (∃ s, e = .infinity s) ∨ ∃ s, e = .finite 0 s) →
    let t := BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000 e)
    t.toNat % D.sign = 0 ∨ D.inf ≤ t.toNat % D.sign := by
  rintro (rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩)
  · right; decide +kernel
  · right; cases s <;> decide +kernel
  · left
    rw [show (BitVec.ofNat 64 (write D .nearest 0x7ff8000000000000 (.finite 0 s))).toNat =
      D.pack (negative 0 s) (round D (EFT.Product.scale D) (0:Int).natAbs) from
        Float64.write_code 0 s]
    have r : round D (EFT.Product.scale D) 0 = 0 := by
      simpa [value] using round_exact D (Nat.pow_pos (n := D.q) (by decide : 0 < 2))
        (Nat.zero_le D.inf)
    have n : negative 0 s = s := by simp [negative]
    rw [Int.natAbs_zero, r, n]
    cases s <;> decide +kernel

theorem quotient_nan {x y : W64} (h : D.inf ≤ x.toNat % D.sign ∨ D.inf < y.toNat % D.sign ∨
    y.toNat % D.sign = 0) : ddiv (dmul x y) (dmul x y) = 0x7ff8000000000000#64 := by
  apply div_self
  apply write_field
  have zero : y.toNat % D.sign = 0 → Float64.val y = 0 := by
    intro e
    unfold Float64.val signedVal
    change (if D.sign ≤ y.toNat then _ else _ : Int) = 0
    rw [show y.toNat % Float64.F.sign = 0 from e]
    simp [value]
  change (read D x.toNat).mul (read D y.toNat) = .nan ∨
    (∃ s, (read D x.toNat).mul (read D y.toNat) = .infinity s) ∨
      ∃ s, (read D x.toNat).mul (read D y.toNat) = .finite 0 s
  rcases read_word x with ⟨fx, ex⟩ | ⟨_, ex | ex⟩
  · rcases read_word y with ⟨fy, ey⟩ | ⟨_, ey | ey⟩
    · have y0 : y.toNat % D.sign = 0 := by
        change x.toNat % D.sign < D.inf at fx
        change y.toNat % D.sign < D.inf at fy
        omega
      rw [ex, ey, zero y0]
      simp [Exact.mul]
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
      split <;> simp

/-! The reduction -/

theorem wide_mod {m s n : W64} (hm : m.toNat < 2^53) (hs : s.toNat ≤ 64) (hn : 0 < n.toNat) :
    (asif_m64_wide_mod m s n).toNat = m.toNat * 2^s.toNat % n.toNat := by
  unfold asif_m64_wide_mod urem
  rw [show BitVec.ult s 12#64 = decide (s.toNat < 12) from BitVec.ult_eq_decide ..]
  by_cases c : s.toNat < 12
  · have p : m.toNat * 2^s.toNat ≤ m.toNat * 2^11 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [decide_eq_true c, Bool.cond_true, BitVec.toNat_umod, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := m.toNat * _) (by omega)]
  · have p : m.toNat * 2^s.toNat ≤ m.toNat * 2^64 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
    have fit : m.toNat * 2^s.toNat < 2^128 := Nat.lt_of_le_of_lt p (by omega)
    have lt : m.toNat * 2^s.toNat % n.toNat < 2^64 := Nat.lt_trans (Nat.mod_lt _ hn) n.isLt
    rw [decide_eq_false c, Bool.cond_false, BitVec.toNat_setWidth, BitVec.toNat_umod,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_widen, toNat_widen,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt lt]

/-- The loop keeps the number below `2^53` and multiplies it by `2^64` modulo `n` in each step. -/
theorem reduce {m n : W64} (hm : m.toNat < 2^53) (hn : 0 < n.toNat) (ln : n.toNat < 2^53)
    (t : Nat) :
    let r := loop (fun _ m => asif_m64_wide_mod m 64#64 n) t m
    r.toNat < 2^53 ∧ r.toNat % n.toNat = m.toNat * 2^(64*t) % n.toNat := by
  induction t with
  | zero => exact ⟨hm, by simp [loop]⟩
  | succ t ih =>
    obtain ⟨lt, eq⟩ := ih
    have step := wide_mod (n := n) (s := 64#64) lt (by decide) hn
    simp only [loop, MathCore.loop] at lt eq step ⊢
    rw [step]
    refine ⟨Nat.lt_trans (Nat.mod_lt _ hn) ln, ?_⟩
    rw [Nat.mod_mod, Nat.mul_mod, eq, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_add]
    rfl

/-! The result -/

/-- **`asif_m64_exact_code`** finds the code of `m * 2^j` units, which has no more than 53 bits. -/
theorem exact_code {m j : W64} (h0 : 0 < m.toNat) (hm : m.toNat < 2^53) (hj : j.toNat ≤ 2045) :
    value (2^52) (asif_m64_exact_code m j).toNat = m.toNat * 2^j.toNat ∧
      (asif_m64_exact_code m j).toNat < 2^63 := by
  have l1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have l2 := Nat.lt_log2_self (n := m.toNat)
  have l3 : m.toNat.log2 < 53 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr hm
  have hz : (BitVec.signExtend 64 (clzll m) - 11#64).toNat = 52 - m.toNat.log2 := by
    rw [BitVec.toNat_sub, zeros_eq, show (11#64).toNat = 11 from rfl]
    omega
  unfold asif_m64_exact_code
  dsimp only
  rw [BitVec.ult_eq_decide, hz]
  generalize BitVec.signExtend 64 (clzll m) - 11#64 = z at hz
  generalize m.toNat.log2 = l at l1 l2 l3 hz
  have norm : m.toNat * 2^(52-l) < 2^53 := by
    calc m.toNat * 2^(52-l) < 2^(l+1) * 2^(52-l) :=
          Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ = 2^53 := by rw [← Nat.pow_add]; congr 1; omega
  have lo : 2^52 ≤ m.toNat * 2^(52-l) := by
    calc 2^52 = 2^l * 2^(52-l) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ l1
  by_cases c : j.toNat < 52 - l
  · have le : m.toNat * 2^j.toNat * 2 ≤ m.toNat * 2^(52-l) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [decide_eq_true c, Bool.cond_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := m.toNat * _) (by omega)]
    have v := value_join (k := 0) (y := m.toNat * 2^j.toNat) (.inl rfl) (by omega)
    rw [Nat.zero_mul, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at v
    exact ⟨v, by omega⟩
  · have code : (((j - z) <<< 52) + (m <<< z.toNat)).toNat =
        (j.toNat - (52 - l)) * 2^52 + m.toNat * 2^(52-l) := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.shiftLeft_eq, hz, Nat.mod_eq_of_lt (a := m.toNat * _) (by omega), BitVec.toNat_sub, hz]
      omega
    rw [← hz, decide_eq_false (by rw [hz]; exact c), Bool.cond_false, code]
    refine ⟨?_, by omega⟩
    rw [value_join (.inr lo) norm, Nat.mul_assoc, ← Nat.pow_add,
      show 52 - l + (j.toNat - (52 - l)) = j.toNat by omega]

/-- The code after the special cases, with the significands and exponents as arguments. -/
def main (x : W64) (m n i j : W64) : W64 :=
  let d := i - j
  let r := loop (fun _ m => asif_m64_wide_mod m 64#64 n)
    (steps 0#32 (BitVec.setWidth 32 (udiv d 64#64))) m
  let r := asif_m64_wide_mod r (urem d 64#64) n
  let sign := x &&& 0x8000000000000000#64
  cond (r == 0#64) sign (sign + asif_m64_exact_code r j)

theorem main_eq {x m n i j : W64} (hm : m.toNat < 2^53) (hn : 0 < n.toNat)
    (ln : n.toNat < 2^53) (le : j.toNat ≤ i.toNat) (hi : i.toNat ≤ 2045)
    (small : ∃ w ≤ D.inf, value (2^52) w = m.toNat * 2^i.toNat % (n.toNat * 2^j.toNat)) :
    main x m n i j = BitVec.ofNat 64 (D.pack (decide (D.sign ≤ x.toNat))
      (round D 1 (m.toNat * 2^i.toNat % (n.toNat * 2^j.toNat)))) := by
  have hk : (i - j).toNat = i.toNat - j.toNat := by rw [BitVec.toNat_sub]; omega
  have hq : (BitVec.setWidth 32 (udiv (i - j) 64#64)).toNat = (i.toNat - j.toNat) / 64 := by
    unfold udiv
    rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, hk, show (64#64).toNat = 64 from rfl]
    omega
  have hs : (urem (i - j) 64#64).toNat = (i.toNat - j.toNat) % 64 := by
    unfold urem
    rw [BitVec.toNat_umod, hk]
    rfl
  have count : steps 0#32 (BitVec.setWidth 32 (udiv (i - j) 64#64)) =
      (i.toNat - j.toNat) / 64 := by
    unfold steps
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hq]; omega), hq]
    simp
    omega
  obtain ⟨lt, eq⟩ := reduce hm hn ln ((i.toNat - j.toNat) / 64)
  unfold main
  dsimp only
  rw [count]
  generalize loop (fun _ m => asif_m64_wide_mod m 64#64 n) ((i.toNat - j.toNat) / 64) m = r at *
  have last := wide_mod (n := n) (s := urem (i - j) 64#64) lt (by rw [hs]; omega) hn
  have val : (asif_m64_wide_mod r (urem (i - j) 64#64) n).toNat =
      m.toNat * 2^(i.toNat - j.toNat) % n.toNat := by
    rw [last, hs, Nat.mul_mod, eq, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_add, Nat.div_add_mod]
  obtain ⟨w, hw, vw⟩ := small
  have r1 : round D 1 (m.toNat * 2^i.toNat % (n.toNat * 2^j.toNat)) = w := by
    have := round_exact D (d := 1) (i := w) (by decide) hw
    rw [Nat.one_mul] at this
    rw [← vw]
    exact this
  rw [r1]
  rw [Fmodf.split_mod le, ← val] at vw
  have below : (asif_m64_wide_mod r (urem (i - j) 64#64) n).toNat < 2^53 := by
    rw [val]
    exact Nat.lt_trans (Nat.mod_lt _ hn) ln
  generalize asif_m64_wide_mod r (urem (i - j) 64#64) n = t at vw below
  by_cases t0 : t = 0#64
  · have w0 : w = 0 := by
      rcases Nat.eq_zero_or_pos w with h | h
      · exact h
      · have := Division.positive D.nt h
        rw [show D.n = 2^52 from rfl, vw, t0] at this
        simp at this
    rw [t0, w0]
    have := add_sign x 0#64
    rw [BitVec.add_zero] at this
    exact this
  · have pos : 0 < t.toNat := Nat.pos_of_ne_zero fun e => t0 (BitVec.eq_of_toNat_eq e)
    obtain ⟨v, _⟩ := exact_code (j := j) pos below (Nat.le_trans le hi)
    have same : (asif_m64_exact_code t j).toNat = w := by
      rw [← vw] at v
      rcases Nat.lt_trichotomy (asif_m64_exact_code t j).toNat w with h | h | h
      · have := increasing (n := 2^52) (by decide) h; omega
      · exact h
      · have := increasing (n := 2^52) (by decide) h; omega
    rw [beq_eq_false_iff_ne.mpr t0, Bool.cond_false, add_sign, same]

/-- **Every pair of words**: the C function is the exact remainder `Remainder.fmod` of binary64. -/
theorem eq_fmod (x y : W64) : as_if_fmod_cr x y =
    BitVec.ofNat 64 (Optimizations.Remainder.fmod D 0x7ff8000000000000 x.toNat y.toNat) := by
  have sign : D.sign = 2^63 := rfl
  have inf : D.inf = 0x7ff0000000000000 := rfl
  have ha := mag_eq x
  have hb := mag_eq y
  unfold as_if_fmod_cr Optimizations.Remainder.fmod
  dsimp only
  generalize hA : x &&& 0x7fffffffffffffff#64 = a at *
  generalize hB : y &&& 0x7fffffffffffffff#64 = b at *
  rw [← sign] at ha hb
  have la : a.toNat < 2^63 := by rw [ha]; exact Nat.mod_lt _ (by decide)
  have lb : b.toNat < 2^63 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  have ub : BitVec.ult a b = decide (a.toNat < b.toNat) := BitVec.ult_eq_decide ..
  have ui : BitVec.ule b 0x7ff0000000000000#64 = decide (b.toNat ≤ 0x7ff0000000000000) :=
    BitVec.ule_eq_decide ..
  have uj : BitVec.ule 0x7ff0000000000000#64 a = decide (0x7ff0000000000000 ≤ a.toNat) :=
    BitVec.ule_eq_decide ..
  have uk : BitVec.ult 0x7ff0000000000000#64 b = decide (0x7ff0000000000000 < b.toNat) :=
    BitVec.ult_eq_decide ..
  have uz : (b == 0#64) = decide (b.toNat = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  rw [ub, ui, uj, uk, uz, ← ha, ← hb, inf]
  by_cases first : a.toNat < b.toNat ∧ b.toNat ≤ 0x7ff0000000000000
  · -- `|x| < |y|`
    rw [decide_eq_true first.1, decide_eq_true first.2, Bool.and_self, Bool.cond_true,
      ite_eq_right (by omega)]
    split
    · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have lt : value D.n a.toNat < value D.n b.toNat := increasing D.nt first.1
      have r := round_exact D (d := 1) (i := a.toNat) (by decide) (by rw [inf]; omega)
      rw [Nat.one_mul] at r
      rw [Nat.mod_eq_of_lt lt, r, ha, word_pack]
  have c : (decide (a.toNat < b.toNat) && decide (b.toNat ≤ 0x7ff0000000000000)) = false := by
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  rw [c, Bool.cond_false]
  by_cases second : 0x7ff0000000000000 ≤ a.toNat ∨ 0x7ff0000000000000 < b.toNat ∨ b.toNat = 0
  · have c : ((decide (0x7ff0000000000000 ≤ a.toNat) || decide (0x7ff0000000000000 < b.toNat)) ||
        decide (b.toNat = 0)) = true := by
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      omega
    rw [c, Bool.cond_true, ite_eq_left second]
    exact quotient_nan (by rw [← ha, ← hb, inf]; exact second)
  have c : ((decide (0x7ff0000000000000 ≤ a.toNat) || decide (0x7ff0000000000000 < b.toNat)) ||
      decide (b.toNat = 0)) = false := by
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  rw [c, Bool.cond_false, ite_eq_right second, ite_eq_right (by omega)]
  obtain ⟨m, i, em, vm, vi⟩ := parts a
  obtain ⟨n, j, en, vn, vj⟩ := parts b
  rw [em, en]
  change main x m n i j = _
  obtain ⟨bm, bi, _⟩ := part_bounds (c := a.toNat) (by rw [inf]; omega)
  obtain ⟨bn, _, _⟩ := part_bounds (c := b.toNat) (by rw [inf]; omega)
  have pos : 0 < mant D.n b.toNat := by
    have := Division.positive D.nt (Nat.pos_of_ne_zero (show b.toNat ≠ 0 by omega))
    rw [Dyadic.fields] at this
    exact Nat.pos_of_mul_pos_right this
  have order : shift D.n b.toNat ≤ shift D.n a.toNat := by
    unfold shift
    exact Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) 1
  obtain ⟨w, hw, vw⟩ := Fmodf.remainder_code D (a := a.toNat) (b := b.toNat) (by rw [inf]; omega)
    (by rw [inf]; omega) (by omega)
  rw [Dyadic.fields, Dyadic.fields D.n a.toNat, Dyadic.fields D.n b.toNat, ← Dyadic.fields] at vw
  rw [main_eq (by rw [vm]; exact bm) (by rw [vn]; exact pos) (by rw [vn]; exact bn)
    (by rw [vi, vj]; exact order) (by rw [vi]; exact bi)
    ⟨w, Nat.le_of_lt hw, by rw [vm, vn, vi, vj]; exact vw⟩, vm, vn, vi, vj, ← Dyadic.fields,
    ← Dyadic.fields]

end AsIf.Math64.Fmod
