import AsIf.Float.IEEE754
import AsIf.Float.Grid
import AsIf.Optimizations.ActivationGate

/-!
Three facts about replacing a comparison of softmax results by a comparison of
inputs in binary32.

- `exp_near_zero_rounds_to_one_counterexample`: two inputs differ, but the
  exponential of their difference rounds to 1.
- `fdiv_strict_of_gap`: a sufficient gap keeps two quotients apart.
- `invSigmoid_antitone`: `1 / (1 + exp z)` is nonincreasing when the
  exponential is monotone. The exponential is a parameter.
-/

namespace AsIf.SoftmaxArgmax

open AsIf AsIf.Format AsIf.Grid AsIf.Ordered AsIf.IEEE754 AsIf.ActivationGate AsIf.MonotoneCompare

/-! ### Distinct inputs that tie -/

/-- The difference of `z0 = 0.25 - 2^-26` and `z1 = 0.25` is exactly `-2^-26`,
and every real number in `[1 - 2^-26, 1]` rounds to 1. That interval contains
`exp(-2^-26)`, which the statement does not define. A softmax normalized by the
larger input therefore ties the two. -/
theorem exp_near_zero_rounds_to_one_counterexample :
    let z0 : Nat := 0x3e7fffff -- 0.25 - 2^-26
    let z1 : Nat := 0x3e800000 -- 0.25
    let one : Nat := 0x3f800000 -- 1.0
    z0 < z1 ∧
    IEEE754.fsub .binary32 .rn 0x7fc00000 z0 z1 = 0xb2800000 ∧
    (∀ num : Nat, (2 ^ 26 - 1) * 2 ^ 149 ≤ num → num ≤ 2 ^ 26 * 2 ^ 149 →
      Grid.round .binary32 (2 ^ 26) num = one) := by
  refine ⟨by decide, ?_, ?_⟩
  · have hval : IEEE754.fsub .binary32 .rn 0x7fc00000 0x3e7fffff 0x3e800000 =
        Format.pack .binary32 true (Grid.round .binary32 (2 ^ Format.binary32.q)
          ((Grid.value Format.binary32.n 0x3e800000 - Grid.value Format.binary32.n 0x3e7fffff) *
            2 ^ Format.binary32.q)) := by
      unfold IEEE754.fsub IEEE754.addExact IEEE754.writeMode
      simp only [Format.binary32, Fused.read, Fused.Exact.scale, Fused.negative, IEEE754.roundMag]
      have h1 : (0x3e800000 ^^^ 2147483648) % 2147483648 = 0x3e800000 := by decide
      have h2 : 2147483648 ≤ (0x3e800000 ^^^ 2147483648) := by decide
      have h3 : (0x3e7fffff : Nat) % 2147483648 = 0x3e7fffff := by decide
      have h4 : ¬(2147483648 ≤ (0x3e7fffff : Nat)) := by decide
      have h5 : ¬(2139095040 < (0x3e7fffff : Nat)) := by decide
      have h6 : ¬((0x3e7fffff : Nat) = 2139095040) := by decide
      have h7 : ¬(2139095040 < (0x3e800000 : Nat)) := by decide
      have h8 : ¬((0x3e800000 : Nat) = 2139095040) := by decide
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true]
      have hneg : ((Grid.value 8388608 0x3e7fffff : Int) + -(Grid.value 8388608 0x3e800000 : Int)) *
          (2 ^ 149 : Nat) < 0 := by decide
      have habs : (((Grid.value 8388608 0x3e7fffff : Int) + -(Grid.value 8388608 0x3e800000 : Int)) *
          (2 ^ 149 : Nat)).natAbs =
          (Grid.value 8388608 0x3e800000 - Grid.value 8388608 0x3e7fffff) * 2 ^ 149 := by decide
      simp only [hneg, decide_true, Bool.true_or, habs]
    rw [hval]
    have hdiff : (Grid.value Format.binary32.n 0x3e800000 - Grid.value Format.binary32.n 0x3e7fffff) *
        2 ^ Format.binary32.q = Grid.value Format.binary32.n 0x32800000 * 2 ^ Format.binary32.q := by decide
    have hcut := (Grid.round_correct .binary32 (d := 2 ^ Format.binary32.q)
      (z := Grid.value Format.binary32.n 0x32800000 * 2 ^ Format.binary32.q)
      (Nat.pow_pos (by decide))).2
    have hround : Grid.round .binary32 (2 ^ Format.binary32.q)
        (Grid.value Format.binary32.n 0x32800000 * 2 ^ Format.binary32.q) = 0x32800000 := by
      have hlo : 0x327fffff < Grid.round .binary32 (2 ^ Format.binary32.q)
          (Grid.value Format.binary32.n 0x32800000 * 2 ^ Format.binary32.q) := by
        rw [hcut 0x327fffff (by decide)]
        unfold Grid.Above; decide
      have hhi : ¬(0x32800000 < Grid.round .binary32 (2 ^ Format.binary32.q)
          (Grid.value Format.binary32.n 0x32800000 * 2 ^ Format.binary32.q)) := by
        rw [hcut 0x32800000 (by decide)]
        unfold Grid.Above; decide
      omega
    rw [hdiff, hround]
    decide
  · intro num hlo hhi
    have hcut := (Grid.round_correct .binary32 (d := 2 ^ 26) (z := num) (by decide)).2
    have hgt : 0x3f7fffff < Grid.round .binary32 (2 ^ 26) num := by
      rw [hcut 0x3f7fffff (by decide)]
      unfold Grid.Above
      have hv1 : Grid.value Format.binary32.n 0x3f7fffff = (2 ^ 24 - 1) * 2 ^ 125 := by decide
      have hv2 : Grid.value Format.binary32.n (0x3f7fffff + 1) = 2 ^ 24 * 2 ^ 125 := by decide
      rw [hv1, hv2]
      exact Or.inl (by omega)
    have hle : ¬(0x3f800000 < Grid.round .binary32 (2 ^ 26) num) := by
      rw [hcut 0x3f800000 (by decide)]
      unfold Grid.Above
      have hv1 : Grid.value Format.binary32.n 0x3f800000 = 2 ^ 23 * 2 ^ 126 := by decide
      have hv2 : Grid.value Format.binary32.n (0x3f800000 + 1) = (2 ^ 23 + 1) * 2 ^ 126 := by decide
      rw [hv1, hv2]
      omega
    omega

/-! ### A sufficient gap -/

/-- At a normal index the spacing is at most one part in n. -/
theorem normal_spacing {n k : Nat} (hn : 0 < n) (hk : n ≤ k) :
    n * spacing n k ≤ value n k := by
  have he : 1 ≤ k / n := by rw [Nat.le_div_iff_mul_le hn, Nat.one_mul]; exact hk
  have hne : k / n ≠ 0 := by omega
  unfold value
  rw [ite_eq_right hne]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem binary32_spacing_le_val (k : Nat) (hnorm : Format.binary32.n ≤ k) :
    Format.binary32.n * spacing Format.binary32.n k ≤ value Format.binary32.n k :=
  normal_spacing Format.binary32.nt hnorm

/-- Below the first normal, the code itself counts full steps. -/
private theorem resolution {n k m : Nat} (hn : 0 < n) (hm : m ≤ n) (hk : m ≤ k) :
    m * spacing n k ≤ value n k := by
  by_cases normal : n ≤ k
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hm) (normal_spacing hn normal)
  have small := Nat.lt_of_not_ge normal
  rw [value, Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small]
  exact Nat.mul_le_mul_right _ (by simp [hk])

/-- The upper and lower midpoints are strictly closer in ratio than
m to m-1, even at a change in spacing. -/
private theorem cell {n k m : Nat} (hn : 0 < n) (hp : 0 < m) (hm : m ≤ n) (hk : m ≤ k) :
    (m-1) * (value n k + value n (k+1)) < m * (value n (k-1) + value n k) := by
  have order : spacing n (k-1) ≤ spacing n k :=
    Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le k 1)) 1)
  have size := resolution hn hm hk
  have bound := Nat.le_trans (Nat.mul_le_mul_left m order) size
  have prev := congrArg (m * ·) (step hn (k-1))
  have next := congrArg (m * ·) (step hn k)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.mul_add] at prev
  rw [Nat.mul_add] at next
  have lt : value n k < value n (k+1) := increasing hn (Nat.lt_succ_self k)
  have pos : 0 < m * value n k :=
    Nat.mul_pos hp (Nat.lt_of_le_of_lt (Nat.zero_le _) (increasing hn (show 0 < k by omega)))
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- A relative gap of at least one part in m suffices if the larger
quotient rounds to a finite word at least m steps above zero and the
format has at least m fraction patterns. -/
theorem quotient_strict (f : Format) {m d a b : Nat} (hd : 0 < d)
    (hp : 0 < m) (hm : m ≤ f.n) (lo : m ≤ round f d b) (hi : round f d b < f.inf)
    (gap : m*a + b ≤ m*b) :
    round f d a < round f d b := by
  let k := round f d b
  have pos := Nat.lt_of_lt_of_le hp lo
  change round f d a < k
  have upper : 2*b ≤ d*(value f.n k + value f.n (k+1)) := by
    have e := mt ((round_correct f hd b).2 k hi).mpr (Nat.lt_irrefl _)
    unfold Above at e
    rw [Nat.mul_add]
    omega
  have sep : m*(2*a) ≤ (m-1)*(2*b) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_left_comm m 2, Nat.mul_left_comm m 2]
    omega
  have strict : 2*a < d*(value f.n (k-1) + value f.n k) := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    apply Nat.lt_of_le_of_lt (Nat.le_trans sep (Nat.mul_le_mul_left _ upper))
    rw [Nat.mul_left_comm (m-1) d, Nat.mul_left_comm m d]
    exact Nat.mul_lt_mul_of_pos_left (cell f.nt hp hm lo) hd
  have exclude : ¬ (k-1 < round f d a) := by
    rw [(round_correct f hd a).2 (k-1) (by omega), Nat.sub_add_cancel (show 1 ≤ k from pos)]
    unfold Above
    rw [← Nat.mul_add]
    omega
  omega

/-- In binary32, at most the first predecessor of one can still tie
with one after normalization to a finite normal peak. -/
theorem fdiv_strict_of_gap {d a b : Nat} (hd : 0 < d)
    (hnorm : binary32.n ≤ round binary32 d b)
    (hfin : round binary32 d b < binary32.inf)
    (hgap : 2 ^ 23 * a + b ≤ 2 ^ 23 * b) :
    round binary32 d a < round binary32 d b :=
  quotient_strict binary32 hd binary32.nt (Nat.le_refl _) hnorm hfin hgap

/-! ### Two-class softmax -/

/-- `1 / (1 + exp z)` with each operation rounded. -/
def ieeeInvSigmoid (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat) (z : Nat) : Nat :=
  let e := expFn z
  let denom := IEEE754.fadd f .rn nan oneCode e
  IEEE754.fdiv f .rn nan oneCode denom

/-- Negating twice returns the word. -/
theorem fneg_involutive (f : Format) {z : Nat} (hz : z < 2 * f.sign) :
    fneg f (fneg f z) = z := by
  have hm : z % f.sign < f.sign := Nat.mod_lt z (Nat.lt_trans f.pos f.room)
  have ⟨hmod, hsign⟩ := Format.packed (f := f) (!decide (f.sign ≤ z)) hm
  unfold fneg
  dsimp only
  rw [hmod, hsign, Bool.not_not]
  unfold Format.pack
  by_cases hs : f.sign ≤ z
  · simp only [decide_eq_true hs, ↓reduceIte]
    have hmod_sub : z % f.sign = z - f.sign := by
      have hz2 : z = (z - f.sign) + f.sign := by omega
      have h1 : ((z - f.sign) + f.sign) % f.sign = (z - f.sign) % f.sign := Nat.add_mod_right ..
      rw [← hz2] at h1
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

/-- This is the sigmoid of the negated input. -/
theorem invSigmoid_eq_sigmoid_fneg (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat)
    {z : Nat} (hz : z < 2 * f.sign) :
    ieeeInvSigmoid f nan oneCode expFn z =
      ieeeSigmoid f nan oneCode expFn (fneg f z) := by
  unfold ieeeInvSigmoid ieeeSigmoid
  rw [fneg_involutive f hz]

/-- For a monotone, nonnegative exponential that maps NaN to NaN, the result is
NaN on NaN, nonnegative and nonincreasing. -/
theorem invSigmoid_antitone (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat)
    (hnan : f.inf < nan % f.sign)
    (h1_pos : 0 < oneCode) (h1_fin : oneCode < f.inf)
    (hExpSpec : MonoSpec f expFn 1)
    (hExpNonneg : ∀ x, 1 ≤ Ordered.word f x → zero f ≤ Ordered.word f (expFn x)) :
    (∀ z, z < 2 * f.sign → Ordered.word f z = 0 →
      Ordered.word f (ieeeInvSigmoid f nan oneCode expFn z) = 0) ∧
    (∀ z, z < 2 * f.sign → 1 ≤ Ordered.word f z →
      zero f ≤ Ordered.word f (ieeeInvSigmoid f nan oneCode expFn z)) ∧
    (∀ z₁ z₂, z₁ < 2 * f.sign → z₂ < 2 * f.sign →
      1 ≤ Ordered.word f z₁ → Ordered.word f z₁ ≤ Ordered.word f z₂ →
      Ordered.word f (ieeeInvSigmoid f nan oneCode expFn z₂) ≤
      Ordered.word f (ieeeInvSigmoid f nan oneCode expFn z₁)) := by
  have hsig := sigmoid_monoSpec f nan oneCode expFn hnan h1_pos h1_fin hExpSpec hExpNonneg
  refine ⟨?_, ?_, ?_⟩
  · intro z hz hzn
    rw [invSigmoid_eq_sigmoid_fneg f nan oneCode expFn hz]
    exact hsig.out_of_domain (fneg f z) (by rw [word_fneg_nan f hzn]; decide)
  · intro z _ hz1
    unfold ieeeInvSigmoid
    have hadd := (fadd_one_pos_and_mono f nan oneCode h1_pos h1_fin).1
      (expFn z) (hExpNonneg z hz1)
    exact (fdiv_one_pos_and_antitone f nan oneCode h1_pos h1_fin).1 _ (by omega)
  · intro z₁ z₂ hz₁ hz₂ h1 hle
    rw [invSigmoid_eq_sigmoid_fneg f nan oneCode expFn hz₁,
        invSigmoid_eq_sigmoid_fneg f nan oneCode expFn hz₂]
    have h2 : 1 ≤ Ordered.word f z₂ := Nat.le_trans h1 hle
    have hnz₂ : 1 ≤ Ordered.word f (fneg f z₂) := (word_fneg_nonnan f h2).2
    have hrev : Ordered.word f (fneg f z₂) ≤ Ordered.word f (fneg f z₁) :=
      word_fneg_antitone f h1 hle
    exact hsig.mono _ _ hnz₂ hrev

end AsIf.SoftmaxArgmax
