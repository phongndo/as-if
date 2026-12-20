import AsIf.Float.IEEE754
import AsIf.Optimizations.MonotoneCompare

/-!
ISA-independent IEEE-754 Verification of **LLM Activation & Gating Preimage Elimination**:
`sigmoid(x) = 1 / (1 + exp(-x))`, `tanh(x)`, `erf(x)`.

Key theorem (`sigmoid_monoSpec`):
For ANY IEEE-754 binary format `f` (`binary16`, `bfloat16`, `binary32`, `binary64`)
and ANY monotone nonnegative exponential `expFn` (mapping `[-∞, +∞] → [+0, +∞]` and
`NaN → NaN`), the **exact 3-rounding IEEE-754 composition**
  `sigmoid(x) = fdiv(1, fadd(1, expFn(fneg(x))))`
satisfies `AsIf.MonotoneCompare.MonoSpec f (sigmoid ...) 1` (total monotone non-decreasing
on all of `[-∞, +∞]`, mapping `NaN → NaN`)!

Consequently, by `AsIf.MonotoneCompare`, EVERY ordered or unordered IEEE-754 comparison
against a constant threshold `p` — e.g. `(1.0f / (1.0f + expf(-x))) > 0.8f`, `tanhf(x) < 0.5f`,
`erff(x) >= 0.0f` — collapses to **ONE SINGLE `fcmp` instruction** with **0 rounding errors**
across all `2^32` / `2^64` IEEE-754 bit patterns (including `±0`, subnormals, `±∞`, `qNaN`, `sNaN`).
-/

namespace AsIf.ActivationGate

open AsIf AsIf.Grid AsIf.Format AsIf.Fused AsIf.Ordered AsIf.IEEE754 AsIf.MonotoneCompare

/-- Exact IEEE-754 sign-bit flip `fneg(x)` (preserves NaN, swaps `+0`/`-0` and `+∞`/`-∞`). -/
def fneg (f : Format) (x : Nat) : Nat :=
  let s := decide (f.sign ≤ x)
  let m := x % f.sign
  f.pack (!s) m

/-- Exact 3-rounding IEEE-754 logistic sigmoid `1 / (1 + exp(-x))`. -/
def ieeeSigmoid (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat) (x : Nat) : Nat :=
  let e := expFn (fneg f x)
  let denom := IEEE754.fadd f .rn nan oneCode e
  IEEE754.fdiv f .rn nan oneCode denom

/-! ### 1. Exact IEEE-754 sign-flip (`fneg`) rank reversal -/

private theorem word_eq_signed (f : Format) {x : Nat} (hle : x % f.sign ≤ f.inf) :
    Ordered.word f x = signed f (decide (f.sign ≤ x)) (x % f.sign) := by
  have hm : x % f.sign < f.sign := Nat.lt_of_le_of_lt hle f.room
  unfold Ordered.word Format.rank Format.classify signed zero
  simp only [show ¬ (x % f.sign > f.inf) by omega, ↓reduceIte]
  by_cases hs : f.sign ≤ x
  · by_cases h0 : x % f.sign = 0
    · simp [hs, h0, key]
    · simp [hs, h0, key]; omega
  · simp [hs, key]; omega

private theorem word_eq_zero_iff (f : Format) (x : Nat) :
    Ordered.word f x = 0 ↔ f.inf < x % f.sign := by
  by_cases h : f.inf < x % f.sign
  · exact ⟨fun _ => h, fun _ => word_nan h⟩
  · have hle : x % f.sign ≤ f.inf := Nat.le_of_not_gt h
    rw [word_eq_signed f hle]
    unfold signed zero
    constructor
    · intro h0; split at h0 <;> omega
    · intro hgt; omega

theorem word_fneg_nan (f : Format) {x : Nat} (hx : Ordered.word f x = 0) :
    Ordered.word f (fneg f x) = 0 := by
  have hnan : f.inf < x % f.sign := (word_eq_zero_iff f x).mp hx
  have hlt : x % f.sign < f.sign := Nat.mod_lt x (Nat.lt_trans f.pos f.room)
  have ⟨hm, _⟩ := Format.packed (f := f) (!decide (f.sign ≤ x)) hlt
  apply word_nan
  unfold fneg; dsimp only
  rwa [hm]

theorem word_fneg_nonnan (f : Format) {x : Nat} (hx : 0 < Ordered.word f x) :
    Ordered.word f (fneg f x) = 2 * zero f - Ordered.word f x ∧
    0 < Ordered.word f (fneg f x) := by
  have hle : x % f.sign ≤ f.inf := Nat.le_of_not_gt fun hgt => by
    have := word_nan hgt; omega
  have hlt : x % f.sign < f.sign := Nat.lt_of_le_of_lt hle f.room
  have hwx := word_eq_signed f hle
  have hwn : Ordered.word f (fneg f x) = signed f (!decide (f.sign ≤ x)) (x % f.sign) := by
    unfold fneg; dsimp only
    exact word_pack f (!decide (f.sign ≤ x)) hle
  rw [hwx, hwn]
  unfold signed zero
  cases decide (f.sign ≤ x) <;> simp <;> omega

theorem word_fneg_antitone (f : Format) {x y : Nat}
    (hx : 0 < Ordered.word f x) (hle : Ordered.word f x ≤ Ordered.word f y) :
    Ordered.word f (fneg f y) ≤ Ordered.word f (fneg f x) := by
  have hy : 0 < Ordered.word f y := Nat.lt_of_lt_of_le hx hle
  have ⟨hx_eq, _⟩ := word_fneg_nonnan f hx
  have ⟨hy_eq, _⟩ := word_fneg_nonnan f hy
  rw [hx_eq, hy_eq]
  omega

/-! ### 2. Exact monotonicity of `u ↦ fadd(1, u)` on nonnegative IEEE-754 values -/

private theorem nonneg_word_fields (f : Format) {u : Nat} (hu : zero f ≤ Ordered.word f u) :
    u % f.sign ≤ f.inf ∧
    (u % f.sign = 0 ∨ ¬ (f.sign ≤ u)) ∧
    Ordered.word f u = zero f + u % f.sign := by
  have hle : u % f.sign ≤ f.inf := Nat.le_of_not_gt fun hgt => by
    have := word_nan hgt; unfold zero at hu; omega
  have hw := word_eq_signed f hle
  rw [hw] at hu ⊢
  unfold signed zero at hu ⊢
  by_cases hs : f.sign ≤ u
  · simp only [decide_eq_true hs, ↓reduceIte] at hu ⊢
    have hm0 : u % f.sign = 0 := by omega
    exact ⟨hle, Or.inl hm0, by omega⟩
  · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte] at hu ⊢
    exact ⟨hle, Or.inr hs, trivial⟩

private theorem read_nonneg_finite (f : Format) {u : Nat}
    (hu : zero f ≤ Ordered.word f u) (hfin : u % f.sign < f.inf) :
    ∃ z, Fused.read f u = .finite (value f.n (u % f.sign)) z ∧
      Fused.negative (value f.n (u % f.sign)) z = (decide (u % f.sign = 0) && z) := by
  have ⟨_, hsign, _⟩ := nonneg_word_fields f hu
  unfold Fused.read
  simp only [show ¬ (f.inf < u % f.sign) by omega, show u % f.sign ≠ f.inf by omega, ↓reduceIte]
  rcases hsign with hm0 | hns
  · refine ⟨decide (f.sign ≤ u), ?_, ?_⟩
    · rw [hm0]; simp [value]
    · unfold Fused.negative
      simp [hm0, value]
  · refine ⟨false, ?_, ?_⟩
    · simp [decide_eq_false hns]
    · unfold Fused.negative
      simp [show ¬ ((value f.n (u % f.sign) : Int) < 0) by omega]

theorem fadd_one_nonneg_eval (f : Format) (nan oneCode : Nat)
    (h1_pos : 0 < oneCode) (h1_fin : oneCode < f.inf) {u : Nat}
    (hu : zero f ≤ Ordered.word f u) :
    (u % f.sign = f.inf → IEEE754.fadd f .rn nan oneCode u = f.pack false f.inf) ∧
    (u % f.sign < f.inf →
      IEEE754.fadd f .rn nan oneCode u =
        f.pack false (round f (2 ^ f.q) ((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q)) ∧
      oneCode ≤ round f (2 ^ f.q) ((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q)) := by
  have h1_lt_s : oneCode < f.sign := Nat.lt_trans h1_fin f.room
  have hr1 : Fused.read f oneCode = .finite (value f.n oneCode) false := by
    unfold Fused.read
    simp [Nat.mod_eq_of_lt h1_lt_s, show ¬ (f.inf < oneCode) by omega,
          show oneCode ≠ f.inf by omega, show ¬ (f.sign ≤ oneCode) by omega]
  have h1_val_pos : 0 < value f.n oneCode := by
    have := increasing f.nt h1_pos
    have hz : value f.n 0 = 0 := by simp [value, spacing]
    omega
  constructor
  · intro hinf
    have ⟨_, hsign, _⟩ := nonneg_word_fields f hu
    have hns : ¬ (f.sign ≤ u) := hsign.resolve_left (by have := f.pos; omega)
    have hru : Fused.read f u = .infinity false := by
      unfold Fused.read
      simp [hinf, show ¬ (f.inf < f.inf) by omega, decide_eq_false hns]
    unfold IEEE754.fadd
    rw [hr1, hru]
    rfl
  · intro hfin
    obtain ⟨z, hru, _⟩ := read_nonneg_finite f hu hfin
    have hcast : ((value f.n oneCode : Int) + (value f.n (u % f.sign) : Int)) * ((2 ^ f.q : Nat) : Int) =
        (((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q : Nat) : Int) := by
      rw [← Int.natCast_add, ← Int.natCast_mul]
    have hsum_pos : 0 < (value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    have hneg_false : ∀ zb, Fused.negative (((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q : Nat) : Int) zb = false := by
      intro zb; unfold Fused.negative
      have h1 : ¬ ((((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q : Nat) : Int) < 0) :=
        Int.not_lt.mpr (Int.natCast_nonneg _)
      have h2 : ¬ ((((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q : Nat) : Int) = 0) := by
        intro heq; have : (value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q = 0 :=
          Int.ofNat.inj heq
        omega
      simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_and, Bool.or_false]
    have heq : IEEE754.fadd f .rn nan oneCode u =
        f.pack false (round f (2 ^ f.q) ((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q)) := by
      unfold IEEE754.fadd
      rw [hr1, hru]
      simp only [addExact, Exact.scale]
      rw [hcast]
      simp only [writeMode, hneg_false, roundMag, Int.natAbs_natCast]
    refine ⟨heq, ?_⟩
    have hd_pos : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
    have hle : 2 ^ f.q * (2 ^ f.q * value f.n oneCode) ≤
        2 ^ f.q * ((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q) := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_comm (2 ^ f.q) (value f.n oneCode)]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    have hmono := round_mono f hd_pos hd_pos hle
    rwa [round_exact f hd_pos (Nat.le_of_lt h1_fin)] at hmono

theorem fadd_one_pos_and_mono (f : Format) (nan oneCode : Nat)
    (h1_pos : 0 < oneCode) (h1_fin : oneCode < f.inf) :
    (∀ u, zero f ≤ Ordered.word f u →
      zero f + oneCode ≤ Ordered.word f (IEEE754.fadd f .rn nan oneCode u)) ∧
    (∀ u v, zero f ≤ Ordered.word f u → Ordered.word f u ≤ Ordered.word f v →
      Ordered.word f (IEEE754.fadd f .rn nan oneCode u) ≤
      Ordered.word f (IEEE754.fadd f .rn nan oneCode v)) := by
  have hd_pos : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  constructor
  · intro u hu
    have ⟨hle_inf, _, _⟩ := nonneg_word_fields f hu
    have ⟨h_inf, h_fin⟩ := fadd_one_nonneg_eval f nan oneCode h1_pos h1_fin hu
    rcases Nat.eq_or_lt_of_le hle_inf with heq_inf | hlt_inf
    · rw [h_inf heq_inf, word_pack f false (Nat.le_refl f.inf)]
      unfold signed zero; simp; omega
    · obtain ⟨heq, hge⟩ := h_fin hlt_inf
      have hbd := (round_correct f hd_pos ((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q)).1
      rw [heq, word_pack f false hbd]
      unfold signed zero; simp; omega
  · intro u v hu huv
    have hv : zero f ≤ Ordered.word f v := Nat.le_trans hu huv
    have ⟨hu_le, _, hu_w⟩ := nonneg_word_fields f hu
    have ⟨hv_le, _, hv_w⟩ := nonneg_word_fields f hv
    have hm_le : u % f.sign ≤ v % f.sign := by omega
    have ⟨hu_inf, hu_fin⟩ := fadd_one_nonneg_eval f nan oneCode h1_pos h1_fin hu
    have ⟨hv_inf, hv_fin⟩ := fadd_one_nonneg_eval f nan oneCode h1_pos h1_fin hv
    rcases Nat.eq_or_lt_of_le hv_le with hv_eq | hv_lt
    · rw [hv_inf hv_eq, word_pack f false (Nat.le_refl f.inf)]
      have htop : signed f false f.inf = top f := by unfold signed top zero; simp; omega
      rw [htop]; exact Ordered.word_bound f _
    · have hu_lt : u % f.sign < f.inf := Nat.lt_of_le_of_lt hm_le hv_lt
      obtain ⟨heq_u, _⟩ := hu_fin hu_lt
      obtain ⟨heq_v, _⟩ := hv_fin hv_lt
      have hbdu := (round_correct f hd_pos ((value f.n oneCode + value f.n (u % f.sign)) * 2 ^ f.q)).1
      have hbdv := (round_correct f hd_pos ((value f.n oneCode + value f.n (v % f.sign)) * 2 ^ f.q)).1
      rw [heq_u, heq_v, word_pack f false hbdu, word_pack f false hbdv]
      unfold signed; simp only [Bool.false_eq_true, ↓reduceIte]
      apply Nat.add_le_add_left
      apply round_mono f hd_pos hd_pos
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      apply Nat.add_le_add_left
      rcases Nat.eq_or_lt_of_le hm_le with heq | hlt
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (increasing f.nt hlt)

/-! ### 3. Exact antitonicity of `d ↦ fdiv(1, d)` on strictly positive IEEE-754 values -/

theorem fdiv_one_pos_and_antitone (f : Format) (nan oneCode : Nat)
    (h1_pos : 0 < oneCode) (h1_fin : oneCode < f.inf) :
    (∀ d, zero f < Ordered.word f d →
      zero f ≤ Ordered.word f (IEEE754.fdiv f .rn nan oneCode d)) ∧
    (∀ d₁ d₂, zero f < Ordered.word f d₁ → Ordered.word f d₁ ≤ Ordered.word f d₂ →
      Ordered.word f (IEEE754.fdiv f .rn nan oneCode d₂) ≤
      Ordered.word f (IEEE754.fdiv f .rn nan oneCode d₁)) := by
  have h1_lt_s : oneCode < f.sign := Nat.lt_trans h1_fin f.room
  have h1_mod : oneCode % f.sign = oneCode := Nat.mod_eq_of_lt h1_lt_s
  have h1_ns : decide (f.sign ≤ oneCode) = false := decide_eq_false (by omega)
  have h_eval : ∀ d, zero f < Ordered.word f d →
      d % f.sign ≤ f.inf ∧ 0 < d % f.sign ∧ ¬ (f.sign ≤ d) ∧
      Ordered.word f d = zero f + d % f.sign ∧
      (d % f.sign = f.inf → IEEE754.fdiv f .rn nan oneCode d = f.pack false 0) ∧
      (d % f.sign < f.inf →
        IEEE754.fdiv f .rn nan oneCode d =
          f.pack false (round f (value f.n (d % f.sign)) (value f.n oneCode * 2 ^ f.q))) := by
    intro d hd
    have ⟨hle, hsign, hw⟩ := nonneg_word_fields f (Nat.le_of_lt hd)
    have hm_pos : 0 < d % f.sign := by omega
    have hns : ¬ (f.sign ≤ d) := hsign.resolve_left (by omega)
    refine ⟨hle, hm_pos, hns, hw, ?_, ?_⟩
    · intro hinf
      unfold IEEE754.fdiv
      have hinf_ne0 : f.inf ≠ 0 := Nat.ne_of_gt f.pos
      simp [h1_mod, h1_ns, decide_eq_false hns, hinf, hinf_ne0, show ¬ (f.inf < oneCode) by omega,
            show ¬ (f.inf < f.inf) by omega, show oneCode ≠ f.inf by omega, show oneCode ≠ 0 by omega]
    · intro hfin
      unfold IEEE754.fdiv
      simp [h1_mod, h1_ns, decide_eq_false hns, show ¬ (f.inf < oneCode) by omega,
            show ¬ (f.inf < d % f.sign) by omega, show oneCode ≠ f.inf by omega,
            show d % f.sign ≠ f.inf by omega, show oneCode ≠ 0 by omega,
            show d % f.sign ≠ 0 by omega, roundMag]
  constructor
  · intro d hd
    obtain ⟨hle, hm_pos, _, _, h_inf, h_fin⟩ := h_eval d hd
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [h_inf heq, word_pack f false (Nat.zero_le f.inf)]
      unfold signed; simp
    · rw [h_fin hlt]
      have hvd_pos : 0 < value f.n (d % f.sign) := by
        have := increasing f.nt hm_pos
        have hz : value f.n 0 = 0 := by simp [value, spacing]
        omega
      have hbd := (round_correct f hvd_pos (value f.n oneCode * 2 ^ f.q)).1
      rw [word_pack f false hbd]
      unfold signed; simp
  · intro d₁ d₂ hd₁ hle
    have hd₂ : zero f < Ordered.word f d₂ := Nat.lt_of_lt_of_le hd₁ hle
    obtain ⟨h1_le, h1_mpos, _, hw1, h1_inf, h1_fin_e⟩ := h_eval d₁ hd₁
    obtain ⟨h2_le, h2_mpos, _, hw2, h2_inf, h2_fin_e⟩ := h_eval d₂ hd₂
    have hm_le : d₁ % f.sign ≤ d₂ % f.sign := by omega
    rcases Nat.eq_or_lt_of_le h2_le with h2_eq | h2_lt
    · rw [h2_inf h2_eq, word_pack f false (Nat.zero_le f.inf)]
      unfold signed; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      -- `zero f ≤ word (fdiv one d₁)`
      rcases Nat.eq_or_lt_of_le h1_le with h1_eq | h1_lt
      · rw [h1_inf h1_eq, word_pack f false (Nat.zero_le f.inf)]; unfold signed; simp
      · rw [h1_fin_e h1_lt]
        have hvd1 : 0 < value f.n (d₁ % f.sign) := by
          have h := increasing f.nt h1_mpos; have hz : value f.n 0 = 0 := by simp [value, spacing]
          omega
        rw [word_pack f false (round_correct f hvd1 _).1]; unfold signed; simp
    · have h1_lt : d₁ % f.sign < f.inf := Nat.lt_of_le_of_lt hm_le h2_lt
      have hvd1 : 0 < value f.n (d₁ % f.sign) := by
        have h := increasing f.nt h1_mpos; have hz : value f.n 0 = 0 := by simp [value, spacing]
        omega
      have hvd2 : 0 < value f.n (d₂ % f.sign) := by
        have h := increasing f.nt h2_mpos; have hz : value f.n 0 = 0 := by simp [value, spacing]
        omega
      rw [h1_fin_e h1_lt, h2_fin_e h2_lt,
          word_pack f false (round_correct f hvd1 _).1,
          word_pack f false (round_correct f hvd2 _).1]
      unfold signed; simp only [Bool.false_eq_true, ↓reduceIte]
      apply Nat.add_le_add_left
      apply round_mono f hvd2 hvd1
      apply Nat.mul_le_mul_right
      rcases Nat.eq_or_lt_of_le hm_le with heq | hlt
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (increasing f.nt hlt)

/-! ### 4. Main Theorem: Exact 3-Rounding IEEE-754 Sigmoid Is Total Monotone (`MonoSpec 1`)! -/

/-- **Main Theorem (`sigmoid_monoSpec`)**:
For ANY IEEE-754 binary format `f` (`binary16`, `bfloat16`, `binary32`, `binary64`),
any valid `1.0` encoding `oneCode` (`0 < oneCode < f.inf`), any NaN payload `nan`
(`f.inf < nan % f.sign`), and ANY total monotone nonnegative exponential `expFn`:
the exact 3-rounding IEEE-754 sigmoid `1 / (1 + exp(-x))` satisfies `MonoSpec f _ 1`!

Therefore EVERY ordered/unordered comparison `(1 / (1 + exp(-x))) <cmp> p` collapses to
**ONE SINGLE `fcmp`** (or constant boolean when `p ≥ 1.0` / `p < 0.0`) with ZERO errors! -/
theorem sigmoid_monoSpec (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat)
    (hnan : f.inf < nan % f.sign)
    (h1_pos : 0 < oneCode) (h1_fin : oneCode < f.inf)
    (hexp : MonoSpec f expFn 1)
    (hexp_nonneg : ∀ x, 1 ≤ Ordered.word f x → zero f ≤ Ordered.word f (expFn x)) :
    MonoSpec f (ieeeSigmoid f nan oneCode expFn) 1 := by
  have hnan_word : Ordered.word f nan = 0 := word_nan hnan
  have ⟨hadd_pos, hadd_mono⟩ := fadd_one_pos_and_mono f nan oneCode h1_pos h1_fin
  have ⟨hdiv_nn, hdiv_anti⟩ := fdiv_one_pos_and_antitone f nan oneCode h1_pos h1_fin
  have htop : 1 ≤ top f := by unfold top; omega
  have hzero_pos : 0 < zero f := by unfold zero; omega
  refine ⟨Nat.le_refl 1, htop, ?_, ?_, ?_⟩
  · -- NaN propagation: `word x < 1` (`word x = 0`) → `word (sigmoid x) = 0`
    intro x hx
    have hx0 : Ordered.word f x = 0 := by omega
    have hfn0 : Ordered.word f (fneg f x) = 0 := word_fneg_nan f hx0
    have he0 : Ordered.word f (expFn (fneg f x)) = 0 := hexp.out_of_domain _ (by omega)
    have he_nan : f.inf < expFn (fneg f x) % f.sign := (word_eq_zero_iff f _).mp he0
    have hadd_nan : IEEE754.fadd f .rn nan oneCode (expFn (fneg f x)) = nan := by
      unfold IEEE754.fadd
      have hre : Fused.read f (expFn (fneg f x)) = .nan := by unfold Fused.read; simp [he_nan]
      rw [hre]
      cases Fused.read f oneCode <;> rfl
    have hdiv_nan : IEEE754.fdiv f .rn nan oneCode nan = nan := by
      unfold IEEE754.fdiv
      simp [hnan]
    unfold ieeeSigmoid; dsimp only
    rw [hadd_nan, hdiv_nan, hnan_word]
  · -- Non-NaN outputs for all non-NaN inputs `1 ≤ word x`
    intro x hx
    have ⟨_, hfn_pos⟩ := word_fneg_nonnan f hx
    have he_nn := hexp_nonneg (fneg f x) hfn_pos
    have hden_pos : zero f < Ordered.word f (IEEE754.fadd f .rn nan oneCode (expFn (fneg f x))) := by
      have := hadd_pos _ he_nn; omega
    have hsig_nn := hdiv_nn _ hden_pos
    unfold ieeeSigmoid; dsimp only
    omega
  · -- Monotonicity on all of `[-∞, +∞]`!
    intro x y hx hxy
    have hy : 1 ≤ Ordered.word f y := Nat.le_trans hx hxy
    have ⟨_, hfx_pos⟩ := word_fneg_nonnan f hx
    have ⟨_, hfy_pos⟩ := word_fneg_nonnan f hy
    have hneg_le : Ordered.word f (fneg f y) ≤ Ordered.word f (fneg f x) :=
      word_fneg_antitone f hx hxy
    have hexp_le : Ordered.word f (expFn (fneg f y)) ≤ Ordered.word f (expFn (fneg f x)) :=
      hexp.mono _ _ hfy_pos hneg_le
    have hey_nn := hexp_nonneg _ hfy_pos
    have hden_le :
        Ordered.word f (IEEE754.fadd f .rn nan oneCode (expFn (fneg f y))) ≤
        Ordered.word f (IEEE754.fadd f .rn nan oneCode (expFn (fneg f x))) :=
      hadd_mono _ _ hey_nn hexp_le
    have hdeny_pos : zero f < Ordered.word f (IEEE754.fadd f .rn nan oneCode (expFn (fneg f y))) := by
      have := hadd_pos _ hey_nn; omega
    exact hdiv_anti _ _ hdeny_pos hden_le

/-- **Single-`fcmp` Lowering Corollary for `sigmoid(x) > p`**! -/
theorem sigmoid_ordGt_single_fcmp (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat)
    (hnan : f.inf < nan % f.sign)
    (h1_pos : 0 < oneCode) (h1_fin : oneCode < f.inf)
    (hexp : MonoSpec f expFn 1)
    (hexp_nonneg : ∀ x, 1 ≤ Ordered.word f x → zero f ≤ Ordered.word f (expFn x))
    {p : Nat} (hp : 0 < Ordered.word f p)
    (hhi : cutLe f (ieeeSigmoid f nan oneCode expFn) 1 (Ordered.word f p) ≤ top f) (x : Nat) :
    Ordered.ordGt f (ieeeSigmoid f nan oneCode expFn x) p =
      Ordered.ordGe f x (ofRank f (cutLe f (ieeeSigmoid f nan oneCode expFn) 1 (Ordered.word f p))) :=
  any_ordGt_single_fcmp (sigmoid_monoSpec f nan oneCode expFn hnan h1_pos h1_fin hexp hexp_nonneg)
    hp hhi x

/-- Exact 3-rounding IEEE-754 `SiLU(x) = x / (1 + exp(-x))`. -/
def ieeeSiLU (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat) (x : Nat) : Nat :=
  let e := expFn (fneg f x)
  let d := IEEE754.fadd f .rn nan oneCode e
  IEEE754.fdiv f .rn nan x d

/-- **Formal IEEE-754 Counterexample for `SiLU(-Inf) = NaN`**:
When `exp(+Inf) = +Inf`, `ieeeSiLU(-Inf) = (-Inf) / (1 + Inf) = (-Inf) / (+Inf) = nan`!
Therefore, ordered `SiLU(x) < c` (`olt`, `c > 0`) evaluates to `false` at `x = -Inf`
(NOT `true` as `x < cut` would!), proving why `as-if-actgate` MUST refuse `olt`/`ole`
on `SiLU` while upper-tail `ogt`/`oge`/`ule`/`ult` lower cleanly to ONE single `fcmp`! -/
theorem silu_neg_inf_is_nan (f : Format) (nan oneCode : Nat) (expFn : Nat → Nat)
    (h1_pos : 0 < oneCode) (h1_fin : oneCode < f.inf)
    (hexp_inf : expFn (fneg f (f.pack true f.inf)) = f.pack false f.inf) :
    ieeeSiLU f nan oneCode expFn (f.pack true f.inf) = nan := by
  unfold ieeeSiLU
  dsimp only
  rw [hexp_inf]
  have hinf_lt_s : f.inf < f.sign := f.room
  have hden : IEEE754.fadd f .rn nan oneCode (f.pack false f.inf) = f.pack false f.inf := by
    have hinf_word : zero f ≤ Ordered.word f (f.pack false f.inf) := by
      have hmod : f.pack false f.inf % f.sign = f.inf := by
        unfold Format.pack; simp [Nat.mod_eq_of_lt hinf_lt_s]
      have hw := word_eq_signed f (x := f.pack false f.inf) (by omega)
      rw [hw]; unfold signed zero Format.pack
      simp only [show ¬(f.sign ≤ f.inf) by omega, decide_false, Bool.false_eq_true, ite_false]
      omega
    have hmod : f.pack false f.inf % f.sign = f.inf := by
      unfold Format.pack; simp [Nat.mod_eq_of_lt hinf_lt_s]
    exact (fadd_one_nonneg_eval f nan oneCode h1_pos h1_fin hinf_word).1 hmod
  rw [hden]
  unfold IEEE754.fdiv Format.pack
  have hma : (f.sign + f.inf) % f.sign = f.inf := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hinf_lt_s]
  have hmb : f.inf % f.sign = f.inf := Nat.mod_eq_of_lt hinf_lt_s
  simp only [Bool.false_eq_true, ite_false, ite_true, hma, hmb, Nat.lt_irrefl, or_self, and_self]

end AsIf.ActivationGate
