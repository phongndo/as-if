import AsIf.Float.IEEE754

/-!
ISA-independent IEEE-754 theory of **Scale-Invariant Online Softmax & FlashAttention**.

Core results (all proved directly on `AsIf.IEEE754` over any IEEE-754 binary format
with even fraction width `f.n % 2 = 0`, including `binary16`, `bfloat16`, `binary32`,
and `binary64`, across all 4 rounding modes `rn`, `rd`, `ru`, `rz`):

1. **Exact power-of-two scaling (`value_add_mul_n`, `roundMag_scale_down`,
   `scalef_neg_int_eq_scaleDown`)**:
   When a normal finite value stays normal after scaling by `2^(-s)` (`s : Nat`),
   IEEE-754 `scalef(a, -s)` shifts only the exponent (`ma - s * f.n`) with **0 ULP**
   rounding error, and composes associatively (`scaleDown (scaleDown a s₁) s₂ =
   scaleDown a (s₁ + s₂)`).

2. **Bit-exact IEEE-754 distributivity (`fadd_scaleDown_distrib`,
   `fmul_scaleDown_distrib`, `fma_scaleDown_distrib`)**:
   Power-of-two scaling distributes **bit-for-bit exactly** over IEEE-754 rounded
   addition, multiplication, and fused multiply-add:
   - `scaleDown (fadd a b) s = fadd (scaleDown a s) (scaleDown b s)`
   - `scaleDown (fmul a b) s = fmul (scaleDown a s) b`
   - `scaleDown (fma a b c) s = fma (scaleDown a s) b (scaleDown c s)`

3. **Negative result (`standard_flash_rescale_not_distributive`)**:
   Standard FlashAttention online softmax rescales partial sums/outputs by a
   non-power-of-two factor `α = fl(exp(m₁ - m₂))`. We prove a minimal IEEE-754
   binary32 counterexample (`α = 0.75f`, `a = 1.0f`, `b = 1.0f + 2^(-23)`) where
   `fmul α (fadd a b) = 0x3fc00000 ≠ 0x3fc00001 = fadd (fmul α a) (fmul α b)`.

4. **1-Pass Power-of-Two Online Softmax & FlashAttention == 2-Pass Global Softmax
   (`online_pow2_eq_twopass`)**:
   By tracking the running maximum as an integer base-2 exponent `k = ⌊max(x · log₂ e)⌋`
   and rescaling accumulators by `2^(k_old - k_new)` (`vscalefps` / `ldexp`, zero `exp`
   calls on rescale), 1-pass tiled online softmax and online attention (`O = ∑ p_j V_j`)
   produce the **exact same IEEE-754 bit pattern** as 2-pass global softmax/attention
   for arbitrary tile streams — eliminating tile-boundary drift completely.

5. **Batch-invariant canonical row evaluation (`batch_eval_invariant`)**:
   Evaluating any row independently with a fixed canonical chunk reduction tree is
   bit-for-bit invariant to batch size and sibling rows.
-/

namespace AsIf.OnlineSoftmax

open AsIf.Grid AsIf.Format AsIf.Fused AsIf.IEEE754

/-! ### 1. Exact grid arithmetic under power-of-two exponent shifts -/

/-- Shifting any normal grid index `i ≥ n` up by `s * n` multiplies its exact value
by `2^s` with zero rounding error. -/
theorem value_add_mul_n {n : Nat} (hn : 0 < n) {i : Nat} (hi : n ≤ i) (s : Nat) :
    value n (i + s * n) = value n i * 2 ^ s := by
  have hdiv : (i + s * n) / n = i / n + s := Nat.add_mul_div_right _ _ hn
  have hmod : (i + s * n) % n = i % n := Nat.add_mul_mod_self_right _ _ _
  have hpos : 0 < i / n := Nat.div_pos hi hn
  have hne1 : i / n ≠ 0 := by omega
  have hne2 : i / n + s ≠ 0 := by omega
  simp only [value, spacing, hdiv, hmod, hne1, hne2, ↓reduceIte]
  rw [show i / n + s - 1 = (i / n - 1) + s by omega, Nat.pow_add, ← Nat.mul_assoc]

/-- Shifting any normal grid index `i ≥ n + s * n` down by `s * n` divides its exact
value by `2^s` (equivalently `value n (i - s * n) * 2^s = value n i`). -/
theorem value_sub_mul_n {n : Nat} (hn : 0 < n) {i s : Nat} (hi : n + s * n ≤ i) :
    value n (i - s * n) * 2 ^ s = value n i := by
  have h1 : n ≤ i - s * n := by omega
  have h2 := value_add_mul_n hn h1 s
  rw [Nat.sub_add_cancel (by omega)] at h2
  exact h2.symm

private theorem mul_pow2_comm (d v p : Nat) : d * p * v = d * (v * p) := by
  rw [Nat.mul_assoc, Nat.mul_comm p v]

private theorem div_mul_add_small {n s r : Nat} (hn : 0 < n) (hr : r < n) :
    (s * n + r) / n = s := by
  rw [Nat.mul_comm s n, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem two_pow_pred {s : Nat} (hs : 0 < s) : 2 ^ s = 2 * 2 ^ (s - 1) := by
  calc 2 ^ s = 2 ^ ((s - 1) + 1) := by congr 1; omega
    _ = 2 ^ (s - 1) * 2 := Nat.pow_succ ..
    _ = 2 * 2 ^ (s - 1) := Nat.mul_comm ..

/-- Shifting the exact rational `z / d` down by `2^s` (replacing denominator `d` with
`d * 2^s`) shifts `Grid.round` down by `s * f.n` whenever the result stays normal. -/
theorem round_scale_down (f : Format) (heven : f.n % 2 = 0)
    {d z s : Nat} (hd : 0 < d)
    (hnorm : f.n + s * f.n ≤ round f d z) (hfin : round f d z < f.inf) :
    round f (d * 2 ^ s) z = round f d z - s * f.n := by
  have h2pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hd2 : 0 < d * 2 ^ s := Nat.mul_pos hd h2pos
  have ⟨_, cutOrig⟩ := round_correct f hd z
  have ⟨_, cutNew⟩ := round_correct f hd2 z
  let k := round f d z
  let k' := k - s * f.n
  have hk'_norm : f.n ≤ k' := by omega
  have hk'_add : k' + s * f.n = k := Nat.sub_add_cancel (by omega)
  have hk'_lt : k' < f.inf := by omega
  have above_equiv : ∀ j, f.n ≤ j →
      (Above (d * 2 ^ s * value f.n j) (d * 2 ^ s * value f.n (j + 1)) j z ↔
       Above (d * value f.n (j + s * f.n)) (d * value f.n (j + s * f.n + 1)) (j + s * f.n) z) := by
    intro j hj
    have hv0 : value f.n (j + s * f.n) = value f.n j * 2 ^ s := value_add_mul_n f.nt hj s
    have hv1 : value f.n (j + s * f.n + 1) = value f.n (j + 1) * 2 ^ s := by
      rw [show j + s * f.n + 1 = (j + 1) + s * f.n by omega]
      exact value_add_mul_n f.nt (by omega) s
    have hpar : (j + s * f.n) % 2 = j % 2 := by
      have : (s * f.n) % 2 = 0 := by rw [Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod]
      omega
    have hm0 : d * 2 ^ s * value f.n j = d * value f.n (j + s * f.n) := by
      rw [hv0, mul_pow2_comm]
    have hm1 : d * 2 ^ s * value f.n (j + 1) = d * value f.n (j + s * f.n + 1) := by
      rw [hv1, mul_pow2_comm]
    unfold Above
    rw [hm0, hm1, hpar]
  have hle : round f (d * 2 ^ s) z ≤ k' := by
    apply Nat.le_of_not_gt
    intro hgt
    have hab := (cutNew k' hk'_lt).mp hgt
    have hab' := (above_equiv k' hk'_norm).mp hab
    rw [hk'_add] at hab'
    exact Nat.lt_irrefl k ((cutOrig k hfin).mpr hab')
  have hge : k' ≤ round f (d * 2 ^ s) z := by
    by_cases hgt_n : f.n < k'
    · have hab' := (cutOrig (k' - 1 + s * f.n) (by omega)).mp (by omega)
      have hab := (above_equiv (k' - 1) (by omega)).mpr hab'
      have hlt := (cutNew (k' - 1) (by omega)).mpr hab
      omega
    · have hk'_eq : k' = f.n := by omega
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp [k', k]
      · have hfn_pos : 0 < f.n := f.nt
        have hab_k := (cutOrig (k - 1) (by omega)).mp (by omega)
        have hval_sub : value f.n (f.n - 1) = f.n - 1 := by
          simp [value, spacing, Nat.div_eq_of_lt (show f.n - 1 < f.n by omega),
                Nat.mod_eq_of_lt (show f.n - 1 < f.n by omega)]
        have hval_n : value f.n f.n = f.n := by
          simp [value, spacing, Nat.div_self hfn_pos, Nat.mod_self f.n]
        have hk_eq : k = f.n + s * f.n := by omega
        have hval_k : value f.n k = f.n * 2 ^ s := by
          rw [hk_eq, value_add_mul_n hfn_pos (Nat.le_refl f.n) s, hval_n]
        have hsp_km1 : spacing f.n (k - 1) = 2 ^ (s - 1) := by
          have hdiv_km1 : (k - 1) / f.n = s := by
            rw [show k - 1 = s * f.n + (f.n - 1) by omega]
            exact div_mul_add_small hfn_pos (by omega)
          simp [spacing, hdiv_km1]
        have hstep_km1 : value f.n k = value f.n (k - 1) + 2 ^ (s - 1) := by
          have := Grid.step hfn_pos (k - 1)
          rw [Nat.sub_add_cancel (by omega), hsp_km1] at this
          exact this
        have hstrict : (value f.n (f.n - 1) + value f.n f.n) * 2 ^ s <
            value f.n (k - 1) + value f.n k := by
          rw [hval_sub, hval_n]
          have h2s := two_pow_pred hs_pos
          have hpow_pos : 0 < 2 ^ (s - 1) := Nat.pow_pos (by decide)
          have hmul_sub : (f.n - 1 + f.n) * 2 ^ s + 2 ^ s = 2 * (f.n * 2 ^ s) := by
            have h1 : (f.n - 1 + f.n) * 2 ^ s + 1 * 2 ^ s = (f.n - 1 + f.n + 1) * 2 ^ s :=
              (Nat.add_mul (f.n - 1 + f.n) 1 (2 ^ s)).symm
            rw [Nat.one_mul, show f.n - 1 + f.n + 1 = 2 * f.n by omega, Nat.mul_assoc] at h1
            exact h1
          omega
        have hab_sub : Above (d * 2 ^ s * value f.n (f.n - 1))
            (d * 2 ^ s * value f.n (f.n - 1 + 1)) (f.n - 1) z := by
          rw [Nat.sub_add_cancel hfn_pos]
          rw [Nat.sub_add_cancel (by omega)] at hab_k
          unfold Above at hab_k ⊢
          have hlhs : d * 2 ^ s * value f.n (f.n - 1) + d * 2 ^ s * value f.n f.n =
              d * ((value f.n (f.n - 1) + value f.n f.n) * 2 ^ s) := by
            rw [mul_pow2_comm, mul_pow2_comm, ← Nat.mul_add, ← Nat.add_mul]
          have hrhs : d * value f.n (k - 1) + d * value f.n k =
              d * (value f.n (k - 1) + value f.n k) := (Nat.mul_add ..).symm
          have hlt_d := Nat.mul_lt_mul_of_pos_left hstrict hd
          rw [hlhs]
          rw [hrhs] at hab_k
          rcases hab_k with hlt | ⟨heq, _⟩ <;> exact Or.inl (by omega)
        have hlt := (cutNew (f.n - 1) (by omega)).mpr hab_sub
        omega
  omega

/-- Exact `downD` scaling down by `2^s` when result stays normal. -/
theorem downD_scale_down (f : Format) {d z s : Nat}
    (hnorm : f.n + s * f.n ≤ downD f d z) (hfin : downD f d z < f.last) :
    downD f (d * 2 ^ s) z = downD f d z - s * f.n := by
  have hfn_pos : 0 < f.n := f.nt
  have ⟨_, cutOrig⟩ := downD_correct f d z
  have ⟨_, cutNew⟩ := downD_correct f (d * 2 ^ s) z
  let k := downD f d z
  let k' := k - s * f.n
  have hk'_norm : f.n ≤ k' := by omega
  have hk'_add : k' + s * f.n = k := Nat.sub_add_cancel (by omega)
  have hle : downD f (d * 2 ^ s) z ≤ k' := by
    apply Nat.le_of_not_gt
    intro hgt
    have h1 := (cutNew k' (by omega)).mp hgt
    have hv : value f.n (k' + 1 + s * f.n) = value f.n (k' + 1) * 2 ^ s :=
      value_add_mul_n hfn_pos (by omega) s
    have h2 : d * value f.n (k + 1) ≤ z := by
      have : k + 1 = k' + 1 + s * f.n := by omega
      rw [this, hv, ← mul_pow2_comm]
      exact h1
    have := (cutOrig k hfin).mpr h2
    omega
  have hge : k' ≤ downD f (d * 2 ^ s) z := by
    have h1 := (cutOrig (k - 1) (by omega)).mp (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h1
    have hv : value f.n (k' + s * f.n) = value f.n k' * 2 ^ s :=
      value_add_mul_n hfn_pos hk'_norm s
    have h2 : d * 2 ^ s * value f.n (k' - 1 + 1) ≤ z := by
      rw [Nat.sub_add_cancel (by omega), mul_pow2_comm, ← hv, hk'_add]
      exact h1
    have hlt := (cutNew (k' - 1) (by omega)).mpr h2
    omega
  omega

/-- Exact `upD` scaling down by `2^s` when result stays normal. -/
theorem upD_scale_down (f : Format) {d z s : Nat} (hd : 0 < d)
    (hnorm : f.n + s * f.n ≤ upD f d z) (hfin : upD f d z < f.inf) :
    upD f (d * 2 ^ s) z = upD f d z - s * f.n := by
  have hfn_pos : 0 < f.n := f.nt
  have h2pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hd2 : 0 < d * 2 ^ s := Nat.mul_pos hd h2pos
  have ⟨_, cutOrig⟩ := upD_correct f hd z
  have ⟨_, cutNew⟩ := upD_correct f hd2 z
  let k := upD f d z
  let k' := k - s * f.n
  have hk'_norm : f.n ≤ k' := by omega
  have hk'_add : k' + s * f.n = k := Nat.sub_add_cancel (by omega)
  have hle : upD f (d * 2 ^ s) z ≤ k' := by
    apply Nat.le_of_not_gt
    intro hgt
    have h1 := (cutNew k' (by omega)).mp hgt
    have hv : value f.n (k' + s * f.n) = value f.n k' * 2 ^ s :=
      value_add_mul_n hfn_pos hk'_norm s
    have h2 : d * value f.n k < z := by
      rw [← hk'_add, hv, ← mul_pow2_comm]
      exact h1
    have := (cutOrig k hfin).mpr h2
    omega
  have hge : k' ≤ upD f (d * 2 ^ s) z := by
    by_cases hgt_n : f.n < k'
    · have h1 := (cutOrig (k - 1) (by omega)).mp (by omega)
      have hv : value f.n (k' - 1 + s * f.n) = value f.n (k' - 1) * 2 ^ s :=
        value_add_mul_n hfn_pos (by omega) s
      have h2 : d * 2 ^ s * value f.n (k' - 1) < z := by
        rw [mul_pow2_comm, ← hv, show k' - 1 + s * f.n = k - 1 by omega]
        exact h1
      have hlt := (cutNew (k' - 1) (by omega)).mpr h2
      omega
    · have hk'_eq : k' = f.n := by omega
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp [k', k]
      · have h1 := (cutOrig (k - 1) (by omega)).mp (by omega)
        have hval_sub : value f.n (f.n - 1) = f.n - 1 := by
          simp [value, spacing, Nat.div_eq_of_lt (show f.n - 1 < f.n by omega),
                Nat.mod_eq_of_lt (show f.n - 1 < f.n by omega)]
        have hval_n : value f.n f.n = f.n := by
          simp [value, spacing, Nat.div_self hfn_pos, Nat.mod_self f.n]
        have hk_eq : k = f.n + s * f.n := by omega
        have hval_k : value f.n k = f.n * 2 ^ s := by
          rw [hk_eq, value_add_mul_n hfn_pos (Nat.le_refl f.n) s, hval_n]
        have hsp_km1 : spacing f.n (k - 1) = 2 ^ (s - 1) := by
          have hdiv : (k - 1) / f.n = s := by
            rw [show k - 1 = s * f.n + (f.n - 1) by omega]
            exact div_mul_add_small hfn_pos (by omega)
          simp [spacing, hdiv]
        have hstep_km1 : value f.n k = value f.n (k - 1) + 2 ^ (s - 1) := by
          have := Grid.step hfn_pos (k - 1)
          rw [Nat.sub_add_cancel (by omega), hsp_km1] at this
          exact this
        have hlt_val : value f.n (f.n - 1) * 2 ^ s < value f.n (k - 1) := by
          rw [hval_sub]
          have h2s := two_pow_pred hs_pos
          have hpow_pos : 0 < 2 ^ (s - 1) := Nat.pow_pos (by decide)
          have hmul_sub : (f.n - 1) * 2 ^ s + 2 ^ s = f.n * 2 ^ s := by
            have h := (Nat.add_mul (f.n - 1) 1 (2 ^ s)).symm
            rw [Nat.one_mul, show f.n - 1 + 1 = f.n by omega] at h
            exact h
          omega
        have h2 : d * 2 ^ s * value f.n (f.n - 1) < z := by
          rw [mul_pow2_comm]
          exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hlt_val hd) h1
        have hlt := (cutNew (f.n - 1) (by omega)).mpr h2
        omega
  omega

/-- Exact `roundMag` scaling down by `2^s` across ALL 4 IEEE-754 rounding modes! -/
theorem roundMag_scale_down (f : Format) (heven : f.n % 2 = 0)
    (mode : RMode) (neg : Bool) {d z s : Nat} (hd : 0 < d)
    (hnorm : f.n + s * f.n ≤ roundMag f mode neg d z)
    (hfin : roundMag f mode neg d z < f.last) :
    roundMag f mode neg (d * 2 ^ s) z = roundMag f mode neg d z - s * f.n := by
  have hlast_lt_inf : f.last < f.inf := by have := f.endpoint; omega
  cases mode with
  | rn => exact round_scale_down f heven hd hnorm (Nat.lt_trans hfin hlast_lt_inf)
  | rz => exact downD_scale_down f hnorm hfin
  | rd =>
    cases neg
    · exact downD_scale_down f hnorm hfin
    · exact upD_scale_down f hd hnorm (Nat.lt_trans hfin hlast_lt_inf)
  | ru =>
    cases neg
    · exact upD_scale_down f hd hnorm (Nat.lt_trans hfin hlast_lt_inf)
    · exact downD_scale_down f hnorm hfin

/-- Multiplying both numerator and denominator by `2^s` cancels identically in `roundMag`! -/
theorem roundMag_mul_cancel (f : Format) (mode : RMode) (neg : Bool)
    {d z s : Nat} :
    roundMag f mode neg (d * 2 ^ s) (z * 2 ^ s) = roundMag f mode neg d z := by
  have h2pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hdown : downD f (d * 2 ^ s) (z * 2 ^ s) = downD f d z := by
    unfold downD
    congr 1; funext i
    apply decide_eq_decide.mpr
    have h0 : d * 2 ^ s * value f.n (i + 1) = (d * value f.n (i + 1)) * 2 ^ s := by
      rw [mul_pow2_comm, Nat.mul_assoc]
    rw [h0]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h h2pos, fun h => Nat.mul_le_mul_right (2 ^ s) h⟩
  have hup : upD f (d * 2 ^ s) (z * 2 ^ s) = upD f d z := by
    unfold upD
    congr 1; funext i
    apply decide_eq_decide.mpr
    have h0 : d * 2 ^ s * value f.n i = (d * value f.n i) * 2 ^ s := by
      rw [mul_pow2_comm, Nat.mul_assoc]
    rw [h0]
    exact ⟨fun h => Nat.lt_of_mul_lt_mul_right h, fun h => Nat.mul_lt_mul_of_pos_right h h2pos⟩
  have hrn : round f (d * 2 ^ s) (z * 2 ^ s) = round f d z := by
    unfold round
    congr 1; funext i
    unfold exceeds
    apply decide_eq_decide.mpr
    have h0 : d * 2 ^ s * value f.n i = (d * value f.n i) * 2 ^ s := by
      rw [mul_pow2_comm, Nat.mul_assoc]
    have h1 : d * 2 ^ s * value f.n (i + 1) = (d * value f.n (i + 1)) * 2 ^ s := by
      rw [mul_pow2_comm, Nat.mul_assoc]
    rw [h0, h1, ← Nat.add_mul, ← Nat.mul_assoc 2 z (2 ^ s)]
    constructor
    · rintro (hlt | ⟨heq, hodd⟩)
      · exact Or.inl (Nat.lt_of_mul_lt_mul_right hlt)
      · exact Or.inr ⟨Nat.eq_of_mul_eq_mul_right h2pos heq, hodd⟩
    · rintro (hlt | ⟨heq, hodd⟩)
      · exact Or.inl (Nat.mul_lt_mul_of_pos_right hlt h2pos)
      · exact Or.inr ⟨congrArg (· * 2 ^ s) heq, hodd⟩
  cases mode with
  | rn => exact hrn
  | rz => exact hdown
  | rd => cases neg <;> simp [roundMag, hdown, hup]
  | ru => cases neg <;> simp [roundMag, hdown, hup]

/-! ### 2. Exact IEEE-754 Power-of-Two Down-Scaling (`scaleDown`) -/

/-- Exact exponent down-shift by `2^(-s)` on an IEEE-754 bit encoding: preserves sign
and reduces magnitude index by `s * f.n` (equals `scalef(a, -s)` whenever normal). -/
def scaleDown (f : Format) (a s : Nat) : Nat :=
  let sa := decide (f.sign ≤ a)
  let ma := a % f.sign
  f.pack sa (ma - s * f.n)

/-- `scaleDown` by `0` is the identity on any valid format encoding `a < 2 * f.sign`. -/
theorem scaleDown_zero (f : Format) {a : Nat} (ha : a < 2 * f.sign) :
    scaleDown f a 0 = a := by
  unfold scaleDown Format.pack
  simp only [Nat.zero_mul, Nat.sub_zero]
  by_cases h : f.sign ≤ a
  · simp only [decide_eq_true h, ↓reduceIte]
    have : a % f.sign = a - f.sign := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

/-- `scaleDown` composes associatively (`2^(-s₁) · 2^(-s₂) = 2^(-(s₁ + s₂))`) with zero error. -/
theorem scaleDown_add (f : Format) {a s₁ s₂ : Nat}
    (hfin : a % f.sign < f.inf) :
    scaleDown f (scaleDown f a s₁) s₂ = scaleDown f a (s₁ + s₂) := by
  have hinf_lt : f.inf < f.sign := f.room
  have hlt1 : a % f.sign - s₁ * f.n < f.sign := by omega
  have ⟨hmod, hsign⟩ := Format.packed (f := f) (decide (f.sign ≤ a)) hlt1
  unfold scaleDown
  dsimp only
  rw [hmod, hsign, Nat.sub_sub, ← Nat.add_mul]

/-- Exact link between `scaleDown` and IEEE-754 `scalef(a, -s)` (AVX-512 `VSCALEF` / Metal `ldexp`):
for any normal finite `a` whose shifted magnitude stays normal, `scalef` shifts only the
exponent with zero rounding error! -/
theorem scalef_neg_int_eq_scaleDown (f : Format) (mode : RMode) (nan : Nat)
    {a b s : Nat}
    (ha_norm : f.n + s * f.n ≤ a % f.sign) (ha_fin : a % f.sign < f.inf)
    (hb_neg : f.sign ≤ b) (hb_fin : b % f.sign < f.inf)
    (hb_val : value f.n (b % f.sign) = s * 2 ^ f.q)
    (hs_span : (s : Int) ≤ 2 * (f.q : Int) + 64) :
    scalef f mode nan a b = scaleDown f a s := by
  unfold scalef scaleDown
  have hma_ne0 : a % f.sign ≠ 0 := by have := f.nt; omega
  have hma_neinf : a % f.sign ≠ f.inf := by omega
  have hma_nlt : ¬ (f.inf < a % f.sign) := by omega
  have hmb_nlt : ¬ (f.inf < b % f.sign) := by omega
  have hmb_neinf : b % f.sign ≠ f.inf := by omega
  have hsb : decide (f.sign ≤ b) = true := decide_eq_true hb_neg
  simp only [hma_nlt, hmb_nlt, or_self, ↓reduceIte, hma_neinf, hma_ne0, hmb_neinf, hsb]
  have hd_pos : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  have hdiv : value f.n (b % f.sign) / 2 ^ f.q = s := by
    rw [hb_val, Nat.mul_div_cancel _ hd_pos]
  have hmod : value f.n (b % f.sign) % 2 ^ f.q = 0 := by
    rw [hb_val, Nat.mul_mod_left]
  simp only [hdiv, hmod, ↓reduceIte]
  have h2pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hval_eq : value f.n (a % f.sign) = value f.n (a % f.sign - s * f.n) * 2 ^ s :=
    (value_sub_mul_n f.nt ha_norm).symm
  have hround_exact : ∀ (d k : Nat) (neg : Bool), 0 < d → k < f.inf →
      roundMag f mode neg d (d * value f.n k) = k := by
    intro d k neg hdp hk_inf
    have hk_le_last : k ≤ f.last := by have := f.endpoint; omega
    have hdown : downD f d (d * value f.n k) = k := by
      have ⟨_, cut⟩ := downD_correct f d (d * value f.n k)
      have hle : downD f d (d * value f.n k) ≤ k := by
        apply Nat.le_of_not_gt; intro hgt
        have h1 := (cut k (by omega)).mp hgt
        have hinc := Nat.mul_lt_mul_of_pos_left (increasing f.nt (show k < k + 1 by omega)) hdp
        omega
      have hge : k ≤ downD f d (d * value f.n k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exact Nat.zero_le _
        · have h1 := (cut (k - 1) (by omega)).mpr (by rw [Nat.sub_add_cancel hk_pos]; exact Nat.le_refl _)
          omega
      omega
    have hup : upD f d (d * value f.n k) = k := by
      have ⟨_, cut⟩ := upD_correct f hdp (d * value f.n k)
      have hle : upD f d (d * value f.n k) ≤ k := by
        apply Nat.le_of_not_gt; intro hgt
        have h1 := (cut k hk_inf).mp hgt
        omega
      have hge : k ≤ upD f d (d * value f.n k) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exact Nat.zero_le _
        · have h1 := (cut (k - 1) (by omega)).mpr
            (Nat.mul_lt_mul_of_pos_left (increasing f.nt (by omega)) hdp)
          omega
      omega
    cases mode with
    | rn => exact round_exact f hdp (Nat.le_of_lt hk_inf)
    | rz => exact hdown
    | rd => cases neg <;> simp [roundMag, hdown, hup]
    | ru => cases neg <;> simp [roundMag, hdown, hup]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hneg0 : Int.neg ((0 : Nat) : Int) = 0 := rfl
    rw [hneg0]
    have h1 : ¬ ((2 * (f.q : Int) + 64 : Int) < 0) := by omega
    have h2 : ¬ ((0 : Int) < -(2 * (f.q : Int) + 64)) := by omega
    simp only [h1, h2, Int.le_refl, ↓reduceIte, Int.natAbs_zero, Nat.pow_zero, Nat.mul_one,
               Nat.zero_mul, Nat.sub_zero]
    congr 1
    simpa [Nat.one_mul] using hround_exact 1 (a % f.sign) (decide (f.sign ≤ a)) (by decide) ha_fin
  · have hneg_s : Int.neg (s : Int) = -(s : Int) := rfl
    rw [hneg_s]
    have hfl_neg : ¬ (0 ≤ -(s : Int)) := by omega
    have hnot_hi : ¬ ((2 * (f.q : Int) + 64 : Int) < -(s : Int)) := by omega
    have hnot_lo : ¬ (-(s : Int) < -(2 * (f.q : Int) + 64)) := by omega
    have hnat : (-(s : Int)).natAbs = s := by simp
    simp only [hnot_hi, hnot_lo, hfl_neg, ↓reduceIte, hnat]
    congr 1
    rw [hval_eq, Nat.mul_comm (value f.n (a % f.sign - s * f.n)) (2 ^ s)]
    exact hround_exact (2 ^ s) (a % f.sign - s * f.n) (decide (f.sign ≤ a)) h2pos (by omega)

/-! ### 3. Bit-Exact IEEE-754 Distributivity of Power-of-Two Scaling -/

private theorem neg_mul_pow2 (v : Int) (z : Bool) (s : Nat) :
    negative (v * (2 ^ s : Nat)) z = negative v z := by
  have h2pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hp : (0 : Int) < (2 ^ s : Nat) := Int.natCast_pos.mpr h2pos
  unfold negative
  have hlt : decide (v * (2 ^ s : Nat) < 0) = decide (v < 0) := by
    apply decide_eq_decide.mpr
    constructor
    · intro h
      by_cases hv : v < 0
      · exact hv
      · have hnn : 0 ≤ v * (2 ^ s : Nat) := Int.mul_nonneg (by omega) (by omega)
        omega
    · intro h
      exact Int.mul_neg_of_neg_of_pos h hp
  have heq : decide (v * (2 ^ s : Nat) = 0) = decide (v = 0) := by
    apply decide_eq_decide.mpr
    exact ⟨fun h => (Int.mul_eq_zero.mp h).resolve_right (by omega), fun h => by simp [h]⟩
  rw [hlt, heq]

private theorem read_scaleDown (f : Format) {a s : Nat}
    (hnorm : f.n + s * f.n ≤ a % f.sign) (hfin : a % f.sign < f.inf) :
    ∃ (v : Int) (z : Bool), Fused.read f a = .finite (v * (2 ^ s : Nat)) z ∧
               Fused.read f (scaleDown f a s) = .finite v z := by
  have hinf_lt : f.inf < f.sign := f.room
  have hval := value_sub_mul_n f.nt hnorm
  have hma'_lt : a % f.sign - s * f.n < f.inf := by omega
  have hma'_sign : a % f.sign - s * f.n < f.sign := Nat.lt_trans hma'_lt hinf_lt
  have ⟨hmod, hsign⟩ := Format.packed (f := f) (decide (f.sign ≤ a)) hma'_sign
  unfold Fused.read scaleDown
  dsimp only
  by_cases hs : f.sign ≤ a
  · refine ⟨-((value f.n (a % f.sign - s * f.n) : Int)), true, ?_, ?_⟩
    · simp only [decide_eq_true hs, ↓reduceIte, show ¬ (f.inf < a % f.sign) by omega,
                 show a % f.sign ≠ f.inf by omega]
      rw [← hval, Int.natCast_mul, Int.neg_mul]
    · rw [hmod, hsign]
      simp only [decide_eq_true hs, ↓reduceIte, show ¬ (f.inf < a % f.sign - s * f.n) by omega,
                 show a % f.sign - s * f.n ≠ f.inf by omega]
  · refine ⟨(value f.n (a % f.sign - s * f.n) : Int), false, ?_, ?_⟩
    · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte,
                 show ¬ (f.inf < a % f.sign) by omega, show a % f.sign ≠ f.inf by omega]
      rw [← hval, Int.natCast_mul]
    · rw [hmod, hsign]
      simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte,
                 show ¬ (f.inf < a % f.sign - s * f.n) by omega,
                 show a % f.sign - s * f.n ≠ f.inf by omega]

private theorem pack_scaleDown (f : Format) (neg : Bool) {k s : Nat}
    (hk : k < f.inf) :
    scaleDown f (f.pack neg k) s = f.pack neg (k - s * f.n) := by
  have ⟨hmod, hsign⟩ := Format.packed (f := f) neg (Nat.lt_trans hk f.room)
  unfold scaleDown
  dsimp only
  rw [hmod, hsign]

private theorem writeMode_mod_eq (f : Format) (mode : RMode) (nan : Nat) (v : Int) (z : Bool) :
    writeMode f mode nan (.finite v z) % f.sign =
    roundMag f mode (negative v z) (2 ^ f.q) v.natAbs := by
  simp only [writeMode]
  have hd_pos : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  have hbd := roundMag_bound f mode (negative v z) hd_pos v.natAbs
  exact (Format.packed (f := f) (negative v z) (Nat.lt_of_le_of_lt hbd f.room)).1

private theorem writeMode_scale_exact (f : Format) (heven : f.n % 2 = 0)
    (mode : RMode) (nan : Nat) (v : Int) (z : Bool) (s : Nat)
    (hnorm : f.n + s * f.n ≤ roundMag f mode (negative v z) (2 ^ f.q) (v.natAbs * 2 ^ s))
    (hfin : roundMag f mode (negative v z) (2 ^ f.q) (v.natAbs * 2 ^ s) < f.last) :
    scaleDown f (writeMode f mode nan (.finite (v * (2 ^ s : Nat)) z)) s =
    writeMode f mode nan (.finite v z) := by
  have hd_pos : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  have habs : (v * (2 ^ s : Nat)).natAbs = v.natAbs * 2 ^ s := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  simp only [writeMode]
  rw [neg_mul_pow2, habs]
  have hlast_lt_inf : f.last < f.inf := by have := f.endpoint; omega
  rw [pack_scaleDown f (negative v z) (Nat.lt_trans hfin hlast_lt_inf)]
  congr 1
  rw [← roundMag_scale_down f heven mode (negative v z) hd_pos hnorm hfin]
  exact roundMag_mul_cancel f mode (negative v z)

/-- **Core Distributivity Theorem (Addition)**:
Power-of-two down-scaling distributes BIT-FOR-BIT EXACTLY over IEEE-754 rounded addition
for any format with even `f.n` (`binary16`, `bfloat16`, `binary32`, `binary64`) and ALL 4
rounding modes, whenever inputs and result stay normal! -/
theorem fadd_scaleDown_distrib (f : Format) (heven : f.n % 2 = 0)
    (mode : RMode) (nan : Nat) {a b s : Nat}
    (ha_norm : f.n + s * f.n ≤ a % f.sign) (ha_fin : a % f.sign < f.inf)
    (hb_norm : f.n + s * f.n ≤ b % f.sign) (hb_fin : b % f.sign < f.inf)
    (hres_norm : f.n + s * f.n ≤ fadd f mode nan a b % f.sign)
    (hres_fin : fadd f mode nan a b % f.sign < f.last) :
    scaleDown f (fadd f mode nan a b) s =
    fadd f mode nan (scaleDown f a s) (scaleDown f b s) := by
  obtain ⟨va, za, hra, hra'⟩ := read_scaleDown f ha_norm ha_fin
  obtain ⟨vb, zb, hrb, hrb'⟩ := read_scaleDown f hb_norm hb_fin
  let z := if mode = .rd then negative va za || negative vb zb
           else negative va za && negative vb zb
  have hsum : (addExact mode (Fused.read f a) (Fused.read f b)).scale f.q =
      .finite (((va + vb) * (2 ^ f.q : Nat)) * (2 ^ s : Nat)) z := by
    rw [hra, hrb]
    simp only [addExact, Exact.scale, neg_mul_pow2, z]
    congr 1
    rw [← Int.add_mul, Int.mul_right_comm]
  have hsum' : (addExact mode (Fused.read f (scaleDown f a s)) (Fused.read f (scaleDown f b s))).scale f.q =
      .finite ((va + vb) * (2 ^ f.q : Nat)) z := by
    rw [hra', hrb']
    simp only [addExact, Exact.scale, z]
  unfold fadd at hres_norm hres_fin ⊢
  rw [hsum] at hres_norm hres_fin ⊢
  rw [hsum']
  rw [writeMode_mod_eq, neg_mul_pow2, Int.natAbs_mul, Int.natAbs_natCast] at hres_norm hres_fin
  exact writeMode_scale_exact f heven mode nan ((va + vb) * (2 ^ f.q : Nat)) z s hres_norm hres_fin

private theorem read_finite_of_lt_inf (f : Format) {b : Nat} (hb : b % f.sign < f.inf) :
    ∃ vb zb, Fused.read f b = .finite vb zb := by
  unfold Fused.read
  simp only [show ¬ (f.inf < b % f.sign) by omega, show b % f.sign ≠ f.inf by omega, ↓reduceIte]
  by_cases hs : f.sign ≤ b
  · exact ⟨-(value f.n (b % f.sign) : Int), true, by simp [decide_eq_true hs]⟩
  · exact ⟨(value f.n (b % f.sign) : Int), false, by simp [decide_eq_false hs]⟩

/-- **Core Distributivity Theorem (Multiplication)**:
Power-of-two down-scaling distributes BIT-FOR-BIT EXACTLY over IEEE-754 rounded
multiplication (`scaleDown (fmul a b) s = fmul (scaleDown a s) b`). -/
theorem fmul_scaleDown_distrib (f : Format) (heven : f.n % 2 = 0)
    (mode : RMode) (nan : Nat) {a b s : Nat}
    (ha_norm : f.n + s * f.n ≤ a % f.sign) (ha_fin : a % f.sign < f.inf)
    (hb_fin : b % f.sign < f.inf)
    (hres_norm : f.n + s * f.n ≤ fmul f mode nan a b % f.sign)
    (hres_fin : fmul f mode nan a b % f.sign < f.last) :
    scaleDown f (fmul f mode nan a b) s =
    fmul f mode nan (scaleDown f a s) b := by
  obtain ⟨va, za, hra, hra'⟩ := read_scaleDown f ha_norm ha_fin
  obtain ⟨vb, zb, hrb⟩ := read_finite_of_lt_inf f hb_fin
  let z := xor (negative va za) (negative vb zb)
  have hmul_eq : (Fused.read f a).mul (Fused.read f b) = .finite ((va * vb) * (2 ^ s : Nat)) z := by
    rw [hra, hrb]
    simp only [Exact.mul, neg_mul_pow2, z]
    congr 1; rw [Int.mul_right_comm]
  have hmul_eq' : (Fused.read f (scaleDown f a s)).mul (Fused.read f b) = .finite (va * vb) z := by
    rw [hra', hrb]
    simp only [Exact.mul, z]
  unfold fmul at hres_norm hres_fin ⊢
  rw [hmul_eq] at hres_norm hres_fin ⊢
  rw [hmul_eq']
  rw [writeMode_mod_eq, neg_mul_pow2, Int.natAbs_mul, Int.natAbs_natCast] at hres_norm hres_fin
  exact writeMode_scale_exact f heven mode nan (va * vb) z s hres_norm hres_fin

/-- **Core Distributivity Theorem (FMA)**:
Power-of-two down-scaling distributes BIT-FOR-BIT EXACTLY over IEEE-754 fused multiply-add:
`scaleDown (fma a b c) s = fma (scaleDown a s) b (scaleDown c s)`.
Certifies exact FlashAttention value accumulation `O ← 2^Δ · O + P · V`! -/
theorem fma_scaleDown_distrib (f : Format) (heven : f.n % 2 = 0)
    (mode : RMode) (nan : Nat) {a b c s : Nat}
    (ha_norm : f.n + s * f.n ≤ a % f.sign) (ha_fin : a % f.sign < f.inf)
    (hb_fin : b % f.sign < f.inf)
    (hc_norm : f.n + s * f.n ≤ c % f.sign) (hc_fin : c % f.sign < f.inf)
    (hres_norm : f.n + s * f.n ≤ fma f mode nan a b c % f.sign)
    (hres_fin : fma f mode nan a b c % f.sign < f.last) :
    scaleDown f (fma f mode nan a b c) s =
    fma f mode nan (scaleDown f a s) b (scaleDown f c s) := by
  obtain ⟨va, za, hra, hra'⟩ := read_scaleDown f ha_norm ha_fin
  obtain ⟨vc, zc, hrc, hrc'⟩ := read_scaleDown f hc_norm hc_fin
  obtain ⟨vb, zb, hrb⟩ := read_finite_of_lt_inf f hb_fin
  let zp := xor (negative va za) (negative vb zb)
  let z := if mode = .rd then negative (va * vb) zp || negative vc zc
           else negative (va * vb) zp && negative vc zc
  have hfma_eq : addExact mode ((Fused.read f a).mul (Fused.read f b)) ((Fused.read f c).scale f.q) =
      .finite ((va * vb + vc * (2 ^ f.q : Nat)) * (2 ^ s : Nat)) z := by
    rw [hra, hrb, hrc]
    simp only [Exact.mul, Exact.scale, addExact, neg_mul_pow2]
    have h1 : va * (2 ^ s : Nat) * vb = (va * vb) * (2 ^ s : Nat) := Int.mul_right_comm ..
    have h2 : vc * (2 ^ s : Nat) * (2 ^ f.q : Nat) = (vc * (2 ^ f.q : Nat)) * (2 ^ s : Nat) :=
      Int.mul_right_comm ..
    rw [h1, h2, neg_mul_pow2]
    simp only [zp, z]
    congr 1; rw [← Int.add_mul]
  have hfma_eq' : addExact mode ((Fused.read f (scaleDown f a s)).mul (Fused.read f b))
      ((Fused.read f (scaleDown f c s)).scale f.q) =
      .finite (va * vb + vc * (2 ^ f.q : Nat)) z := by
    rw [hra', hrb, hrc']
    simp only [Exact.mul, Exact.scale, addExact, neg_mul_pow2, zp, z]
  unfold IEEE754.fma at hres_norm hres_fin ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hres_norm hres_fin ⊢
  rw [hfma_eq] at hres_norm hres_fin ⊢
  rw [hfma_eq']
  rw [writeMode_mod_eq, neg_mul_pow2, Int.natAbs_mul, Int.natAbs_natCast] at hres_norm hres_fin
  exact writeMode_scale_exact f heven mode nan (va * vb + vc * (2 ^ f.q : Nat)) z s hres_norm hres_fin

/-! ### 4. Negative Result: Standard FlashAttention Rescaling Is NOT Distributive! -/

private theorem round_eq_of_bracket (f : Format) {d z k : Nat} (hd : 0 < d)
    (hk : k < f.inf)
    (hlo : k = 0 ∨ Above (d * value f.n (k - 1)) (d * value f.n k) (k - 1) z)
    (hhi : ¬ Above (d * value f.n k) (d * value f.n (k + 1)) k z) :
    round f d z = k := by
  have ⟨_, cut⟩ := round_correct f hd z
  have hle : round f d z ≤ k := by
    apply Nat.le_of_not_gt; intro hgt
    exact hhi ((cut k hk).mp hgt)
  have hge : k ≤ round f d z := by
    rcases hlo with rfl | hab
    · exact Nat.zero_le _
    · cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
        have hlt := (cut k' (by omega)).mpr hab
        omega
  omega

private theorem fadd_pos_rn (f : Format) (nan : Nat) {a b : Nat}
    (ha : a < f.inf) (hb : b < f.inf) :
    fadd f .rn nan a b = round f (2 ^ f.q) ((value f.n a + value f.n b) * 2 ^ f.q) := by
  have hinf_lt : f.inf < f.sign := f.room
  have hra : Fused.read f a = .finite (value f.n a) false := by
    unfold Fused.read
    simp [Nat.mod_eq_of_lt (Nat.lt_trans ha hinf_lt), show ¬ (f.inf < a) by omega,
          show a ≠ f.inf by omega, show ¬ (f.sign ≤ a) by omega]
  have hrb : Fused.read f b = .finite (value f.n b) false := by
    unfold Fused.read
    simp [Nat.mod_eq_of_lt (Nat.lt_trans hb hinf_lt), show ¬ (f.inf < b) by omega,
          show b ≠ f.inf by omega, show ¬ (f.sign ≤ b) by omega]
  have hcast : ((value f.n a : Int) + (value f.n b : Int)) * ((2 ^ f.q : Nat) : Int) =
      (((value f.n a + value f.n b) * 2 ^ f.q : Nat) : Int) := by
    rw [← Int.natCast_add, ← Int.natCast_mul]
  have hneg : negative (((value f.n a + value f.n b) * 2 ^ f.q : Nat) : Int)
      (if RMode.rn = RMode.rd then negative (↑(value f.n a)) false || negative (↑(value f.n b)) false
       else negative (↑(value f.n a)) false && negative (↑(value f.n b)) false) = false := by
    have h1 : negative (↑(value f.n a)) false = false := by
      unfold negative; simp [show ¬ ((↑(value f.n a) : Int) < 0) by omega]
    have h2 : negative (↑(value f.n b)) false = false := by
      unfold negative; simp [show ¬ ((↑(value f.n b) : Int) < 0) by omega]
    rw [h1, h2]; unfold negative; simp only [Bool.and_self, Bool.or_self, ite_self,
      Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
    exact Int.not_lt.mpr (Int.natCast_nonneg _)
  unfold fadd
  rw [hra, hrb]
  simp only [addExact, Exact.scale]
  rw [hcast]
  simp only [writeMode, hneg, Format.pack, Bool.false_eq_true, ↓reduceIte, roundMag, Int.natAbs_natCast]

private theorem fmul_pos_rn (f : Format) (nan : Nat) {a b : Nat}
    (ha : a < f.inf) (hb : b < f.inf) :
    fmul f .rn nan a b = round f (2 ^ f.q) (value f.n a * value f.n b) := by
  have hinf_lt : f.inf < f.sign := f.room
  have hra : Fused.read f a = .finite (value f.n a) false := by
    unfold Fused.read
    simp [Nat.mod_eq_of_lt (Nat.lt_trans ha hinf_lt), show ¬ (f.inf < a) by omega,
          show a ≠ f.inf by omega, show ¬ (f.sign ≤ a) by omega]
  have hrb : Fused.read f b = .finite (value f.n b) false := by
    unfold Fused.read
    simp [Nat.mod_eq_of_lt (Nat.lt_trans hb hinf_lt), show ¬ (f.inf < b) by omega,
          show b ≠ f.inf by omega, show ¬ (f.sign ≤ b) by omega]
  have hcast : (↑(value f.n a) : Int) * ↑(value f.n b) = ((value f.n a * value f.n b : Nat) : Int) :=
    (Int.natCast_mul ..).symm
  have hneg : negative ((value f.n a * value f.n b : Nat) : Int)
      (xor (negative (↑(value f.n a)) false) (negative (↑(value f.n b)) false)) = false := by
    have h1 : negative (↑(value f.n a)) false = false := by
      unfold negative; simp [show ¬ ((↑(value f.n a) : Int) < 0) by omega]
    have h2 : negative (↑(value f.n b)) false = false := by
      unfold negative; simp [show ¬ ((↑(value f.n b) : Int) < 0) by omega]
    rw [h1, h2]; unfold negative; simp only [Bool.xor_self, Bool.and_false, Bool.or_false,
      decide_eq_false_iff_not]
    exact Int.not_lt.mpr (Int.natCast_nonneg _)
  unfold fmul
  rw [hra, hrb]
  simp only [Exact.mul]
  rw [hcast]
  simp only [writeMode, hneg, Format.pack, Bool.false_eq_true, ↓reduceIte, roundMag, Int.natAbs_natCast]

/-- Minimal binary32 counterexample proving that standard FlashAttention online softmax
rescaling by a non-power-of-two factor `α = 0.75f` (`0x3f400000`) FAILS to distribute
over IEEE-754 addition:
  - `fadd 1.0f (1.0f + 2^(-23)) = 2.0f` (`0x40000000`, tie-to-even), so `fmul 0.75f (fadd a b) = 1.5f` (`0x3fc00000`)
  - `fmul 0.75f 1.0f = 0.75f`, `fmul 0.75f (1.0f + 2^(-23)) = 0.75f + 2^(-23)` (`0x3f400002`, tie-to-even),
    so `fadd (fmul 0.75f a) (fmul 0.75f b) = 1.5f + 2^(-23)` (`0x3fc00001`).
Hence `fmul α (fadd a b) ≠ fadd (fmul α a) (fmul α b)`! -/
theorem standard_flash_rescale_not_distributive :
    let f := Format.binary32
    let nan := 0x7fc00000
    let alpha := 0x3f400000 -- 0.75f (exact, not a power of two)
    let a := 0x3f800000     -- 1.0f
    let b := 0x3f800001     -- 1.0f + 2^(-23)
    fmul f .rn nan alpha (fadd f .rn nan a b) ≠
    fadd f .rn nan (fmul f .rn nan alpha a) (fmul f .rn nan alpha b) := by
  intro f nan alpha a b
  have hv_3f400000 : value f.n 0x3f400000 = 0xc00000 * 2 ^ 125 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3f400001 : value f.n 0x3f400001 = 0xc00001 * 2 ^ 125 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3f400002 : value f.n 0x3f400002 = 0xc00002 * 2 ^ 125 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3f400003 : value f.n 0x3f400003 = 0xc00003 * 2 ^ 125 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3f800000 : value f.n 0x3f800000 = 0x800000 * 2 ^ 126 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3f800001 : value f.n 0x3f800001 = 0x800001 * 2 ^ 126 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3fc00000 : value f.n 0x3fc00000 = 0xc00000 * 2 ^ 126 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3fc00001 : value f.n 0x3fc00001 = 0xc00001 * 2 ^ 126 := by
    simp [f, Format.binary32, value, spacing]
  have hv_3fffffff : value f.n 0x3fffffff = 0xffffff * 2 ^ 126 := by
    simp [f, Format.binary32, value, spacing]
  have hv_40000000 : value f.n 0x40000000 = 0x800000 * 2 ^ 127 := by
    simp [f, Format.binary32, value, spacing]
  have hv_40000001 : value f.n 0x40000001 = 0x800001 * 2 ^ 127 := by
    simp [f, Format.binary32, value, spacing]
  have hq : f.q = 149 := rfl
  have hd_pos : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  have h_add_ab : fadd f .rn nan a b = 0x40000000 := by
    rw [fadd_pos_rn f nan (by decide) (by decide)]
    apply round_eq_of_bracket f hd_pos (by decide)
    · right; unfold Above
      rw [hv_3fffffff, hv_40000000, hv_3f800000, hv_3f800001]
      left
      have hpow : 0 < 2 ^ f.q * 2 ^ 126 := Nat.mul_pos hd_pos (Nat.pow_pos (by decide))
      have h1 : 2 ^ f.q * (0xffffff * 2 ^ 126) + 2 ^ f.q * (0x800000 * 2 ^ 127) =
          0x1ffffff * (2 ^ f.q * 2 ^ 126) := by
        rw [show (2 : Nat) ^ 127 = 2 * 2 ^ 126 by rfl, ← Nat.mul_assoc 0x800000 2,
            Nat.mul_left_comm (2 ^ f.q) 0xffffff, Nat.mul_left_comm (2 ^ f.q) (0x800000 * 2),
            ← Nat.add_mul]
      have h2 : 2 * ((0x800000 * 2 ^ 126 + 0x800001 * 2 ^ 126) * 2 ^ f.q) =
          0x2000002 * (2 ^ f.q * 2 ^ 126) := by
        rw [← Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 126) (2 ^ f.q), ← Nat.mul_assoc]
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right (by decide) hpow
    · unfold Above
      rw [hv_40000000, hv_40000001, hv_3f800000, hv_3f800001]
      have h1 : 2 ^ f.q * (0x800000 * 2 ^ 127) + 2 ^ f.q * (0x800001 * 2 ^ 127) =
          0x2000002 * (2 ^ f.q * 2 ^ 126) := by
        rw [show (2 : Nat) ^ 127 = 2 * 2 ^ 126 by rfl, ← Nat.mul_assoc 0x800000 2,
            ← Nat.mul_assoc 0x800001 2,
            Nat.mul_left_comm (2 ^ f.q) (0x800000 * 2), Nat.mul_left_comm (2 ^ f.q) (0x800001 * 2),
            ← Nat.add_mul]
      have h2 : 2 * ((0x800000 * 2 ^ 126 + 0x800001 * 2 ^ 126) * 2 ^ f.q) =
          0x2000002 * (2 ^ f.q * 2 ^ 126) := by
        rw [← Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ 126) (2 ^ f.q), ← Nat.mul_assoc]
      rw [h1, h2]
      rintro (hlt | ⟨_, hodd⟩)
      · exact Nat.lt_irrefl _ hlt
      · revert hodd; decide
  have h_mul_lhs : fmul f .rn nan alpha 0x40000000 = 0x3fc00000 := by
    rw [fmul_pos_rn f nan (by decide) (by decide)]
    have heq : value f.n alpha * value f.n 0x40000000 = 2 ^ f.q * value f.n 0x3fc00000 := by
      rw [hv_3f400000, hv_40000000, hv_3fc00000, hq]
    rw [heq]; exact round_exact f hd_pos (by decide)
  have h_mul_a : fmul f .rn nan alpha a = 0x3f400000 := by
    rw [fmul_pos_rn f nan (by decide) (by decide)]
    have heq : value f.n alpha * value f.n a = 2 ^ f.q * value f.n 0x3f400000 := by
      rw [hv_3f400000, hv_3f800000, hq]
    rw [heq]; exact round_exact f hd_pos (by decide)
  have h_mul_b : fmul f .rn nan alpha b = 0x3f400002 := by
    rw [fmul_pos_rn f nan (by decide) (by decide)]
    have hpow_pos : 0 < 2 ^ 251 := Nat.pow_pos (by decide)
    have hpow274 : 2 ^ f.q * 2 ^ 125 = 2 ^ 23 * 2 ^ 251 := by
      rw [hq, ← Nat.pow_add]
    have hprod : 2 * (value f.n alpha * value f.n b) = (2 * 0xc00000 * 0x800001) * 2 ^ 251 := by
      rw [hv_3f400000, hv_3f800001, Nat.mul_mul_mul_comm, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    apply round_eq_of_bracket f hd_pos (by decide)
    · right; unfold Above
      rw [hv_3f400001, hv_3f400002, hprod]
      have hl : 2 ^ f.q * (0xc00001 * 2 ^ 125) + 2 ^ f.q * (0xc00002 * 2 ^ 125) =
          (2 ^ 23 * (0xc00001 + 0xc00002)) * 2 ^ 251 := by
        rw [Nat.mul_left_comm (2 ^ f.q) 0xc00001, Nat.mul_left_comm (2 ^ f.q) 0xc00002,
            hpow274, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul,
            Nat.mul_comm 0xc00001 (2 ^ 23), Nat.mul_comm 0xc00002 (2 ^ 23), ← Nat.mul_add]
      rw [hl]
      right; exact ⟨by congr 1, by decide⟩
    · unfold Above
      rw [hv_3f400002, hv_3f400003, hprod]
      have hl : 2 ^ f.q * (0xc00002 * 2 ^ 125) + 2 ^ f.q * (0xc00003 * 2 ^ 125) =
          (2 ^ 23 * (0xc00002 + 0xc00003)) * 2 ^ 251 := by
        rw [Nat.mul_left_comm (2 ^ f.q) 0xc00002, Nat.mul_left_comm (2 ^ f.q) 0xc00003,
            hpow274, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul,
            Nat.mul_comm 0xc00002 (2 ^ 23), Nat.mul_comm 0xc00003 (2 ^ 23), ← Nat.mul_add]
      rw [hl]
      have hgt : 2 * 0xc00000 * 0x800001 < 2 ^ 23 * (0xc00002 + 0xc00003) := by decide
      have hgt' := Nat.mul_lt_mul_of_pos_right hgt hpow_pos
      omega
  have h_add_rhs : fadd f .rn nan 0x3f400000 0x3f400002 = 0x3fc00001 := by
    rw [fadd_pos_rn f nan (by decide) (by decide)]
    have heq : (value f.n 0x3f400000 + value f.n 0x3f400002) * 2 ^ f.q =
        2 ^ f.q * value f.n 0x3fc00001 := by
      rw [hv_3f400000, hv_3f400002, hv_3fc00001, Nat.mul_comm _ (2 ^ f.q)]
    rw [heq]; exact round_exact f hd_pos (by decide)
  rw [h_add_ab, h_mul_lhs, h_mul_a, h_mul_b, h_add_rhs]
  decide

/-! ### 5. Tile-Invariant 1-Pass Power-of-Two Online Softmax & FlashAttention -/

/-- A single tile summary: `(local_exp, local_val)` where `local_val` is the tile's
partial sum `∑_{j ∈ T} 2^(x_j - local_exp)` (or weighted value vector component
`∑_{j ∈ T} 2^(x_j - local_exp) · V_j`). -/
structure Tile where
  exp : Nat
  val : Nat

/-- Online 1-pass state: `(running_exp, running_val)`. -/
def onlineStep (f : Format) (mode : RMode) (nan : Nat)
    (st : Tile) (t : Tile) : Tile :=
  if st.exp ≤ t.exp then
    ⟨t.exp, fadd f mode nan (scaleDown f st.val (t.exp - st.exp)) t.val⟩
  else
    ⟨st.exp, fadd f mode nan st.val (scaleDown f t.val (st.exp - t.exp))⟩

/-- Run 1-pass power-of-two online accumulation across a stream of tiles. -/
def onlineRun (f : Format) (mode : RMode) (nan : Nat) (init : Tile) (ts : List Tile) : Tile :=
  ts.foldl (onlineStep f mode nan) init

/-- Maximum integer exponent across a tile stream. -/
def maxExp (init : Nat) (ts : List Tile) : Nat :=
  ts.foldl (fun m t => Nat.max m t.exp) init

/-- 2-pass global accumulation: shift every tile directly to the global max exponent `E`,
then combine with `fadd` left-to-right. -/
def twoPassRun (f : Format) (mode : RMode) (nan : Nat) (E : Nat)
    (init : Tile) (ts : List Tile) : Nat :=
  ts.foldl (fun acc t => fadd f mode nan acc (scaleDown f t.val (E - t.exp)))
    (scaleDown f init.val (E - init.exp))

/-- Safety invariant for normal-range online accumulation relative to global peak `E`:
no intermediate value underflows below normal or overflows to `last`/`inf`. -/
def NormalSafe (f : Format) (mode : RMode) (nan : Nat) (E : Nat) : Tile → List Tile → Prop
  | st, [] =>
      st.exp ≤ E ∧
      f.n + (E - st.exp) * f.n ≤ st.val % f.sign ∧
      st.val % f.sign < f.last
  | st, t :: ts =>
      st.exp ≤ E ∧ t.exp ≤ E ∧
      f.n + (E - st.exp) * f.n ≤ st.val % f.sign ∧ st.val % f.sign < f.last ∧
      f.n + (E - t.exp) * f.n ≤ t.val % f.sign ∧ t.val % f.sign < f.last ∧
      NormalSafe f mode nan E (onlineStep f mode nan st t) ts

private theorem onlineRun_exp (f : Format) (mode : RMode) (nan : Nat)
    (init : Tile) (ts : List Tile) :
    (onlineRun f mode nan init ts).exp = maxExp init.exp ts := by
  induction ts generalizing init with
  | nil => rfl
  | cons t ts ih =>
    change (onlineRun f mode nan (onlineStep f mode nan init t) ts).exp =
      maxExp (Nat.max init.exp t.exp) ts
    have hstep : (onlineStep f mode nan init t).exp = Nat.max init.exp t.exp := by
      unfold onlineStep
      split <;> dsimp <;> simp [Nat.max_def] <;> omega
    rw [ih, hstep]

private theorem scaleDown_mod_bounds (f : Format) {v d1 d2 : Nat}
    (hnorm : f.n + (d1 + d2) * f.n ≤ v % f.sign) (hfin : v % f.sign < f.last) :
    f.n + d2 * f.n ≤ scaleDown f v d1 % f.sign ∧ scaleDown f v d1 % f.sign < f.inf := by
  have hlast_lt_inf : f.last < f.inf := by have := f.endpoint; omega
  have hlt_s : v % f.sign - d1 * f.n < f.sign :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans (Nat.lt_trans hfin hlast_lt_inf) f.room)
  unfold scaleDown
  rw [(Format.packed (f := f) (decide (f.sign ≤ v)) hlt_s).1]
  have hadd : (d1 + d2) * f.n = d1 * f.n + d2 * f.n := Nat.add_mul d1 d2 f.n
  omega

private theorem scaleDown_onlineRun_eq_twoPass (f : Format) (heven : f.n % 2 = 0)
    (mode : RMode) (nan : Nat) (E : Nat) (init : Tile) (ts : List Tile)
    (hsafe : NormalSafe f mode nan E init ts) :
    scaleDown f (onlineRun f mode nan init ts).val (E - (onlineRun f mode nan init ts).exp) =
    twoPassRun f mode nan E init ts := by
  have hlast_lt_inf : f.last < f.inf := by have := f.endpoint; omega
  induction ts generalizing init with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hie, hte, hin, hif, htn, htf, hnext⟩ := hsafe
    change scaleDown f (onlineRun f mode nan (onlineStep f mode nan init t) ts).val
        (E - (onlineRun f mode nan (onlineStep f mode nan init t) ts).exp) =
      ts.foldl (fun acc t' => fadd f mode nan acc (scaleDown f t'.val (E - t'.exp)))
        (fadd f mode nan (scaleDown f init.val (E - init.exp)) (scaleDown f t.val (E - t.exp)))
    rw [ih (onlineStep f mode nan init t) hnext]
    unfold twoPassRun
    congr 1
    have hnext_bounds : (onlineStep f mode nan init t).exp ≤ E ∧
        f.n + (E - (onlineStep f mode nan init t).exp) * f.n ≤ (onlineStep f mode nan init t).val % f.sign ∧
        (onlineStep f mode nan init t).val % f.sign < f.last := by
      cases ts with
      | nil => exact hnext
      | cons _ _ => exact ⟨hnext.1, hnext.2.2.1, hnext.2.2.2.1⟩
    unfold onlineStep at hnext_bounds ⊢
    by_cases hle : init.exp ≤ t.exp
    · simp only [hle, ↓reduceIte] at hnext_bounds ⊢
      have heq_sub : (t.exp - init.exp) + (E - t.exp) = E - init.exp := by omega
      have ⟨h_sub_norm, h_sub_fin⟩ :=
        scaleDown_mod_bounds f (heq_sub ▸ hin) hif
      rw [fadd_scaleDown_distrib f heven mode nan h_sub_norm h_sub_fin htn
            (Nat.lt_trans htf hlast_lt_inf) hnext_bounds.2.1 hnext_bounds.2.2]
      rw [scaleDown_add f (Nat.lt_trans hif hlast_lt_inf), heq_sub]
    · simp only [hle, ↓reduceIte] at hnext_bounds ⊢
      have heq_sub : (init.exp - t.exp) + (E - init.exp) = E - t.exp := by omega
      have ⟨h_sub_norm, h_sub_fin⟩ :=
        scaleDown_mod_bounds f (heq_sub ▸ htn) htf
      rw [fadd_scaleDown_distrib f heven mode nan hin (Nat.lt_trans hif hlast_lt_inf)
            h_sub_norm h_sub_fin hnext_bounds.2.1 hnext_bounds.2.2]
      rw [scaleDown_add f (Nat.lt_trans htf hlast_lt_inf), heq_sub]

/-- **Main Theorem: 1-Pass Power-of-Two Online Softmax & FlashAttention == 2-Pass Global Softmax**!
When the global integer exponent peak is `E = maxExp init.exp ts` and intermediates stay
in the normal IEEE-754 range (`NormalSafe`), the final value of 1-pass tiled online
accumulation (`onlineRun`) is **BIT-FOR-BIT IDENTICAL** to 2-pass global accumulation
(`twoPassRun`), for ANY number of tiles and ANY exponent ordering! -/
theorem online_pow2_eq_twopass (f : Format) (heven : f.n % 2 = 0)
    (mode : RMode) (nan : Nat) (init : Tile) (ts : List Tile)
    (hsafe : NormalSafe f mode nan (maxExp init.exp ts) init ts)
    (hfin_enc : (onlineRun f mode nan init ts).val < 2 * f.sign) :
    (onlineRun f mode nan init ts).val =
    twoPassRun f mode nan (maxExp init.exp ts) init ts := by
  have h := scaleDown_onlineRun_eq_twoPass f heven mode nan (maxExp init.exp ts) init ts hsafe
  rw [onlineRun_exp, Nat.sub_self, scaleDown_zero f hfin_enc] at h
  exact h

/-- **Batch-Invariant Row Evaluation Theorem**:
If each row of a batch is reduced independently by a fixed canonical row operator `rowOp`
(e.g., fixed chunk size `C = 16` + canonical binary tree + power-of-two online softmax),
then row `i` produces the exact same IEEE-754 bit vector regardless of batch size `B`
or sibling rows in the batch. -/
theorem batch_eval_invariant {α β : Type} (rowOp : α → β)
    (batch₁ batch₂ : List α) (i : Nat)
    (hi₁ : i < batch₁.length) (hi₂ : i < batch₂.length)
    (hsame : batch₁[i] = batch₂[i]) :
    (batch₁.map rowOp)[i]'(by simp [hi₁]) = (batch₂.map rowOp)[i]'(by simp [hi₂]) := by
  simp [hsame]

end AsIf.OnlineSoftmax
