import AsIf.Float.IEEE754
import AsIf.Optimizations.RMSNorm
import AsIf.Optimizations.RsqrtCR

/-!
ISA-independent Formal Verification of **Exact `LayerNorm` & `GroupNorm`**:

1. **Catastrophic Cancellation of One-Pass `E[x²] - E[x]²` (`onepass_var_catastrophic_cancellation`)**:
   Proves directly in `IEEE754` `binary32` arithmetic that for the 2-element vector
   `x = [4096.0f, 4097.0f]` (`[0x45800000, 0x45800800]`):
   - Exact mean `μ = 4096.5f` (`0x45800400`), exact two-pass variance `0.25f` (`0x3e800000`).
   - Textbook one-pass `E[x²] - E[x]²` computes `RN(4097²) = 16,785,408` (losing `+1`),
     `E[x²] = 16,781,312` (`0x4b800800`), `RN(4096.5²) = 16,781,312` (`0x4b800800`),
     and **`E[x²] - E[x]² = 0.0f` (`0x00000000`)** — 100% relative error!
2. **Variance Reduction-Order Divergence (`var_order_drift_counterexample`)**:
   Proves directly in `IEEE754.fadd .binary32 .rn` that accumulating squared deviations
   `[2^24, 1.0f, 1.0f]` left-to-right gives `2^24` (`0x4b800000`) while right-to-left
   gives `2^24 + 2` (`0x4b800001`), justifying a fixed 32-lane canonical reduction tree.
3. **Canonical 32-Lane Two-Pass `LayerNorm` & `GroupNorm` Batch/Group Invariance**:
   - `lnSum32_append`, `lnVar32_append`: exact block-list decomposition matching
     the raw-ELF AVX-512 loops proved in `AsIf/X86/LayerNorm.lean`.
   - `layerNormBatch_invariant`: `B = 1` decode equals `B = 64` prefill bit-for-bit.
   - `groupNorm_group_independent`: arbitrary group-sharded parallel execution produces
     bit-for-bit identical normalized tensors across all `G` groups!
-/

namespace AsIf.LayerNorm

open AsIf AsIf.Format AsIf.Grid AsIf.IEEE754 AsIf.RMSNorm

def qnan32 : Nat := 0x7fc00000

private theorem round_exact_binary32 {d k : Nat} (hd : 0 < d) (hk : k < Format.binary32.inf) :
    Grid.round .binary32 d (Grid.value Format.binary32.n k * d) = k := by
  have hcut := (Grid.round_correct .binary32 (d := d) (z := Grid.value Format.binary32.n k * d) hd).2
  have hle : ¬(k < Grid.round .binary32 d (Grid.value Format.binary32.n k * d)) := by
    rw [hcut k hk]
    unfold Grid.Above
    have hstep : Grid.value Format.binary32.n k < Grid.value Format.binary32.n (k + 1) :=
      Grid.increasing Format.binary32.nt (Nat.lt_succ_self k)
    have h1 : d * Grid.value Format.binary32.n k = Grid.value Format.binary32.n k * d := Nat.mul_comm ..
    have h2 : d * Grid.value Format.binary32.n k < d * Grid.value Format.binary32.n (k + 1) :=
      Nat.mul_lt_mul_of_pos_left hstep hd
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · omega
  · have hgt : k - 1 < Grid.round .binary32 d (Grid.value Format.binary32.n k * d) := by
      rw [hcut (k - 1) (by omega), Nat.sub_add_cancel hpos]
      unfold Grid.Above
      have hstep : Grid.value Format.binary32.n (k - 1) < Grid.value Format.binary32.n k :=
        Grid.increasing Format.binary32.nt (by omega)
      have h1 : d * Grid.value Format.binary32.n (k - 1) < d * Grid.value Format.binary32.n k :=
        Nat.mul_lt_mul_of_pos_left hstep hd
      have h2 : d * Grid.value Format.binary32.n k = Grid.value Format.binary32.n k * d := Nat.mul_comm ..
      exact Or.inl (by omega)
    omega

private theorem read_pos_fin {x : Nat} (hx : x < Format.binary32.inf) :
    Fused.read .binary32 x = .finite (Grid.value Format.binary32.n x : Int) false := by
  have hsign : Format.binary32.sign = 0x80000000 := by decide
  have hinf  : Format.binary32.inf  = 0x7f800000 := by decide
  have hx_lt : x < Format.binary32.sign := by omega
  unfold Fused.read
  simp [Nat.not_le.mpr hx_lt, Nat.mod_eq_of_lt hx_lt, Nat.not_lt.mpr (Nat.le_of_lt hx),
    Nat.ne_of_lt hx]

private theorem fadd_pos_round {x y k : Nat}
    (hx : x < Format.binary32.inf) (hy : y < Format.binary32.inf)
    (hr : Grid.round .binary32 (2 ^ Format.binary32.q)
            ((Grid.value Format.binary32.n x + Grid.value Format.binary32.n y) * 2 ^ Format.binary32.q) = k) :
    IEEE754.fadd .binary32 .rn qnan32 x y = k := by
  unfold IEEE754.fadd
  rw [read_pos_fin hx, read_pos_fin hy]
  simp only [IEEE754.addExact, Fused.Exact.scale, IEEE754.writeMode, Fused.negative,
    Format.pack, IEEE754.roundMag]
  rw [← Int.natCast_add, ← Int.natCast_mul]
  simp only [Int.natAbs_natCast, Int.not_lt.mpr (Int.natCast_nonneg _), decide_false,
    Bool.and_false, Bool.or_self, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
  exact hr

private theorem fmul_pos_round {x y k : Nat}
    (hx : x < Format.binary32.inf) (hy : y < Format.binary32.inf)
    (hr : Grid.round .binary32 (2 ^ Format.binary32.q)
            (Grid.value Format.binary32.n x * Grid.value Format.binary32.n y) = k) :
    IEEE754.fmul .binary32 .rn qnan32 x y = k := by
  unfold IEEE754.fmul
  rw [read_pos_fin hx, read_pos_fin hy]
  simp only [Fused.Exact.mul, IEEE754.writeMode, Fused.negative, Format.pack, IEEE754.roundMag]
  rw [← Int.natCast_mul]
  simp only [Int.natAbs_natCast, Int.not_lt.mpr (Int.natCast_nonneg _), decide_false,
    Bool.xor_self, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact hr

private theorem fsub_self_concrete :
    IEEE754.fsub .binary32 .rn qnan32 0x4b800800 0x4b800800 = 0 := by
  have hx : (0x4b800800 : Nat) < Format.binary32.inf := by decide
  have hrneg : Fused.read .binary32 (0x4b800800 ^^^ Format.binary32.sign) =
      .finite (-(Grid.value Format.binary32.n 0x4b800800 : Int)) true := by
    change Fused.read .binary32 0xcb800800 = _
    unfold Fused.read
    have hge : Format.binary32.sign ≤ 0xcb800800 := by decide
    have hmod : 0xcb800800 % Format.binary32.sign = 0x4b800800 := by decide
    simp [hge, hmod, Nat.not_lt.mpr (Nat.le_of_lt hx), Nat.ne_of_lt hx]
  unfold IEEE754.fsub
  rw [read_pos_fin hx, hrneg]
  simp only [IEEE754.addExact, Fused.Exact.scale, IEEE754.writeMode, Fused.negative,
    Format.pack, IEEE754.roundMag, Int.add_right_neg, Int.zero_mul, Int.natAbs_zero,
    decide_true, Bool.true_and, reduceCtorEq, ↓reduceIte, Bool.and_false]
  have hlt0 : ¬ ((0 : Int) < 0) := by omega
  simp only [hlt0, decide_false]
  have hnotlt : ¬ ((Grid.value Format.binary32.n 0x4b800800 : Int) < 0) :=
    Int.not_lt.mpr (Int.natCast_nonneg _)
  have h0 : Grid.round .binary32 (2 ^ Format.binary32.q) 0 = 0 := by
    have := round_exact_binary32 (d := 2 ^ Format.binary32.q) (k := 0) (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
    simpa [Grid.value, Grid.spacing] using this
  simpa [hnotlt] using h0

private theorem round_tie_to_even_binary32 {d k : Nat} (hd : 0 < d) (hk : k < Format.binary32.inf)
    (hpos : 0 < k) (heven : k % 2 = 0)
    (hz : 2 * (Grid.value Format.binary32.n k * d + Grid.spacing Format.binary32.n k * d / 2) =
          d * Grid.value Format.binary32.n k + d * Grid.value Format.binary32.n (k + 1)) :
    Grid.round .binary32 d
      (Grid.value Format.binary32.n k * d + Grid.spacing Format.binary32.n k * d / 2) = k := by
  let z := Grid.value Format.binary32.n k * d + Grid.spacing Format.binary32.n k * d / 2
  have hcut := (Grid.round_correct .binary32 (d := d) (z := z) hd).2
  have hle : ¬(k < Grid.round .binary32 d z) := by
    rw [hcut k hk]
    unfold Grid.Above
    intro h
    rcases h with hlt | ⟨_, hodd⟩
    · omega
    · omega
  have hgt : k - 1 < Grid.round .binary32 d z := by
    rw [hcut (k - 1) (by omega), Nat.sub_add_cancel hpos]
    unfold Grid.Above
    have hstep : Grid.value Format.binary32.n (k - 1) < Grid.value Format.binary32.n k :=
      Grid.increasing Format.binary32.nt (by omega)
    have h1 : d * Grid.value Format.binary32.n (k - 1) < d * Grid.value Format.binary32.n k :=
      Nat.mul_lt_mul_of_pos_left hstep hd
    have h2 : d * Grid.value Format.binary32.n k = Grid.value Format.binary32.n k * d := Nat.mul_comm ..
    exact Or.inl (by dsimp only [z]; omega)
  change Grid.round .binary32 d z = k
  omega

/-- **Catastrophic Cancellation of One-Pass Variance (`E[x²] - E[x]²`)**:
For `x = [4096.0f, 4097.0f]` (`0x45800000`, `0x45800800`):
- True mean `μ = 4096.5f` (`0x45800400`), exact centered deviations `±0.5f`,
  exact two-pass variance **`0.25f` (`0x3e800000`)**.
- One-pass `E[x²] - E[x]²` computes:
  - `RN(4096²) = 16,777,216` (`0x4b800000`),
  - `RN(4097²) = 16,785,408` (`0x4b801000`, losing `+1` to tie-to-even!),
  - `E[x²] = 0.5 * (RN(4096²) + RN(4097²)) = 16,781,312` (`0x4b800800`),
  - `RN(4096.5²) = 16,781,312` (`0x4b800800`, losing `+0.25`!),
  - **`E[x²] - E[x]² = 0.0f` (`0x00000000`)** — **100% relative error!** -/
theorem onepass_var_catastrophic_cancellation :
    let x0 := 0x45800000 -- 4096.0f
    let x1 := 0x45800800 -- 4097.0f
    let half := 0x3f000000 -- 0.5f
    let mu := IEEE754.fmul .binary32 .rn qnan32 half (IEEE754.fadd .binary32 .rn qnan32 x0 x1)
    let x0sq := IEEE754.fmul .binary32 .rn qnan32 x0 x0
    let x1sq := IEEE754.fmul .binary32 .rn qnan32 x1 x1
    let ex2 := IEEE754.fmul .binary32 .rn qnan32 half (IEEE754.fadd .binary32 .rn qnan32 x0sq x1sq)
    let mu2 := IEEE754.fmul .binary32 .rn qnan32 mu mu
    let varOnePass := IEEE754.fsub .binary32 .rn qnan32 ex2 mu2
    mu = 0x45800400 ∧
    ex2 = 0x4b800800 ∧
    mu2 = 0x4b800800 ∧
    varOnePass = 0x00000000 := by
  have hsum_x : IEEE754.fadd .binary32 .rn qnan32 0x45800000 0x45800800 = 0x46000400 := by
    apply fadd_pos_round (by decide) (by decide)
    have hval : Grid.value Format.binary32.n 0x45800000 + Grid.value Format.binary32.n 0x45800800 =
        Grid.value Format.binary32.n 0x46000400 := by
      change 0x800000 * 2 ^ 138 + 0x800800 * 2 ^ 138 = 0x800400 * 2 ^ 139
      rw [show (139 : Nat) = 1 + 138 by rfl, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    rw [hval]
    exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
  have hmu : IEEE754.fmul .binary32 .rn qnan32 0x3f000000 0x46000400 = 0x45800400 := by
    apply fmul_pos_round (by decide) (by decide)
    have hval : Grid.value Format.binary32.n 0x3f000000 * Grid.value Format.binary32.n 0x46000400 =
        Grid.value Format.binary32.n 0x45800400 * 2 ^ Format.binary32.q := by
      change (0x800000 * 2 ^ 125) * (0x800400 * 2 ^ 139) = (0x800400 * 2 ^ 138) * 2 ^ 149
      have h1 : (0x800000 : Nat) = 2 ^ 23 := rfl
      rw [h1, Nat.mul_comm (2 ^ 23 * 2 ^ 125), Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    rw [hval]
    exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
  have hx0sq : IEEE754.fmul .binary32 .rn qnan32 0x45800000 0x45800000 = 0x4b800000 := by
    apply fmul_pos_round (by decide) (by decide)
    have hval : Grid.value Format.binary32.n 0x45800000 * Grid.value Format.binary32.n 0x45800000 =
        Grid.value Format.binary32.n 0x4b800000 * 2 ^ Format.binary32.q := by
      change (0x800000 * 2 ^ 138) * (0x800000 * 2 ^ 138) = (0x800000 * 2 ^ 150) * 2 ^ 149
      have h1 : (0x800000 : Nat) = 2 ^ 23 := rfl
      rw [h1, ← Nat.pow_add, ← Nat.pow_add]
    rw [hval]
    exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
  have hx1sq : IEEE754.fmul .binary32 .rn qnan32 0x45800800 0x45800800 = 0x4b801000 := by
    apply fmul_pos_round (by decide) (by decide)
    have hmid : Grid.value Format.binary32.n 0x45800800 * Grid.value Format.binary32.n 0x45800800 =
        Grid.value Format.binary32.n 0x4b801000 * 2 ^ Format.binary32.q +
        Grid.spacing Format.binary32.n 0x4b801000 * 2 ^ Format.binary32.q / 2 := by
      change (0x800800 * 2 ^ 138) * (0x800800 * 2 ^ 138) =
        (0x801000 * 2 ^ 150) * 2 ^ 149 + 2 ^ 150 * 2 ^ 149 / 2
      have ha : (0x800800 : Nat) = 4097 * 2 ^ 11 := rfl
      have hb : (0x801000 : Nat) = 4098 * 2 ^ 11 := rfl
      have hp150 : 2 ^ 150 = 2 * 2 ^ 149 := by rw [show (150 : Nat) = 1 + 149 by rfl, Nat.pow_add, Nat.pow_one]
      have hdiv : 2 ^ 150 * 2 ^ 149 / 2 = 2 ^ 149 * 2 ^ 149 := by
        rw [hp150, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
      rw [ha, hb, hdiv]
    rw [hmid]
    apply round_tie_to_even_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide) (by decide) (by decide)
    change 2 * ((0x801000 * 2 ^ 150) * 2 ^ 149 + 2 ^ 150 * 2 ^ 149 / 2) =
      2 ^ 149 * (0x801000 * 2 ^ 150) + 2 ^ 149 * (0x801001 * 2 ^ 150)
    have hdiv : 2 * (2 ^ 150 * 2 ^ 149 / 2) = 2 ^ 150 * 2 ^ 149 := by
      have hp150 : 2 ^ 150 = 2 * 2 ^ 149 := by rw [show (150 : Nat) = 1 + 149 by rfl, Nat.pow_add, Nat.pow_one]
      rw [hp150, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [Nat.mul_add, hdiv]
  have hsum_sq : IEEE754.fadd .binary32 .rn qnan32 0x4b800000 0x4b801000 = 0x4c000800 := by
    apply fadd_pos_round (by decide) (by decide)
    have hval : Grid.value Format.binary32.n 0x4b800000 + Grid.value Format.binary32.n 0x4b801000 =
        Grid.value Format.binary32.n 0x4c000800 := by
      change 0x800000 * 2 ^ 150 + 0x801000 * 2 ^ 150 = 0x800800 * 2 ^ 151
      rw [show (151 : Nat) = 1 + 150 by rfl, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    rw [hval]
    exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
  have hex2 : IEEE754.fmul .binary32 .rn qnan32 0x3f000000 0x4c000800 = 0x4b800800 := by
    apply fmul_pos_round (by decide) (by decide)
    have hval : Grid.value Format.binary32.n 0x3f000000 * Grid.value Format.binary32.n 0x4c000800 =
        Grid.value Format.binary32.n 0x4b800800 * 2 ^ Format.binary32.q := by
      change (0x800000 * 2 ^ 125) * (0x800800 * 2 ^ 151) = (0x800800 * 2 ^ 150) * 2 ^ 149
      have h1 : (0x800000 : Nat) = 2 ^ 23 := rfl
      rw [h1, Nat.mul_comm (2 ^ 23 * 2 ^ 125), Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    rw [hval]
    exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
  have hmu2 : IEEE754.fmul .binary32 .rn qnan32 0x45800400 0x45800400 = 0x4b800800 := by
    apply fmul_pos_round (by decide) (by decide)
    have hd : 0 < 2 ^ Format.binary32.q := Nat.pow_pos (show 0 < 2 by decide)
    let z := Grid.value Format.binary32.n 0x45800400 * Grid.value Format.binary32.n 0x45800400
    let S := 2 ^ 148 * 2 ^ 148
    have hS : 0 < S := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hp149 : 2 ^ 149 = 2 * 2 ^ 148 := by rw [show (149 : Nat) = 1 + 148 by rfl, Nat.pow_add, Nat.pow_one]
    have hp150 : 2 ^ 150 = 4 * 2 ^ 148 := by rw [show (150 : Nat) = 2 + 148 by rfl, Nat.pow_add]
    have hz : z = (16781312 * 4 + 1) * S := by
      dsimp only [z, S]
      change (0x800400 * 2 ^ 138) * (0x800400 * 2 ^ 138) = (16781312 * 4 + 1) * (2 ^ 148 * 2 ^ 148)
      have ha : (0x800400 : Nat) = 8193 * 2 ^ 10 := rfl
      rw [ha]
    have hv : 2 ^ Format.binary32.q * Grid.value Format.binary32.n 0x4b800800 = 16781312 * 4 * S := by
      dsimp only [S]
      change 2 ^ 149 * (0x800800 * 2 ^ 150) = 16781312 * 4 * (2 ^ 148 * 2 ^ 148)
      rw [hp149, hp150]
    have hv1 : 2 ^ Format.binary32.q * Grid.value Format.binary32.n (0x4b800800 + 1) = (16781312 + 2) * 4 * S := by
      dsimp only [S]
      change 2 ^ 149 * (0x800801 * 2 ^ 150) = (16781312 + 2) * 4 * (2 ^ 148 * 2 ^ 148)
      rw [hp149, hp150]
    have hvm1 : 2 ^ Format.binary32.q * Grid.value Format.binary32.n (0x4b800800 - 1) = (16781312 - 2) * 4 * S := by
      dsimp only [S]
      change 2 ^ 149 * (0x8007ff * 2 ^ 150) = (16781312 - 2) * 4 * (2 ^ 148 * 2 ^ 148)
      rw [hp149, hp150]
    have hcut := (Grid.round_correct .binary32 (d := 2 ^ Format.binary32.q) (z := z) hd).2
    have hle : ¬(0x4b800800 < Grid.round .binary32 (2 ^ Format.binary32.q) z) := by
      rw [hcut 0x4b800800 (by decide)]
      unfold Grid.Above
      rw [hv, hv1, hz]
      have ha : 16781312 * 4 * S + (16781312 + 2) * 4 * S = (2 * 16781312 * 4 + 8) * S := by
        rw [← Nat.add_mul]
      have hb : 2 * ((16781312 * 4 + 1) * S) = (2 * 16781312 * 4 + 2) * S := by
        rw [← Nat.mul_assoc]
      rw [ha, hb]
      intro h; rcases h with h1 | ⟨h1, _⟩ <;> omega
    have hgt : 0x4b800800 - 1 < Grid.round .binary32 (2 ^ Format.binary32.q) z := by
      rw [hcut (0x4b800800 - 1) (by decide)]
      have hsucc : (0x4b800800 - 1) + 1 = 0x4b800800 := by decide
      rw [hsucc]
      unfold Grid.Above
      rw [hvm1, hv, hz]
      left
      have ha : (16781312 - 2) * 4 * S + 16781312 * 4 * S = (2 * 16781312 * 4 - 8) * S := by
        rw [← Nat.add_mul]
      have hb : 2 * ((16781312 * 4 + 1) * S) = (2 * 16781312 * 4 + 2) * S := by
        rw [← Nat.mul_assoc]
      rw [ha, hb]
      exact Nat.mul_lt_mul_of_pos_right (by decide) hS
    change Grid.round .binary32 (2 ^ Format.binary32.q) z = 0x4b800800
    omega
  have hsub0 : IEEE754.fsub .binary32 .rn qnan32 0x4b800800 0x4b800800 = 0x00000000 :=
    fsub_self_concrete
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum_x, hmu]
  · rw [hx0sq, hx1sq, hsum_sq, hex2]
  · rw [hsum_x, hmu, hmu2]
  · rw [hx0sq, hx1sq, hsum_sq, hex2, hsum_x, hmu, hmu2, hsub0]

/-- **Variance Reduction-Order Divergence Counterexample (`var_order_drift_counterexample`)**:
Accumulating squared deviations `[2^24, 1.0f, 1.0f]` (`[0x4b800000, 0x3f800000, 0x3f800000]`):
- Forward `(2^24 + 1) + 1 = 2^24` (`0x4b800000`),
- Reverse `(1 + 1) + 2^24 = 2^24 + 2` (`0x4b800001`),
proving why a fixed 32-lane canonical tree is essential for cross-silicon `LayerNorm`/`GroupNorm`. -/
theorem var_order_drift_counterexample :
    let big := 0x4b800000 -- 2^24
    let one := 0x3f800000 -- 1.0f
    let fwd := IEEE754.fadd .binary32 .rn qnan32 (IEEE754.fadd .binary32 .rn qnan32 big one) one
    let rev := IEEE754.fadd .binary32 .rn qnan32 big (IEEE754.fadd .binary32 .rn qnan32 one one)
    fwd = 0x4b800000 ∧ rev = 0x4b800001 ∧ fwd ≠ rev := by
  have hbig1 : IEEE754.fadd .binary32 .rn qnan32 0x4b800000 0x3f800000 = 0x4b800000 := by
    apply fadd_pos_round (by decide) (by decide)
    have hmid : (Grid.value Format.binary32.n 0x4b800000 + Grid.value Format.binary32.n 0x3f800000) *
        2 ^ Format.binary32.q =
        Grid.value Format.binary32.n 0x4b800000 * 2 ^ Format.binary32.q +
        Grid.spacing Format.binary32.n 0x4b800000 * 2 ^ Format.binary32.q / 2 := by
      change (0x800000 * 2 ^ 150 + 0x800000 * 2 ^ 126) * 2 ^ 149 =
        (0x800000 * 2 ^ 150) * 2 ^ 149 + 2 ^ 150 * 2 ^ 149 / 2
      rw [Nat.add_mul]
    rw [hmid]
    apply round_tie_to_even_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide) (by decide) (by decide)
    change 2 * ((0x800000 * 2 ^ 150) * 2 ^ 149 + 2 ^ 150 * 2 ^ 149 / 2) =
      2 ^ 149 * (0x800000 * 2 ^ 150) + 2 ^ 149 * (0x800001 * 2 ^ 150)
    have hdiv : 2 * (2 ^ 150 * 2 ^ 149 / 2) = 2 ^ 150 * 2 ^ 149 := by
      have hp150 : 2 ^ 150 = 2 * 2 ^ 149 := by rw [show (150 : Nat) = 1 + 149 by rfl, Nat.pow_add, Nat.pow_one]
      rw [hp150, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
    rw [Nat.mul_add, hdiv]
  have h11 : IEEE754.fadd .binary32 .rn qnan32 0x3f800000 0x3f800000 = 0x40000000 := by
    apply fadd_pos_round (by decide) (by decide)
    have hval : Grid.value Format.binary32.n 0x3f800000 + Grid.value Format.binary32.n 0x3f800000 =
        Grid.value Format.binary32.n 0x40000000 := by
      change 0x800000 * 2 ^ 126 + 0x800000 * 2 ^ 126 = 0x800000 * 2 ^ 127
      rw [show (127 : Nat) = 1 + 126 by rfl, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul]
    rw [hval]
    exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
  have hbig2 : IEEE754.fadd .binary32 .rn qnan32 0x4b800000 0x40000000 = 0x4b800001 := by
    apply fadd_pos_round (by decide) (by decide)
    have hval : Grid.value Format.binary32.n 0x4b800000 + Grid.value Format.binary32.n 0x40000000 =
        Grid.value Format.binary32.n 0x4b800001 := by
      change 0x800000 * 2 ^ 150 + 0x800000 * 2 ^ 127 = 0x800001 * 2 ^ 150
      have h1 : 0x800000 * 2 ^ 127 = 1 * 2 ^ 150 := by
        have h2 : (0x800000 : Nat) = 2 ^ 23 := rfl
        rw [h2, Nat.one_mul, ← Nat.pow_add]
      rw [h1, ← Nat.add_mul]
    rw [hval]
    exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [hbig1, hbig1]
  · rw [h11, hbig2]
  · rw [hbig1, hbig1, h11, hbig2]; decide

/-! ### Canonical 32-Lane Two-Pass `LayerNorm` & `GroupNorm` Specification -/

/-- Pass-1 lane step: accumulate `acc[k] = fadd(acc[k], x[k])` for one 32-float block. -/
def lnSumBlock32 (nan : Nat) (acc blk : List Nat) : List Nat :=
  (acc.zip blk).map fun p => IEEE754.fadd .binary32 .rn nan p.1 p.2

def lnSum32 (nan : Nat) (acc0 : List Nat) (blocks : List (List Nat)) : List Nat :=
  blocks.foldl (lnSumBlock32 nan) acc0

/-- Pass-2 lane step: accumulate `acc[k] = fma(x[k] - μ, x[k] - μ, acc[k])`. -/
def lnVarBlock32 (nan mu : Nat) (acc blk : List Nat) : List Nat :=
  (acc.zip blk).map fun p =>
    let d := IEEE754.fsub .binary32 .rn nan p.2 mu
    IEEE754.fma .binary32 .rn nan d d p.1

def lnVar32 (nan mu : Nat) (acc0 : List Nat) (blocks : List (List Nat)) : List Nat :=
  blocks.foldl (lnVarBlock32 nan mu) acc0

theorem lnSum32_append (nan : Nat) (acc0 : List Nat) (b1 b2 : List (List Nat)) :
    lnSum32 nan acc0 (b1 ++ b2) = lnSum32 nan (lnSum32 nan acc0 b1) b2 :=
  List.foldl_append

theorem lnVar32_append (nan mu : Nat) (acc0 : List Nat) (b1 b2 : List (List Nat)) :
    lnVar32 nan mu acc0 (b1 ++ b2) = lnVar32 nan mu (lnVar32 nan mu acc0 b1) b2 :=
  List.foldl_append

/-- Complete canonical 32-lane two-pass `LayerNorm` using an exact `rsqrt` oracle
(instantiated on hardware by our 0-ULP pure-FP32 `cr_rsqrtf` from `AsIf.RsqrtCR`!). -/
def layerNorm32Row (nan invD eps : Nat) (crRsqrt : Nat → Nat)
    (gamma beta : List (List Nat)) (blocks : List (List Nat)) : List (List Nat) :=
  let sumAcc := lnSum32 nan (List.replicate 32 0) blocks
  let sumTotal := RMSNorm.treeReduce32 .binary32 nan (fun i => sumAcc.getD i.val 0)
  let mu := IEEE754.fmul .binary32 .rn nan sumTotal invD
  let varAcc := lnVar32 nan mu (List.replicate 32 0) blocks
  let varTotal := RMSNorm.treeReduce32 .binary32 nan (fun i => varAcc.getD i.val 0)
  let varEps := IEEE754.fma .binary32 .rn nan varTotal invD eps
  let invStd := crRsqrt varEps
  ((blocks.zip gamma).zip beta).map fun ((xb, gb), bb) =>
    ((xb.zip gb).zip bb).map fun ((x, g), b) =>
      let d := IEEE754.fsub .binary32 .rn nan x mu
      let norm := IEEE754.fmul .binary32 .rn nan d invStd
      IEEE754.fadd .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan norm g) b

def layerNormBatch (nan invD eps : Nat) (crRsqrt : Nat → Nat)
    (gamma beta : List (List Nat)) (rows : List (List (List Nat))) : List (List (List Nat)) :=
  rows.map (layerNorm32Row nan invD eps crRsqrt gamma beta)

/-- **Batch-Size Invariance of Canonical 32-Lane `LayerNorm` (`layerNormBatch_invariant`)**:
Evaluating any row `rows[i]` inside a batch of size `B` produces **BIT-FOR-BIT IDENTICAL**
outputs to evaluating `rows[i]` alone (`B = 1`). -/
theorem layerNormBatch_invariant (nan invD eps : Nat) (crRsqrt : Nat → Nat)
    (gamma beta : List (List Nat)) (rows : List (List (List Nat))) (i : Nat) (hi : i < rows.length) :
    (layerNormBatch nan invD eps crRsqrt gamma beta rows)[i]'(by simp [layerNormBatch, hi]) =
      layerNorm32Row nan invD eps crRsqrt gamma beta (rows[i]'hi) := by
  simp [layerNormBatch]

/-- **Canonical `GroupNorm`**: applies `layerNorm32Row` independently to each of `G` channel
groups `(blocks_g, gamma_g, beta_g)` across `(C / G) * H * W`. -/
def groupNorm32 (nan invGroupD eps : Nat) (crRsqrt : Nat → Nat)
    (groups : List (List (List Nat) × List (List Nat) × List (List Nat))) :
    List (List (List Nat)) :=
  groups.map fun (xb, gb, bb) => layerNorm32Row nan invGroupD eps crRsqrt gb bb xb

/-- **Group-Shard Independence of `GroupNorm` (`groupNorm_group_independent`)**:
Partitioning the `G` groups across arbitrary CPU threads or GPU workgroups preserves
**EVERY OUTPUT BIT** across the entire tensor! -/
theorem groupNorm_group_independent (nan invGroupD eps : Nat) (crRsqrt : Nat → Nat)
    (g1 g2 : List (List (List Nat) × List (List Nat) × List (List Nat))) :
    groupNorm32 nan invGroupD eps crRsqrt (g1 ++ g2) =
      groupNorm32 nan invGroupD eps crRsqrt g1 ++ groupNorm32 nan invGroupD eps crRsqrt g2 :=
  List.map_append

end AsIf.LayerNorm
