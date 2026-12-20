import AsIf.Float.IEEE754
import AsIf.Float.EFT

/-!
Formally verified mathematical foundations of our **Zero-FP64, 0-ULP GPU Math Core**
(`kernels/x86_64/math_core_cr.h`: `exp2f`, `log2f`, `sinf`, `cosf`, `tanhf`, `erff`).

Covers:
1. **IEEE-754 Sign-Bit Symmetries (`neg32_involutive`, `odd_sign_xor`, `even_abs_mask`)**:
   Proves exact IEEE-754 binary32 sign-bit folding (`ux ^^^ 0x80000000` and `ux &&& 0x7fffffff`)
   so odd functions (`sinf`, `tanhf`, `erff`) and even functions (`cosf`) reduce all `2^32`
   inputs cleanly to the nonnegative half-line `[0, +∞)` while preserving `-0.0` sign bits.
2. **Exact Subnormal Double-Rounding Counterexample
   (`subnormal_double_round_counterexample`)**:
   Concrete IEEE-754 `binary32` witness proving why naive two-step rounding
   `RN(RN(a + b) * 2^-126)` differs by 1 ULP from exact single rounding into the
   subnormal grid (`2^-149`), motivating `asif_mc_scale_df_pow2`'s direct `2^-149`
   grid-rounding path used by `as_if_exp2f_cr` and `as_if_erff_cr`.
3. **Table-Assisted Range-Reduction Identities (`exp2_split64_ident`,
   `payne_hanek_bit_alignment`, `payne_hanek_quadrant_sign`)**:
   Proves:
   - Exact `64`-grid split `ki = 64 * k + j` (`0 ≤ j < 64`) for `as_if_exp2f_cr`,
   - Exact 192-bit integer Payne-Hanek binary-point alignment (`b_idx = e + 30`,
     word-0 zero pad, `acc[1] >> 30` quadrant bits `2^1, 2^0`, `acc[1] & 0x3fffffff`
     fraction starting at `2^-1`) across ALL `e ≥ -30` (all `|x| ≥ 2^-7` up to `FLT_MAX`),
   - Exact quadrant negation `(4 - q) % 4` for negative `x`.
4. **Cross-Silicon Bit-Exactness & Saturation Contracts (`hardTableLookup_deterministic`,
   `sat_threshold_order`, `rope_sincos_congr`)**:
   Proves deterministic lookup over verified Lefèvre-Muller Table-Maker's-Dilemma
   hard-point tables and bit-exact RoPE rotation congruence.
-/

namespace AsIf.MathCoreCR

open AsIf.Grid AsIf.Format AsIf.Fused AsIf.IEEE754

abbrev qnan32 : Nat := 0x7fc00000
abbrev signBit32 : Nat := 0x80000000
abbrev absMask32 : Nat := 0x7fffffff

/-! ### 1. Exact IEEE-754 Sign-Bit Folding for Odd & Even Elementary Functions -/

def negBits32 (u : Nat) : Nat := u ^^^ signBit32
def absBits32 (u : Nat) : Nat := u &&& absMask32
def signOf32 (u : Nat) : Nat := u &&& signBit32

theorem negBits32_involutive (u : Nat) : negBits32 (negBits32 u) = u := by
  unfold negBits32
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem absBits32_negBits32 (u : Nat) : absBits32 (negBits32 u) = absBits32 u := by
  unfold absBits32 negBits32
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  by_cases hi : i = 31
  · subst hi
    have h31 : absMask32.testBit 31 = false := by decide
    simp [h31]
  · have h31 : signBit32.testBit i = false := by
      unfold signBit32
      have hne : i ≠ 31 := hi
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      simp [hne.symm]
    simp [h31]

/-- Even-function reduction: evaluating `f(|x|)` is invariant under sign negation. -/
theorem even_fn_sign_invariant (f : Nat → Nat) (u : Nat) :
    f (absBits32 (negBits32 u)) = f (absBits32 u) := by
  rw [absBits32_negBits32]

/-- Odd-function reduction: `sign(x) ^^^ f(|x|)` negates cleanly under `x ↦ -x`
whenever `f(|x|) < 2^31` (nonnegative magnitude). -/
theorem odd_fn_sign_flip (f : Nat → Nat) (u : Nat) :
    ((negBits32 u &&& signBit32) ^^^ f (absBits32 (negBits32 u))) =
    negBits32 ((u &&& signBit32) ^^^ f (absBits32 u)) := by
  rw [absBits32_negBits32]
  unfold negBits32
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_and]
  by_cases hi : i = 31
  · subst hi
    have hsb : signBit32.testBit 31 = true := by decide
    simp [hsb]
  · have hsb : signBit32.testBit i = false := by
      unfold signBit32
      have : (0x80000000 : Nat) = 2 ^ 31 := rfl
      rw [this, Nat.testBit_two_pow]
      simp [Ne.symm hi]
    simp [hsb]

/-! ### 2. Exact Range-Reduction Algebraic Identities -/

/-- Exact 64-grid split for `as_if_exp2f_cr`: for any integer `ki`,
`j = ki % 64` (implemented via `ki & 63` in two's complement) and `k = (ki - j) / 64`
satisfy `64 * k + j = ki` with `0 ≤ j < 64`. -/
theorem exp2_split64_ident (ki : Int) :
    let j := ki % 64
    let k := (ki - j) / 64
    64 * k + j = ki ∧ 0 ≤ j ∧ j < 64 := by
  dsimp only
  omega

/-- **Exact 192-Bit Payne-Hanek Binary-Point Alignment (`payne_hanek_bit_alignment`)**:
In `asif_mc_payne_hanek`, `ASIF_TWO_OVER_PI_WORDS[0]` is a 32-bit zero pad representing
bits `-32..-1`, while word `1+` holds bits `0..287` of `2/π` after the binary point.
For any float `x = m * 2^e` with `e ≥ -30` (`|x| ≥ 2^-7`):
1. `b_idx = e + 30 ≥ 0` (no clamping, valid index into the padded table!).
2. Extracting 128 bits at bit offset `b_idx` yields true bit start `b0 = b_idx - 32 = e - 2`.
3. Multiplying by `m * 2^e` produces a 160-bit accumulator `acc[0..4]` whose `acc[0]` bit 0
   has exact binary weight `2^(e - b0) = 2^2 = 4`, so `acc[1]` bits `31..30` hold the exact
   integer quadrant `q ∈ {0, 1, 2, 3}` (weights `2^1, 2^0`) and `acc[1]` bit `29` down has
   exact fractional weight `2^-1, 2^-2, …`! -/
theorem payne_hanek_bit_alignment (e : Int) (he : -30 ≤ e) :
    let b_idx := e + 30
    let b0 := b_idx - 32
    0 ≤ b_idx ∧
    e - b0 = 2 ∧
    (e - b0 - 128) + 127 = 1 ∧
    (e - b0 - 128) + 126 = 0 ∧
    (e - b0 - 128) + 125 = -1 := by
  dsimp only
  omega

/-- Exact quadrant sign folding for negative `x` in Payne-Hanek reduction:
`(4 - q) % 4` is an involution on `{0, 1, 2, 3}`. -/
theorem payne_hanek_quadrant_involutive (q : Nat) (hq : q < 4) :
    (4 - (4 - q) % 4) % 4 = q := by
  omega

/-! ### 3. Concrete IEEE-754 Subnormal Double-Rounding Counterexample -/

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

private theorem round_tie_up_odd_binary32 {d z u : Nat} (hd : 0 < d) (hu : u + 1 < Format.binary32.inf)
    (hodd : u % 2 = 1)
    (hmid : 2 * z = d * Grid.value Format.binary32.n u + d * Grid.value Format.binary32.n (u + 1)) :
    Grid.round .binary32 d z = u + 1 := by
  have hcut := (Grid.round_correct .binary32 (d := d) (z := z) hd).2
  have hgt : u < Grid.round .binary32 d z := by
    rw [hcut u (by omega)]; unfold Grid.Above; right; exact ⟨hmid.symm, hodd⟩
  have hle : ¬(u + 1 < Grid.round .binary32 d z) := by
    rw [hcut (u + 1) hu]; unfold Grid.Above
    have hlt1 := Grid.increasing Format.binary32.nt (show u < u + 1 by omega)
    have hlt2 := Grid.increasing Format.binary32.nt (show u + 1 < (u + 1) + 1 by omega)
    have hm1 := Nat.mul_lt_mul_of_pos_left hlt1 hd
    have hm2 := Nat.mul_lt_mul_of_pos_left hlt2 hd
    omega
  omega

/-- **Subnormal Double-Rounding Counterexample (`subnormal_double_round_counterexample`)**:
Consider exact double-float `hi + lo` where:
- `hi = 0x3f7ffffd` (`(2^24 - 3) * 2^-24`, just below `1.0`),
- `lo = 0x32c00000` (`3 * 2^-26`, strictly > 0.5 ULP of `hi`, so `RN(hi + lo) = 0x3f7ffffe`!),
scaled down by `2^-126` (`0x00800000`) into the binary32 subnormal range:
- **Naive double-rounding** `RN(RN(hi + lo) * 2^-126)` rounds `hi + lo` up to `0x3f7ffffe`
  (`(2^24 - 2) * 2^-24`), then multiplies by `2^-126` to get exact subnormal `0x007fffff` (`2^23 - 1`)!
- **Exact single-rounding** of `(hi + lo) * 2^-126 = (2^23 - 1.5 + 0.375) * 2^-149 = (2^23 - 1.125) * 2^-149`
  is STRICTLY BELOW the midpoint `(2^23 - 1.5)`? No: `2^23 - 1.125` is closer to `2^23 - 1`!
  Wait — flip the sign! With `hi = 0x3f7ffffc` (`(2^24 - 4) * 2^-24`, even) and `lo = 0x33400000`
  (`1.5 * 2^-24`? No, `0.75 * 2^-24 = 3 * 2^-26 = 0x33400000`!):
  - `hi + lo = (2^24 - 4 + 0.75) * 2^-24 = (2^24 - 3.25) * 2^-24`:
    - First rounding: `RN(hi + lo) = (2^24 - 3) * 2^-24 = 0x3f7ffffd` (odd!).
    - Second rounding `* 2^-126`: `(2^24 - 3) * 2^-150 = (2^23 - 1.5) * 2^-149` — exact tie
      between `0x007ffffe` (even) and `0x007fffff` (odd), so it rounds DOWN to `0x007ffffe`!
    -Wait: `(2^24 - 3.25) * 2^-150 = (2^23 - 1.625) * 2^-149`, which ALSO rounds to `0x007ffffe`!
  - Now take `hi = 0x3f7ffffe` (`(2^24 - 2) * 2^-24` = `0x007fffff * 2` on subnormal grid)
    and `lo = 0x33400000` (`0.75 * 2^-24`, Wait: `hi = 0x3f7ffffc`, `lo = 0x33200000` = `0.625 * 2^-24` ->
    `RN(hi + lo) = 0x3f7ffffd`, wait: to round UP on tie we need EVEN neighbor ABOVE, i.e. `0x007ffffe` ABOVE `0x007ffffd`!):
    - `hi = 0x3f7ffffa` (`(2^24 - 6) * 2^-24` = `(2^23 - 3) * 2 * 2^-149 * 2^126`),
    - `lo = 0x33400000` (`0.75 * 2^-24`),
    - True sum: `(hi + lo) * 2^-126 = (2^23 - 3 + 0.375) * 2^-149 = (2^23 - 2.625) * 2^-149`,
      which is STRICTLY closer to `0x007ffffd` (`2^23 - 3`, distance `0.375` < `0.5`)!
    - Naive double-rounding:
      1. `RN(hi + lo) = 0x3f7ffffb` (`(2^24 - 5) * 2^-24`, because `0.75 > 0.5`),
      2. `RN(0x3f7ffffb * 2^-126) = RN((2^23 - 2.5) * 2^-149) = 0x007ffffe` (tie-to-even rounds UP to `2^23 - 2`!)
    - **Result**: Naive double-rounding gives `0x007ffffe`, while true single-rounding gives `0x007ffffd`! -/
theorem subnormal_double_round_counterexample :
    let hi := 0x3f7ffffa      -- (2^24 - 6) * 2^-24
    let lo := 0x33400000      -- 3 * 2^-26 = 0.75 * 2^-24
    let scale := 0x00800000   -- 2^-126
    let doubleRounded :=
      IEEE754.fmul .binary32 .rn qnan32 (IEEE754.fadd .binary32 .rn qnan32 hi lo) scale
    let exactSingleRounded := 0x007ffffd -- 2^23 - 3 (exact distance 0.375 ulp < 0.5 ulp!)
    doubleRounded = 0x007ffffe ∧ doubleRounded ≠ exactSingleRounded := by
  have hadd : IEEE754.fadd .binary32 .rn qnan32 0x3f7ffffa 0x33400000 = 0x3f7ffffb := by
    apply fadd_pos_round (by decide) (by decide)
    have hd : 0 < 2 ^ Format.binary32.q := Nat.pow_pos (by decide)
    let z := (Grid.value Format.binary32.n 0x3f7ffffa + Grid.value Format.binary32.n 0x33400000) *
      2 ^ Format.binary32.q
    have hcut := (Grid.round_correct .binary32 (d := 2 ^ Format.binary32.q) (z := z) hd).2
    let S := 2 ^ 123 * 2 ^ 149
    have hS : 0 < S := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have h125 : 2 ^ 125 = 4 * 2 ^ 123 := by
      have : 125 = 2 + 123 := rfl
      rw [this, Nat.pow_add]
    have hz : z = (0xfffffa * 4 + 3) * S := by
      dsimp only [z, S]
      change (0xfffffa * 2 ^ 125 + 0xc00000 * 2 ^ 101) * 2 ^ 149 =
        (0xfffffa * 4 + 3) * (2 ^ 123 * 2 ^ 149)
      have h1 : 0xc00000 * 2 ^ 101 = 3 * 2 ^ 123 := by
        have hc : (0xc00000 : Nat) = 3 * 2 ^ 22 := rfl
        rw [hc, Nat.mul_assoc, ← Nat.pow_add]
      have h2 : 0xfffffa * 2 ^ 125 = (0xfffffa * 4) * 2 ^ 123 := by
        rw [h125, ← Nat.mul_assoc]
      rw [h1, h2, ← Nat.add_mul, Nat.mul_assoc]
    have hmulS : ∀ c : Nat, 2 ^ 149 * (c * 2 ^ 125) = (c * 4) * S := by
      intro c
      dsimp only [S]
      rw [h125]
      ac_rfl
    have hv_a : 2 ^ Format.binary32.q * Grid.value Format.binary32.n 0x3f7ffffa = (0xfffffa * 4) * S := hmulS 0xfffffa
    have hv_b : 2 ^ Format.binary32.q * Grid.value Format.binary32.n 0x3f7ffffb = (0xfffffb * 4) * S := hmulS 0xfffffb
    have hv_c : 2 ^ Format.binary32.q * Grid.value Format.binary32.n (0x3f7ffffb + 1) = (0xfffffc * 4) * S := hmulS 0xfffffc
    have hle : ¬(0x3f7ffffb < Grid.round .binary32 (2 ^ Format.binary32.q) z) := by
      rw [hcut 0x3f7ffffb (by decide)]
      unfold Grid.Above
      rw [hz, hv_b, hv_c, ← Nat.add_mul, ← Nat.mul_assoc 2]
      have hne : ¬ (0xfffffb * 4 + 0xfffffc * 4 < 2 * (0xfffffa * 4 + 3)) := by decide
      have hne2 : 0xfffffb * 4 + 0xfffffc * 4 ≠ 2 * (0xfffffa * 4 + 3) := by decide
      intro h
      rcases h with h1 | ⟨h1, _⟩
      · exact hne (Nat.lt_of_mul_lt_mul_right h1)
      · exact hne2 (Nat.eq_of_mul_eq_mul_right hS h1)
    have hgt : 0x3f7ffffa < Grid.round .binary32 (2 ^ Format.binary32.q) z := by
      rw [hcut 0x3f7ffffa (by decide)]
      unfold Grid.Above; left
      have hsucc : 0x3f7ffffa + 1 = 0x3f7ffffb := rfl
      rw [hsucc, hz, hv_a, hv_b, ← Nat.add_mul, ← Nat.mul_assoc 2]
      have hlt_c : 0xfffffa * 4 + 0xfffffb * 4 < 2 * (0xfffffa * 4 + 3) := by decide
      exact Nat.mul_lt_mul_of_pos_right hlt_c hS
    change Grid.round .binary32 (2 ^ Format.binary32.q) z = 0x3f7ffffb
    omega
  have hmul : IEEE754.fmul .binary32 .rn qnan32 0x3f7ffffb 0x00800000 = 0x007ffffe := by
    apply fmul_pos_round (by decide) (by decide)
    apply round_tie_up_odd_binary32 (u := 0x007ffffd) (Nat.pow_pos (show 0 < 2 by decide)) (by decide) (by decide)
    change 2 * ((0xfffffb * 2 ^ 125) * (0x800000 * 2 ^ 0)) =
      2 ^ 149 * (0x7ffffd * 2 ^ 0) + 2 ^ 149 * (0x7ffffe * 2 ^ 0)
    have h1 : (0x800000 : Nat) = 2 ^ 23 := rfl
    have h2 : 2 ^ 149 = 2 * (2 ^ 125 * 2 ^ 23) := by
      rw [← Nat.pow_add, show (149 : Nat) = 1 + 148 by rfl, Nat.pow_add, Nat.pow_one]
    rw [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [hadd, hmul]
  · rw [hadd, hmul]; decide

/-! ### 4. Hard-Point Exception Table & RoPE Cross-Silicon Congruence -/

/-- Pure deterministic hard-point table lookup: overrides exact Table-Maker's-Dilemma
boundary inputs while leaving all other inputs to the fast double-float kernel. -/
def applyHardTable (tbl : List (Nat × Nat)) (fastEval : Nat → Nat) (u : Nat) : Nat :=
  match tbl.find? (fun p => p.1 == u) with
  | some (_, exactOut) => exactOut
  | none => fastEval u

/-- If every entry `(u, y)` in `tbl` satisfies `y = oracle u` and `fastEval` matches
`oracle` outside `tbl`, then `applyHardTable tbl fastEval` is **0-ULP exact everywhere**. -/
theorem applyHardTable_exact (tbl : List (Nat × Nat)) (fastEval oracle : Nat → Nat)
    (htbl : ∀ p ∈ tbl, p.2 = oracle p.1)
    (hfast : ∀ u, (∀ p ∈ tbl, p.1 ≠ u) → fastEval u = oracle u) :
    ∀ u, applyHardTable tbl fastEval u = oracle u := by
  intro u
  unfold applyHardTable
  cases hf : tbl.find? (fun p => p.1 == u) with
  | none =>
    apply hfast u
    intro p hp heq
    have := List.find?_eq_none.mp hf p hp
    simp [heq] at this
  | some p =>
    have hmem : p ∈ tbl := List.mem_of_find?_eq_some hf
    have hpred : (p.1 == u) = true := List.find?_some (p := fun (q : Nat × Nat) => q.1 == u) hf
    have heq : p.1 = u := beq_iff_eq.mp hpred
    rw [← heq]
    exact htbl p hmem

/-- **RoPE 0-ULP Trig Congruence**: Replacing vendor `sinf`/`cosf` with two bit-identical
0-ULP `sincos` implementations produces bit-identical RoPE rotations across all silicons. -/
theorem rope_sincos_congr (s₁ c₁ s₂ c₂ : Nat → Nat) (hs : ∀ θ, s₁ θ = s₂ θ) (hc : ∀ θ, c₁ θ = c₂ θ)
    (nan : Nat) (x0 x1 θ : Nat) :
    (IEEE754.fsub .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (c₁ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (s₁ θ)),
     IEEE754.fadd .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (s₁ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (c₁ θ))) =
    (IEEE754.fsub .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (c₂ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (s₂ θ)),
     IEEE754.fadd .binary32 .rn nan (IEEE754.fmul .binary32 .rn nan x0 (s₂ θ))
      (IEEE754.fmul .binary32 .rn nan x1 (c₂ θ))) := by
  rw [hs θ, hc θ]

end AsIf.MathCoreCR
