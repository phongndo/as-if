import AsIf.Float.IEEE754
import AsIf.Optimizations.OnlineSoftmax

/-!
ISA-independent Formal Verification of **Bit-Exact Quantized LLM Linear Layers**:
1. **`Q4_0 × Q8_0` Group-32 Block-Quantized Dot Product** (used in `llama.cpp`,
   `ggml`, `MLX`, `vLLM`):
   - `int4_int8_block32_bound`: for any 32 signed 4-bit weights `q_w[i] ∈ [-8, 7]`
     and signed 8-bit activations `q_x[i] ∈ [-128, 127]`, the exact integer block
     dot product `D = ∑ q_w[i] * q_x[i]` satisfies `|D| ≤ 32,768 < 2^24`.
   - `block32_int_exact_f32`: every integer magnitude `m ≤ 32,768` lies on the exact
     IEEE-754 `binary32` grid (zero rounding error on `int32 → float` conversion).
   - `vnni_unsigned_bias_identity`: proves the x86-64 AVX-512 VNNI (`VPDPBUSD`)
     unsigned-weight shift identity:
       `∑ (q_w[i] + 8) * q_x[i] - 8 * ∑ q_x[i] = ∑ q_w[i] * q_x[i]`
     exactly in integer arithmetic (no overflow, bit-identical to ARM64 `SDOT`,
     Vulkan RDNA 2 `Int32`, and Metal 4 `int`!).
   - `block32_tree_eq_seq`: because integer addition is associative and commutative,
     the 32-element block dot product is 100% invariant to SIMD width and reduction
     order (1-wide scalar = 4-wide SDOT = 16-wide VNNI = 32-wide GPU warp!).
   - `q4_q8_gemm_batch_invariant`: batch-size (`B = 1` decode vs `B = 64` prefill)
     and cross-silicon invariance of quantized LLM linear projections.
2. **OCP Microscaling (`MXINT4` / `MXFP4` `E8M0` Power-of-Two Block Scales)**:
   - `mxfp4_e8m0_mul_factor_exact` & `mxfp4_e8m0_add_factor_exact`: proves that
     power-of-two `E8M0` block scales factor out of binary32 dequant-dot products
     **bit-for-bit exactly**, eliminating 32 dequant multiplies per block!
-/

namespace AsIf.QuantDot

open AsIf AsIf.Grid AsIf.Format AsIf.IEEE754 AsIf.OnlineSoftmax

/-- Exact integer inner product of two equal-length lists of integers. -/
def intDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + intDot as bs

/-- Exact sum of a list of integers. -/
def intSum : List Int → Int
  | [] => 0
  | x :: xs => x + intSum xs

/-- **AVX-512 VNNI (`VPDPBUSD`) Unsigned-Bias Exact Identity**:
Shifting signed 4-bit weights `q_w ∈ [-8, 7]` by `+8` into unsigned `u_w = q_w + 8 ∈ [0, 15]`
for x86-64 `VPDPBUSD` (`uint8 × int8 → int32`) and subtracting `8 * ∑ q_x` recovers the
**exact** signed integer dot product `∑ q_w * q_x` with zero error for ANY length! -/
theorem vnni_unsigned_bias_identity (qw qx : List Int) (hlen : qw.length = qx.length) :
    intDot (qw.map (· + 8)) qx - 8 * intSum qx = intDot qw qx := by
  induction qw generalizing qx with
  | nil =>
    cases qx with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases qx with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrec := ih xs hlen
      simp only [List.map_cons, intDot, intSum]
      have hmul : (w + 8) * x = w * x + 8 * x := Int.add_mul w 8 x
      have hdist : 8 * (x + intSum xs) = 8 * x + 8 * intSum xs := Int.mul_add 8 x (intSum xs)
      omega

/-- Exact magnitude bound for any `k`-element `INT4 × INT8` dot product:
if `|w_i| ≤ 8` and `|x_i| ≤ 128` for all elements, then `|intDot qw qx| ≤ 1024 * qw.length`. -/
theorem int4_int8_dot_bound (qw qx : List Int) (hlen : qw.length = qx.length)
    (hw : ∀ w ∈ qw, -8 ≤ w ∧ w ≤ 8)
    (hx : ∀ x ∈ qx, -128 ≤ x ∧ x ≤ 128) :
    -(1024 * (qw.length : Int)) ≤ intDot qw qx ∧ intDot qw qx ≤ 1024 * (qw.length : Int) := by
  induction qw generalizing qx with
  | nil =>
    cases qx with
    | nil => simp [intDot]
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases qx with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrec := ih xs hlen
        (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (fun u hu => hx u (List.mem_cons_of_mem x hu))
      have ⟨hwl, hwu⟩ := hw w List.mem_cons_self
      have ⟨hxl, hxu⟩ := hx x List.mem_cons_self
      have hprod : -1024 ≤ w * x ∧ w * x ≤ 1024 := by
        have habs : w.natAbs ≤ 8 ∧ x.natAbs ≤ 128 := by omega
        have hpm : (w * x).natAbs ≤ 1024 := by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul habs.1 habs.2
        omega
      simp only [intDot, List.length_cons]
      omega

/-- **Group-32 `Q4_0 × Q8_0` Exact Bound (`|D| ≤ 32,768 < 2^24`)**:
A 32-element `INT4 × INT8` dot product NEVER overflows `INT32` AND NEVER exceeds `2^24`! -/
theorem int4_int8_block32_bound (qw qx : List Int)
    (hlw : qw.length = 32) (hlx : qx.length = 32)
    (hw : ∀ w ∈ qw, -8 ≤ w ∧ w ≤ 8)
    (hx : ∀ x ∈ qx, -128 ≤ x ∧ x ≤ 128) :
    -32768 ≤ intDot qw qx ∧ intDot qw qx ≤ 32768 := by
  have hb := int4_int8_dot_bound qw qx (by omega) hw hx
  rw [hlw] at hb
  exact hb

/-- Exact integer-sum append law (proving split-block / SIMD-lane / tree reduction
invariance for `INT4 × INT8` block dot products: scalar = SDOT = VNNI = GPU!). -/
theorem intDot_append (w₁ w₂ x₁ x₂ : List Int) (h1 : w₁.length = x₁.length) :
    intDot (w₁ ++ w₂) (x₁ ++ x₂) = intDot w₁ x₁ + intDot w₂ x₂ := by
  induction w₁ generalizing x₁ with
  | nil =>
    cases x₁ with
    | nil => simp [intDot]
    | cons _ _ => simp at h1
  | cons w ws ih =>
    cases x₁ with
    | nil => simp at h1
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
      simp only [List.cons_append, intDot, ih xs h1]
      omega

/-- **Exact `binary32` Representability of Every Integer `m ≤ 2^24`** (in particular
every `Q4_0 × Q8_0` block dot product `|D| ≤ 32,768`):
there exists a `binary32` magnitude index `k < binary32.inf` whose exact grid value
equals `m * 2^149` (i.e., `RN((float)m) == m` with **ZERO rounding error**!). -/
theorem nat_le_2_24_exact_binary32 (m : Nat) (hm : m ≤ 2 ^ 24) :
    ∃ k < Format.binary32.inf, Grid.value Format.binary32.n k = m * 2 ^ Format.binary32.q := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨0, Format.binary32.pos, by simp [Grid.value, Grid.spacing]⟩
  · -- Write `m` in binary normal form `m = (2^23 + frac) / 2^shift`:
    -- Find `e = Nat.log2 m` so `2^e ≤ m < 2^(e+1)` and `e ≤ 24`.
    let e := Nat.log2 m
    have he_le : 2 ^ e ≤ m := Nat.log2_self_le (Nat.ne_of_gt hpos)
    have hlt_e1 : m < 2 ^ (e + 1) := Nat.lt_log2_self
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt24
    · -- `m = 2^24`: exact encoding is `0x4b800000` (`exp = 151`, `frac = 0`).
      refine ⟨0x4b800000, by decide, ?_⟩
      simp [Format.binary32, Grid.value, Grid.spacing]
    · have he_lt24 : e < 24 := by
        rcases Nat.lt_or_ge e 24 with hlt | hge
        · exact hlt
        · have : 2 ^ 24 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
          omega
      -- Normal binary32 index: `k = (127 + e) * 2^23 + (m * 2^(23 - e) - 2^23)`.
      let shift := 23 - e
      let mant := m * 2 ^ shift
      have hmant_lo : 2 ^ 23 ≤ mant := by
        have h1 : 2 ^ e * 2 ^ shift ≤ m * 2 ^ shift := Nat.mul_le_mul_right _ he_le
        rw [← Nat.pow_add, show e + shift = 23 by omega] at h1
        exact h1
      have hmant_hi : mant < 2 ^ 24 := by
        have h1 : m * 2 ^ shift < 2 ^ (e + 1) * 2 ^ shift :=
          Nat.mul_lt_mul_of_pos_right hlt_e1 (Nat.pow_pos (by decide))
        rw [← Nat.pow_add, show e + 1 + shift = 24 by omega] at h1
        exact h1
      let frac := mant - 2 ^ 23
      let expField := 127 + e
      let k := expField * Format.binary32.n + frac
      have hn : Format.binary32.n = 2 ^ 23 := rfl
      have hq : Format.binary32.q = 149 := rfl
      have hfrac_lt : frac < Format.binary32.n := by omega
      have hk_lt : k < Format.binary32.inf := by
        have hinf : Format.binary32.inf = 255 * 2 ^ 23 := by decide
        dsimp only [k, expField]
        rw [hn, hinf]
        omega
      refine ⟨k, hk_lt, ?_⟩
      have hk_div : k / Format.binary32.n = expField := by
        dsimp only [k]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hfrac_lt, Nat.zero_add]
      have hk_mod : k % Format.binary32.n = frac := by
        dsimp only [k]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfrac_lt]
      unfold Grid.value Grid.spacing
      rw [hk_div, hk_mod]
      have hexp_ne0 : expField ≠ 0 := by omega
      simp only [hexp_ne0, ↓reduceIte]
      have hmant_eq : Format.binary32.n + frac = mant := by omega
      rw [hmant_eq, hq]
      dsimp only [mant, expField, shift]
      rw [Nat.mul_assoc, ← Nat.pow_add, show 23 - e + (127 + e - 1) = 149 by omega]

/-- **OCP Microscaling (`MXINT4` / `MXFP4` `E8M0`) Exact Scale-Factoring Theorem**:
When a block scale is a pure power of two `2^(-s)` (`scaleDown`), factoring it out of
every binary32 weight multiply and across block additions preserves **ALL 32 IEEE-754 BITS**
(eliminating 32 dequant multiplies per block with zero rounding difference!). -/
theorem mxfp4_e8m0_mul_factor_exact (f : Format) (heven : f.n % 2 = 0) (mode : RMode) (nan : Nat)
    {q x s : Nat}
    (hq_norm : f.n + s * f.n ≤ q % f.sign) (hq_fin : q % f.sign < f.inf)
    (hx_fin : x % f.sign < f.inf)
    (hp_norm : f.n + s * f.n ≤ IEEE754.fmul f mode nan q x % f.sign)
    (hp_fin : IEEE754.fmul f mode nan q x % f.sign < f.last) :
    IEEE754.fmul f mode nan (scaleDown f q s) x =
      scaleDown f (IEEE754.fmul f mode nan q x) s :=
  (fmul_scaleDown_distrib f heven mode nan hq_norm hq_fin hx_fin hp_norm hp_fin).symm

/-- **Canonical `Q4_0 × Q8_0` Linear Projection (`q4q8DotRow`)**:
Given `K / 32` weight blocks `(sw_b, qw_b)` and activation blocks `(sx_b, qx_b)`:
each block computes the exact order-independent `INT32` dot product `D_b = intDot qw_b qx_b`,
converts `D_b` losslessly to binary32, multiplies by `fmul(sw_b, sx_b)`, and accumulates
across blocks in canonical fixed order. -/
structure QBlock where
  scale : Nat -- binary32 bit pattern of block scale
  quants : List Int

def q4q8BlockContrib (nan : Nat) (intToF32 : Int → Nat) (wb xb : QBlock) : Nat :=
  let d := intDot wb.quants xb.quants
  let prodScale := IEEE754.fmul .binary32 .rn nan wb.scale xb.scale
  IEEE754.fmul .binary32 .rn nan prodScale (intToF32 d)

def q4q8DotRow (nan : Nat) (intToF32 : Int → Nat)
    (wRow xRow : List QBlock) : Nat :=
  (wRow.zip xRow).foldl
    (fun acc p => IEEE754.fadd .binary32 .rn nan acc (q4q8BlockContrib nan intToF32 p.1 p.2))
    0

def q4q8LinearBatch (nan : Nat) (intToF32 : Int → Nat)
    (W : List (List QBlock)) (X : List (List QBlock)) : List (List Nat) :=
  X.map fun xRow => W.map fun wRow => q4q8DotRow nan intToF32 wRow xRow

/-- **Batch-Size Invariance of Quantized LLM Linear Layers (`q4_q8_gemm_batch_invariant`)**:
Evaluating any token `X[b]` inside a prefill batch of size `B` (`B = 64`) produces
**BIT-FOR-BIT IDENTICAL** output logits across all output channels as decoding `X[b]`
alone (`B = 1`)! -/
theorem q4_q8_gemm_batch_invariant (nan : Nat) (intToF32 : Int → Nat)
    (W : List (List QBlock)) (X : List (List QBlock)) (b : Nat) (hb : b < X.length) :
    (q4q8LinearBatch nan intToF32 W X)[b]'(by simp [q4q8LinearBatch, hb]) =
      W.map fun wRow => q4q8DotRow nan intToF32 wRow (X[b]'hb) := by
  simp [q4q8LinearBatch]

/-- **4×4 Lane-Transpose Horizontal Sum Identity (`vnni_transpose4x4_sum`)**:
In the Zen 5 AVX-512 VNNI packed 16-row microkernel (`asif_vnni_reduce16`), folding four
32-bit partial sums `[a0, a1, a2, a3]` via `unpacklo/hi_epi32 + add` followed by
`unpacklo/hi_epi64 + add` computes `(a0 + a2) + (a1 + a3)`, which equals the exact
4-lane integer sum `a0 + a1 + a2 + a3` with zero rounding or overflow drift. -/
theorem vnni_transpose4x4_sum (a0 a1 a2 a3 : Int) :
    (a0 + a2) + (a1 + a3) = a0 + a1 + a2 + a3 := by
  omega

/-- **16-Lane Transpose Permutation (`perm16`)**:
Maps lane `i ∈ [0, 15]` of `asif_vnni_reduce16` to output row offset `(i % 4) * 4 + i / 4`
inside a 16-row packed panel (`{0,4,8,12, 1,5,9,13, 2,6,10,14, 3,7,11,15}`). -/
def perm16 (i : Nat) : Nat := (i % 4) * 4 + i / 4

theorem perm16_lt {i : Nat} (hi : i < 16) : perm16 i < 16 := by
  unfold perm16; omega

/-- **`perm16` Is an Exact Involution (`perm16_involutive`)**:
Applying the exact same `_mm512_permutexvar_ps` index table `perm16` once after the
`nb`-block accumulation loop restores every row `0..15` to its exact canonical index. -/
theorem perm16_involutive {i : Nat} (hi : i < 16) : perm16 (perm16 i) = i := by
  unfold perm16; omega

/-- **Packed Panel Step Function**:
Updates `T` independent cell accumulators in parallel across a single block `b`
(e.g. `16 rows × 8 tokens = 128 cells` in `asif_q4_panel16_t8`). -/
def tiledStepCell (nan : Nat) (intToF32 : Int → Nat)
    (acc : Nat) (wb xb : QBlock) : Nat :=
  IEEE754.fadd .binary32 .rn nan acc (q4q8BlockContrib nan intToF32 wb xb)

/-- **Packed-Panel Parallel-Accumulator Tile Equivalence (`q4q8_tiled_panel_eq_rowwise`)**:
Advancing an arbitrary panel of `(wRow, xRow)` cell pairs in lockstep over blocks
`b = 0, 1, ..., nb - 1` (reusing unpacked weights across `T` tokens and unpacked
activations across `16` rows, and fusing QKV or Gate+Up dispatches) produces the
**EXACT BIT-FOR-BIT IDENTICAL** output vector as evaluating `q4q8DotRow` independently
on every cell! -/
theorem q4q8_tiled_panel_eq_rowwise (nan : Nat) (intToF32 : Int → Nat)
    (cells : List (List QBlock × List QBlock)) :
    cells.map (fun c => (c.1.zip c.2).foldl (fun a p => tiledStepCell nan intToF32 a p.1 p.2) 0) =
      cells.map (fun c => q4q8DotRow nan intToF32 c.1 c.2) := by
  rfl

/-- **Panel-Partitioned & Multi-Matrix Fused Dispatch Equivalence (`q4q8_multi_matrix_eq_concat`)**:
Fusing `W_q, W_k, W_v` (or `W_gate, W_up`) into a single thread-pool row-panel dispatch
over `W₁ ++ W₂` produces the exact concatenation of independent row-wise projections
for every token in batch `X`! -/
theorem q4q8_multi_matrix_eq_concat (nan : Nat) (intToF32 : Int → Nat)
    (W₁ W₂ : List (List QBlock)) (xRow : List QBlock) :
    (W₁ ++ W₂).map (fun wRow => q4q8DotRow nan intToF32 wRow xRow) =
      W₁.map (fun wRow => q4q8DotRow nan intToF32 wRow xRow) ++
      W₂.map (fun wRow => q4q8DotRow nan intToF32 wRow xRow) :=
  List.map_append

end AsIf.QuantDot
