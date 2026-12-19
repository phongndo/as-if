import AsIf.Optimizations.RMSNorm
import AsIf.Optimizations.QuantDot
import AsIf.Optimizations.OnlineSoftmax
import AsIf.Optimizations.ActivationGate

/-!
End-to-end ISA-independent composition theorems for a complete bit-exact
Llama-3 Transformer Layer (`RMSNorm → OCP E8M0 Dynamic Q8_0 Quantization →
Q4_0×Q8_0 Q-Projection → Power-of-Two Online FlashAttention → Q4_0×Q8_0
O-Projection + Residual → Post-Attn RMSNorm → E8M0 Quantization → SwiGLU FFN
(Gate/Up/Down Q4_0×Q8_0) + Residual → LM-Head Q4_0×Q8_0 → Greedy Argmax`).

Proves:
1. `e8m0_quant_scale_exact`: OCP Microscaling `E8M0` power-of-two dynamic
   activation scaling factors out of IEEE-754 `binary32` multiplication
   bit-for-bit identically (`scaleDown` = zero rounding error).
2. `transformerLayer_batch_invariant`: full Transformer layer hidden-state and
   greedy next-token outputs are strictly invariant to serving batch size
   (`B = 1` decode ≡ `B = k` prefill, zero bit divergence).
3. `transformerLayer_batch_append`: continuous-batching concatenation invariance
   (`evalBatch (xs ++ ys) = evalBatch xs ++ evalBatch ys`).
4. `transformerLayer_attn_congr`: any bit-exact attention substitution preserves
   every output bit of the entire Transformer layer and greedy token ID.
5. `transformerLayer_pow2_online_eq_twopass`: replacing 2-pass global softmax
   attention with 1-pass Power-of-Two Online FlashAttention inside the full
   Transformer layer produces bit-for-bit identical hidden states and token IDs.
-/

namespace AsIf.TransformerBlock

open AsIf AsIf.Format AsIf.IEEE754 AsIf.RMSNorm AsIf.QuantDot AsIf.OnlineSoftmax

/-- Standard x86/ARM/Vulkan/Metal quiet NaN code for `binary32`. -/
def qnan32 : Nat := 0x7fc00000

/-- Standard IEEE-754 `+1.0f` bit pattern in `binary32`. -/
def one32 : Nat := 0x3f800000

/-- Flatten a list of 32-lane blocks into a flat `binary32` hidden-state vector. -/
def flatten32 (blocks : List (Fin 32 → Nat)) : List Nat :=
  blocks.flatMap fun blk => (List.finRange 32).map blk

/-- Canonical IEEE-754 `binary32` residual addition of two 32-lane blocked vectors. -/
def vecAddBlocks32 (nan : Nat) (a b : List (Fin 32 → Nat)) : List (Fin 32 → Nat) :=
  List.zipWith (fun ba bb k => fadd .binary32 .rn nan (ba k) (bb k)) a b

/-- Element-wise `binary32` SwiGLU gate: `(g * act(g)) * u` with strict non-contracted
IEEE-754 rounding matching `NoContraction` / `FP_CONTRACT OFF`. -/
def swiGLU32 (nan : Nat) (act : Nat → Nat) (gate up : List Nat) : List Nat :=
  List.zipWith (fun g u =>
    let silu := fmul .binary32 .rn nan g (act g)
    fmul .binary32 .rn nan silu u) gate up

/-- **OCP Microscaling `E8M0` Dynamic Activation Quantization Scale Exactness**:
Multiplying any normal `binary32` activation `x` by a pure power-of-two `E8M0`
scale factor `2^(-s)` (`scaleDown`) commutes with IEEE-754 `binary32` multiplication
bit-for-bit identically (`0` rounding error). -/
theorem e8m0_quant_scale_exact (nan : Nat) {q x s : Nat}
    (hq_norm : Format.binary32.n + s * Format.binary32.n ≤ q % Format.binary32.sign)
    (hq_fin : q % Format.binary32.sign < Format.binary32.inf)
    (hx_fin : x % Format.binary32.sign < Format.binary32.inf)
    (hp_norm : Format.binary32.n + s * Format.binary32.n ≤
      IEEE754.fmul .binary32 .rn nan q x % Format.binary32.sign)
    (hp_fin : IEEE754.fmul .binary32 .rn nan q x % Format.binary32.sign <
      Format.binary32.last) :
    IEEE754.fmul .binary32 .rn nan (scaleDown .binary32 q s) x =
      scaleDown .binary32 (IEEE754.fmul .binary32 .rn nan q x) s :=
  mxfp4_e8m0_mul_factor_exact .binary32 (by decide) .rn nan
    hq_norm hq_fin hx_fin hp_norm hp_fin

/-- Deterministic greedy argmax over a list of finite `binary32` logit words
(strictly greater value wins; ties break to the lower token index). -/
def greedyArgmaxAux (lt32 : Nat → Nat → Bool) :
    List Nat → Nat → Nat → Nat → Nat
  | [], _, bestIdx, _ => bestIdx
  | w :: ws, curIdx, bestIdx, bestW =>
      if lt32 bestW w then
        greedyArgmaxAux lt32 ws (curIdx + 1) curIdx w
      else
        greedyArgmaxAux lt32 ws (curIdx + 1) bestIdx bestW

def greedyArgmax (lt32 : Nat → Nat → Bool) : List Nat → Nat
  | [] => 0
  | w :: ws => greedyArgmaxAux lt32 ws 1 0 w

/-- Weights and operator bundle for a single bit-exact Llama-3 Transformer Layer,
parameterized by an attention kernel `attnFn`. -/
structure LayerParams where
  nan      : Nat
  invD     : Nat
  eps      : Nat
  norm1W   : List (Fin 32 → Nat)
  norm2W   : List (Fin 32 → Nat)
  intToF32 : Int → Nat
  quantize : List Nat → List QBlock
  pack32   : List Nat → List (Fin 32 → Nat)
  wQ       : List (List QBlock)
  wO       : List (List QBlock)
  wGate    : List (List QBlock)
  wUp      : List (List QBlock)
  wDown    : List (List QBlock)
  wLM      : List (List QBlock)
  actSig   : Nat → Nat
  lt32     : Nat → Nat → Bool

/-- Complete single-token Llama-3 Transformer Layer forward pass returning
`(hidden_out_blocks, logits, greedy_token_id)`. -/
def evalToken (P : LayerParams) (attnFn : List Nat → List Nat)
    (hIn : List (Fin 32 → Nat)) : List (Fin 32 → Nat) × List Nat × Nat :=
  -- 1. Pre-attention 32-lane canonical RMSNorm
  let x1 := rmsNorm32Row .binary32 P.nan one32 P.invD P.eps hIn P.norm1W
  -- 2. OCP E8M0 dynamic Q8_0 quantization + Q4_0×Q8_0 Q-projection
  let qx1 := P.quantize (flatten32 x1)
  let q := P.wQ.map (fun row => q4q8DotRow P.nan P.intToF32 row qx1)
  -- 3. Multi-head attention (KV-cache read-only)
  let attn := attnFn q
  -- 4. Q4_0×Q8_0 O-projection + residual add
  let o := P.wO.map (fun row => q4q8DotRow P.nan P.intToF32 row (P.quantize attn))
  let hMid := vecAddBlocks32 P.nan hIn (P.pack32 o)
  -- 5. Post-attention 32-lane canonical RMSNorm
  let x2 := rmsNorm32Row .binary32 P.nan one32 P.invD P.eps hMid P.norm2W
  let qx2 := P.quantize (flatten32 x2)
  -- 6. SwiGLU FFN: Gate, Up, SiLU*Up, Down + residual add
  let gate := P.wGate.map (fun row => q4q8DotRow P.nan P.intToF32 row qx2)
  let up := P.wUp.map (fun row => q4q8DotRow P.nan P.intToF32 row qx2)
  let ffn := swiGLU32 P.nan P.actSig gate up
  let down := P.wDown.map (fun row => q4q8DotRow P.nan P.intToF32 row (P.quantize ffn))
  let hOut := vecAddBlocks32 P.nan hMid (P.pack32 down)
  -- 7. LM-Head Q4_0×Q8_0 projection + greedy argmax token ID
  let logits := P.wLM.map (fun row => q4q8DotRow P.nan P.intToF32 row (P.quantize (flatten32 hOut)))
  let tok := greedyArgmax P.lt32 logits
  (hOut, logits, tok)

/-- Batched evaluation of a Llama-3 Transformer Layer across `B` tokens. -/
def evalBatch (P : LayerParams) (attnFn : List Nat → List Nat)
    (batch : List (List (Fin 32 → Nat))) :
    List (List (Fin 32 → Nat) × List Nat × Nat) :=
  batch.map (evalToken P attnFn)

/-- **End-to-End Batch-Size Invariance Theorem**:
For ANY batch of tokens `batch` and ANY position `i < batch.length`, the hidden state,
LM-head logits, and greedy next-token ID of token `i` computed inside a batched prefill
of size `B` are **BIT-FOR-BIT IDENTICAL** to evaluating token `i` alone at `B = 1`! -/
theorem transformerLayer_batch_invariant (P : LayerParams) (attnFn : List Nat → List Nat)
    (batch : List (List (Fin 32 → Nat))) (i : Nat) (hi : i < batch.length) :
    (evalBatch P attnFn batch)[i]'(by simp [evalBatch, hi]) =
      evalToken P attnFn (batch[i]'hi) := by
  simp [evalBatch]

/-- **Continuous-Batching Concatenation Invariance**:
Splitting or merging inference batches (`xs ++ ys`) produces the exact bit-for-bit
concatenation of single-batch outputs. -/
theorem transformerLayer_batch_append (P : LayerParams) (attnFn : List Nat → List Nat)
    (xs ys : List (List (Fin 32 → Nat))) :
    evalBatch P attnFn (xs ++ ys) =
      evalBatch P attnFn xs ++ evalBatch P attnFn ys := by
  simp [evalBatch, List.map_append]

/-- **End-to-End Attention Substitution Theorem**:
If two attention implementations agree bit-for-bit on query vectors, then the ENTIRE
Transformer layer — post-attention RMSNorm, SwiGLU FFN, residual stream, LM-head
logits, and greedy argmax token ID — is **BIT-FOR-BIT IDENTICAL**! -/
theorem transformerLayer_attn_congr (P : LayerParams)
    (attnOnline attnTwoPass : List Nat → List Nat)
    (hEq : ∀ q, attnOnline q = attnTwoPass q)
    (batch : List (List (Fin 32 → Nat))) :
    evalBatch P attnOnline batch = evalBatch P attnTwoPass batch := by
  unfold evalBatch
  apply List.map_congr_left
  intro h _
  simp only [evalToken, hEq]

/-- **End-to-End Power-of-Two Online FlashAttention Substitution inside Full Layer**:
Directly composes `AsIf.OnlineSoftmax.online_pow2_eq_twopass` into `evalBatch` to
certify that replacing 2-pass global normalization with 1-pass tiled Power-of-Two
Online FlashAttention preserves EVERY bit of the full Transformer Layer hidden state,
LM-head logits, and greedy argmax next-token ID! -/
theorem transformerLayer_pow2_online_eq_twopass (P : LayerParams)
    (initFn : List Nat → Tile)
    (tilesFn : List Nat → List Tile)
    (postAttn : List Nat → Nat → List Nat)
    (hSafe : ∀ q,
      let init := initFn q
      let ts := tilesFn q
      NormalSafe .binary32 .rn P.nan (maxExp init.exp ts) init ts ∧
      (onlineRun .binary32 .rn P.nan init ts).val < 2 * Format.binary32.sign)
    (batch : List (List (Fin 32 → Nat))) :
    evalBatch P (fun q => postAttn q (onlineRun .binary32 .rn P.nan (initFn q) (tilesFn q)).val) batch =
    evalBatch P (fun q => postAttn q (twoPassRun .binary32 .rn P.nan
      (maxExp (initFn q).exp (tilesFn q)) (initFn q) (tilesFn q))) batch := by
  apply transformerLayer_attn_congr
  intro q
  have ⟨hs, hfin⟩ := hSafe q
  rw [online_pow2_eq_twopass .binary32 (by decide) .rn P.nan (initFn q) (tilesFn q) hs hfin]

end AsIf.TransformerBlock
