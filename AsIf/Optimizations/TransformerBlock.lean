import AsIf.Optimizations.RMSNorm
import AsIf.Optimizations.QuantDot
import AsIf.Optimizations.OnlineSoftmax
import AsIf.Optimizations.ActivationGate

/-!
One Llama-style layer as a pure function: RMSNorm, quantization, projections,
residual additions, SwiGLU, output head and greedy argmax. Quantization, the
exponential and attention are parameters. The batch theorems are indexing and
append of `List.map`. The attention theorem substitutes
`OnlineSoftmax.online_pow2_eq_twopass` and needs its `NormalSafe` hypothesis
for the query vectors of the batch. No theorem covers a kernel.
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

/-- `(g * act g) * u` in each position, with every operation rounded. -/
def swiGLU32 (nan : Nat) (act : Nat → Nat) (gate up : List Nat) : List Nat :=
  List.zipWith (fun g u =>
    let silu := fmul .binary32 .rn nan g (act g)
    fmul .binary32 .rn nan silu u) gate up

/-- Scaling a factor by `2^(-s)` scales the rounded product by `2^(-s)` while
both stay normal. -/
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

/-- Weights, constants and the operations that the layer leaves abstract. -/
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

/-- The query vector that the layer forms from a hidden state. -/
def query (P : LayerParams) (hIn : List (Fin 32 → Nat)) : List Nat :=
  let x1 := rmsNorm32Row .binary32 P.nan one32 P.invD P.eps hIn P.norm1W
  let qx1 := P.quantize (flatten32 x1)
  P.wQ.map (fun row => q4q8DotRow P.nan P.intToF32 row qx1)

/-- One token through the layer: hidden state, logits and token index. -/
def evalToken (P : LayerParams) (attnFn : List Nat → List Nat)
    (hIn : List (Fin 32 → Nat)) : List (Fin 32 → Nat) × List Nat × Nat :=
  -- 1. to 3. RMSNorm, quantization, query projection and attention
  let attn := attnFn (query P hIn)
  -- 4. Q4_0×Q8_0 O-projection + residual add
  let o := P.wO.map (fun row => q4q8DotRow P.nan P.intToF32 row (P.quantize attn))
  let hMid := vecAddBlocks32 P.nan hIn (P.pack32 o)
  -- 5. RMSNorm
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

/-- The same evaluation applied to each token. -/
def evalBatch (P : LayerParams) (attnFn : List Nat → List Nat)
    (batch : List (List (Fin 32 → Nat))) :
    List (List (Fin 32 → Nat) × List Nat × Nat) :=
  batch.map (evalToken P attnFn)

/-- Entry `i` of the batch is the evaluation of entry `i`. This is indexing into
`List.map`. -/
theorem transformerLayer_batch_invariant (P : LayerParams) (attnFn : List Nat → List Nat)
    (batch : List (List (Fin 32 → Nat))) (i : Nat) (hi : i < batch.length) :
    (evalBatch P attnFn batch)[i]'(by simp [evalBatch, hi]) =
      evalToken P attnFn (batch[i]'hi) := by
  simp [evalBatch]

/-- The batch map distributes over append. -/
theorem transformerLayer_batch_append (P : LayerParams) (attnFn : List Nat → List Nat)
    (xs ys : List (List (Fin 32 → Nat))) :
    evalBatch P attnFn (xs ++ ys) =
      evalBatch P attnFn xs ++ evalBatch P attnFn ys := by
  simp [evalBatch, List.map_append]

/-- Attention functions that agree on the queries of the batch give the same
results. This is substitution of equals. -/
theorem transformerLayer_attn_congr (P : LayerParams)
    (attnOnline attnTwoPass : List Nat → List Nat)
    (batch : List (List (Fin 32 → Nat)))
    (hEq : ∀ h ∈ batch, attnOnline (query P h) = attnTwoPass (query P h)) :
    evalBatch P attnOnline batch = evalBatch P attnTwoPass batch := by
  unfold evalBatch
  apply List.map_congr_left
  intro h hmem
  simp only [evalToken, hEq h hmem]

/-- One-pass attention can replace two-pass attention if `NormalSafe` holds for
the queries of the batch. `postAttn` receives the
query and one accumulated word, not a vector of accumulators. -/
theorem transformerLayer_pow2_online_eq_twopass (P : LayerParams)
    (initFn : List Nat → Tile)
    (tilesFn : List Nat → List Tile)
    (postAttn : List Nat → Nat → List Nat)
    (batch : List (List (Fin 32 → Nat)))
    (hSafe : ∀ h ∈ batch,
      let init := initFn (query P h)
      let ts := tilesFn (query P h)
      NormalSafe .binary32 .rn P.nan (maxExp init.exp ts) init ts ∧
      (onlineRun .binary32 .rn P.nan init ts).val < 2 * Format.binary32.sign) :
    evalBatch P (fun q => postAttn q (onlineRun .binary32 .rn P.nan (initFn q) (tilesFn q)).val) batch =
    evalBatch P (fun q => postAttn q (twoPassRun .binary32 .rn P.nan
      (maxExp (initFn q).exp (tilesFn q)) (initFn q) (tilesFn q))) batch := by
  apply transformerLayer_attn_congr
  intro h hmem
  have ⟨hs, hfin⟩ := hSafe h hmem
  rw [online_pow2_eq_twopass .binary32 (by decide) .rn P.nan _ _ hs hfin]

end AsIf.TransformerBlock
