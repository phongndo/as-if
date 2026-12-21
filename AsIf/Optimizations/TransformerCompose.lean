import AsIf.Optimizations.TransformerBlock
import AsIf.Optimizations.PagedAttention
import AsIf.Optimizations.Sampling
import AsIf.Optimizations.MathCoreCR

/-!
A model of a stack of layers and of repeated decoding. Layers, embedding,
output head and sampler are arbitrary pure functions. The theorems are
induction and substitution over that model. The batch results are indexing,
append and reversal of `List.map`. The congruence results assume that the two
implementations already agree on every layer. No theorem covers a kernel, a
device or a scheduler.
-/

namespace AsIf.TransformerCompose

/-! ### Layer stack -/

/-- One layer: hidden state and cache to new hidden state and cache. -/
abbrev LayerStep (H KV : Type) := H → KV → H × KV

/-- Run the layers in order. If there are fewer caches than layers, the layers
without a cache are skipped, so the model fits only equal lengths. -/
def stackEvalSingle {H KV : Type} :
    List (LayerStep H KV) → H → List KV → H × List KV
  | [], h, kvs => (h, kvs)
  | _ :: fs, h, [] =>
      stackEvalSingle fs h []
  | f :: fs, h, kv :: kvs =>
      let (h', kv') := f h kv
      let (hFinal, kvsFinal) := stackEvalSingle fs h' kvs
      (hFinal, kv' :: kvsFinal)

/-- The same evaluation applied to each item. -/
def stackEvalBatch {H KV : Type} (layers : List (LayerStep H KV))
    (batch : List (H × List KV)) : List (H × List KV) :=
  batch.map fun item => stackEvalSingle layers item.1 item.2

/-- Item `i` of the batch is the evaluation of item `i`. This is indexing into
`List.map`. -/
theorem stackEval_batch_independent {H KV : Type} (layers : List (LayerStep H KV))
    (batch : List (H × List KV)) (i : Nat) (hi : i < batch.length) :
    (stackEvalBatch layers batch)[i]'(by simp [stackEvalBatch, hi]) =
    stackEvalSingle layers (batch[i]'hi).1 (batch[i]'hi).2 := by
  simp [stackEvalBatch]

/-- The batch map distributes over append. -/
theorem stackEval_batch_append {H KV : Type} (layers : List (LayerStep H KV))
    (b1 b2 : List (H × List KV)) :
    stackEvalBatch layers (b1 ++ b2) =
    stackEvalBatch layers b1 ++ stackEvalBatch layers b2 := by
  simp [stackEvalBatch]

/-- The batch map commutes with reversal. -/
theorem stackEval_batch_reverse {H KV : Type} (layers : List (LayerStep H KV))
    (batch : List (H × List KV)) :
    stackEvalBatch layers batch.reverse = (stackEvalBatch layers batch).reverse := by
  simp [stackEvalBatch]

/-! ### Congruence and simulation -/

/-- Stacks whose layers agree at every position agree on every input. -/
theorem stackEval_congr {H KV : Type}
    (layers₁ layers₂ : List (LayerStep H KV))
    (hlen : layers₁.length = layers₂.length)
    (heq : ∀ (i : Nat) (h1 : i < layers₁.length) (h2 : i < layers₂.length)
        (x : H) (kv : KV),
      (layers₁[i]'h1) x kv = (layers₂[i]'h2) x kv) :
    ∀ (h : H) (kvs : List KV),
      stackEvalSingle layers₁ h kvs = stackEvalSingle layers₂ h kvs := by
  induction layers₁ generalizing layers₂ with
  | nil =>
    cases layers₂ with
    | nil => intro _ _; rfl
    | cons _ _ => simp at hlen
  | cons f1 fs1 ih =>
    cases layers₂ with
    | nil => simp at hlen
    | cons f2 fs2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro h kvs
      cases kvs with
      | nil =>
        simp only [stackEvalSingle]
        exact ih fs2 hlen (fun i hi1 hi2 x kv =>
          heq (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) x kv) h []
      | cons kv kvs' =>
        simp only [stackEvalSingle]
        have hf : f1 h kv = f2 h kv :=
          heq 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) h kv
        rw [hf]
        have htail := ih fs2 hlen (fun i hi1 hi2 x k =>
          heq (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) x k) (f2 h kv).1 kvs'
        rw [htail]

/-- Element-wise simulation relation across per-layer KV stacks. -/
inductive ListRel {A B : Type} (R : A → B → Prop) : List A → List B → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- If each pair of layers gives equal hidden states and preserves `R` between
the two caches, so does the whole stack. The paged and contiguous caches of the
name are one possible choice of `R`. The per-layer hypothesis is not proved
here. -/
theorem stackEval_paged_eq_contiguous {H KVp KVc : Type}
    (R : KVp → KVc → Prop)
    (layersP : List (LayerStep H KVp))
    (layersC : List (LayerStep H KVc))
    (hlen : layersP.length = layersC.length)
    (hsim : ∀ (i : Nat) (h1 : i < layersP.length) (h2 : i < layersC.length)
        (x : H) (kvp : KVp) (kvc : KVc),
      R kvp kvc →
      ((layersP[i]'h1) x kvp).1 = ((layersC[i]'h2) x kvc).1 ∧
      R ((layersP[i]'h1) x kvp).2 ((layersC[i]'h2) x kvc).2) :
    ∀ (h : H) (kvsp : List KVp) (kvsc : List KVc),
      ListRel R kvsp kvsc →
      (stackEvalSingle layersP h kvsp).1 = (stackEvalSingle layersC h kvsc).1 ∧
      ListRel R (stackEvalSingle layersP h kvsp).2 (stackEvalSingle layersC h kvsc).2 := by
  induction layersP generalizing layersC with
  | nil =>
    cases layersC with
    | nil =>
      intro h kvsp kvsc hrel
      exact ⟨rfl, hrel⟩
    | cons _ _ => simp at hlen
  | cons fp fps ih =>
    cases layersC with
    | nil => simp at hlen
    | cons fc fcs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      intro h kvsp kvsc hrel
      cases hrel with
      | nil =>
        simp only [stackEvalSingle]
        exact ih fcs hlen (fun i hi1 hi2 x kp kc hr =>
          hsim (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) x kp kc hr)
          h [] [] ListRel.nil
      | @cons a b as bs hhd htl =>
        simp only [stackEvalSingle]
        have hstep := hsim 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) h a b hhd
        simp only [List.getElem_cons_zero] at hstep
        rw [hstep.1]
        have hrec := ih fcs hlen (fun i hi1 hi2 x kp kc hr =>
          hsim (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) x kp kc hr)
          (fc h b).1 as bs htl
        exact ⟨hrec.1, ListRel.cons hstep.2 hrec.2⟩

/-! ### Repeated decoding -/

/-- Embedding, layers, output head and a sampler indexed by step. -/
structure AutoregModel (Tok H KV Logits : Type) where
  embed  : Tok → H
  layers : List (LayerStep H KV)
  lmHead : H → Logits
  sample : Nat → Logits → Tok

/-- Single decode step at counter `stepIdx`. -/
def decodeStep {Tok H KV Logits : Type} (M : AutoregModel Tok H KV Logits)
    (stepIdx : Nat) (tok : Tok) (kvs : List KV) : Tok × H × Logits × List KV :=
  let (hOut, kvsOut) := stackEvalSingle M.layers (M.embed tok) kvs
  let logits := M.lmHead hOut
  let nextTok := M.sample stepIdx logits
  (nextTok, hOut, logits, kvsOut)

/-- `T` steps: the tokens and the final caches. -/
def autoregRollout {Tok H KV Logits : Type} (M : AutoregModel Tok H KV Logits) :
    Nat → Nat → Tok → List KV → List Tok × List KV
  | 0, _, _, kvs => ([], kvs)
  | t + 1, stepIdx, tok, kvs =>
      let (nextTok, _, _, kvs') := decodeStep M stepIdx tok kvs
      let (rest, kvsFinal) := autoregRollout M t (stepIdx + 1) nextTok kvs'
      (nextTok :: rest, kvsFinal)

/-- Models with equal components give equal tokens and caches for every number
of steps. -/
theorem autoregRollout_congr {Tok H KV Logits : Type}
    (M₁ M₂ : AutoregModel Tok H KV Logits)
    (hemb : ∀ t, M₁.embed t = M₂.embed t)
    (hlen : M₁.layers.length = M₂.layers.length)
    (hlay : ∀ (i : Nat) (h1 : i < M₁.layers.length) (h2 : i < M₂.layers.length)
        (x : H) (kv : KV),
      (M₁.layers[i]'h1) x kv = (M₂.layers[i]'h2) x kv)
    (hlm  : ∀ h, M₁.lmHead h = M₂.lmHead h)
    (hsmp : ∀ s l, M₁.sample s l = M₂.sample s l) :
    ∀ (T stepIdx : Nat) (tok : Tok) (kvs : List KV),
      autoregRollout M₁ T stepIdx tok kvs = autoregRollout M₂ T stepIdx tok kvs := by
  intro T
  induction T with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro stepIdx tok kvs
    simp only [autoregRollout, decodeStep]
    rw [hemb tok, stackEval_congr M₁.layers M₂.layers hlen hlay (M₂.embed tok) kvs,
      hlm, hsmp]
    rw [ih (stepIdx + 1)]

/-- Under the same per-layer hypothesis, every number of steps gives equal
tokens and caches related by `R`. -/
theorem autoregRollout_paged_eq_contiguous {Tok H KVp KVc Logits : Type}
    (R : KVp → KVc → Prop)
    (Mp : AutoregModel Tok H KVp Logits)
    (Mc : AutoregModel Tok H KVc Logits)
    (hemb : ∀ t, Mp.embed t = Mc.embed t)
    (hlen : Mp.layers.length = Mc.layers.length)
    (hsim : ∀ (i : Nat) (h1 : i < Mp.layers.length) (h2 : i < Mc.layers.length)
        (x : H) (kvp : KVp) (kvc : KVc),
      R kvp kvc →
      ((Mp.layers[i]'h1) x kvp).1 = ((Mc.layers[i]'h2) x kvc).1 ∧
      R ((Mp.layers[i]'h1) x kvp).2 ((Mc.layers[i]'h2) x kvc).2)
    (hlm  : ∀ h, Mp.lmHead h = Mc.lmHead h)
    (hsmp : ∀ s l, Mp.sample s l = Mc.sample s l) :
    ∀ (T stepIdx : Nat) (tok : Tok) (kvsp : List KVp) (kvsc : List KVc),
      ListRel R kvsp kvsc →
      (autoregRollout Mp T stepIdx tok kvsp).1 =
      (autoregRollout Mc T stepIdx tok kvsc).1 ∧
      ListRel R (autoregRollout Mp T stepIdx tok kvsp).2
                (autoregRollout Mc T stepIdx tok kvsc).2 := by
  intro T
  induction T with
  | zero =>
    intro _ _ _ _ hrel
    exact ⟨rfl, hrel⟩
  | succ t ih =>
    intro stepIdx tok kvsp kvsc hrel
    simp only [autoregRollout, decodeStep]
    rw [hemb tok]
    have hstk := stackEval_paged_eq_contiguous R Mp.layers Mc.layers hlen hsim
      (Mc.embed tok) kvsp kvsc hrel
    rw [hstk.1, hlm, hsmp]
    have hrec := ih (stepIdx + 1) (Mc.sample stepIdx (Mc.lmHead (stackEvalSingle Mc.layers (Mc.embed tok) kvsc).1)) _ _ hstk.2
    exact ⟨congrArg _ hrec.1, hrec.2⟩

end AsIf.TransformerCompose
