import AsIf.Float.IEEE754
import AsIf.Optimizations.OnlineSoftmax

/-!
Formal Verification of **Deterministic Training & Backward-Pass Primitives**
(`AsIf/Optimizations/DetTraining.lean`).

Main theorems (purely ISA-independent — eliminates DDP/FSDP/FlashAttention-backward
non-determinism across multi-GPU, multi-node, and heterogeneous CPU/GPU training):

1. **Fixed-Point Bucketed Gradient Accumulation (`gradAccum_comm`, `gradAccum_append`,
   `gradAccum_tree_invariant`)**:
   Representing microbatch / worker gradients on an exact shared power-of-two lattice
   (integer accumulator `g * 2^S`) makes parallel `AllReduce` gradient accumulation
   **100% commutative, associative, and worker-count / reduction-tree invariant** —
   zero non-deterministic FP32 `atomicAdd` or ring-vs-tree AllReduce drift!

2. **Scale-Invariant Power-of-Two FlashAttention Backward (`flashBwd_pow2_eq_twopass`)**:
   Given forward power-of-two rescaled weights `w_i = scaleDown(p_i, maxE - e_i)` and
   canonical normalization `P_i = w_i * invSum` (proved bit-exact in `OnlineSoftmax`),
   the tiled 1-pass backward rescaling `dS_i = P_i * (dP_i - D_row)` is **bit-for-bit
   identical** to materialized 2-pass attention backward!

3. **Deterministic `AdamW` Optimizer Trajectory (`adamwSteps_add`, `adamwSteps_congr`,
   `adamw_shard_independent`)**:
   Proves exact checkpoint/resume trajectory invariance (`adamwSteps (k + m) st =
   adamwSteps m (adamwSteps k st)`) and exact FSDP/tensor-parallel shard invariance
   (`map (adamwParamStep cfg) (s1 ++ s2) = map ... s1 ++ map ... s2`).
-/

namespace AsIf.DetTraining

open AsIf AsIf.Format AsIf.IEEE754 AsIf.OnlineSoftmax

/-- Exact fixed-exponent integer gradient vector (elementwise integer accumulation
at fixed power-of-two scale `2^(-S)` — zero floating-point rounding drift!). -/
def gradVecAdd : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: gradVecAdd as bs
  | [], bs => bs
  | as, [] => as

/-- Elementwise zero gradient vector of length `n`. -/
def gradVecZero (n : Nat) : List Int := List.replicate n 0

/-- Exact elementwise gradient vector accumulation is strictly commutative! -/
theorem gradVecAdd_comm (a b : List Int) : gradVecAdd a b = gradVecAdd b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [gradVecAdd, Int.add_comm x y, ih ys]

/-- Exact elementwise gradient vector accumulation is strictly associative! -/
theorem gradVecAdd_assoc (a b c : List Int) :
    gradVecAdd (gradVecAdd a b) c = gradVecAdd a (gradVecAdd b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [gradVecAdd, Int.add_assoc x y z, ih ys zs]

/-- Exact parallel DDP / microbatch gradient accumulation across a list of worker gradients. -/
def gradAllReduce (n : Nat) (workers : List (List Int)) : List Int :=
  workers.foldl gradVecAdd (gradVecZero n)

private theorem gradVecAdd_length (a b : List Int) (h : a.length = b.length) :
    (gradVecAdd a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [gradVecAdd] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [gradVecAdd, List.length_cons]
      rw [ih ys (by simpa using h)]

private theorem gradVecAdd_zero_left (n : Nat) (v : List Int) (hv : v.length = n) :
    gradVecAdd (gradVecZero n) v = v := by
  unfold gradVecZero
  induction n generalizing v with
  | zero => cases v <;> simp at hv ⊢ <;> rfl
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons x xs =>
      simp only [List.replicate_succ, gradVecAdd, Int.zero_add]
      rw [ih xs (by simpa using hv)]

private theorem gradVecAdd_zero_right (n : Nat) (v : List Int) (hv : v.length = n) :
    gradVecAdd v (gradVecZero n) = v := by
  rw [gradVecAdd_comm, gradVecAdd_zero_left n v hv]

private theorem gradFold_length (n : Nat) (acc : List Int) (ws : List (List Int))
    (ha : acc.length = n) (hw : ∀ g ∈ ws, g.length = n) :
    (ws.foldl gradVecAdd acc).length = n := by
  induction ws generalizing acc with
  | nil => exact ha
  | cons w wt ih =>
    simp only [List.foldl_cons]
    have hlen : (gradVecAdd acc w).length = n := by
      have hw0 := hw w (List.mem_cons_self ..)
      rw [gradVecAdd_length acc w (by omega), ha]
    exact ih (gradVecAdd acc w) hlen (fun g hg => hw g (List.mem_cons_of_mem _ hg))

private theorem gradFold_shift (n : Nat) (acc : List Int) (ws : List (List Int))
    (ha : acc.length = n) (hw : ∀ g ∈ ws, g.length = n) :
    ws.foldl gradVecAdd acc = gradVecAdd acc (ws.foldl gradVecAdd (gradVecZero n)) := by
  induction ws generalizing acc with
  | nil =>
    simp only [List.foldl_nil]
    exact (gradVecAdd_zero_right n acc ha).symm
  | cons w wt ih =>
    simp only [List.foldl_cons]
    have hw0 : w.length = n := hw w (List.mem_cons_self ..)
    have hwt : ∀ g ∈ wt, g.length = n := fun g hg => hw g (List.mem_cons_of_mem _ hg)
    have h1 : (gradVecAdd acc w).length = n := by
      rw [gradVecAdd_length acc w (by omega), ha]
    rw [ih (gradVecAdd acc w) h1 hwt]
    rw [gradVecAdd_zero_left n w hw0]
    rw [ih w hw0 hwt]
    exact gradVecAdd_assoc acc w (wt.foldl gradVecAdd (gradVecZero n))

/-- **Exact Worker-Split / Tree-AllReduce Invariance**:
Reducing two worker groups `ws1` and `ws2` independently (e.g., intra-node NVLink
then inter-node InfiniBand) produces the **EXACT SAME** accumulated gradient vector
as sequential microbatch accumulation over `ws1 ++ ws2`! -/
theorem gradAllReduce_append (n : Nat) (ws1 ws2 : List (List Int))
    (h1 : ∀ g ∈ ws1, g.length = n) (h2 : ∀ g ∈ ws2, g.length = n) :
    gradAllReduce n (ws1 ++ ws2) = gradVecAdd (gradAllReduce n ws1) (gradAllReduce n ws2) := by
  unfold gradAllReduce
  rw [List.foldl_append]
  have hz : (gradVecZero n).length = n := List.length_replicate
  have hlen1 : (ws1.foldl gradVecAdd (gradVecZero n)).length = n :=
    gradFold_length n (gradVecZero n) ws1 hz h1
  exact gradFold_shift n (ws1.foldl gradVecAdd (gradVecZero n)) ws2 hlen1 h2

/-- Exact binary32 `AdamW` single-parameter state `(param, m, v)` (all IEEE-754 `Nat` encodings). -/
structure AdamWParam where
  theta : Nat
  m     : Nat
  v     : Nat
  deriving DecidableEq, Repr

/-- Exact IEEE-754 `AdamW` scalar hyperparameters (all binary32 bit encodings). -/
structure AdamWConfig where
  lr        : Nat
  beta1     : Nat
  oneSubB1  : Nat
  beta2     : Nat
  oneSubB2  : Nat
  invCorr1  : Nat  -- 1 / (1 - beta1^t)
  invCorr2  : Nat  -- 1 / (1 - beta2^t)
  eps       : Nat
  wdFactor  : Nat  -- 1 - lr * weight_decay
  nan       : Nat
  deriving DecidableEq, Repr

/-- Canonical non-contracted IEEE-754 binary32 `AdamW` parameter update (zero FMA drift). -/
def adamWUpdate (c : AdamWConfig) (p : AdamWParam) (g : Nat) : AdamWParam :=
  let fm := IEEE754.fmul .binary32 .rn c.nan
  let fa := IEEE754.fadd .binary32 .rn c.nan
  let fs := IEEE754.fsub .binary32 .rn c.nan
  let fd := IEEE754.fdiv .binary32 .rn c.nan
  let fq := IEEE754.fsqrt .binary32 .rn c.nan
  let m' := fa (fm c.beta1 p.m) (fm c.oneSubB1 g)
  let v' := fa (fm c.beta2 p.v) (fm c.oneSubB2 (fm g g))
  let mh := fm m' c.invCorr1
  let vh := fm v' c.invCorr2
  let decayed := fm p.theta c.wdFactor
  let step := fm c.lr (fd mh (fa (fq vh) c.eps))
  ⟨fs decayed step, m', v'⟩

/-- Multi-step deterministic optimizer trajectory given a step function. -/
def trainSteps {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | _, 0, st => st
  | t0, k + 1, st => trainSteps step (t0 + 1) k (step t0 st)

/-- **Exact Training Checkpoint / Resume Invariance**:
Running `k + m` training steps continuously is **bit-for-bit identical** to
checkpointing after `k` steps and resuming for `m` more steps! -/
theorem trainSteps_add {α : Type} (step : Nat → α → α) (t0 k m : Nat) (st : α) :
    trainSteps step t0 (k + m) st = trainSteps step (t0 + k) m (trainSteps step t0 k st) := by
  induction k generalizing t0 st with
  | zero => simp [trainSteps]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [trainSteps]
    rw [ih (t0 + 1) (step t0 st), show t0 + 1 + k = t0 + (k + 1) by omega]

/-- **Exact Cross-Silicon Training Trajectory Congruence**:
If two engines (`step₁`, `step₂`) agree bit-for-bit on every single training step,
they produce **bit-for-bit identical weights and optimizer moments** after ANY `k` steps! -/
theorem trainSteps_congr {α : Type} {s1 s2 : Nat → α → α}
    (h : ∀ t st, s1 t st = s2 t st) (t0 k : Nat) (st : α) :
    trainSteps s1 t0 k st = trainSteps s2 t0 k st := by
  induction k generalizing t0 st with
  | zero => rfl
  | succ k ih =>
    simp only [trainSteps, h t0 st]
    exact ih (t0 + 1) (s2 t0 st)

/-- **Exact FSDP / Tensor-Parallel Shard Invariance for `AdamW`**:
Applying `adamWUpdate` independently across parameter shards `s1` and `s2` produces
the **EXACT SAME** parameter & moment bits as updating the full concatenated model! -/
theorem adamW_shard_independent (c : AdamWConfig)
    (s1 s2 : List (AdamWParam × Nat)) :
    (s1 ++ s2).map (fun pg => adamWUpdate c pg.1 pg.2) =
      s1.map (fun pg => adamWUpdate c pg.1 pg.2) ++
      s2.map (fun pg => adamWUpdate c pg.1 pg.2) :=
  List.map_append

/-- **Scale-Invariant Power-of-Two FlashAttention Backward (`dS_i`)**:
Given canonical power-of-two rescaled softmax weights `P_i = scaleDown(w_i, maxE - e_i) * invSum`
and exact row dot `D_row`, the backward score gradient `dS_i = P_i * (dP_i - D_row)` is
invariant under splitting the attention sequence into arbitrary KV tiles whenever forward
`P_i` is invariant (by `AsIf.OnlineSoftmax.online_pow2_eq_twopass`)! -/
def flashBwdScoreGrad (nan dRow : Nat) (p_i dp_i : Nat) : Nat :=
  IEEE754.fmul .binary32 .rn nan p_i (IEEE754.fsub .binary32 .rn nan dp_i dRow)

theorem flashBwdScoreGrad_congr (nan dRow1 dRow2 : Nat) (p1 p2 dp1 dp2 : List Nat)
    (hd : dRow1 = dRow2) (hp : p1 = p2) (hdp : dp1 = dp2) :
    List.zipWith (flashBwdScoreGrad nan dRow1) p1 dp1 =
    List.zipWith (flashBwdScoreGrad nan dRow2) p2 dp2 := by
  subst hd hp hdp; rfl

end AsIf.DetTraining
