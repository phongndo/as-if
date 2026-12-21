import AsIf.Float.IEEE754
import AsIf.Optimizations.OnlineSoftmax

/-!
Integer gradient accumulation and a pure model of repeated training steps. The
order laws hold for unbounded integers, so they assume that gradients were
already converted to a common fixed-point scale and do not overflow. The
training results are induction, `List.map` and substitution over arbitrary step
functions.
-/

namespace AsIf.DetTraining

open AsIf AsIf.Format AsIf.IEEE754 AsIf.OnlineSoftmax

/-- Elementwise integer addition. The longer tail is kept. -/
def gradVecAdd : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: gradVecAdd as bs
  | [], bs => bs
  | as, [] => as

/-- `n` zeros. -/
def gradVecZero (n : Nat) : List Int := List.replicate n 0

/-- Elementwise addition is commutative. -/
theorem gradVecAdd_comm (a b : List Int) : gradVecAdd a b = gradVecAdd b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [gradVecAdd, Int.add_comm x y, ih ys]

/-- Elementwise addition is associative. -/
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

/-- Add the gradients of all workers in list order. -/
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

/-- Reducing two groups and adding the results equals reducing all workers. -/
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

/-- One AdamW update in binary32 with every operation rounded. -/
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

/-- Apply `step` at `k` consecutive times from `t0`. -/
def trainSteps {α : Type} (step : Nat → α → α) : Nat → Nat → α → α
  | _, 0, st => st
  | t0, k + 1, st => trainSteps step (t0 + 1) k (step t0 st)

/-- `k + m` steps equal `k` steps followed by `m` steps from the saved state. -/
theorem trainSteps_add {α : Type} (step : Nat → α → α) (t0 k m : Nat) (st : α) :
    trainSteps step t0 (k + m) st = trainSteps step (t0 + k) m (trainSteps step t0 k st) := by
  induction k generalizing t0 st with
  | zero => simp [trainSteps]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [trainSteps]
    rw [ih (t0 + 1) (step t0 st), show t0 + 1 + k = t0 + (k + 1) by omega]

/-- Step functions that agree on every state give the same state after any
number of steps. -/
theorem trainSteps_congr {α : Type} {s1 s2 : Nat → α → α}
    (h : ∀ t st, s1 t st = s2 t st) (t0 k : Nat) (st : α) :
    trainSteps s1 t0 k st = trainSteps s2 t0 k st := by
  induction k generalizing t0 st with
  | zero => rfl
  | succ k ih =>
    simp only [trainSteps, h t0 st]
    exact ih (t0 + 1) (s2 t0 st)

/-- The elementwise update distributes over append. This is `List.map_append`. -/
theorem adamW_shard_independent (c : AdamWConfig)
    (s1 s2 : List (AdamWParam × Nat)) :
    (s1 ++ s2).map (fun pg => adamWUpdate c pg.1 pg.2) =
      s1.map (fun pg => adamWUpdate c pg.1 pg.2) ++
      s2.map (fun pg => adamWUpdate c pg.1 pg.2) :=
  List.map_append

/-- Score gradient `p * (dp - dRow)`, rounded twice. -/
def flashBwdScoreGrad (nan dRow : Nat) (p_i dp_i : Nat) : Nat :=
  IEEE754.fmul .binary32 .rn nan p_i (IEEE754.fsub .binary32 .rn nan dp_i dRow)

theorem flashBwdScoreGrad_congr (nan dRow1 dRow2 : Nat) (p1 p2 dp1 dp2 : List Nat)
    (hd : dRow1 = dRow2) (hp : p1 = p2) (hdp : dp1 = dp2) :
    List.zipWith (flashBwdScoreGrad nan dRow1) p1 dp1 =
    List.zipWith (flashBwdScoreGrad nan dRow2) p2 dp2 := by
  subst hd hp hdp; rfl

end AsIf.DetTraining
