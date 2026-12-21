import AsIf.Float.IEEE754
import AsIf.Optimizations.RMSNorm
import AsIf.Optimizations.RsqrtCR

/-!
Two binary32 counterexamples and a list model of LayerNorm and GroupNorm with
a 32-lane accumulator. The append theorems are `foldl` over an append. The
batch and group theorems are indexing and append of `List.map`. The kernels in
`AsIf/X86/LayerNorm.lean` have their own theorems, and no theorem here connects
them to this model.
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

/-- For the inputs 4096 and 4097 the formula `E[x²] - E[x]²` gives zero in
binary32. The squares of 4097 and 4096.5 both lose their low part. Averaging
the squared deviations from the mean gives 0.25, the exact variance. -/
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
    let d0 := IEEE754.fsub .binary32 .rn qnan32 x0 mu
    let d1 := IEEE754.fsub .binary32 .rn qnan32 x1 mu
    let varTwoPass := IEEE754.fmul .binary32 .rn qnan32 half
      (IEEE754.fma .binary32 .rn qnan32 d1 d1 (IEEE754.fmul .binary32 .rn qnan32 d0 d0))
    mu = 0x45800400 ∧
    ex2 = 0x4b800800 ∧
    mu2 = 0x4b800800 ∧
    varOnePass = 0x00000000 ∧
    varTwoPass = 0x3e800000 := by
  decide +kernel

/-- Adding `2^24`, 1 and 1 from the left gives `2^24`, and from the right
`2^24 + 2`. The order of a floating-point sum has to be fixed. -/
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

/-! ### List model with 32 lanes -/

/-- Add one block to the lane sums. -/
def lnSumBlock32 (nan : Nat) (acc blk : List Nat) : List Nat :=
  (acc.zip blk).map fun p => IEEE754.fadd .binary32 .rn nan p.1 p.2

def lnSum32 (nan : Nat) (acc0 : List Nat) (blocks : List (List Nat)) : List Nat :=
  blocks.foldl (lnSumBlock32 nan) acc0

/-- Add the squared deviations of one block to the lane sums, with an FMA. -/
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

/-- Two-pass LayerNorm of one row. The reciprocal square root is a parameter. -/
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

/-- Row `i` of the batch is the result for row `i`. This is indexing into
`List.map`. -/
theorem layerNormBatch_invariant (nan invD eps : Nat) (crRsqrt : Nat → Nat)
    (gamma beta : List (List Nat)) (rows : List (List (List Nat))) (i : Nat) (hi : i < rows.length) :
    (layerNormBatch nan invD eps crRsqrt gamma beta rows)[i]'(by simp [layerNormBatch, hi]) =
      layerNorm32Row nan invD eps crRsqrt gamma beta (rows[i]'hi) := by
  simp [layerNormBatch]

/-- `layerNorm32Row` applied to each group. -/
def groupNorm32 (nan invGroupD eps : Nat) (crRsqrt : Nat → Nat)
    (groups : List (List (List Nat) × List (List Nat) × List (List Nat))) :
    List (List (List Nat)) :=
  groups.map fun (xb, gb, bb) => layerNorm32Row nan invGroupD eps crRsqrt gb bb xb

/-- The group map distributes over append. -/
theorem groupNorm_group_independent (nan invGroupD eps : Nat) (crRsqrt : Nat → Nat)
    (g1 g2 : List (List (List Nat) × List (List Nat) × List (List Nat))) :
    groupNorm32 nan invGroupD eps crRsqrt (g1 ++ g2) =
      groupNorm32 nan invGroupD eps crRsqrt g1 ++ groupNorm32 nan invGroupD eps crRsqrt g2 :=
  List.map_append

end AsIf.LayerNorm
