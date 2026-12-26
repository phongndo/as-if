import AsIf.Optimizations.SoftmaxReciprocal

/-!
Arithmetic schedule of `softmax_flash_std_kernel` in
`kernels/metal/asif_llm.metal`. Each tile sums full groups of 16 at
the new running maximum. At a tile boundary the old sum is rescaled
with a rounded multiplication, then added to the new tile's sum.
Output weights are recomputed at the final maximum.

All operations here are binary32 nearest-even with gradual underflow.
Only the index of the first maximum is compared across normalizations.
This model does not check Metal code generation, thread synchronization,
address bounds or the accuracy of a device exponential.
-/

namespace AsIf.SoftmaxArgmax.Online

open MathCore EFT.Lane Grid

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {x y d p q : W} {xs ys : List W}

private theorem operand {i z : Nat} (hi : i < F.inf) (le : value F.n i ≤ z) :
    i ≤ round F 1 z := by
  have h := round_exact F (by decide : 0 < 1) (Nat.le_of_lt hi)
  rw [Nat.one_mul] at h
  exact Nat.le_trans (Nat.le_of_eq h.symm)
    (round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ le))

private theorem add_limits {a b c : Nat} (left : x.toNat ≤ a) (right : y.toNat ≤ b)
    (fa : a < F.inf) (fb : b < F.inf) (top : round F 1 (value F.n a + value F.n b) ≤ c) :
    (fadd x y).toNat ≤ c ∧ x.toNat ≤ (fadd x y).toNat ∧ y.toNat ≤ (fadd x y).toNat := by
  have fx := Nat.lt_of_le_of_lt left fa
  have fy := Nat.lt_of_le_of_lt right fb
  rw [add_nonnegative fx fy]
  refine ⟨?_,operand fx (Nat.le_add_right ..),operand fy (Nat.le_add_left ..)⟩
  exact Nat.le_trans (round_mono F (by decide) (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (value_le.mpr left) (value_le.mpr right)))) top

private def pair (stride : Nat) (v : Nat → W) (i : Nat) := fadd (v i) (v (i+stride))

/-- Exactly the strides 8, 4, 2 and 1 used by `tree16_sum_tg`.
Only lanes 0 through 15 are read. -/
def tree16 (v : Nat → W) := pair 1 (pair 2 (pair 4 (pair 8 v))) 0

/-- Every original lane has a surviving parent at least as large. -/
private def Stage (v w : Nat → W) (n bound : Nat) :=
  (∀ i < n, (w i).toNat ≤ bound) ∧
    ∀ i < 16, ∃ j < n, (v i).toNat ≤ (w j).toNat

private theorem halve {v w : Nat → W} {a : Nat} (n b : Nat) (h : Stage v w (n+n) a)
    (fin : a < F.inf) (top : round F 1 (value F.n a + value F.n a) ≤ b) :
    Stage v (pair n w) n b := by
  have step (j) (lt : j < n) :=
    add_limits (h.1 j (by omega)) (h.1 (j+n) (by omega)) fin fin top
  refine ⟨fun j lt => (step j lt).1,?_⟩
  intro i hi
  obtain ⟨j,hj,le⟩ := h.2 i hi
  by_cases low : j < n
  · exact ⟨j,low,Nat.le_trans le (step j low).2.1⟩
  · have high := (step (j-n) (by omega)).2.2
    change (w (j-n+n)).toNat ≤ (pair n w (j-n)).toNat at high
    rw [Nat.sub_add_cancel (by omega : n ≤ j)] at high
    exact ⟨j-n,by omega,Nat.le_trans le high⟩

theorem tree16_bounds {v : Nat → W} (small : ∀ i < 16, (v i).toNat ≤ one.toNat) :
    (tree16 v).toNat ≤ 0x41800000 ∧ ∀ i < 16, (v i).toNat ≤ (tree16 v).toNat := by
  have s : Stage v v 16 one.toNat := ⟨small,fun i hi => ⟨i,hi,Nat.le_refl _⟩⟩
  have a := halve 8 0x40000000 s (by decide) (by decide +kernel)
  have b := halve 4 0x40800000 a (by decide) (by decide +kernel)
  have c := halve 2 0x41000000 b (by decide) (by decide +kernel)
  have d := halve 1 0x41800000 c (by decide) (by decide +kernel)
  refine ⟨d.1 0 (by decide),?_⟩
  intro i hi
  obtain ⟨j,hj,le⟩ := d.2 i hi
  obtain rfl : j = 0 := by omega
  exact le

def lanes (v : Nat → W) := (List.range 16).map v

/-- A nonempty sequence of full chunks, all using the same weight
function. The first chunk initializes the left fold. -/
inductive Tile (w : W → W) : List W → W → Prop where
  | first (v : Nat → W) : Tile w (lanes v) (tree16 (w ∘ v))
  | more {xs : List W} {d : W} (prior : Tile w xs d) (v : Nat → W) :
      Tile w (xs ++ lanes v) (fadd d (tree16 (w ∘ v)))

private theorem chunk {w : W → W} {v : Nat → W}
    (small : ∀ x ∈ lanes v, (w x).toNat ≤ one.toNat) :
    (tree16 (w ∘ v)).toNat ≤ 0x41800000 ∧
      ∀ x ∈ lanes v, (w x).toNat ≤ (tree16 (w ∘ v)).toNat := by
  have h := tree16_bounds (v := w ∘ v)
    (fun i hi => small (v i) (List.mem_map_of_mem (List.mem_range.mpr hi)))
  refine ⟨h.1,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact h.2 i (List.mem_range.mp hi)

/-- Binary32 encoding of 2^28. At that point adding 16 is a tie
that rounds down. Monotonicity bounds all smaller updates. -/
abbrev tileCap : Nat := 0x4d800000

theorem Tile.bounds {w : W → W} (tile : Tile w xs d)
    (small : ∀ x ∈ xs, (w x).toNat ≤ one.toNat) :
    d.toNat ≤ tileCap ∧ ∀ x ∈ xs, (w x).toNat ≤ d.toNat := by
  induction tile with
  | first v =>
    obtain ⟨hi,lo⟩ := chunk small
    exact ⟨Nat.le_trans hi (by decide),lo⟩
  | more prior v ih =>
    obtain ⟨left,old⟩ := ih (fun x hx => small x (List.mem_append_left _ hx))
    obtain ⟨right,new⟩ := chunk (v := v) (w := w)
      (fun x hx => small x (List.mem_append_right _ hx))
    obtain ⟨bound,keep,add⟩ := add_limits (c := tileCap) left right
      (by decide) (by decide) (by decide +kernel)
    refine ⟨bound,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with l | r
    · exact Nat.le_trans (old x l) keep
    · exact Nat.le_trans (new x r) add

variable {e : W → W}

/-- Only this much is required of an exponential approximation. The
nonpositive arguments include minus infinity from subtraction overflow.
The results have clear sign bits even when they underflow to zero. -/
structure Law (e : W → W) : Prop where
  small : ∀ {z}, Nonpositive z → (e z).toNat ≤ one.toNat
  unit : ∀ {z}, Nonpositive z → z.toNat % F.sign = 0 → e z = one

theorem Law.cr (law : AntitoneExp) : Law as_if_expf_cr := by
  refine ⟨fun h => (exp_cuts law h).1,?_⟩
  intro z hz zero
  obtain ⟨small,cuts⟩ := exp_cuts law hz
  apply BitVec.eq_of_toNat_eq
  exact Nat.le_antisymm small ((cuts 0 (by decide)).mpr (by rw [zero]; exact Nat.zero_le _))

def gain (e : W → W) (p x : W) := e (fsub x p)

theorem Law.gain_le (law : Law e) (hx : finite x) (hp : finite p) (le : val x ≤ val p) :
    (gain e p x).toNat ≤ one.toNat :=
  law.small (nonpositive_sub hx hp le)

/-- Equal numerical peaks force an exact unit rescale, even when one
operand is positive zero and the other is negative zero. -/
theorem Law.gain_eq (law : Law e) (hx : finite x) (hp : finite p) (eq : val x = val p) :
    gain e p x = one := by
  apply law.unit (nonpositive_sub hx hp (Int.le_of_eq eq))
  change gap x p = 0
  rw [gap_exact hx hp, eq, Int.sub_self]
  decide +kernel

/-- The first maximum comes from the first tile. Every subsequent
maximum comes from the old pivot or an actual score in the incoming
tile. Ties may select either operand. The first tile has no rescale. -/
inductive Run (e : W → W) : List W → W → W → Prop where
  | start {xs : List W} {p t : W} (peak : Peak xs p) (tile : Tile (gain e p) xs t) :
      Run e xs p t
  | next {xs ys : List W} {p q d t : W} (prior : Run e xs p d)
      (peak : Peak (p :: ys) q) (tile : Tile (gain e q) ys t) :
      Run e (xs ++ ys) q (fadd (fmul d (gain e q p)) t)

theorem append_peak (prior : Peak xs p) (peak : Peak (p :: ys) q) : Peak (xs ++ ys) q := by
  constructor
  · rcases List.mem_cons.mp peak.1 with rfl | hit
    · exact List.mem_append_left _ prior.1
    · exact List.mem_append_right _ hit
  · intro x hx
    rcases List.mem_append.mp hx with old | new
    · obtain ⟨fin,le⟩ := prior.2 x old
      exact ⟨fin,Int.le_trans le (peak.2 p (by simp)).2⟩
    · exact peak.2 x (List.mem_cons_of_mem _ new)

theorem Run.peak (run : Run e xs p d) : Peak xs p := by
  induction run with
  | start peak => exact peak
  | next _ peak _ ih => exact append_peak ih peak

private theorem swap_mul (x y : W) : fmul x y = fmul y x := by
  have comm (a b : Fused.Exact) : a.mul b = b.mul a := by
    cases a <;> cases b <;> simp [Fused.Exact.mul, Bool.xor_comm, Int.mul_comm]
  unfold fmul mul
  rw [comm]

/-- Binary32 encoding of 2^52. As at the tile level, the largest
allowed update at this point is a midpoint tie to the even endpoint. -/
abbrev runCap : Nat := 0x59800000

/-- No bound on the number of tiles or full chunks per tile. The
old contribution cannot grow on rescaling. If the maximum increases,
the incoming tile supplies a one. Otherwise the old sum survives. -/
theorem Run.bounds (run : Run e xs p d) (law : Law e) :
    Denominator d ∧ d.toNat ≤ runCap := by
  induction run with
  | @start xs p t peak tile =>
    obtain ⟨upper,all⟩ := tile.bounds (fun x hx =>
      law.gain_le (peak.2 x hx).1 peak.finite_peak (peak.2 x hx).2)
    have lower := all p peak.1
    rw [law.gain_eq peak.finite_peak peak.finite_peak rfl] at lower
    exact ⟨⟨lower,Nat.lt_of_le_of_lt upper (by decide)⟩,Nat.le_trans upper (by decide)⟩
  | @next xs ys p q d t prior peak tile ih =>
    obtain ⟨hd,cap⟩ := ih
    have old := peak.2 p (by simp)
    have scale := law.gain_le old.1 peak.finite_peak old.2
    have kept := Nat.le_trans (Reciprocal.bound scale hd.2) cap
    have incoming (x) (hx : x ∈ ys) := peak.2 x (List.mem_cons_of_mem _ hx)
    obtain ⟨tileHi,all⟩ := tile.bounds (fun x hx =>
      law.gain_le (incoming x hx).1 peak.finite_peak (incoming x hx).2)
    obtain ⟨hi,left,right⟩ := add_limits (c := runCap) kept tileHi
      (by decide) (by decide) (by decide +kernel)
    rw [swap_mul d]
    refine ⟨⟨?_,Nat.lt_of_le_of_lt hi (by decide)⟩,hi⟩
    by_cases same : val p = val q
    · rw [law.gain_eq old.1 peak.finite_peak same, Reciprocal.one_mul hd.2] at left ⊢
      exact Nat.le_trans hd.1 left
    · have hit := (List.mem_cons.mp peak.1).resolve_left (fun eq => same (congrArg val eq.symm))
      have lower := all q hit
      rw [law.gain_eq peak.finite_peak peak.finite_peak rfl] at lower
      exact Nat.le_trans lower right

/-- The final exponential can even differ from the one used in the
denominator. Only weights recomputed at the final pivot are compared. -/
theorem Run.first_one {out : W → W} (run : Run e xs p d) (law : Law e) (final : Law out) :
    first (xs.map fun x => fmul (gain out p x) (fdiv one d)) =
      xs.findIdx fun x => gain out p x == one := by
  obtain ⟨hd,cap⟩ := run.bounds law
  have peak := run.peak
  have unit : one ∈ xs.map (gain out p) := List.mem_map.mpr
    ⟨p,peak.1,final.gain_eq peak.finite_peak peak.finite_peak rfl⟩
  exact Reciprocal.first_one unit (fun x hx =>
    final.gain_le (peak.2 x hx).1 peak.finite_peak (peak.2 x hx).2)
    ((reciprocal_bound hd).2.mpr (Nat.lt_of_le_of_lt cap (by decide))) (peak_le_one hd)

/-- For the generated exponential on the output pass, the first
maximizing index is the first hit of the narrow gap search. -/
theorem Run.index (run : Run e xs p d) (law : Law e) (cr : AntitoneExp) :
    first (Reciprocal.scaled xs p (fdiv one d)) = search xs p 0 := by
  obtain ⟨hd,cap⟩ := run.bounds law
  exact Reciprocal.index_of_denominator cr run.peak hd (Nat.lt_of_le_of_lt cap (by decide))

/-- Compare only the first index with the serial reciprocal reference.
Even the two pivots may have different encodings of the same zero. -/
theorem Run.same_serial (run : Run e xs p d) (law : Law e) (cr : AntitoneExp)
    (peak : Peak xs q) :
    first (Reciprocal.scaled xs p (fdiv one d)) = Reciprocal.serialWinner xs q := by
  rw [run.index law cr, Reciprocal.serial_index cr peak]
  have eq : val p = val q :=
    Int.le_antisymm (peak.2 p run.peak.1).2 (run.peak.2 q peak.1).2
  unfold search
  apply find_same
  intro x hx
  have fin := (peak.2 x hx).1
  rw [gap_exact fin run.peak.finite_peak, eq, gap_exact fin peak.finite_peak]

end AsIf.SoftmaxArgmax.Online
