import AsIf.Optimizations.SoftmaxReciprocal
import AsIf.Optimizations.SoftmaxClasses

/-!
With a separately rounded multiplier, even an external denominator
needs no extra message if the receiver knows the rounded peak. Its
encoding determines one of five possible cuts.
-/

namespace AsIf.SoftmaxArgmax.Reciprocal

open MathCore EFT.Lane Grid Observation

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {a r d p : W} {xs : List W}

/-- Number of predecessors of one tying after multiplication. The range
of interest starts at code 2^21, the reciprocal of the largest finite D. -/
def tier (r : W) := F.n / r.toNat

theorem tier_lt (lo : 2^21 ≤ r.toNat) : tier r < 5 := by
  rw [tier, Nat.div_lt_iff_lt_mul (by omega), F_n]
  omega

private theorem units {k : Nat} (h : k ≤ F.n) : value F.n k = k := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · decide +kernel
  · simp [value, spacing, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]

/-- In the subnormal range, j predecessor steps cost exactly
j·r.code / 2^24 output steps. At half a step the code of r is even. -/
private theorem near {k j : Nat} (lo : 2^21 ≤ k) (hi : k ≤ F.n) (hj : j ≤ 5) :
    k - 1 < round F (2^149) (value F.n (one.toNat-j) * value F.n k) ↔ j*k ≤ F.n := by
  have weights : ∀ i : Fin 6, value F.n (one.toNat-i.val) + 2^125*i.val = 2^149 := by
    decide +kernel
  have deficit : value F.n (one.toNat-j) * k + 2^125*(j*k) = 2^149*k := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, weights ⟨j, by omega⟩]
  have even : j*k = 2^23 → (k-1) % 2 = 1 := by
    intro eq
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have fit := Nat.lt_of_le_of_lt hi (by decide : F.n < F.inf)
  rw [(round_correct F (by decide) _).2 (k-1) (by omega), Above,
    Nat.sub_add_cancel (by omega : 1 ≤ k), units hi, units (by omega : k-1 ≤ F.n), F_n]
  rw [F_n] at deficit
  omega

/-- Only the two endpoints around the proposed cut need testing.
Product monotonicity then handles the whole interval [0,1]. -/
theorem tied_iff (ha : a.toNat ≤ one.toNat) (lo : 2^21 ≤ r.toNat) (hi : r.toNat < F.inf) :
    fmul a r = r ↔ one.toNat - tier r ≤ a.toNat := by
  by_cases normal : F.n < r.toNat
  · rw [tier, Nat.div_eq_of_lt normal, Nat.sub_zero, tie_one ha normal hi, ← BitVec.toNat_inj]
    omega
  have small := Nat.le_of_not_gt normal
  have size := tier_lt lo
  have pos : 0 < r.toNat := by omega
  have hit := (near lo small (show tier r ≤ 5 by omega)).mpr (Nat.div_mul_le_self ..)
  have miss := mt (near lo small (show tier r + 1 ≤ 5 by omega)).mp
    (Nat.not_le_of_lt ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (tier r))))
  have mono {i j : Nat} (le : i ≤ j) :
      round F (2^149) (value F.n i * value F.n r.toNat) ≤
      round F (2^149) (value F.n j * value F.n r.toNat) :=
    round_mono F (by decide) (by decide)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (value_le.mpr le)))
  rw [← BitVec.toNat_inj]
  constructor
  · intro eq
    apply Nat.le_of_not_gt
    intro low
    have upper := mono (show a.toNat ≤ one.toNat - (tier r + 1) by omega)
    rw [← product ha hi, eq] at upper
    exact miss (Nat.lt_of_lt_of_le (by omega) upper)
  · intro enough
    apply Nat.le_antisymm (bound ha hi)
    rw [product ha hi]
    have lower := Nat.lt_of_lt_of_le hit (mono enough)
    omega

theorem external_index (law : AntitoneExp) (h : Peak xs p) (hd : Denominator d) :
    first (scaled xs p (fdiv one d)) = search xs p (tier (fdiv one d)) := by
  have peak : one ∈ xs.map (weight p) := List.mem_map.mpr ⟨p, h.1, weight_self h.finite_peak⟩
  have hi := peak_le_one hd
  have lo := (reciprocal_bound hd).1
  have cut := tier_lt lo
  rw [scaled, first_tied peak (fun _ hx => weights_le law h hx) hi]
  apply find_same
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, tied_iff (weights_le law h hx) lo
    (Nat.lt_of_le_of_lt hi (by decide : one.toNat < F.inf))]
  exact (exp_cuts law (nonpositive_sub (h.2 x hx).1 h.finite_peak (h.2 x hx).2)).2 _ (by omega)

/-- The same two-logit row refutes the narrow cut at *every* larger
external denominator, starting at the exact power 2^126. -/
theorem narrow_iff (law : AntitoneExp) (hd : Denominator d) :
    (∀ ys p, Peak ys p → first (scaled ys p (fdiv one d)) = search ys p 0) ↔
      d.toNat < 0x7e800000 := by
  refine ⟨?_, fun small _ _ h => index_of_denominator law h hd small⟩
  intro all
  have row : Peak [0xb3800000, 0] 0 := by
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, finite]
    decide +kernel
  have control : ∀ j : Fin 5,
      search [0xb3800000, 0] 0 j.val = if j.val = 0 then 1 else 0 := by decide +kernel
  have eq := all _ _ row
  obtain ⟨lo, cut⟩ := reciprocal_bound hd
  rw [external_index law row hd, control ⟨_, tier_lt lo⟩, control ⟨0, by decide⟩] at eq
  apply cut.mp
  change (if tier (fdiv one d) = 0 then 1 else 0) = (1 : Nat) at eq
  have pos : 0 < (fdiv one d).toNat := by omega
  have small : F.n / (fdiv one d).toNat < 1 := by unfold tier at eq; split at eq <;> omega
  simpa using (Nat.div_lt_iff_lt_mul pos).mp small

/-- Concrete disagreement with direct division, well within the
ordinary serial range. At the smallest normal multiplication itself
creates a tie between the first two weights. -/
theorem boundaries :
    let ys : List W := [0xb3800000, 0, 0xb5000000]
    winner ys 0 = 0 ∧ serialWinner ys 0 = 1 ∧
    fdiv one 0x7e800000 = 0x00800000 ∧ fmul prevOne 0x00800000 = 0x00800000 := by
  decide +kernel

/-- The same external-denominator queries as for direct division.
The decision is whether this product ties the rounded peak. -/
def hit (q : Query) := fmul (as_if_expf_cr q.z) q.peak == q.peak

theorem hit_iff (law : AntitoneExp) (q : Query) :
    hit q = true ↔ q.z.toNat % F.sign ≤ cutoff (tier q.peak) := by
  obtain ⟨ha, cut⟩ := exp_cuts law q.shift
  have lo := (reciprocal_bound q.valid).1
  have hi := Nat.lt_of_le_of_lt (peak_le_one q.valid) (by decide : one.toNat < F.inf)
  rw [hit, beq_iff_eq, Query.peak, tied_iff ha lo hi]
  exact cut _ (Nat.lt_trans (tier_lt lo) (by decide))

theorem peak_sufficient (law : AntitoneExp) :
    Sufficient (fun q : Query => (q.z, q.peak)) hit := by
  apply sufficient_of_decoder (fun v => decide (v.1.toNat % F.sign ≤ cutoff (tier v.2)))
  intro q
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (hit_iff law q).symm

def encode (d : W) : Fin 5 := ⟨tier (fdiv one d) % 5, Nat.mod_lt _ (by decide)⟩

theorem encode_enough (law : AntitoneExp) :
    Sufficient (fun q : Query => (q.z, encode q.d)) hit := by
  apply sufficient_of_decoder (fun v => decide (v.1.toNat % F.sign ≤ cutoff v.2.val))
  intro q
  apply Bool.eq_iff_iff.mpr
  simp only [encode, Nat.mod_eq_of_lt (tier_lt (reciprocal_bound q.valid).1),
    decide_eq_true_eq, hit_iff law, Query.peak]

private def sample (i : Fin 5) : W :=
  match i.val with
  | 0 => one
  | 1 => 0x7e800000
  | 2 => 0x7f000000
  | 3 => 0x7f500000
  | _ => 0x7f7fffff

private theorem examples : ∀ i : Fin 5, Denominator (sample i) ∧
    tier (fdiv one (sample i)) = i.val := by
  unfold Denominator
  decide +kernel

private def edge (i j : Fin 5) : Query where
  z := shifted (cutoff j.val)
  d := sample i
  shift := by
    have all : ∀ j : Fin 5, Nonpositive (shifted (cutoff j.val)) := by
      unfold Nonpositive
      decide +kernel
    exact all j
  valid := (examples i).1

private theorem edge_hit (i j : Fin 5) : hit (edge i j) = true ↔ j.val ≤ i.val := by
  have hd := (examples i).1
  have w := (adjacent_cuts ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩).2.1
  change (as_if_expf_cr (shifted (cutoff j.val))).toNat = one.toNat - j.val at w
  have upper := Nat.le_trans (Nat.le_of_eq w) (Nat.sub_le ..)
  rw [hit, beq_iff_eq]
  change fmul (as_if_expf_cr (shifted (cutoff j.val))) (fdiv one (sample i)) =
    fdiv one (sample i) ↔ _
  rw [tied_iff upper (reciprocal_bound hd).1 (Nat.lt_of_le_of_lt (peak_le_one hd)
    (by decide : one.toNat < F.inf)), (examples i).2, w]
  have : one.toNat = 0x3f800000 := rfl
  omega

/-- Five messages are necessary when only the shifted argument is free.
Giving the receiver the peak as well eliminates this cost entirely. -/
theorem five_minimum {k : Nat} {send : W → Fin k}
    (ok : Sufficient (fun q : Query => (q.z, send q.d)) hit) : 5 ≤ k := by
  let ds := (List.finRange 5).map sample
  have pairs : ds.Pairwise (Confusable Query.z Query.d hit) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    let u := (List.finRange 5)[i]
    let v := (List.finRange 5)[j]
    refine ⟨edge u v, edge v v, rfl, rfl, rfl, ?_⟩
    intro eq
    have le := (edge_hit u v).mp (eq.trans ((edge_hit v v).mpr (Nat.le_refl _)))
    exact (Nat.not_le_of_lt lt) (by simpa [u, v] using le)
  simpa [ds] using alphabet (side := Query.d) ok pairs

end AsIf.SoftmaxArgmax.Reciprocal
