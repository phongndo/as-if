import AsIf.Float.Nearest
import AsIf.Optimizations.SoftmaxDecision
import AsIf.Optimizations.SoftmaxPeak

/-!
The multiply after a separately rounded reciprocal has the rounded
multiplier itself as its peak. This places the larger product at a grid
point. Testing the lower midpoint alone therefore suffices.

All words here use binary32 nearest-even with gradual underflow.
Unsigned upper bounds on weights and multipliers require a clear sign
bit, including for zero. The multiplier need not have come from a
particular reduction or division.
-/

namespace AsIf.SoftmaxArgmax.Reciprocal

open MathCore EFT.Lane Grid

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {a r d p : W} {xs : List W}

theorem product (ha : a.toNat ≤ one.toNat) (hr : r.toNat < F.inf) :
    (fmul a r).toNat = round F (2^149) (value F.n a.toNat * value F.n r.toNat) := by
  have finite_a := Nat.lt_of_le_of_lt ha (by decide : one.toNat < F.inf)
  have out (x : Fused.Exact) :
      Fused.write F .nearest 0x7fc00000 x = IEEE754.writeMode F .rn 0x7fc00000 x := by
    cases x <;> rfl
  rw [fmul, mul, BitVec.toNat_ofNat, out, ← IEEE754.fmul,
    IEEE754.fmul_nonneg_rn F _ finite_a hr]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (round_correct F (by decide) _).1 (by decide)

theorem one_mul (hr : r.toNat < F.inf) : fmul one r = r := by
  apply BitVec.eq_of_toNat_eq
  rw [product (Nat.le_refl _) hr, show value F.n one.toNat = 2^149 by decide +kernel]
  exact round_exact F (by decide) (Nat.le_of_lt hr)

/-- The loss from any smaller numerator is at least r / 2^24. When
the predecessor of r is normal, this exceeds half the step below r,
including at a binade boundary. -/
theorem strict (ha : a.toNat < one.toNat) (lo : F.n < r.toNat) (hi : r.toNat < F.inf) :
    (fmul a r).toNat < r.toNat := by
  have loss := Nat.mul_le_mul_right (value F.n r.toNat)
    (value_le.mpr (show a.toNat ≤ prevOne.toNat from Nat.le_of_lt_succ ha))
  rw [show value F.n prevOne.toNat = 2^149 - 2^125 by decide +kernel] at loss
  have dist := normal_spacing F.nt (show F.n ≤ r.toNat-1 by omega)
  have step_r := step F.nt (r.toNat-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r.toNat)] at step_r
  rw [product (Nat.le_of_lt ha) hi]
  apply Nat.lt_of_not_ge
  intro ge
  have above := ((round_correct F (by decide : 0 < 2^149) _).2 (r.toNat-1)
    (by omega)).mp (Nat.lt_of_lt_of_le (by omega : r.toNat-1 < r.toNat) ge)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r.toNat), Above] at above
  have pos := spacing_pos F.n (r.toNat-1)
  rw [F_n] at dist step_r pos above loss
  omega

theorem tie_one (ha : a.toNat ≤ one.toNat) (lo : F.n < r.toNat) (hi : r.toNat < F.inf) :
    fmul a r = r ↔ a = one := by
  constructor
  · intro eq
    apply BitVec.eq_of_toNat_eq
    exact Nat.le_antisymm ha (Nat.le_of_not_gt fun low =>
      Nat.ne_of_lt (strict low lo hi) (congrArg BitVec.toNat eq))
  · rintro rfl
    exact one_mul hi

theorem bound (ha : a.toNat ≤ one.toNat) (hi : r.toNat < F.inf) :
    (fmul a r).toNat ≤ r.toNat := by
  have full := product (Nat.le_refl one.toNat) hi
  rw [one_mul hi] at full
  rw [product ha hi]
  exact Nat.le_trans (round_mono F (by decide) (by decide)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (value_le.mpr ha)))) (Nat.le_of_eq full.symm)

/-- Any weight function with a unit peak. The multiplier is the
maximum result even when multiplication introduces additional ties. -/
theorem first_tied {w : W → W} (peak : one ∈ xs.map w)
    (small : ∀ x ∈ xs, (w x).toNat ≤ one.toNat) (hi : r.toNat ≤ one.toNat) :
    first (xs.map fun x => fmul (w x) r) = xs.findIdx fun x => fmul (w x) r == r := by
  have finite_r := Nat.lt_of_le_of_lt hi (by decide : one.toNat < F.inf)
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp peak
  let ys := xs.map fun x => fmul (w x) r
  have mem : r ∈ ys := List.mem_map.mpr ⟨p, hp, by rw [eq, one_mul finite_r]⟩
  have le : ∀ y ∈ ys, y.toNat ≤ r.toNat := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact bound (small _ hx) finite_r
  rw [first, List.findIdx_map]
  apply find_same
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  exact largest mem hi le (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Above the smallest normal, multiplication preserves exactly the
set of maximizing weights. No exponential or sum law is needed. -/
theorem first_one {w : W → W} (peak : one ∈ xs.map w)
    (small : ∀ x ∈ xs, (w x).toNat ≤ one.toNat) (lo : F.n < r.toNat)
    (hi : r.toNat ≤ one.toNat) :
    first (xs.map fun x => fmul (w x) r) = xs.findIdx fun x => w x == one := by
  rw [first_tied peak small hi]
  apply find_same
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  exact tie_one (small _ hx) lo (Nat.lt_of_le_of_lt hi (by decide))

def scaled (xs : List W) (p r : W) := xs.map fun x => fmul (weight p x) r

theorem index (law : AntitoneExp) (h : Peak xs p) (lo : F.n < r.toNat)
    (hi : r.toNat ≤ one.toNat) :
    first (scaled xs p r) = search xs p 0 := by
  have peak : one ∈ xs.map (weight p) := List.mem_map.mpr ⟨p, h.1, weight_self h.finite_peak⟩
  rw [scaled, first_one peak (fun _ hx => weights_le law h hx) lo hi]
  apply find_same
  intro x hx
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  exact peaks_tie law (h.2 x hx).1 h.finite_peak (h.2 x hx).2

theorem index_of_denominator (law : AntitoneExp) (h : Peak xs p) (hd : Denominator d)
    (small : d.toNat < 0x7e800000) :
    first (scaled xs p (fdiv one d)) = search xs p 0 :=
  index law h ((reciprocal_bound hd).2.mpr small) (peak_le_one hd)

def serialWinner (xs : List W) (p : W) := first (scaled xs p (fdiv one (serial xs p)))

/-- No length bound for the serial reference. -/
theorem serial_index (law : AntitoneExp) (h : Peak xs p) :
    serialWinner xs p = search xs p 0 := by
  obtain ⟨hd, cap_d⟩ := serial_bounds law h
  exact index_of_denominator law h hd (Nat.lt_of_le_of_lt cap_d (by decide))

/-- Both the addition order and grouping may vary. The index still
refers to the original row, before the permutation of the weights. -/
theorem tree_index (law : AntitoneExp) (h : Peak xs p) {ws : List W}
    (order : ws.Perm (xs.map (weight p))) (reduction : Tree ws d) (size : xs.length ≤ 2^64) :
    first (scaled xs p (fdiv one d)) = search xs p 0 := by
  have count : ws.length ≤ 2^64 := by simpa [order.length_eq] using size
  have peak : one ∈ ws := order.mem_iff.mpr (List.mem_map.mpr ⟨p, h.1, weight_self h.finite_peak⟩)
  have small : ∀ w ∈ ws, w.toNat ≤ one.toNat := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (order.mem_iff.mp hw)
    exact weights_le law h hx
  exact index_of_denominator law h (tree_bounds reduction small peak count).1
    (Nat.lt_of_le_of_lt (tree_upper reduction small count) (by decide))

end AsIf.SoftmaxArgmax.Reciprocal
