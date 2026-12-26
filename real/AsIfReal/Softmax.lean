import AsIfReal.Exp
import AsIfReal.Math64.Nearest
import AsIf.Optimizations.SoftmaxClasses
import AsIf.Optimizations.SoftmaxCertificate
import AsIf.Optimizations.SoftmaxLower
import AsIf.Optimizations.SoftmaxRow

/-!
The softmax cuts use the order of the generated binary32 exponential
on nonpositive inputs. Finite input logits can still give a shift of −∞.
This module discharges that common hypothesis from expf_correct.
-/

namespace AsIfReal
open AsIf.EFT.Lane AsIf.Grid AsIf.MathCore AsIf.SoftmaxArgmax

private theorem shifted_fields {i : ℕ} (hi : i < 0x7f800000) :
    finite (shifted i) ∧ val (shifted i) = -(value F.n i : ℤ) := by
  have code : (shifted i).toNat = 0x80000000 + i := by
    rw [shifted, BitVec.toNat_ofNat]
    omega
  have mag : (shifted i).toNat % 2^31 = i := by omega
  constructor
  · unfold finite
    rwa [F_sign, F_inf, mag]
  · rw [val_signed, mag, ite_eq_left (by omega)]

/-- A larger magnitude gives a smaller argument. Nearest-even rounding
preserves weak order, including ties and underflow to positive zero. -/
theorem expf_antitone : AsIf.SoftmaxArgmax.AntitoneExp := by
  intro i j hij hj
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · obtain ⟨fi, vi⟩ := shifted_fields (Nat.lt_of_le_of_lt hij hj)
    obtain ⟨fj, vj⟩ := shifted_fields hj
    -- Use the common midpoint theorem specialized to the binary32 grid.
    refine Math64.Nearest.mono (Math64.nearest32_iff.mpr (expf_correct fj))
      (Math64.nearest32_iff.mpr (expf_correct fi)) (Real.exp_le_exp.mpr ?_)
    unfold real
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [vj, vi, Int.cast_neg, Int.cast_natCast]
    exact neg_le_neg (by exact_mod_cast value_le.mpr hij)
  · rw [show shifted 0x7f800000 = 0xff800000#32 by decide +kernel, expf_special.2.1]
    exact Nat.zero_le _

variable {x y p d : W} {xs : List W}

theorem softmax_two (hx : finite x) (hy : finite y) :
    direct x y = second (probabilities (x, y)) :=
  pair_correct expf_antitone hx hy

theorem softmax_index (h : Peak xs p) (hd : Denominator d) :
    AsIf.SoftmaxArgmax.first (normalized xs p d) = search xs p (tag d) :=
  first_eq_search expf_antitone h hd

theorem softmax_tree (h : Peak xs p) (reduction : Tree (xs.map (weight p)) d)
    (size : xs.length ≤ 2^64) :
    AsIf.SoftmaxArgmax.first (normalized xs p d) = select (candidates xs p) d := by
  obtain ⟨hd, small⟩ := tree_denominator expf_antitone h reduction size
  exact (softmax_index h hd).trans (search_select xs p small)

theorem softmax_serial (h : Peak xs p) : PeakTest.decideRow xs p = winner xs p :=
  PeakTest.decideRow_correct expf_antitone h

/-- Neither the first index nor the peak value is supplied to the scan. -/
theorem softmax_row (op : Row.Normalization) (ne : xs ≠ [])
    (fin : ∀ x ∈ xs, finite x) :
    ∃ p, Peak xs p ∧ xs[AsIf.SoftmaxArgmax.first xs]? = some p ∧
      Row.evaluate op xs = some (Row.reference op xs p) :=
  Row.complete expf_antitone op ne fin

theorem softmax_decode {m : ℕ} (s : Prefix.Stream m) :
    Prefix.decode m (Prefix.main s) (Prefix.encode m (Prefix.side s)) = Prefix.answer s :=
  Prefix.decode_correct expf_antitone s

theorem softmax_guard {n k : ℕ} (actual : PeakTest.Rows n k p xs) :
    AsIf.Observation.Exact (PeakTest.Rows n k p) (fun ys => winner ys p) (PeakTest.guard n k p) :=
  PeakTest.exact_guard expf_antitone actual

theorem softmax_answers {k n : ℕ} (hp : finite p) (valid : k < n)
    (reject : PeakTest.guard n k p = none) :
    0 < k ∧ ∃ d, ∀ i ≤ k, PeakTest.Example p d n k i :=
  PeakTest.all_answers expf_antitone hp valid reject

theorem softmax_prefix (m : ℕ) :
    Prefix.Enough (Prefix.encode m) m ∧
      ∀ {k} (send : Prefix.Side → Fin k), Prefix.Enough send m → Prefix.cost m ≤ k :=
  Prefix.optimal expf_antitone m

end AsIfReal
