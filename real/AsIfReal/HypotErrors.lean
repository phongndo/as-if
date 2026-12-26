import AsIfReal.HypotCensus

/-!
# Exactly which widened norms round incorrectly?

On finite binary32 magnitudes, uncorrected narrowing is wrong precisely
on the rows selected by the integer census and its parity test. Each error
crosses exactly one cut. This conclusion includes underflow and overflow.
-/

namespace AsIfReal.HypotCensus

open AsIf AsIf.Grid AsIf.Format AsIf.Hypot AsIf.HypotExact AsIf.HypotMidpoint
open HypotGrid (exponent coefficient)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

def sum (x y : ℕ) := value binary32.n x ^ 2 + value binary32.n y ^ 2

private abbrev D := 2^f32ToF64Shift
private def rootCode (x y : ℕ) := wide binary64 (sum x y * D^2)

def narrow (x y : ℕ) := round binary32 D (value binary64.n (rootCode x y))

def correct (x y : ℕ) := mag binary32 (sum x y)

private abbrev boundary (c : ℕ) := value binary32.n c + value binary32.n (c+1)

variable {x y c : ℕ} {r : Cell}

private theorem narrow_cut (x y : ℕ) (hc : c < binary32.inf) :
    c < narrow x y ↔
      boundary c * D < 2 * value binary64.n (rootCode x y) ∨
        (boundary c * D = 2 * value binary64.n (rootCode x y) ∧ c%2 = 1) := by
  rw [narrow, (round_correct binary32 (Nat.two_pow_pos _) _).2 c hc,
    Above, ← Nat.mul_add, Nat.mul_comm D]

/-- The wide pipeline fixes every squared narrow boundary. -/
private theorem fixed (hc : c < binary32.inf) :
    ∃ m : ℕ, 2 * value binary64.n m = boundary c * D ∧
        4 * value binary64.n m ^ 2 = midpoint4 binary32.n c * D^2 ∧
        wide binary64 (value binary64.n m ^ 2) = m := by
  obtain ⟨m, hm, _, center⟩ := midpoint hc
  obtain ⟨p, hp, square⟩ := midpoint_square hc
  have scale : 4 * value binary64.n m ^ 2 = midpoint4 binary32.n c * D^2 := by
    have eq := congrArg (fun a : ℕ => a^2) center
    rw [Nat.mul_pow, Nat.mul_pow] at eq
    exact eq
  exact ⟨m, center, scale, wide_exact binary64 hm.le hp.le
    (Nat.mul_left_cancel (by decide : 0 < 4) (scale.trans square.symm))⟩

/-- At any unhit cut monotonicity preserves the strict side. -/
theorem off (hc : c < binary32.inf) (miss : ¬ Hit x y c) :
    c < narrow x y ↔ c < correct x y := by
  obtain ⟨m, center, scale, fix⟩ := fixed hc
  rw [narrow_cut x y hc, ← center, correct, (mag_correct _ _).2 c hc, AboveSq]
  change 2 * value binary64.n (rootCode x y) ≠ boundary c * D at miss
  rw [← center] at miss
  rcases lt_or_gt_of_ne miss with lt | gt
  · have below : 4 * sum x y < midpoint4 binary32.n c := by
      by_contra! h
      have le := Nat.mul_le_mul_right (D^2) h
      rw [← scale, Nat.mul_assoc, mul_le_mul_iff_right₀ (by decide : (0:ℕ) < 4)] at le
      have eq := wide_mono binary64 le
      rw [fix] at eq
      exact lt.not_ge (Nat.mul_le_mul_left 2 (monotone binary64.nt eq))
    omega
  · have above : midpoint4 binary32.n c < 4 * sum x y := by
      by_contra! h
      have le := Nat.mul_le_mul_right (D^2) h
      rw [← scale, Nat.mul_assoc, mul_le_mul_iff_right₀ (by decide : (0:ℕ) < 4)] at le
      have eq := wide_mono binary64 le
      rw [fix] at eq
      exact gt.not_ge (Nat.mul_le_mul_left 2 (monotone binary64.nt eq))
    omega

private theorem Cell.Legs.squared {j : ℕ} (legs : r.Legs j x y) :
    4 * sum x y * 4^r.d = (r.X^2 * 4^r.d + r.n^2) * (2^j)^2 := by
  have q : 4^r.d = (2^r.d)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
  rw [q, sum]
  obtain ⟨xleg, yleg⟩ := legs
  rw [pow_succ] at yleg
  calc
    _ = (value binary32.n x * 2)^2 * (2^r.d)^2 +
        (value binary32.n y * (2^r.d * 2))^2 := by ring
    _ = _ := by rw [xleg, yleg]; ring

private theorem Cell.Matches.parity (m : r.Matches x y c) :
    (c%2 = 1 ↔ r.k%4 = 3) := by
  have eq := m.center
  unfold coefficient at eq
  split at eq <;> omega

/-- `upper` is the true rounding direction, even when the norm is
exactly a midpoint. The uncorrected cast uses only `k mod 4`. -/
def Cell.Upper (r : Cell) : Prop :=
  r.k^2 * 4^r.d < r.X^2 * 4^r.d + r.n^2 ∨
    (r.k^2 * 4^r.d = r.X^2 * 4^r.d + r.n^2 ∧ r.k%4 = 3)

def Cell.Wrong (r : Cell) : Prop :=
  (r.k%4 = 1 ∧ r.k^2 * 4^r.d < r.X^2 * 4^r.d + r.n^2) ∨
  (r.k%4 = 3 ∧ r.X^2 * 4^r.d + r.n^2 < r.k^2 * 4^r.d)

theorem Cell.Matches.side (m : r.Matches x y c) (hc : c < binary32.inf) :
    (c < correct x y ↔ r.Upper) := by
  have lhs : midpoint4 binary32.n c * 4^r.d = r.k^2 * 4^r.d * (2^exponent c)^2 := by
    change AsIf.MathCore.mid c ^ 2 * 4^r.d = _
    rw [HypotGrid.mid_eq, m.center]
    ring
  have rhs : 4 * sum x y * 4^r.d = (r.X^2 * 4^r.d + r.n^2) * (2^exponent c)^2 := by
    rcases m.inputs with a | a
    · exact a.squared
    · rw [show sum x y = sum y x by unfold sum; exact Nat.add_comm _ _]
      exact a.squared
  rw [correct, (mag_correct _ _).2 c hc, AboveSq, m.parity, Cell.Upper]
  have p : 0 < 4^r.d := by positivity
  have q : 0 < (2^exponent c)^2 := by positivity
  rw [← Nat.mul_lt_mul_right p, lhs, rhs, Nat.mul_lt_mul_right q]
  have eq : midpoint4 binary32.n c = 4 * sum x y ↔
      r.k^2 * 4^r.d = r.X^2 * 4^r.d + r.n^2 := by
    constructor
    · intro h
      apply Nat.mul_right_cancel q
      rw [← lhs, ← rhs, h]
    · intro h
      apply Nat.mul_right_cancel p
      rw [lhs, rhs, h]
  rw [eq]

private theorem Cell.Matches.cross (m : r.Matches x y c)
    (hx : x < binary32.inf) (hy : y < binary32.inf) (hc : c < binary32.inf) :
    (¬ (c < narrow x y ↔ c < correct x y)) ↔ r.Wrong := by
  have h := (hit_iff hx hy hc).mpr ⟨_, m⟩
  change 2 * value binary64.n (rootCode x y) = boundary c * D at h
  have odd := m.valid.factors.2.2.1
  rw [narrow_cut x y hc, h, m.side hc, Cell.Upper, Cell.Wrong]
  have := m.parity
  omega

private theorem limits (x y : ℕ) :
    narrow x y ≤ binary32.inf ∧ correct x y ≤ binary32.inf :=
  ⟨(round_correct binary32 (Nat.two_pow_pos _) _).1, (mag_correct binary32 _).1⟩

/-- Every failure has a unique cut, and the failure crosses that cut by
one word. The value of `binary32.inf` is the overflow code. -/
theorem errors (hx : x < binary32.inf) (hy : y < binary32.inf) :
    narrow x y ≠ correct x y ↔
      ∃ c < binary32.inf, ∃ r : Cell, r.Matches x y c ∧ r.Wrong := by
  constructor
  · intro ne
    obtain ⟨n, t⟩ := limits x y
    let c := min (narrow x y) (correct x y)
    have hi : c < binary32.inf := by unfold c; omega
    have diff : ¬ (c < narrow x y ↔ c < correct x y) := by unfold c; omega
    have hit : Hit x y c := Classical.byContradiction fun miss => diff (off hi miss)
    obtain ⟨r, m⟩ := (hit_iff hx hy hi).mp hit
    exact ⟨c, hi, r, m, (m.cross hx hy hi).mp diff⟩
  · rintro ⟨c, hc, r, m, wrong⟩ eq
    exact (m.cross hx hy hc).mpr wrong (by rw [eq])

theorem adjacent (x y : ℕ) :
    narrow x y ≤ correct x y + 1 ∧ correct x y ≤ narrow x y + 1 := by
  obtain ⟨n, t⟩ := limits x y
  have uniq {i j : ℕ} (hi : i < binary32.inf) (hj : j < binary32.inf)
      (di : ¬ (i < narrow x y ↔ i < correct x y))
      (dj : ¬ (j < narrow x y ↔ j < correct x y)) : i = j := by
    have a : Hit x y i := Classical.byContradiction fun miss => di (off hi miss)
    have b : Hit x y j := Classical.byContradiction fun miss => dj (off hj miss)
    exact a.cut_unique b
  constructor
  · by_contra! h
    have := uniq (i := correct x y) (j := correct x y + 1) (by omega)
      (by omega) (by omega) (by omega)
    omega
  · by_contra! h
    have := uniq (i := narrow x y) (j := narrow x y + 1) (by omega)
      (by omega) (by omega) (by omega)
    omega

end AsIfReal.HypotCensus
