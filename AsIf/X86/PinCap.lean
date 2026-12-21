import AsIf.X86.PinBound

/-!
How large can a single initially-zero rounded accumulator become?

For a maximum step of d units, the first power of two with upward
spacing at least 2d is a barrier. Below it every positive step of size
d rounds strictly upward. This proves a *least* bound when that step
is attainable. Step sizes here count units of the least subnormal.

The application is to the separate accumulator lanes of the NVFP4 ×
Q8_0 dot, before horizontal addition. A width bound counts elementary
products inside one FMA. It says nothing about the number of FMAs.
-/

namespace AsIf.X86.PinCap
open Format Grid Optimizations.NVScale Optimizations.NVMinimal PinBound

/-- For d ≥ 2 this is the code at the first binade where 2d fits
inside the upward spacing. The binade must be finite. -/
def boundary (f : Format) (d : Nat) : Nat := f.n * ((d - 1).log2 + 3)

theorem barrier (f : Format) (evenCount : f.n % 2 = 0) {d : Nat} (hd : 2 ≤ d)
    (fits : boundary f d < f.inf) :
    (∀ x ≤ value f.n (boundary f d) + d, round f 1 x ≤ boundary f d) ∧
    (∀ i < boundary f d, i < round f 1 (value f.n i + d)) := by
  let j := (d - 1).log2
  have h : d - 1 ≠ 0 := by omega
  have ⟨lower, upper⟩ := (Nat.log2_eq_iff (k := j) h).mp rfl
  have mid : 2^(j + 1) < 2*d := by rw [Nat.pow_succ]; omega
  constructor
  · apply (round_cap_iff f fits d).mpr
    have top : spacing f.n (boundary f d) = 2^(j+2) := by
      rw [spacing, boundary, Nat.mul_div_cancel_left _ f.nt]
      rfl
    rw [top, Nat.pow_succ]
    have even : boundary f d % 2 = 0 := by
      rw [boundary, Nat.mul_mod, evenCount]
      simp
    omega
  · intro i hi
    have lt : i / f.n < j + 3 :=
      (Nat.div_lt_iff_lt_mul f.nt).mpr (by rw [Nat.mul_comm]; exact hi)
    have smaller : spacing f.n i < 2*d :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right Nat.zero_lt_two
        (show i / f.n - 1 ≤ j + 1 by omega)) mid
    apply ((round_correct f (by decide : 0 < 1) _).2 i (Nat.lt_trans hi fits)).mpr
    rw [Nat.one_mul, Nat.one_mul, Grid.step f.nt]
    exact Or.inl (by omega)

private abbrev F := binary32

def maxHalf : Half := ⟨0x7bff, by decide⟩

def maxStep (width : Nat) : Nat := width * (12 * 127) * productUnits 126 maxHalf

theorem maxStep_value (k : Nat) : maxStep k = k * 22361493504 * 2^149 := by
  rw [maxStep, Nat.mul_assoc k, Nat.mul_assoc k]
  exact congrArg (k * ·) (by decide)

theorem upper_step {k : Nat} {g : Group} (h : g.lanes.length ≤ k) :
    (total g.terms).natAbs ≤ maxStep k := by
  rw [g.sum, Int.natAbs_mul, Int.natAbs_natCast]
  have hs := monotone (n := 8) (by decide) (show g.s.val ≤ 126 by omega)
  have hd := monotone binary16.nt (Nat.le_sub_one_of_lt g.d.isLt)
  exact Nat.mul_le_mul (Nat.le_trans g.raw_bound (Nat.mul_le_mul_right _ h))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hd))

/-- All lanes choose the positive, largest magnitude nibble and integer. -/
def maximal (k : Nat) (hk : k ≤ 16) : Group :=
  ⟨126, maxHalf, List.replicate k ⟨7, 127, by decide⟩, by simpa using hk⟩

theorem maximal_value (k : Nat) (hk : k ≤ 16) :
    total (maximal k hk).terms = (maxStep k : Int) := by
  have raw (n : Nat) :
      ((List.replicate n (⟨7, 127, by decide⟩ : Lane)).map Lane.raw).sum =
        ↑(n * (12 * 127)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.succ_mul n,
        Int.natCast_add, Int.add_comm]
      rfl
  rw [Group.sum, Group.raw, maxStep, Int.natCast_mul]
  simp only [maximal, raw]

def limit (k : Nat) := boundary F (maxStep k)

private theorem fits {k : Nat} (h : 1 ≤ k) (hk : k ≤ 16) :
    2 ≤ maxStep k ∧ limit k < F.inf := by
  have lo := Nat.mul_le_mul_right (productUnits 126 maxHalf)
    (Nat.mul_le_mul_right (12*127) h)
  have hi := Nat.mul_le_mul_right (productUnits 126 maxHalf)
    (Nat.mul_le_mul_right (12*127) hk)
  have big : 2 ≤ maxStep k := Nat.le_trans (by decide) lo
  have small : maxStep k ≤ 2^188 := Nat.le_trans hi (by decide)
  have exp : (maxStep k - 1).log2 < 188 :=
    (Nat.log2_lt (by omega)).mpr (by omega)
  exact ⟨big, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left F.n
    (show (maxStep k - 1).log2 + 3 ≤ 190 by omega)) (by decide)⟩

private theorem step_word {w : Nat} (h : Bounded w) (g : Group) (nan : Nat) :
    g.step nan w = word (total g.terms + EFT.signedVal F w) := by
  obtain ⟨v, rfl, _, hv⟩ := h
  exact g.step_word nan (Nat.le_trans hv (by decide))

private theorem advance {k : Nat} (lo : 1 ≤ k) (hi : k ≤ 16)
    {w : Nat} (h : Bounded w) (within : w % F.sign ≤ limit k) (nan : Nat)
    (g : Group) (width : g.lanes.length ≤ k) : g.step nan w % F.sign ≤ limit k := by
  have ⟨hd, fit⟩ := fits lo hi
  have old : (EFT.signedVal F w).natAbs ≤ value F.n (limit k) := by
    unfold EFT.signedVal
    split <;> simpa using monotone F.nt within
  have bound := Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (upper_step width) old)
  rw [Nat.add_comm (maxStep k)] at bound
  have cap := (barrier F (by decide) hd fit).1 _ bound
  have small := Nat.lt_of_le_of_lt cap (Nat.lt_trans fit F.room)
  rw [step_word h, word, (packed _ small).1]
  exact cap

theorem upper {k : Nat} (lo : 1 ≤ k) (hi : k ≤ 16) (nan : Nat) (gs : List Group)
    (width : ∀ g ∈ gs, g.lanes.length ≤ k) :
    run nan gs % F.sign ≤ limit k := by
  have result : Bounded (run nan gs) ∧ run nan gs % F.sign ≤ limit k :=
    gs.foldlRecOn (motive := fun w => Bounded w ∧ w % F.sign ≤ limit k)
      (fun w g => g.step nan w) ⟨Bounded.zero, by simp⟩
      (fun _ h g hg => ⟨h.1.step nan g, advance lo hi h.1 h.2 nan g (width g hg)⟩)
  exact result.2

private theorem round_step {d w : Nat} (hd : 2 ≤ d) (fit : boundary F d < F.inf)
    (le : w ≤ boundary F d) :
    min (w + 1) (boundary F d) ≤ round F 1 (value F.n w + d) ∧
      round F 1 (value F.n w + d) ≤ boundary F d := by
  have ⟨top, below⟩ := barrier F (by decide) hd fit
  refine ⟨?_, top _ (Nat.add_le_add (monotone F.nt le) (Nat.le_refl _))⟩
  · rcases Nat.eq_or_lt_of_le le with eq | lt
    · have point := round_exact F (by decide : 0 < 1) (Nat.le_trans le (Nat.le_of_lt fit))
      rw [Nat.one_mul] at point
      have mono := round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
        (Nat.mul_le_mul_left 1 (Nat.le_add_right (value F.n w) d))
      rw [point] at mono
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans (Nat.le_of_eq eq.symm) mono)
    · exact Nat.le_trans (Nat.min_le_left ..) (below w lt)

private theorem positive_word (z : Nat) : word (z : Int) = round F 1 z := by
  have nonneg : ¬(z : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg z)
  simp [word, pack, F, nonneg]

private theorem next_positive {w d : Nat} {g : Group} (h : Bounded w)
    (small : w < F.sign) (inc : total g.terms = ↑d) (nan : Nat) :
    g.step nan w = round F 1 (value F.n w + d) := by
  have sign : EFT.signedVal F w = (value F.n w : Int) := by
    simp [EFT.signedVal, Nat.not_le.mpr small, Nat.mod_eq_of_lt small]
  rw [step_word h, inc, sign, Int.add_comm, ← Int.natCast_add, positive_word]

private theorem step_maximal {k : Nat} (lo : 1 ≤ k) (hi : k ≤ 16) (nan : Nat)
    {w : Nat} (h : Bounded w) (le : w ≤ limit k) :
    min (w + 1) (limit k) ≤ (maximal k hi).step nan w ∧
      (maximal k hi).step nan w ≤ limit k := by
  have ⟨hd, fit⟩ := fits lo hi
  have small := Nat.lt_of_le_of_lt le (Nat.lt_trans fit F.room)
  rw [next_positive h small (maximal_value k hi) nan]
  exact round_step hd fit le

/-- Repeated maximal steps attain the bound in at most one update per
positive code. This is a loose bound on the iteration count. -/
theorem attained {k : Nat} (lo : 1 ≤ k) (hi : k ≤ 16) (nan : Nat) {n : Nat}
    (enough : limit k ≤ n) : run nan (List.replicate n (maximal k hi)) = limit k := by
  have growth (j : Nat) :
      let w := run nan (List.replicate j (maximal k hi))
      min j (limit k) ≤ w ∧ w ≤ limit k := by
    induction j with
    | zero => simp [run]
    | succ j ih =>
      rw [List.replicate_succ']
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have step := step_maximal lo hi nan (bounded nan _) ih.2
      simp only [run] at step ih
      omega
  have g := growth n
  omega

/-- Necessary and sufficient bound, including every mixed-sign sequence. -/
theorem sharp {k : Nat} (lo : 1 ≤ k) (hi : k ≤ 16) (nan b : Nat) :
    (∀ gs : List Group, (∀ g ∈ gs, g.lanes.length ≤ k) →
      run nan gs % F.sign ≤ b) ↔ limit k ≤ b := by
  constructor
  · intro h
    have cap := h (List.replicate (limit k) (maximal k hi)) (by
      intro g mem
      rw [(List.mem_replicate.mp mem).2]
      simp [maximal])
    rw [attained lo hi nan (Nat.le_refl _),
      Nat.mod_eq_of_lt (Nat.lt_trans (fits lo hi).2 F.room)] at cap
    exact cap
  · exact fun le gs width => Nat.le_trans (upper lo hi nan gs width) le

/-- The VNNI lane accumulates four products at a time, whereas the
16-way group corresponds to another supported reduction. -/
theorem limits :
    limit 4 = 0x5e000000 ∧ value binary32.n (limit 4) = 2^(149+61) ∧
    limit 16 = 0x5f000000 ∧ value binary32.n (limit 16) = 2^(149+63) := by decide

end AsIf.X86.PinCap
