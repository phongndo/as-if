import AsIf.Optimizations.SoftmaxSum

/-!
The observation is the least index of a largest *rounded* probability.
The quadratic reference makes that tie rule explicit. The implementation
searches the shifted inputs for the first crossing of a selected cutoff.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane

variable {x y p d : W} {xs : List W}

def first (ys : List W) :=
  ys.findIdx (fun x => ys.all fun y => !(flt x y))

def normalized (xs : List W) (p d : W) :=
  xs.map fun x => fdiv (weight p x) d

def search (xs : List W) (p : W) (j : Nat) :=
  xs.findIdx fun x => decide (gap x p ≤ cutoff j)

theorem raw_lt (hx : x.toNat ≤ one.toNat) (hy : y.toNat ≤ one.toNat) :
    flt x y = true ↔ x.toNat < y.toNat := by
  have h1 := Nat.le_trans hx (by decide : one.toNat ≤ F.inf)
  have h2 := Nat.le_trans hy (by decide : one.toNat ≤ F.inf)
  have k1 : Ordered.word F x.toNat = Ordered.zero F + x.toNat := Ordered.word_pack F false h1
  have k2 : Ordered.word F y.toNat = Ordered.zero F + y.toNat := Ordered.word_pack F false h2
  unfold flt Ordered.ordLt
  rw [k1, k2, decide_eq_true_eq]
  unfold Ordered.zero
  omega

theorem largest {ys : List W} {top : W} (mem : top ∈ ys)
    (bound : top.toNat ≤ one.toNat) (le : ∀ y ∈ ys, y.toNat ≤ top.toNat) (hx : x ∈ ys) :
    (ys.all fun y => !(flt x y)) = true ↔ x = top := by
  rw [List.all_eq_true]
  constructor
  · intro all
    apply BitVec.eq_of_toNat_eq
    apply Nat.le_antisymm (le _ hx)
    apply Nat.le_of_not_gt
    intro lt
    have h := all top mem
    rw [(raw_lt (Nat.le_trans (le _ hx) bound) bound).mpr lt] at h
    contradiction
  · rintro rfl y hy
    have notlt := Nat.not_lt_of_le (le y hy)
    have ne := mt (raw_lt bound (Nat.le_trans (le _ hy) bound)).mp notlt
    rw [Bool.eq_false_iff.mpr ne]
    rfl

theorem find_same {f g : W → Bool} (h : ∀ x ∈ xs, f x = g x) :
    xs.findIdx f = xs.findIdx g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findIdx_cons, List.findIdx_cons, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A fixed peak and any common finite binary32 denominator at least one.
The denominator need not be the result of a particular reduction order. -/
theorem first_eq_search (law : AntitoneExp) (h : Peak xs p) (hd : Denominator d) :
    first (normalized xs p d) = search xs p (tag d) := by
  have mem : fdiv one d ∈ normalized xs p d :=
    List.mem_map.mpr ⟨p, h.1, by rw [weight_self h.finite_peak]⟩
  have le : ∀ y ∈ normalized xs p d, y.toNat ≤ (fdiv one d).toNat := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (normalize hd (weights_le law h hx)).1
  unfold first normalized search
  rw [List.findIdx_map]
  apply find_same
  intro x hx
  apply Bool.eq_iff_iff.mpr
  change (List.all (normalized xs p d) (fun y => !(flt (fdiv (weight p x) d) y))) = true ↔ _
  rw [largest mem (peak_le_one hd) le (List.mem_map.mpr ⟨x, hx, rfl⟩), decide_eq_true_eq]
  exact (classify law hd (nonpositive_sub (h.2 x hx).1 h.finite_peak (h.2 x hx).2)).2

/-- The wider cut is first. On a prefix a missing index is its length. -/
def candidates (xs : List W) (p : W) := (search xs p 1, search xs p 0)

def useWide (d : W) := fdiv prevOne d == fdiv one d

def select (indices : Nat × Nat) (d : W) :=
  if useWide d then indices.1 else indices.2

theorem search_select (xs : List W) (p : W) (small : d.toNat ≤ 0x7e800000) :
    search xs p (tag d) = select (candidates xs p) d := by
  rw [short_tag small]
  unfold select useWide candidates
  cases fdiv prevOne d == fdiv one d <;> rfl

def winner (xs : List W) (p : W) := first (normalized xs p (serial xs p))

theorem serial_select (law : AntitoneExp) (h : Peak xs p) :
    winner xs p = select (candidates xs p) (serial xs p) := by
  obtain ⟨hd, small⟩ := serial_bounds law h
  exact (first_eq_search law h hd).trans
    (search_select _ _ (Nat.le_trans small (by decide : cap ≤ 0x7e800000)))

/-- The denominator is evaluated only on disagreement. -/
def choose (xs : List W) (p : W) :=
  let indices := candidates xs p
  if indices.1 = indices.2 then indices.1 else select indices (serial xs p)

theorem choose_correct (law : AntitoneExp) (h : Peak xs p) :
    choose xs p = winner xs p := by
  rw [serial_select law h, choose]
  dsimp only
  split
  · rename_i eq
    rw [select, eq, ite_self]
  · rfl

/-- With only the normalizer bounds known, this guard is exact.
A fixed serial reduction can impose additional constraints on the sum. -/
theorem exact_guard (indices : Nat × Nat) :
    Observation.Exact (fun d => Denominator d ∧ d.toNat ≤ cap) (select indices)
      (if indices.1 = indices.2 then some indices.1 else none) := by
  apply Observation.exact_two
  · intro d _
    unfold select
    split <;> simp
  · exact ⟨0x403ffffe, by simp only [Denominator]; decide +kernel,
      ite_eq_left (by decide +kernel)⟩
  · exact ⟨0x403fffff, by simp only [Denominator]; decide +kernel,
      ite_eq_right (by decide +kernel)⟩

end AsIf.SoftmaxArgmax
