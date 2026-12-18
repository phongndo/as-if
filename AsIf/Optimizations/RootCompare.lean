import AsIf.Float.Root
import AsIf.Float.Directed
import AsIf.Float.Format

/-!
Exact comparison of a nearest-even square root with a threshold in the same
format. No square root is needed in the replacement. The threshold can
be computed at compile time, hoisted, or evaluated at run time. Observable:
the comparison alone. The model has gradual underflow and no FP status,
traps or errno. It makes no assumptions on signs, NaNs or infinities.
-/

namespace AsIf.RootCompare

open Grid Format

/-- Ordered values 0 through `inf`, with `inf` representing +∞. -/
def sqrt (f : Format) (x : Nat) : Nat :=
  if x = f.inf then f.inf else root f.n f.q x f.last

/-- The two endpoints are explicit. Using infinity in the product for
`last` would give +∞ instead of the largest finite value. -/
def cut (f : Format) (i : Nat) : Nat :=
  if f.inf ≤ i then f.inf
  else if i = f.last then f.last
  else down f.n f.q f.last (product f.n i)

/-- A cheap certificate for a cut proposed by another implementation.
Only the two neighboring values need to be evaluated. -/
def certificate (f : Format) (i k : Nat) : Bool :=
  if f.inf ≤ i then k == f.inf
  else if i = f.last then k == f.last
  else decide (k ≤ f.last ∧ radicand f.n f.q k ≤ product f.n i ∧
    (k = f.last ∨ product f.n i < radicand f.n f.q (k+1)))

theorem certificate_iff (f : Format) (i k : Nat) :
    certificate f i k = true ↔ cut f i = k := by
  rw [certificate, cut]
  split
  · rw [beq_iff_eq]; exact eq_comm
  split
  · rw [beq_iff_eq]; exact eq_comm
  rw [decide_eq_true_eq]
  unfold radicand
  have ⟨b, spec⟩ := down_correct f.nt f.q f.last (product f.n i)
  constructor
  · intro ⟨hk, ok, next⟩
    have := (spec _ hk).mpr ok
    rcases next with eq | gt
    · omega
    by_cases last : k = f.last
    · omega
    have := spec (k+1) (by omega)
    omega
  · rintro rfl
    exact down_maximal f.nt _ _ _

theorem cut_iff (f : Format) {x : Nat} (hx : x ≤ f.inf) (i : Nat) :
    sqrt f x ≤ i ↔ x ≤ cut f i := by
  have endp := f.endpoint
  unfold sqrt cut
  by_cases h : x = f.inf
  · rw [ite_eq_left h, h]
    have := (down_correct f.nt f.q f.last (product f.n i)).1
    split
    · omega
    · split <;> omega
  rw [ite_eq_right h]
  have finite : x ≤ f.last := by omega
  have ⟨b, near⟩ := root_correct f.precision finite (q := f.q)
    (by rw [endp]; exact f.one)
  split
  · omega
  split
  · omega
  · rw [(down_correct f.nt f.q f.last (product f.n i)).2 x finite]
    exact Nat.lt_succ_iff.symm.trans (root_lt f.precision near i)

def source (f : Format) (xb yb : Nat) : Relation :=
  match f.classify xb, f.classify yb with
  | .nonneg x, .nonneg y =>
    let r := sqrt f x
    if r < y then .lt else if y < r then .gt else .eq
  | .nonneg _, .negative => .gt
  | _, _ => .uno

def target (f : Format) (xb yb : Nat) : Relation :=
  match f.classify xb, f.classify yb with
  | .nonneg x, .nonneg y =>
    if 0 < y ∧ x ≤ cut f (y-1) then .lt
    else if cut f y < x then .gt else .eq
  | .nonneg _, .negative => .gt
  | _, _ => .uno

theorem correct (f : Format) (xb yb : Nat) : target f xb yb = source f xb yb := by
  unfold target source
  cases hx : f.classify xb <;> cases f.classify yb <;> try rfl
  case nonneg.nonneg x y =>
    have b := classified hx
    have lt : (0 < y ∧ x ≤ cut f (y-1)) ↔ sqrt f x < y := by
      rw [← cut_iff f b]
      omega
    have gt : cut f y < x ↔ y < sqrt f x := by
      have := cut_iff f b y
      omega
    simp only [lt, gt]

theorem binary32 (p : BitVec 4) (x y : BitVec 32) :
    Relation.test p (target Format.binary32 x.toNat y.toNat) =
      Relation.test p (source Format.binary32 x.toNat y.toNat) :=
  congrArg _ (correct ..)

theorem binary64 (p : BitVec 4) (x y : BitVec 64) :
    Relation.test p (target Format.binary64 x.toNat y.toNat) =
      Relation.test p (source Format.binary64 x.toNat y.toNat) :=
  congrArg _ (correct ..)

end AsIf.RootCompare
