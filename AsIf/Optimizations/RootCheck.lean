import AsIf.Optimizations.RootCompare
import AsIf.Semantics.Filter

namespace AsIf.RootCompare

open Format

/-- Independent specification of the comparison as an expression over
input ranks. The proposed strict and inclusive cuts are checked separately. -/
def reference (f : Format) (yb : Nat) (p : BitVec 4) (lo hi : Nat) : Filter :=
  let bit r := Filter.lit (Relation.test p r)
  let valid := Filter.gt f.last
  match f.classify yb with
  | .nan => bit .uno
  | .negative => .branch valid (bit .gt) (bit .uno)
  | .nonneg y =>
    let below := if y = 0 then Filter.lit false else .le (f.inf + lo)
    .branch valid (.branch below (bit .lt)
      (.branch (.gt (f.inf + hi)) (bit .gt) (bit .eq))) (bit .uno)

def certified (f : Format) (yb lo hi : Nat) : Bool :=
  match f.classify yb with
  | .nonneg y => (y == 0 || certificate f (y-1) lo) && certificate f y hi
  | _ => true

theorem reference_correct (f : Format) (xb yb : Nat) (p : BitVec 4)
    {lo hi : Nat} (h : certified f yb lo hi = true) :
    Filter.eval (f.rank xb) (reference f yb p lo hi) = Relation.test p (source f xb yb) := by
  rw [← correct]
  simp only [reference, target, Format.rank]
  have endp := f.endpoint
  cases hx : f.classify xb with
  | nan => cases f.classify yb <;> rfl
  | negative =>
    have le := negative_rank hx
    cases f.classify yb <;> simp [Filter.eval, Nat.not_lt.mpr le]
  | nonneg x =>
    have pos : f.last < f.inf + x := by omega
    cases hy : f.classify yb with
    | nan | negative => simp [Filter.eval, pos]
    | nonneg y =>
      simp only [certified, hy, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        certificate_iff] at h
      rw [← h.2]
      by_cases zero : y = 0
      · simp [Filter.eval, pos, zero]
        split <;> rfl
      · have low := h.1.resolve_left zero
        simp [Filter.eval, pos, zero, ← low, Nat.pos_of_ne_zero zero]
        split
        · rfl
        · split <;> rfl

/-- Check a lowered Boolean expression for one constant and predicate.
The parser which supplies `code` is outside this theorem. -/
def check (f : Format) (yb : Nat) (p : BitVec 4) (lo hi : Nat) (code : Filter) : Bool :=
  certified f yb lo hi && Filter.agrees (code.bounded (2*f.inf))
    ((reference f yb p lo hi).bounded (2*f.inf))

theorem sound {f : Format} {yb : Nat} {p : BitVec 4} {lo hi : Nat} {code : Filter}
    (h : check f yb p lo hi code = true) (xb : Nat) :
    Filter.eval (f.rank xb) code = Relation.test p (source f xb yb) := by
  rw [check, Bool.and_eq_true, Filter.agrees_iff] at h
  have eq := h.2 (f.rank xb)
  rw [Filter.bounded_eval _ (f.rank_bound xb), Filter.bounded_eval _ (f.rank_bound xb)] at eq
  exact eq.trans (reference_correct f xb yb p h.1)

end AsIf.RootCompare
