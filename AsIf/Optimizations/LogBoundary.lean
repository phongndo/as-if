import AsIf.Optimizations.ExpCut
import AsIf.Optimizations.Log2Boundary

/-!
Strict rounding in a binary format. The exact result must be above
every lower midpoint and below every upper one. A tie has no strict
rounding certificate. For the natural log of a ≥ 1, compare the
exponential of each nonnegative midpoint to a, using Euler's limit.
-/

namespace AsIf.StrictRound
open Grid Format Exp2Boundary

def inCell (f : Format) (above below : Nat → Prop) (r : Nat) :=
  r ≤ f.inf ∧ ∀ i < f.inf, (i < r → above (midpoint f i)) ∧ (r ≤ i → below (midpoint f i))

theorem unique {f : Format} {a b : Nat → Prop} {r s : Nat}
    (sep : ∀ p, a p → ¬ b p) (hr : inCell f a b r) (hs : inCell f a b s) : r = s := by
  have h₁ := hr.1
  have h₂ := hs.1
  rcases Nat.lt_trichotomy r s with lt | eq | gt
  · exact False.elim (sep _ ((hs.2 r (by omega)).1 lt) ((hr.2 r (by omega)).2 (Nat.le_refl _)))
  · exact eq
  · exact False.elim (sep _ ((hr.2 s (by omega)).1 gt) ((hs.2 s (by omega)).2 (Nat.le_refl _)))

theorem mid_mono (f : Format) {i j : Nat} (h : i ≤ j) : midpoint f i ≤ midpoint f j := by
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · exact eq ▸ Nat.le_refl _
  · exact Nat.le_of_lt (Nat.add_lt_add (increasing f.nt lt)
      (increasing f.nt (Nat.succ_lt_succ lt)))

theorem adjacent {f : Format} {a b : Nat → Prop} {r : Nat}
    (ha : ∀ {p q : Nat}, p ≤ q → a q → a p)
    (hb : ∀ {p q : Nat}, p ≤ q → b p → b q)
    (fin : r ≤ f.inf) (lo : a (midpoint f (r-1))) (hi : b (midpoint f r)) :
    inCell f a b r :=
  ⟨fin, fun _ _ => ⟨fun h => ha (mid_mono f (by omega)) lo, fun h => hb (mid_mono f h) hi⟩⟩

end AsIf.StrictRound

namespace AsIf.LogBoundary
open Format Exp2Boundary ExpCut Log2Boundary StrictRound

def magnitude (f : Format) (x : Ratio) (r : Nat) :=
  0 < x.d ∧ x.d ≤ x.n ∧
  inCell f (fun p => expLt p (divisor f) x) (fun p => expGt p (divisor f) x) r

theorem unique {f : Format} {x : Ratio} {r s : Nat}
    (hr : magnitude f x r) (hs : magnitude f x s) : r = s :=
  StrictRound.unique (fun _ => disjoint (Nat.pow_pos (by decide))) hr.2.2 hs.2.2

def check (B k : Nat) (f : Format) (x : Ratio) (r : Nat) : Bool :=
  decide (0 < x.d ∧ x.d ≤ x.n ∧ 0 < r ∧ r < f.inf) &&
  ltCheck B k (midpoint f (r-1)) (divisor f) x && gtCheck B k (midpoint f r) (divisor f) x

theorem check_sound {B k : Nat} {f : Format} {x : Ratio} {r : Nat}
    (hB : 0 < B) (h : check B k f x r) : magnitude f x r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hs, _, hf⟩, lo⟩, hi⟩ := h
  have hq : 0 < divisor f := Nat.pow_pos (by decide)
  exact ⟨hd, hs, adjacent (expLt_anti hq) (expGt_mono hq) (Nat.le_of_lt hf)
    (lt_sound hB hq lo) (gt_sound hB hq hi)⟩

/-- Finite binary32 input x. Exclude undefined logs and the signed-zero
case at argument one. Reciprocal gives magnitude for a negative result. -/
def rounded (f : Format) (plus : Bool) (x r : Nat) :=
  let a := argument plus x
  (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf ∧ a ≠ unit) ∧
  if a < unit then f.sign ≤ r ∧ magnitude f ⟨unit,a⟩ (r - f.sign)
  else magnitude f ⟨a,unit⟩ r

theorem rounded_unique {f : Format} {plus : Bool} {x r s : Nat}
    (hr : rounded f plus x r) (hs : rounded f plus x s) : r = s := by
  have a := hr.2
  have b := hs.2
  split at a <;> rename_i h
  · rw [ite_eq_left h] at b
    have e := unique a.2 b.2
    omega
  · rw [ite_eq_right h] at b
    exact unique a b

def cert (f : Format) (plus : Bool) (x r : Nat) : Bool :=
  let a := argument plus x
  decide (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf ∧ a ≠ unit) &&
  if a < unit then decide (f.sign ≤ r) && check (2^352) 128 f ⟨unit,a⟩ (r - f.sign)
  else check (2^352) 128 f ⟨a,unit⟩ r

theorem certified {f : Format} {plus : Bool} {x r : Nat}
    (h : cert f plus x r) : rounded f plus x r := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  split <;> rename_i ha
  · rw [ite_eq_left ha, Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.2.1, check_sound (Nat.pow_pos (by decide)) h.2.2⟩
  · rw [ite_eq_right ha] at h
    exact check_sound (Nat.pow_pos (by decide)) h.2

/-- The middle word is the unique binary64 rounding. Its RN narrowing
differs from the unique direct binary32 result. -/
def disagreement (x direct wide via : Nat) :=
  rounded binary32 false x direct ∧ rounded binary64 false x wide ∧
  IEEE754.f64ToF32Mode .rn wide = via ∧ direct ≠ via

theorem double_rounding :
    disagreement 0x3c413d3a 0xc08e158f 0xc011c2b1f0000000 0xc08e1590 ∧
    disagreement 0x41178feb 0x400fe5e7 0x4001fcbcf0000000 0x400fe5e8 ∧
    disagreement 0x4c5d65a5 0x418f034b 0x4031e06950000000 0x418f034a ∧
    disagreement 0x65d890d3 0x4254d1f9 0x404a9a3f10000000 0x4254d1f8 ∧
    disagreement 0x6f31a8ec 0x42845a89 0x40508b5110000000 0x42845a88 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨certified (by decide +kernel), certified (by decide +kernel),
      by decide +kernel, by decide⟩

end AsIf.LogBoundary
