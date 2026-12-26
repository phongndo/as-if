import AsIfReal.HypotErrors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Counting wrong widened norms on signed binary32 words

Each canonical copy gives both input orders and four sign assignments.
The count concerns result words. It leaves exception flags and the
execution of any particular enumeration outside the model.
-/

namespace AsIfReal.HypotCensus

open AsIf.Format (binary32)
open AsIf.HypotMidpoint (result32 result32_correct)

abbrev Input := BitVec 32 × BitVec 32

def magnitude (w : BitVec 32) := w.toNat % binary32.sign

/-- Round the squared sum and root in binary64 and then cast to binary32.
Keep the same infinity and canonical NaN dispatch as the reference. -/
def staged (x y : BitVec 32) : ℕ :=
  if magnitude x < binary32.inf ∧ magnitude y < binary32.inf then
    narrow (magnitude x) (magnitude y)
  else result32 x y

-- Keep the word enumeration opaque. Only membership in univ is used.
noncomputable local instance wordEnum : Fintype (BitVec 32) :=
  Classical.choice ⟨Fintype.ofEquiv (Fin (2^32))
    ⟨BitVec.ofFin, BitVec.toFin, by intro x; simp, by intro x; simp⟩⟩

open scoped Classical

noncomputable def Cell.inputs (r : Cell) : Finset Input :=
  Finset.univ.filter fun w =>
    magnitude w.1 < binary32.inf ∧ magnitude w.2 < binary32.inf ∧
    ∃ c < binary32.inf, r.Matches (magnitude w.1) (magnitude w.2) c

variable {r s : Cell} {w : Input}

theorem mem_inputs :
    w ∈ r.inputs ↔ magnitude w.1 < binary32.inf ∧ magnitude w.2 < binary32.inf ∧
      ∃ c < binary32.inf, r.Matches (magnitude w.1) (magnitude w.2) c := by
  simp only [Cell.inputs, Finset.mem_filter, Finset.mem_univ, true_and]

theorem disjoint (ne : r ≠ s) : Disjoint r.inputs s.inputs := by
  apply Finset.disjoint_left.mpr
  intro z hz gz
  obtain ⟨x, y, c, hc, a⟩ := mem_inputs.mp hz
  obtain ⟨_, _, b, hb, d⟩ := mem_inputs.mp gz
  have eq := ((hit_iff x y hc).mpr ⟨r, a⟩).cut_unique ((hit_iff x y hb).mpr ⟨s, d⟩)
  subst b
  exact ne (a.unique d)

theorem raw_errors (x y : BitVec 32) :
    staged x y ≠ result32 x y ↔ ∃ r : Cell, (x,y) ∈ r.inputs ∧ r.Wrong := by
  have ref (hx : magnitude x < binary32.inf) (hy : magnitude y < binary32.inf) :
      result32 x y = correct (magnitude x) (magnitude y) := by
    rw [result32_correct, ← AsIf.Hypot.hypot_abs]
    exact AsIf.Hypot.hypot_finite binary32 0x7fc00000 hx hy
  constructor
  · intro ne
    unfold staged at ne
    split at ne
    next h =>
      rw [ref h.1 h.2] at ne
      obtain ⟨c, hc, r, m, bad⟩ := (errors h.1 h.2).mp ne
      exact ⟨r, mem_inputs.mpr ⟨h.1, h.2, c, hc, m⟩, bad⟩
    next => exact False.elim (ne rfl)
  · rintro ⟨r, h, bad⟩
    obtain ⟨hx, hy, c, hc, m⟩ := mem_inputs.mp h
    rw [staged, ite_eq_left (And.intro hx hy), ref hx hy]
    exact (errors hx hy).mpr ⟨c, hc, r, m, bad⟩

/-! ### Recovering both signs, the order and the copy -/

private def sign (w : BitVec 32) := decide (binary32.sign ≤ w.toNat)

private def word (a : Bool) (m : ℕ) := BitVec.ofNat 32 (binary32.pack a m)

private theorem word_val (a : Bool) {m : ℕ} (h : m < binary32.sign) :
    (word a m).toNat = binary32.pack a m := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  change binary32.pack a m < 2 * binary32.sign
  unfold AsIf.Format.pack
  split <;> omega

private theorem unpack (a : Bool) {m : ℕ} (h : m < binary32.inf) :
    magnitude (word a m) = m ∧ sign (word a m) = a := by
  have small := h.trans binary32.room
  rw [magnitude, sign, word_val a small]
  exact AsIf.Format.packed a small

private theorem repack (w : BitVec 32) : word (sign w) (magnitude w) = w := by
  obtain ⟨a, m, h, eq⟩ := AsIf.Format.words (f := binary32) w.isLt
  obtain ⟨mag, neg⟩ := AsIf.Format.packed a h
  apply BitVec.eq_of_toNat_eq
  rw [sign, magnitude, eq, mag, neg, word_val a h]

private def emit (p : Copy r) (a b swap : Bool) : Input :=
  (word a (if swap then p.y else p.x), word b (if swap then p.x else p.y))

private theorem read_emit (p : Copy r) (a b swap : Bool) :
    magnitude (emit p a b swap).1 = (if swap then p.y else p.x) ∧
    magnitude (emit p a b swap).2 = (if swap then p.x else p.y) ∧
    sign (emit p a b swap).1 = a ∧ sign (emit p a b swap).2 = b := by
  have left : (if swap then p.y else p.x) < binary32.inf := by split; exact p.hy; exact p.hx
  have right : (if swap then p.x else p.y) < binary32.inf := by split; exact p.hx; exact p.hy
  exact ⟨(unpack a left).1, (unpack b right).1, (unpack a left).2, (unpack b right).2⟩

private theorem emitted (v : r.Valid) (p : Copy r) (a b swap : Bool) :
    let z := emit p a b swap
    magnitude z.1 < binary32.inf ∧ magnitude z.2 < binary32.inf ∧
      r.Matches (magnitude z.1) (magnitude z.2) p.c := by
  obtain ⟨x, y, _⟩ := read_emit p a b swap
  dsimp only
  rw [x, y]
  cases swap
  · exact ⟨p.hx, p.hy, v, p.center, (p.range v).1, .inl p.legs⟩
  · exact ⟨p.hy, p.hx, v, p.center, (p.range v).1, .inr p.legs⟩

/-- A chosen order and two independent signs give distinct raw inputs.
The common cut identifies the copy before the order is recovered. -/
theorem Cell.Valid.input_count (v : r.Valid) :
    r.inputs.card = 8 * (253 - r.d) := by
  let f : (Bool × Bool × Bool) × Copy r → ↥r.inputs := fun ⟨⟨a, b, t⟩, p⟩ =>
    let h := emitted v p a b t
    ⟨emit p a b t, mem_inputs.mpr ⟨h.1, h.2.1, p.c, p.hc, h.2.2⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, b, t⟩, p⟩ ⟨⟨a', b', t'⟩, q⟩ eq
      have same : emit p a b t = emit q a' b' t' := congrArg Subtype.val eq
      obtain ⟨x, y, m⟩ := emitted v p a b t
      obtain ⟨x', y', m'⟩ := emitted v q a' b' t'
      have h := (hit_iff x y p.hc).mpr ⟨r, m⟩
      rw [same] at h
      have cut := h.cut_unique ((hit_iff x' y' q.hc).mpr ⟨r, m'⟩)
      have copies := p.same q v (congrArg HypotGrid.exponent cut)
      subst q
      obtain ⟨u, _, sa, sb⟩ := read_emit p a b t
      obtain ⟨u', _, sa', sb'⟩ := read_emit p a' b' t'
      rw [same] at u sa sb
      have order : t = t' := by
        have e := u.symm.trans u'
        have ne := (p.distinct v).2.2
        cases t <;> cases t'
        · rfl
        · exact False.elim (ne e)
        · exact False.elim (ne e.symm)
        · rfl
      rw [sa.symm.trans sa', sb.symm.trans sb', order]
    · rintro ⟨⟨x, y⟩, mem⟩
      obtain ⟨hx, hy, c, hc, m⟩ := mem_inputs.mp mem
      rcases m.inputs with legs | legs
      · let p : Copy r := ⟨magnitude x, magnitude y, c, hx, hy, hc, m.center, legs⟩
        refine ⟨((sign x, sign y, false), p), Subtype.ext ?_⟩
        exact Prod.ext (repack x) (repack y)
      · let p : Copy r := ⟨magnitude y, magnitude x, c, hy, hx, hc, m.center, legs⟩
        refine ⟨((sign x, sign y, true), p), Subtype.ext ?_⟩
        exact Prod.ext (repack x) (repack y)
  have two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [← Nat.card_eq_finsetCard, ← Nat.card_eq_of_bijective f bij,
    Nat.card_prod, Nat.card_prod, Nat.card_prod, two, v.copies]

/-- The completeness premise below is attainable by finite bounds on
the four fields. This argument does not certify a specific archive. -/
theorem complete_exists : ∃ cells : Finset Cell, ∀ r : Cell, r ∈ cells ↔ r.Valid := by
  let box := Finset.range 12 ×ˢ (Finset.range (2^24) ×ˢ
    (Finset.range (2^25) ×ˢ Finset.range (2^25)))
  let make (a : ℕ × ℕ × ℕ × ℕ) : Cell := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2⟩
  refine ⟨(box.image make).filter Cell.Valid, fun r => ?_⟩
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨And.right, fun v => ⟨?_, v⟩⟩
  refine ⟨(r.d, r.n, r.k, r.X), ?_, rfl⟩
  simp only [box, Finset.mem_product, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le v.denom, v.small, v.hi, v.factors.2.1.trans v.hi⟩

/-- The completeness premise belongs to the supplied finite collection.
Every left-hand mismatch contributes to one term on the right. -/
theorem error_count (cells : Finset Cell) (complete : ∀ r : Cell, r ∈ cells ↔ r.Valid) :
    Nat.card {w : Input // staged w.1 w.2 ≠ result32 w.1 w.2} =
      ∑ r ∈ cells.filter Cell.Wrong, 8 * (253 - r.d) := by
  let bad := cells.filter Cell.Wrong
  have spec (z : Input) :
      z ∈ bad.biUnion Cell.inputs ↔ staged z.1 z.2 ≠ result32 z.1 z.2 := by
    rw [Finset.mem_biUnion, raw_errors]
    constructor
    · rintro ⟨r, h, input⟩
      exact ⟨r, input, (Finset.mem_filter.mp h).2⟩
    · rintro ⟨r, input, wrong⟩
      obtain ⟨_, _, _, _, m⟩ := mem_inputs.mp input
      exact ⟨r, Finset.mem_filter.mpr ⟨(complete r).mpr m.valid, wrong⟩, input⟩
  have apart : (bad : Set Cell).PairwiseDisjoint Cell.inputs := fun _ _ _ _ ne => disjoint ne
  rw [Nat.subtype_card _ spec, Finset.card_biUnion apart]
  exact Finset.sum_congr rfl fun r h => ((complete r).mp (Finset.mem_filter.mp h).1).input_count

end AsIfReal.HypotCensus
