import AsIf.Float.Lane
import AsIf.Float.TwoSumFamily

namespace AsIf.EFT.Lane
open Grid

variable {a b : Word}

theorem RN_unique {x y z : Int} (h : RN F x y) (g : RN F x z) : y = z := by
  have := h.pos
  have := h.neg
  have := g.pos
  have := g.neg
  have := h.mag
  have := g.mag
  omega

def excepted (a b : Word) :=
  ∃ j < 8388606, TwoSumFamily.inputs j = (val a,val b)

/-- A finite high word followed by a nonfinite first subtraction,
classified directly in terms of the decoded input pair. -/
theorem exceptional_iff (ha : finite a) (hb : finite b) :
    (finite (add a b) ∧ ¬finite (sub (add a b) a)) ↔ excepted a b := by
  unfold excepted
  rw [← TwoSumFamily.coverage]
  have h := add_result ha hb
  constructor
  · rintro ⟨hs,hv⟩
    refine ⟨fits ha,fits hb,_,h.spec hs,?_⟩
    rw [(sub_result hs ha).iff] at hv
    exact Classical.byContradiction hv
  · rintro ⟨_,_,s,hs,ho⟩
    have fin := h.iff.mpr (Nat.ne_of_lt hs.fin)
    rw [(sub_result fin ha).iff,RN_unique (h.spec fin) hs]
    exact ⟨fin, fun h => h ho⟩

def residual (a b : Word) : Word :=
  let s := add a b
  let v := sub s a
  add (sub a (sub s v)) (sub b v)

structure Correct (a b s e : Word) : Prop where
  sum : finite s
  rounded : RN F (val a + val b) (val s)
  error : finite e
  exact : val s + val e = val a + val b

theorem sum_error (ha : finite a) (hb : finite b)
    (hs : finite (add a b)) (safe : ¬excepted a b) :
    let s := add a b
    let v := sub s a
    let p := sub s v
    finite v ∧ finite p ∧ finite (sub a p) ∧ finite (sub b v) ∧
      Correct a b s (residual a b) := by
  have sr := (add_result ha hb).spec hs
  have hv : finite (sub (add a b) a) :=
    Classical.byContradiction fun bad => safe ((exceptional_iff ha hb).mp ⟨hs,bad⟩)
  have vr := (sub_result hs ha).spec hv
  obtain ⟨fp,fu,fw⟩ := components (by decide) (fits ha) (fits hb) sr vr
  obtain ⟨hp,ep⟩ := (sub_result hs hv).exact fp
  rw [← ep] at fu
  obtain ⟨hu,eu⟩ := (sub_result ha hp).exact fu
  obtain ⟨hw,ew⟩ := (sub_result hb hv).exact fw
  have h := add_result hu hw
  rw [eu,ew,ep,show val a - (val (add a b) - val (sub (add a b) a)) +
      (val b - val (sub (add a b) a)) = val a + val b - val (add a b) by omega] at h
  obtain ⟨hr,er⟩ := h.exact (sr.residual (fits ha) (fits hb))
  refine ⟨hv,hp,hu,hw,hs,sr,hr,?_⟩
  unfold residual
  dsimp only
  rw [er]
  omega

/-- Sorting the arguments by magnitude avoids the exceptional family.
The simpler three-operation algorithm then recovers exactly the same
signed integer error without a second high-part reconstruction. -/
theorem ordered (ha : finite a) (hb : finite b) (hs : finite (add a b))
    (order : (val b).natAbs ≤ (val a).natAbs) :
    ¬excepted a b ∧ Correct a b (add a b) (sub b (sub (add a b) a)) := by
  have sr := (add_result ha hb).spec hs
  obtain ⟨hv,ev⟩ := (sub_result hs ha).exact (sr.difference (fits ha) (fits hb) order)
  have err := sub_result hb hv
  rw [ev, show val b - (val (add a b) - val a) = val a + val b - val (add a b) by omega] at err
  obtain ⟨he,ee⟩ := err.exact (sr.residual (fits ha) (fits hb))
  exact ⟨fun bad => ((exceptional_iff ha hb).mpr bad).2 hv,hs,sr,he,by omega⟩

open Fused

def inf (z : Bool) : Word := BitVec.ofNat 32 (F.pack z F.inf)

private theorem sub_inf (ha : finite a) (z : Bool) : sub a (inf z) = inf (!z) := by
  have e : read F (neg (inf z)).toNat = .infinity (!z) := by
    cases z <;> decide +kernel
  unfold sub add
  rw [read_val ha,e]
  rfl

theorem overflow_word (ha : finite a) (hb : finite b)
    (over : Overflow F (val a - val b)) : ∃ z, sub a b = inf z := by
  rw [Int.sub_eq_add_neg, ← neg_val] at over
  unfold Overflow at over
  have store_inf (z : Bool) : ∃ r, store (val a + val (neg b)) z = inf r := by
    refine ⟨negative (val a + val (neg b)) z,?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [stored,over]
    unfold inf
    rw [BitVec.toNat_ofNat]
    cases negative (val a + val (neg b)) z <;> decide +kernel
  unfold sub add
  rw [read_val ha,read_val (finite_neg hb)]
  exact store_inf _

theorem exceptional_result (ha : finite a) (hb : finite b) (bad : excepted a b) :
    residual a b = 0x7fc00000#32 := by
  obtain ⟨hs,hv⟩ := (exceptional_iff ha hb).mpr bad
  rw [(sub_result hs ha).iff] at hv
  obtain ⟨z,h⟩ := overflow_word hs ha (Classical.byContradiction hv)
  unfold residual
  dsimp only
  rw [h,sub_inf hs z,sub_inf ha (!z),sub_inf hb z]
  cases z <;> decide +kernel

end AsIf.EFT.Lane
