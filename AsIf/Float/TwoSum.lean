import AsIf.Float.FastTwoSum

/-!
Knuth TwoSum with no magnitude order requirement. Only the initial
sum and the first subtraction are required to round to finite values.
All remaining operations have exactly representable results.
-/

namespace AsIf.EFT
open Grid

variable {f : Format} {x a b s v p u w r : Int}

private theorem double_grid (f : Format) (i : Nat) :
    2 * value f.n i ≤ value f.n (i + f.n) ∧
    spacing f.n (i+f.n) ≤ 2 * spacing f.n i := by
  simp only [value,spacing,Nat.add_div_right i f.nt,Nat.add_mod_right,
    Nat.add_sub_cancel,Nat.succ_ne_zero,↓reduceIte]
  by_cases hz : i / f.n = 0
  · have := Nat.mod_lt i f.nt
    simp [hz]
    omega
  · have e : 2^(i / f.n) = 2 * 2^(i/f.n - 1) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
    simp only [hz,↓reduceIte,e]
    rw [Nat.mul_left_comm]
    omega

/-- In a binary format with at least three precision bits, rounding
the sum perturbs it by at most one quarter of the larger operand.
If that operand is subnormal, the sum is exact. -/
theorem RN.quarter (h : RN f (a+b) s) (prec : 4 ≤ f.n)
    (hb : Fits f b) (ab : a.natAbs ≤ b.natAbs) :
    4 * (a+b-s).natAbs ≤ b.natAbs := by
  have cap := h.twice hb (by omega)
  obtain ⟨i,_,eq⟩ := hb
  obtain ⟨d,q⟩ := double_grid f i
  have idx : round f 1 (a+b).natAbs ≤ i + f.n := by
    apply Nat.le_of_not_gt
    intro gt
    have := increasing f.nt gt
    rw [h.mag] at this
    omega
  have he := h.error
  have sp := spacing_mono (n := f.n) idx
  by_cases hz : i/f.n = 0
  · have g : spacing f.n (i+f.n) = 1 := by
      simp [spacing,Nat.add_div_right i f.nt,hz]
    omega
  · have le : 4 * spacing f.n i ≤ value f.n i := by
      unfold value
      rw [ite_eq_right hz]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem Fits.close (ha : Fits f a) (hb : Fits f b)
    (near : 2*(a-b).natAbs ≤ a.natAbs) : Fits f (a-b) := by
  obtain ⟨i,hi,vi⟩ := ha
  obtain ⟨j,hj,vj⟩ := hb
  obtain ⟨k,hk,eq⟩ := sterbenz f hi hj (by omega) (by omega)
  unfold distance at eq
  exact ⟨k,hk,by omega⟩

private theorem exact_first (h : RN f (a+b) s) (ha : Fits f a) (hb : Fits f b)
    (eq : v = s-a) :
    Fits f (s-v) ∧ Fits f (a-(s-v)) ∧ Fits f (b-v) := by
  rw [show s-v=a by omega, Int.sub_self, show b-v=a+b-s by omega]
  exact ⟨ha,Fits.zero f,h.residual ha hb⟩

/-- Once v is finite the next three differences are representable.
For the unordered case with |s| ≥ |a|, apply FastTwoSum to s and
−a. This recovers s-v and the rounding error of the first difference.
The remaining difference is covered by Sterbenz. -/
theorem components (prec : 4 ≤ f.n) (ha : Fits f a) (hb : Fits f b)
    (h : RN f (a+b) s) (hv : RN f (s-a) v) :
    Fits f (s-v) ∧ Fits f (a-(s-v)) ∧ Fits f (b-v) := by
  rcases Nat.le_total b.natAbs a.natAbs with ba|ab
  · exact exact_first h ha hb (hv.exact (h.difference ha hb ba))
  rcases Nat.le_total s.natAbs a.natAbs with sa|as'
  · have hs := h.cancel ha hb sa (Nat.le_trans sa ab)
    have eq : s-a = b := by omega
    exact exact_first h ha hb (hv.exact (by rw [eq]; exact hb))
  have sub : RN f (s + -a) v := by rwa [← Int.sub_eq_add_neg]
  have hp := (sub.difference h.fits ha.neg (by omega)).neg
  have he := (sub.residual h.fits ha.neg).neg
  have hq := h.quarter prec hb ab
  have hb' := hv.best hb
  rw [show -(v-s) = s-v by omega] at hp
  rw [show -(s + -a - v) = a-(s-v) by omega] at he
  exact ⟨hp,he,hb.close hv.fits (by omega)⟩

theorem twoSum (prec : 4 ≤ f.n) (ha : Fits f a) (hb : Fits f b)
    (hs : RN f (a+b) s) (hv : RN f (s-a) v)
    (hp : RN f (s-v) p) (hu : RN f (a-p) u) (hw : RN f (b-v) w)
    (hr : RN f (u+w) r) : s+r = a+b := by
  obtain ⟨fp,fu,fw⟩ := components prec ha hb hs hv
  have ep := hp.exact fp
  rw [← ep] at fu
  have eu := hu.exact fu
  have ew := hw.exact fw
  have fr : Fits f (u+w) := by rw [show u+w=a+b-s by omega]; exact hs.residual ha hb
  have := hr.exact fr
  omega

end AsIf.EFT
