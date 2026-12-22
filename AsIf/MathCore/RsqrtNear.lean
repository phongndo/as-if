import AsIf.MathCore.RsqrtTools
import AsIf.MathCore.Source

/-!
The arithmetic of `as_if_rsqrtf_cr` between its integer steps, for an argument `a` in `[1,4)`.
The errors are followed by hand, as the distance of `a*y^2` from 1: a Newton step squares it.
The polished root is within 1.1 spacings of `1/sqrt a`. Both sign tests at the end are right
when `a*M^2` is at least `2^-42` away from 1.
-/

namespace AsIf.Rsqrt
open MathCore Real32 Model EFT.Lane

/-! The parts of the C function. -/

def seed (a : W) : W := 0x5f375a86#32 - (a >>> 1)

def newton (a y : W) : W := fmul y (fmaf (fneg (fmul 0x3f000000#32 a)) (fmul y y) 0x3fc00000#32)

/-- `y + y/2*(1 - a*y^2)`, with the residual from exact products. -/
def polish (a y : W) : W :=
  let y2_hi : W := fmul y y
  let y2_lo : W := fmaf y y (fneg y2_hi)
  let ay2_hi : W := fmul a y2_hi
  let ay2_lo : W := fmaf a y2_lo (fmaf a y2_hi (fneg ay2_hi))
  let r : W := fsub (fsub 0x3f800000#32 ay2_hi) ay2_lo
  fmaf (fmul 0x3f000000#32 y) r y

/-- `a*(hi+lo) - 1`. -/
def side (a hi lo : W) : W :=
  let q : W := fmul a hi
  fadd (fsub q 0x3f800000#32) (fmaf a lo (fmaf a hi (fneg q)))

def residual (a y : W) : W := side a (fmul y y) (fmaf y y (fneg (fmul y y)))

/-- `a*M^2 - 1` for the midpoint `M` of the neighbors `y` and `z`. -/
def middle (a y z : W) : W :=
  let h : W := fmul 0x3f000000#32 (fsub z y)
  let s_hi : W := fmul y y
  let s_lo : W := fmaf y y (fneg s_hi)
  let c1 : W := fmul (fmul 0x40000000#32 y) h
  let t_hi : W := fadd s_hi c1
  let t_lo : W := fadd (fadd (fadd (fsub s_hi t_hi) c1) s_lo) (fmul h h)
  side a t_hi t_lo

/-- Move to a neighbor if the root lies beyond the midpoint. -/
def pick (a y : W) : W :=
  cond (flt 0x00000000#32 (residual a y))
    (cond (flt 0x00000000#32 (middle a (y - 1#32) y) ||
        (feq (middle a (y - 1#32) y) 0x00000000#32 && ((y &&& 1#32) != 0))) (y - 1#32) y)
    (cond (flt (residual a y) 0x00000000#32)
      (cond (flt (middle a y (y + 1#32)) 0x00000000#32 ||
        (feq (middle a y (y + 1#32)) 0x00000000#32 && ((y &&& 1#32) != 0))) (y + 1#32) y) y)

def core (a : W) : W := pick a (polish a (newton a (newton a (seed a))))

/-! Bounds. -/

theorem rv_half : finite 0x3f000000#32 ∧ rv 0x3f000000#32 = 1/2 :=
  ⟨by unfold finite; decide, by decide +kernel⟩
theorem rv_one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 :=
  ⟨by unfold finite; decide, by decide +kernel⟩
theorem rv_sesqui : finite 0x3fc00000#32 ∧ rv 0x3fc00000#32 = 3/2 :=
  ⟨by unfold finite; decide, by decide +kernel⟩
theorem rv_two : finite 0x40000000#32 ∧ rv 0x40000000#32 = 2 :=
  ⟨by unfold finite; decide, by decide +kernel⟩

/-- `y` is near `1/sqrt a`. -/
theorem range {a y e : Rat} (a1 : 1 ≤ a) (a4 : a ≤ 4) (y0 : 0 ≤ y) (h : Within (a*y*y - 1) e)
    (he : e ≤ 1/8) : 5/11 ≤ y ∧ y ≤ 12/11 := by
  obtain ⟨lo, hi⟩ := h
  have s := Rat.mul_nonneg y0 y0
  have p := Rat.mul_nonneg (show 0 ≤ a-1 by grind) s
  have q := Rat.mul_nonneg (show 0 ≤ 4-a by grind) s
  constructor
  · apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_nonneg (show 0 ≤ 5/11-y by grind) (show 0 ≤ 5/11+y by grind)
    grind
  · apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_nonneg (show 0 ≤ y-12/11 by grind) (show 0 ≤ 12/11+y by grind)
    grind

/-- A step from `y` to `y*(1 - (a*y^2-1)/2) + d`. -/
theorem newton_exact {a y e d w : Rat} (a1 : 1 ≤ a) (a4 : a ≤ 4) (y0 : 0 ≤ y)
    (h : Within (a*y*y - 1) e) (he : e ≤ 1/8) {g : Rat} (hd : Within d g) (hg : g ≤ 1/2^10)
    (hw : w = y*(1 - (a*y*y - 1)/2) + d) :
    Within (a*w*w - 1) (25/32*(e*e) + 11*g) ∧ 0 ≤ w := by
  have r := range a1 a4 y0 h he
  have e0 : 0 ≤ e := by unfold Within at h; grind
  have g0 : 0 ≤ g := by unfold Within at hd; grind
  generalize hz : a*y*y - 1 = z at *
  have z2 := h.mul h
  have z3 := z2.mul h
  -- `a*y*(1 - z/2)` and `a*d` are bounded by their factors.
  have ay : Within (a*y) (48/11) := by
    have := Rat.mul_nonneg (show 0 ≤ 4-a by grind) y0
    have := Rat.mul_nonneg (show 0 ≤ a by grind) y0
    constructor <;> grind
  have k : Within (1 - z/2) (17/16) := by unfold Within at h; constructor <;> grind
  have ad : Within (a*d) (4*g) := by
    have : Within a 4 := by constructor <;> grind
    exact this.mul hd
  have t1 := (ay.mul k).mul hd
  have t2 := ad.mul hd
  have small : 4*g*g ≤ 1/2^8*g := by
    have := Rat.mul_nonneg (show 0 ≤ 1/2^10 - g by grind) g0
    grind
  have cube : e*e*e ≤ 1/8*(e*e) := by
    have := Rat.mul_nonneg (show 0 ≤ 1/8 - e by grind) (Rat.mul_nonneg e0 e0)
    grind
  have form : a*w*w - 1 = -(3/4)*(z*z) + z*z*z/4 + 2*(a*y*(1 - z/2)*d) + a*d*d := by
    rw [hw]
    have : a*y*y = 1 + z := by grind
    grind
  refine ⟨?_, ?_⟩
  · rw [form]
    have s0 : 0 ≤ z*z := by
      rcases Rat.le_total (a := 0) (b := z) with p | p
      · exact Rat.mul_nonneg p p
      · have := Rat.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ -z by grind); grind
    clear form hw ay k ad h hd
    unfold Within at *
    constructor <;> grind
  · rw [hw]
    have : 0 ≤ (y - 5/11)*(1 - z/2) := Rat.mul_nonneg (by grind) (by unfold Within at h; grind)
    unfold Within at *
    grind

theorem newton_step {a y : W} (fa : finite a) (fy : finite y) (a1 : 1 ≤ rv a) (a4 : rv a ≤ 4)
    (y0 : 0 ≤ rv y) {e : Rat} (h : Within (rv a*rv y*rv y - 1) e) (he : e ≤ 1/8) :
    finite (newton a y) ∧ 0 ≤ rv (newton a y) ∧
      Within (rv a*rv (newton a y)*rv (newton a y) - 1) (25/32*(e*e) + 1/2^17) := by
  have r := range a1 a4 y0 h he
  unfold newton
  have ⟨fh, h1⟩ := mul_eps (B := 2) rv_half.1 fa (by decide +kernel) (by decide +kernel)
    (by rw [rv_half.2]; constructor <;> grind)
  have ⟨fn, h2⟩ := neg_eps fh
  have wy : Within (rv y) (12/11) := by constructor <;> grind
  have sq : Within (rv y*rv y) (6/5) := (wy.mul wy).mono (by decide +kernel)
  have ⟨fs, h3⟩ := mul_eps fy fy (by decide +kernel) (by decide +kernel) sq
  rw [rv_half.2] at h1
  generalize fmul 0x3f000000#32 a = hw at *
  generalize fmul y y = sw at *
  generalize hd0 : rv hw - 1/2*rv a = d0 at *
  generalize hd1 : rv sw - rv y*rv y = d1 at *
  have ws : Within (rv sw) (5/4) := (show rv sw = rv y*rv y + d1 by grind) ▸
    (sq.add h3).mono (by decide +kernel)
  have t0 := h1.mul ws
  have t1 := (show Within (rv a/2) 2 by constructor <;> grind).mul h3
  have err : rv hw*rv sw = rv a*rv y*rv y/2 + (d0*rv sw + rv a/2*d1) := by grind
  have small : 2*eps*(5/4) + 2*(6/5*eps) ≤ 5*eps ∧ 5*eps ≤ 1/2^20 := by decide +kernel
  have e2 := (t0.add t1).mono small.1
  generalize d0*rv sw + rv a/2*d1 = d2 at *
  have mid : Within (rv (fneg hw)*rv sw + rv 0x3fc00000#32) (3/2) := by
    rw [h2, rv_sesqui.2]
    unfold Within at h e2 ⊢
    constructor <;> grind
  have ⟨ff, h4⟩ := fused_eps fn fs rv_sesqui.1 (by decide +kernel) (by decide +kernel) mid
  generalize fmaf (fneg hw) sw 0x3fc00000#32 = f at *
  rw [h2, rv_sesqui.2] at h4 mid
  generalize hd3 : rv f - (-rv hw*rv sw + 3/2) = d3 at *
  have wf : Within (rv f) (8/5) := (show rv f = (-rv hw*rv sw + 3/2) + d3 by grind) ▸
    (mid.add h4).mono (by decide +kernel)
  have ⟨fw, h5⟩ := mul_eps fy ff (by decide +kernel) (by decide +kernel)
    ((wy.mul wf).mono (show _ ≤ (2:Rat) by decide +kernel))
  generalize fmul y f = w at *
  generalize hd4 : rv w - rv y*rv f = d4 at *
  have t2 := wy.mul (h4.add e2.neg)
  have total := (t2.add h5).mono (show _ ≤ 11*eps by decide +kernel)
  have := newton_exact a1 a4 y0 h he total (by decide +kernel) (w := rv w) (by grind)
  refine ⟨fw, this.2, this.1.mono ?_⟩
  have : 11*(11*eps) ≤ 1/2^17 := by decide +kernel
  grind

/-- The residual `1 - a*y^2` and the last Newton step, before its rounding. -/
theorem polish_near {a y : W} (fa : finite a) (fy : finite y) (a1 : 1 ≤ rv a) (a4 : rv a ≤ 4)
    (y0 : 0 ≤ rv y) (h : Within (rv a*rv y*rv y - 1) (1/2^13)) :
    ∃ x : Int, finite (polish a y) ∧ RoundedWord x (polish a y) ∧ 0 ≤ (x:Rat)/2^298 ∧
      Within (rv a*((x:Rat)/2^298)*((x:Rat)/2^298) - 1) (1/2^26) := by
  have r := range a1 a4 y0 h (by decide +kernel)
  have wy : Within (rv y) (12/11) := by constructor <;> grind
  have wa : Within (rv a) 4 := by constructor <;> grind
  have sq : Within (rv y*rv y) (6/5) := (wy.mul wy).mono (by decide +kernel)
  have low : 1/2^3 ≤ rv y*rv y := by
    have := Rat.mul_nonneg (show 0 ≤ rv y - 5/11 by grind) (show 0 ≤ rv y - 5/11 by grind)
    grind
  unfold polish
  extract_lets y2_hi y2_lo ay2_hi ay2_lo res
  obtain ⟨f1, f2, e2, b2⟩ := prod_eps fy fy (by grind) (by grind) (by decide +kernel)
    (by decide +kernel) sq
  change finite y2_hi at f1
  change finite y2_lo at f2
  change rv y2_lo = _ - rv y2_hi at e2
  change Within (rv y2_lo) _ at b2
  have t1 := wa.mul b2
  have near1 : Within (rv a*rv y2_hi - 1) (1/2^12) := by
    have t1 := t1.mono (show _ ≤ (1/2^20 : Rat) by decide +kernel)
    rw [e2] at t1
    unfold Within at h t1 ⊢
    constructor <;> grind
  have hiB : 1/2^40 ≤ rv y2_hi := by
    have := b2.mono (show _ ≤ (1/2^20 : Rat) by decide +kernel)
    unfold Within at this
    grind
  obtain ⟨f3, f4, e4, b4⟩ := prod_eps (B := 9/8) fa f1 (by grind) hiB (by decide +kernel)
    (by decide +kernel) (by unfold Within at near1 ⊢; constructor <;> grind)
  change finite ay2_hi at f3
  change rv (fmaf a y2_hi (fneg ay2_hi)) = _ - rv ay2_hi at e4
  have ⟨f5, b5⟩ := fused_eps fa f2 f4 (by decide +kernel) (by decide +kernel)
    ((t1.add b4).mono (show _ ≤ (7*eps : Rat) by decide +kernel))
  change finite ay2_lo at f5
  change Within (rv ay2_lo - _) _ at b5
  have ⟨f6, b6⟩ := sub_eps (B := 1/2^11) rv_one.1 f3 (by decide +kernel) (by decide +kernel) (by
    have b4 := b4.mono (show _ ≤ (1/2^20 : Rat) by decide +kernel)
    rw [e4] at b4
    rw [rv_one.2]
    unfold Within at near1 b4 ⊢
    constructor <;> grind)
  have ⟨f7, b7⟩ := sub_eps (B := 1/2^10) f6 f5 (by decide +kernel) (by decide +kernel) (by
    have c4 := b4.mono (show _ ≤ (1/2^20 : Rat) by decide +kernel)
    have c1 := t1.mono (show _ ≤ (1/2^20 : Rat) by decide +kernel)
    have c5 := b5.mono (show _ ≤ (1/2^40 : Rat) by decide +kernel)
    have c6 := b6.mono (show _ ≤ (1/2^20 : Rat) by decide +kernel)
    rw [e4] at c4 c5
    rw [rv_one.2] at c6
    unfold Within at near1 c1 c4 c5 c6 ⊢
    constructor <;> grind)
  change finite res at f7
  change Within (rv res - _) _ at b7
  rw [rv_one.2] at b6
  -- `res` is the residual.
  have hr : Within (rv res + (rv a*rv y*rv y - 1)) (1/2^33) := by
    rw [e2, e4] at b5
    have b := ((b7.add b6).add b5.neg).mono (show _ ≤ (1/2^33 : Rat) by decide +kernel)
    generalize rv (fsub 0x3f800000#32 ay2_hi) = q at *
    unfold Within at b ⊢
    constructor <;> grind
  have ⟨f8, b8⟩ := mul_eps (B := 1) rv_half.1 fy (by decide +kernel) (by decide +kernel)
    (by rw [rv_half.2]; constructor <;> grind)
  rw [rv_half.2] at b8
  have res' := fused_result f8 f7 fy
  have eq : ((val (fmul 0x3f000000#32 y)*val res + val y*(EFT.Product.scale F : Int) : Int) : Rat)/2^298 =
      rv (fmul 0x3f000000#32 y)*rv res + rv y := by
    unfold rv
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul,
      show ((EFT.Product.scale F : Int) : Rat) = 2^149 by decide +kernel]
    grind
  have hh : Within (rv (fmul 0x3f000000#32 y) - 1/2*rv y) (1/2^23) :=
    b8.mono (by decide +kernel)
  generalize hg : rv (fmul 0x3f000000#32 y) = g at *
  have wg : Within g 1 := by unfold Within at hh; constructor <;> grind
  have d1 := wg.mul hr
  have d2 := hh.mul h
  have d := (d1.add d2.neg).mono (show _ ≤ (1/2^32 : Rat) by decide +kernel)
  have step := newton_exact a1 a4 y0 h (by decide +kernel) d (by decide +kernel)
    (w := g*rv res + rv y) (by grind)
  have top := range a1 a4 step.2 step.1 (by decide +kernel)
  refine ⟨_, ?_, res', ?_⟩
  · exact (fused_eps (B := 2) f8 f7 fy (by decide +kernel) (by decide +kernel)
      (by rw [hg]; exact ⟨Rat.le_trans (by decide +kernel) top.1,
        Rat.le_trans top.2 (by decide +kernel)⟩)).1
  · rw [eq]
    exact ⟨step.2, step.1.mono (by decide +kernel)⟩

/-! The two sign tests. -/

/-- `side` has the sign of `v - 1`, where `v` is close to `a*(hi+lo)`. -/
theorem side_sign {a hi lo : W} {v : Rat} (fa : finite a) (fh : finite hi) (fl : finite lo)
    (a1 : 1 ≤ rv a) (h1 : 1/2^40 ≤ rv hi) (small : Within (rv a*rv lo) (1/2^21))
    (near : Within (rv a*(rv hi + rv lo) - v) (1/2^44)) (hv : Within (v - 1) (1/2^19)) :
    finite (side a hi lo) ∧ (1 + 1/2^42 ≤ v → 0 < val (side a hi lo)) ∧
      (v ≤ 1 - 1/2^42 → val (side a hi lo) < 0) := by
  unfold side
  extract_lets q
  have b0 : Within (rv a*rv hi) (1 + 1/2^17) := by unfold Within at *; constructor <;> grind
  obtain ⟨f1, f2, e2, b2⟩ := prod_eps fa fh (by grind) h1 (by decide +kernel) (by decide +kernel) b0
  change finite q at f1
  change rv (fmaf a hi (fneg q)) = _ - rv q at e2
  have ⟨f3, b3⟩ := fused_eps (B := 1/2^20) fa fl f2 (by decide +kernel) (by decide +kernel)
    ((small.add b2).mono (by decide +kernel))
  have b3 := b3.mono (show _ ≤ (17/16*(1/2^44) : Rat) by decide +kernel)
  have b2' := b2.mono (show _ ≤ (1/2^20 : Rat) by decide +kernel)
  rw [e2] at b2'
  have ⟨f4, e4⟩ := sub_one f1 (by unfold Within at *; grind) (by unfold Within at *; grind)
  rw [e2] at b3
  generalize fmaf a lo (fmaf a hi (fneg q)) = l at *
  have total : Within (rv (fsub q 0x3f800000#32) + rv l - (v - 1)) (3/2^44) := by
    rw [e4]
    unfold Within at *
    constructor <;> grind
  have s := add_sign f4 f3 (by unfold Within at *; constructor <;> grind)
  exact ⟨s.1, fun h => s.2.1 (by unfold Within at total; grind),
    fun h => s.2.2 (by unfold Within at total; grind)⟩

theorem residual_sign {a y : W} (fa : finite a) (fy : finite y) (a1 : 1 ≤ rv a) (a4 : rv a ≤ 4)
    (y0 : 0 ≤ rv y) (h : Within (rv a*rv y*rv y - 1) (1/2^19)) :
    finite (residual a y) ∧ (1 + 1/2^42 ≤ rv a*rv y*rv y → 0 < val (residual a y)) ∧
      (rv a*rv y*rv y ≤ 1 - 1/2^42 → val (residual a y) < 0) := by
  have r := range a1 a4 y0 h (by decide +kernel)
  have wy : Within (rv y) (12/11) := by constructor <;> grind
  have wa : Within (rv a) 4 := by constructor <;> grind
  have sq : Within (rv y*rv y) (6/5) := (wy.mul wy).mono (by decide +kernel)
  have low : 1/2^3 ≤ rv y*rv y := by
    have := Rat.mul_nonneg (show 0 ≤ rv y - 5/11 by grind) (show 0 ≤ rv y - 5/11 by grind)
    grind
  obtain ⟨f1, f2, e2, b2⟩ := prod_eps fy fy (by grind) (by grind) (by decide +kernel)
    (by decide +kernel) sq
  have t := (wa.mul b2).mono (show _ ≤ (1/2^21 : Rat) by decide +kernel)
  have b := b2.mono (show _ ≤ (1/2^10 : Rat) by decide +kernel)
  refine side_sign fa f1 f2 a1 (by rw [e2] at b; unfold Within at b; grind) t ?_ h
  rw [e2]
  exact (show rv a*(rv (fmul y y) + (rv y*rv y - rv (fmul y y))) - rv a*rv y*rv y = 0 by grind) ▸
    ⟨by decide +kernel, by decide +kernel⟩

/-- The words `n/2^24` in `[1/2, 1]`. -/
def root (n : Nat) : W := BitVec.ofNat 32 (125*2^23 + n)

theorem root_spec {n : Nat} (lo : 2^23 ≤ n) (hi : n ≤ 2^24) : finite (root n) ∧
    (root n).toNat = 125*2^23 + n ∧ val (root n) = n*2^125 ∧ rv (root n) = (n:Rat)/2^24 := by
  have h := rv_code (k := 125) lo hi (by decide)
  have v := (of_code (c := 125*2^23+n) (by omega)).2.1
  rw [value_at lo hi] at v
  refine ⟨h.1, h.2.1, v, ?_⟩
  unfold root
  rw [h.2.2]
  push_cast
  grind

theorem gap {k : Nat} (lo : 2^23 ≤ k) (hi : k < 2^24) :
    fmul 0x3f000000#32 (fsub (root (k+1)) (root k)) = 0x33000000#32 := by
  have ⟨f0, _, v0, _⟩ := root_spec lo (Nat.le_of_lt hi)
  have ⟨f1, _, v1, _⟩ := root_spec (n := k+1) (by omega) hi
  have d : val (root (k+1)) - val (root k) = 2^125 := by rw [v0, v1]; push_cast; omega
  have r := (sub_result f1 f0).exact (by rw [d]; exact fits_of 1 125 (by decide) (by decide) (by decide))
  rw [d] at r
  have e : fsub (root (k+1)) (root k) = 0x33800000#32 := by
    have v : val 0x33800000#32 = 2^125 := by decide +kernel
    exact word_eq r.1 (by unfold finite; decide) (r.2.trans v.symm)
      (by rw [show val (fsub (root (k+1)) (root k)) = _ from r.2]; decide)
  rw [e]
  decide +kernel

theorem middle_near {a y z : W} (fa : finite a) (a1 : 1 ≤ rv a) (fy : finite y)
    (y1 : 1/2 ≤ rv y) (y2 : rv y ≤ 1) (eh : fmul 0x3f000000#32 (fsub z y) = 0x33000000#32)
    {M : Rat} (hM : M = rv y + 1/2^25) (h : Within (rv a*M*M - 1) (1/2^19)) :
    finite (middle a y z) ∧ (1 + 1/2^42 ≤ rv a*M*M → 0 < val (middle a y z)) ∧
      (rv a*M*M ≤ 1 - 1/2^42 → val (middle a y z) < 0) := by
  unfold middle
  extract_lets h' s_hi s_lo c1 t_hi t_lo
  have eh : h' = 0x33000000#32 := eh
  clear_value h'
  subst eh
  have hq : rv 0x33000000#32 = 1/2^25 := by decide +kernel
  have fq : finite 0x33000000#32 := by unfold finite; decide
  have hh : finite (fmul 0x33000000#32 0x33000000#32) ∧
      rv (fmul 0x33000000#32 0x33000000#32) = 1/2^50 := by
    rw [show fmul 0x33000000#32 0x33000000#32 = 0x26800000#32 by decide +kernel]
    exact ⟨by unfold finite; decide, by decide +kernel⟩
  -- Every bound is a multiple of `S = y^2`.
  have S1 : 1/4 ≤ rv y*rv y := by
    have := Rat.mul_nonneg (show 0 ≤ rv y - 1/2 by grind) (show 0 ≤ rv y + 1/2 by grind); grind
  have S2 : rv y*rv y ≤ 1 := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - rv y by grind) (show 0 ≤ 1 + rv y by grind); grind
  have yS : rv y ≤ 2*(rv y*rv y) := by
    have := Rat.mul_nonneg (show 0 ≤ rv y - 1/2 by grind) (show 0 ≤ rv y by grind); grind
  have aS : rv a*(rv y*rv y) ≤ 1 + 1/2^18 := by
    have := Rat.mul_nonneg (show 0 ≤ rv a by grind) (show 0 ≤ 1/2^24*rv y + 1/2^50 by grind)
    rw [hM] at h; unfold Within at h; grind
  obtain ⟨f1, f2, e2, b2⟩ := prod_eps (B := rv y*rv y) fy fy (by grind) (by grind) (by grind)
    (by grind) (by constructor <;> grind)
  change finite s_hi at f1
  change finite s_lo at f2
  change rv s_lo = _ - rv s_hi at e2
  change Within (rv s_lo) _ at b2
  have goal : rv y*rv y + rv y/2^24 + 1/2^50 = M*M := by rw [hM]; grind
  generalize rv y*rv y = S at *
  obtain ⟨s, hs⟩ : ∃ s, s = S*eps := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = s*eps := ⟨_, rfl⟩
  have s1 : S/2^24 ≤ s ∧ s ≤ S/2^23 := by
    have l := Rat.mul_nonneg (show 0 ≤ S by grind) (show 0 ≤ eps - 1/2^24 by decide +kernel)
    have u := Rat.mul_nonneg (show 0 ≤ S by grind) (show 0 ≤ 1/2^23 - eps by decide +kernel)
    constructor <;> grind
  have t1 : s/2^24 ≤ t ∧ t ≤ s/2^23 := by
    have l := Rat.mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ eps - 1/2^24 by decide +kernel)
    have u := Rat.mul_nonneg (show 0 ≤ s by grind) (show 0 ≤ 1/2^23 - eps by decide +kernel)
    constructor <;> grind
  have ⟨f3, b3⟩ := mul_eps (B := 4*S) rv_two.1 fy (by grind) (by grind)
    (by rw [rv_two.2]; constructor <;> grind)
  rw [rv_two.2, show 4*S*eps = 4*s by grind] at b3
  have ⟨f4, b4⟩ := mul_eps (B := 5/2*s) f3 fq (by grind) (by grind)
    (by rw [hq]; unfold Within at b3; constructor <;> grind)
  change finite c1 at f4
  change Within (rv c1 - _) _ at b4
  rw [hq, show 5/2*s*eps = 5/2*t by grind] at b4
  have c : Within (rv c1 - rv y/2^24) (9/2*t) := by
    unfold Within at b3 b4 ⊢; constructor <;> grind
  clear b3 b4
  rw [← hs] at b2
  have ⟨f5, b5⟩ := add_eps (B := 17/16*S) f1 f4 (by grind) (by grind)
    (by unfold Within at b2 c ⊢; constructor <;> grind)
  change finite t_hi at f5
  change Within (rv t_hi - _) _ at b5
  rw [show 17/16*S*eps = 17/16*s by grind] at b5
  have ⟨f6, b6⟩ := sub_eps (B := 4*s) f1 f5 (by grind) (by grind)
    (by unfold Within at c b5 ⊢; constructor <;> grind)
  rw [show 4*s*eps = 4*t by grind] at b6
  have ⟨f7, b7⟩ := add_eps (B := 9/8*s) f6 f4 (by grind) (by grind)
    (by unfold Within at b5 b6 ⊢; constructor <;> grind)
  rw [show 9/8*s*eps = 9/8*t by grind] at b7
  have ⟨f8, b8⟩ := add_eps (B := 9/4*s) f7 f2 (by grind) (by grind)
    (by unfold Within at b2 b5 b6 b7 ⊢; constructor <;> grind)
  rw [show 9/4*s*eps = 9/4*t by grind] at b8
  have ⟨f9, b9⟩ := add_eps (B := 5/2*s) f8 hh.1 (by grind) (by grind)
    (by rw [hh.2]; unfold Within at b2 b5 b6 b7 b8 ⊢; constructor <;> grind)
  change finite t_lo at f9
  change Within (rv t_lo - _) _ at b9
  rw [hh.2, show 5/2*s*eps = 5/2*t by grind] at b9
  have sum : Within (rv t_hi + rv t_lo - M*M) (15*t) := by
    unfold Within at c b6 b7 b8 b9 ⊢; constructor <;> grind
  have low : Within (rv t_lo) (3*s) := by
    unfold Within at b2 b5 b6 b7 b8 b9 ⊢; constructor <;> grind
  have high : 1/2^40 ≤ rv t_hi := by unfold Within at b2 c b5; grind
  clear b2 b5 b6 b7 b8 b9 c
  -- Multiply by `a`, where `a*S` is about 1.
  have a0 : 0 ≤ rv a := by grind
  have as : rv a*s ≤ (1 + 1/2^18)*eps := by
    have := Rat.mul_le_mul_of_nonneg_right aS (show 0 ≤ eps by decide +kernel); grind
  have at' : rv a*t ≤ (1 + 1/2^18)*eps*eps := by
    have := Rat.mul_le_mul_of_nonneg_right as (show 0 ≤ eps by decide +kernel); grind
  have n1 : 3*((1 + 1/2^18)*eps) ≤ 1/2^21 := by decide +kernel
  have n2 : 15*((1 + 1/2^18)*eps*eps) ≤ 1/2^44 := by decide +kernel
  have scale {x r : Rat} (h : Within x r) : Within (rv a*x) (rv a*r) := by
    have l := Rat.mul_le_mul_of_nonneg_left h.1 a0
    have u := Rat.mul_le_mul_of_nonneg_left h.2 a0
    constructor <;> grind
  have low := (scale low).mono (show _ ≤ (1/2^21 : Rat) by grind)
  have sum := (scale sum).mono (show _ ≤ (1/2^44 : Rat) by grind)
  rw [show rv a*(rv t_hi + rv t_lo - M*M) = rv a*(rv t_hi + rv t_lo) - rv a*M*M by grind] at sum
  exact side_sign fa f5 f9 a1 high low sum h

theorem middle_sign {a : W} {k : Nat} (fa : finite a) (a1 : 1 ≤ rv a) (lo : 2^23 ≤ k)
    (hi : k < 2^24) {M : Rat} (hM : M = ((2*k+1 : Nat) : Rat)/2^25)
    (h : Within (rv a*M*M - 1) (1/2^19)) :
    finite (middle a (root k) (root (k+1))) ∧
      (1 + 1/2^42 ≤ rv a*M*M → 0 < val (middle a (root k) (root (k+1)))) ∧
      (rv a*M*M ≤ 1 - 1/2^42 → val (middle a (root k) (root (k+1))) < 0) := by
  have ⟨fy, _, _, vy⟩ := root_spec lo (Nat.le_of_lt hi)
  have y1 : 1/2 ≤ rv (root k) := by
    have : ((2^23 : Nat) : Rat) ≤ k := by exact_mod_cast lo
    rw [vy]; push_cast at this; grind
  have y2 : rv (root k) ≤ 1 := by
    have : (k : Rat) ≤ ((2^24 : Nat) : Rat) := by exact_mod_cast Nat.le_of_lt hi
    rw [vy]; push_cast at this; grind
  exact middle_near fa a1 fy y1 y2 (gap lo hi) (by rw [hM, vy]; push_cast; grind) h

end AsIf.Rsqrt
