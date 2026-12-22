import AsIf.MathCore.RsqrtNear
import AsIf.MathCore.RsqrtGrid

/-!
The last step of `as_if_rsqrtf_cr`. The polished root is the word nearest to a number `Y` with
`a*Y^2` within `2^-26` of 1. If no midpoint is within `2^-42` of `1/sqrt a` (`Far`), the residual
and the midpoint tests select the word nearest to `1/sqrt a`. `a = 1` is excluded: there the
residual is exactly 0.
-/

namespace AsIf.Rsqrt
open MathCore Real32 Model EFT.Lane Grid

/-- `n/2^24` is nearest to `1/sqrt A`: `A*z^2 < 1` at the midpoint below and `> 1` above. -/
def Nearer (A : Rat) (n : Nat) : Prop :=
  A*((2*(n:Rat)-1)/2^25)*((2*(n:Rat)-1)/2^25) < 1 ∧
    1 < A*((2*(n:Rat)+1)/2^25)*((2*(n:Rat)+1)/2^25)

/-! Squares. -/

theorem sq_mono {A y z : Rat} (A0 : 0 ≤ A) (y0 : 0 ≤ y) (h : y ≤ z) : A*y*y ≤ A*z*z := by
  have p := Rat.mul_nonneg (show 0 ≤ z - y by grind) (show 0 ≤ z + y by grind)
  have q := Rat.mul_nonneg A0 (show 0 ≤ z*z - y*y by grind)
  grind

theorem sq_below {A Y z : Rat} (A1 : 1 ≤ A) (Y1 : 1/2 ≤ Y) (z0 : 0 ≤ z) (h : z + 1/2^24 ≤ Y) :
    A*z*z + 1/2^25 ≤ A*Y*Y := by
  have p := Rat.mul_nonneg (show 0 ≤ Y - z - 1/2^24 by grind) (show 0 ≤ Y + z by grind)
  have q := Rat.mul_nonneg (show 0 ≤ A - 1 by grind) (show 0 ≤ Y*Y - z*z - 1/2^25 by grind)
  grind

theorem sq_near {A Y z e : Rat} (A0 : 0 ≤ A) (A4 : A ≤ 4) (Y0 : 0 ≤ Y) (Y2 : Y ≤ 2)
    (e1 : e ≤ 1) (h : Within (z - Y) e) : Within (A*z*z - A*Y*Y) (20*e) := by
  have s : Within (z + Y) 5 := by unfold Within at h ⊢; constructor <;> grind
  have q := (show Within A 4 from ⟨by grind, A4⟩).mul (h.mul s)
  unfold Within at q ⊢
  constructor <;> grind

theorem mid_near {A Y M : Rat} (A0 : 0 ≤ A) (A4 : A ≤ 4) (Y0 : 0 ≤ Y) (Y2 : Y ≤ 2)
    (near : Within (A*Y*Y - 1) (1/2^26)) (h : Within (M - Y) (1/2^24)) :
    Within (A*M*M - 1) (1/2^19) := by
  have s := sq_near A0 A4 Y0 Y2 (by decide +kernel) h
  unfold Within at s near ⊢
  constructor <;> grind

/-! The polished root. -/

/-- The polished root is `n/2^24`, within `2^-25` of `Y`. -/
theorem polish_word {A : Rat} {y : W} {x : Int} (a1 : 1 ≤ A) (a4 : A ≤ 4 - 1/2^22)
    (fy : finite y) (hy : RoundedWord x y) (x0 : 0 ≤ (x:Rat)/2^298)
    (near : Within (A*((x:Rat)/2^298)*((x:Rat)/2^298) - 1) (1/2^26)) :
    ∃ n, y = root n ∧ 2^23 ≤ n ∧ n ≤ 2^24 ∧ Within ((n:Rat)/2^24 - (x:Rat)/2^298) (1/2^25) ∧
      1/2 < (x:Rat)/2^298 ∧ (x:Rat)/2^298 ≤ 1 + 1/2^26 := by
  have xr : (x:Rat) = (x:Rat)/2^298*2^298 := by grind
  generalize hY : (x:Rat)/2^298 = Y at *
  unfold Within at near
  have Y1 : 1/2 < Y := by
    apply Rat.not_le.mp
    intro le
    have p := Rat.mul_nonneg (show 0 ≤ 1/2 - Y by grind) (show 0 ≤ 1/2 + Y by grind)
    have q := Rat.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ 1/4 - Y*Y by grind)
    grind
  have Y2 : Y ≤ 1 + 1/2^26 := by
    apply Rat.not_lt.mp
    intro lt
    have p := Rat.mul_nonneg (show 0 ≤ Y - (1 + 1/2^26) by grind)
      (show 0 ≤ Y + (1 + 1/2^26) by grind)
    have q := Rat.mul_nonneg (show 0 ≤ A - 1 by grind)
      (Rat.mul_nonneg (show 0 ≤ Y by grind) (show 0 ≤ Y by grind))
    grind
  have x0' : 0 ≤ x := by
    have : ((0:Int) : Rat) ≤ (x : Rat) := by push_cast; grind
    exact Rat.intCast_le_intCast.mp this
  -- The code of `y` lies in the binade `[1/2, 1]`.
  have bt := code_rat hy fy (b := 126*2^23) (c := 127*2^23) (by decide) (by decide)
    (by rw [show ((value F.n (126*2^23) : Nat) : Rat) = 2^148 by decide +kernel]; grind)
    (by
      rw [show ((value F.n (127*2^23) : Nat) : Rat) + ((value F.n (127*2^23+1) : Nat) : Rat) =
        2^149 + (2^23+1)*2^126 by decide +kernel]
      grind)
  obtain ⟨n, hn⟩ : ∃ n, y.toNat = 125*2^23 + n := ⟨y.toNat - 125*2^23, by omega⟩
  have lo : 2^23 ≤ n := by omega
  have hi : n ≤ 2^24 := by omega
  have ey : y = root n := by
    apply BitVec.eq_of_toNat_eq
    rw [hn, (root_spec lo hi).2.1]
  refine ⟨n, ey, lo, hi, ?_, Y1, Y2⟩
  have cn := near_rat hy fy x0' (c := 125*2^23 + n) (by omega) (by omega) hn
  have vn : ((value F.n (125*2^23 + n) : Nat) : Rat) = (n:Rat)*2^125 := by
    have := value_at (k := 125) lo hi
    exact_mod_cast this
  rw [vn] at cn
  constructor
  rotate_left
  · -- `Y` is at most half a spacing below `n/2^24`.
    rcases Nat.lt_or_eq_of_le lo with lt | e
    · have v : value F.n (125*2^23 + n - 1) + 2^125 = n*2^125 := by
        rw [show 125*2^23 + n - 1 = 125*2^23 + (n-1) by omega, value_at (k := 125) (m := n-1)
          (by omega) (by omega), ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have v : ((value F.n (125*2^23 + n - 1) : Nat) : Rat) + 2^125 = (n:Rat)*2^125 := by
        exact_mod_cast v
      grind
    · have : (n:Rat) = 2^23 := by rw [← e]; exact_mod_cast rfl
      rw [this]
      grind
  · -- `Y` is at most half a spacing above `n/2^24`.
    rcases Nat.lt_or_eq_of_le hi with lt | e
    · have v : value F.n (125*2^23 + n + 1) = (n+1)*2^125 := by
        rw [show 125*2^23 + n + 1 = 125*2^23 + (n+1) by omega, value_at (k := 125) (m := n+1)
          (by omega) (by omega)]
      have v : ((value F.n (125*2^23 + n + 1) : Nat) : Rat) = ((n:Rat)+1)*2^125 := by
        exact_mod_cast v
      grind
    · have : (n:Rat) = 2^24 := by rw [e]; exact_mod_cast rfl
      rw [this]
      grind

/-! The two sign tests. -/

theorem rv_zero : finite 0x00000000#32 ∧ val 0x00000000#32 = 0 :=
  ⟨by unfold finite; decide, by decide +kernel⟩

theorem root_pred (k : Nat) : root (k+1) - 1#32 = root k := by
  apply BitVec.eq_of_toNat_eq
  unfold root
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem root_succ (k : Nat) : root k + 1#32 = root (k+1) := by
  apply BitVec.eq_of_toNat_eq
  unfold root
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The tests select the nearest word, for `1 < a < 4` and `Far a`. -/
theorem pick_right {a : W} (fa : finite a) (a1 : 1 + 1/2^23 ≤ rv a) (a4 : rv a ≤ 4 - 1/2^22)
    (far : Far (rv a)) {n : Nat} (lo : 2^23 ≤ n) (hi : n ≤ 2^24) {Y : Rat}
    (near : Within (rv a*Y*Y - 1) (1/2^26)) (close : Within ((n:Rat)/2^24 - Y) (1/2^25))
    (Y1 : 1/2 < Y) (Y2 : Y ≤ 1 + 1/2^26) :
    ∃ k, pick a (root n) = root k ∧ 2^23 ≤ k ∧ k ≤ 2^24 ∧ Nearer (rv a) k := by
  obtain ⟨fy, -, -, ry⟩ := root_spec lo hi
  obtain ⟨f0, v0⟩ := rv_zero
  have A0 : 0 ≤ rv a := by grind
  have A4 : rv a ≤ 4 := by grind
  have Y0 : 0 ≤ Y := by grind
  have Y3 : Y ≤ 2 := by grind
  have ln : (2^23 : Rat) ≤ n := by exact_mod_cast lo
  have hn : (n : Rat) ≤ 2^24 := by exact_mod_cast hi
  unfold Within at close
  -- `a*y^2` and `a*M^2` are near 1 for `y = n/2^24` and its midpoints `M`.
  have dy := mid_near A0 A4 Y0 Y3 near (M := (n:Rat)/2^24) (by constructor <;> grind)
  -- The midpoints next to them are on the expected sides.
  have two_lo : rv a*((2*(n:Rat)-3)/2^25)*((2*(n:Rat)-3)/2^25) < 1 := by
    have := sq_below (A := rv a) (Y := Y) (z := (2*(n:Rat)-3)/2^25) (by grind) (by grind)
      (by grind) (by grind)
    unfold Within at near
    grind
  have two_hi : 1 < rv a*((2*(n:Rat)+3)/2^25)*((2*(n:Rat)+3)/2^25) := by
    have := sq_below (A := rv a) (Y := (2*(n:Rat)+3)/2^25) (z := Y) (by grind) (by grind)
      Y0 (by grind)
    unfold Within at near
    grind
  have rs := residual_sign fa fy (by grind) A4 (by rw [ry]; grind) (by rw [ry]; exact dy)
  rw [ry] at rs
  unfold pick
  by_cases hp : 0 < val (residual a (root n))
  · -- `y` is too large or nearest. Compare with the midpoint below.
    have c1 : flt 0x00000000#32 (residual a (root n)) = true := by
      rw [flt_eq f0 rs.1, v0]; exact decide_eq_true hp
    rw [c1, cond_t]
    have big : 1 - 1/2^42 < rv a*((n:Rat)/2^24)*((n:Rat)/2^24) :=
      Rat.not_le.mp fun le => by have := rs.2.2 le; omega
    have nlo : 2^23 < n := by
      rcases Nat.lt_or_eq_of_le lo with lt | e
      · exact lt
      · exfalso
        rw [← e] at big
        push_cast at big
        grind
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    push_cast at *
    rw [root_pred k]
    have ms := middle_sign fa (by grind) (k := k) (by omega) (by omega) rfl
      (mid_near A0 A4 Y0 Y3 near (by push_cast; constructor <;> grind))
    push_cast at ms
    rw [flt_eq f0 ms.1, feq_eq ms.1 f0, v0]
    rcases far (2*k+1) (by omega) with f | f
    · -- The midpoint is above the root: keep `y`.
      push_cast at f
      have m0 := ms.2.2 f
      rw [decide_eq_false (show ¬ (0:Int) < val (middle a (root k) (root (k+1))) by omega),
        decide_eq_false (show ¬ val (middle a (root k) (root (k+1))) = (0:Int) by omega)]
      refine ⟨k+1, rfl, by omega, by omega, ?_⟩
      constructor
      · push_cast; grind
      · rcases far (2*k+3) (by omega) with g | g
        · have := sq_mono A0 (y := ((k:Rat)+1)/2^24) (z := (2*(k:Rat)+3)/2^25) (by grind) (by grind)
          push_cast at g
          grind
        · push_cast at g ⊢
          grind
    · -- The midpoint is below the root: move down.
      push_cast at f
      have m0 := ms.2.1 f
      rw [decide_eq_true m0]
      refine ⟨k, rfl, by omega, by omega, ?_⟩
      constructor
      · grind
      · grind
  · have c1 : flt 0x00000000#32 (residual a (root n)) = false := by
      rw [flt_eq f0 rs.1, v0]; exact decide_eq_false hp
    rw [c1, cond_f]
    by_cases hm : val (residual a (root n)) < 0
    · -- `y` is too small or nearest. Compare with the midpoint above.
      have c2 : flt (residual a (root n)) 0x00000000#32 = true := by
        rw [flt_eq rs.1 f0, v0]; exact decide_eq_true hm
      rw [c2, cond_t]
      have small : rv a*((n:Rat)/2^24)*((n:Rat)/2^24) < 1 + 1/2^42 :=
        Rat.not_le.mp fun le => by have := rs.2.1 le; omega
      have nhi : n < 2^24 := by
        rcases Nat.lt_or_eq_of_le hi with lt | e
        · exact lt
        · exfalso
          rw [e] at small
          push_cast at small
          grind
      rw [root_succ n]
      have ms := middle_sign fa (by grind) (k := n) lo nhi rfl
        (mid_near A0 A4 Y0 Y3 near (by push_cast; constructor <;> grind))
      push_cast at ms
      rw [flt_eq ms.1 f0, feq_eq ms.1 f0, v0]
      rcases far (2*n+1) (by omega) with f | f
      · -- The midpoint is below the root: move up.
        push_cast at f
        have m0 := ms.2.2 f
        rw [decide_eq_true m0]
        refine ⟨n+1, rfl, by omega, by omega, ?_⟩
        constructor
        · push_cast; grind
        · push_cast; grind
      · -- The midpoint is above the root: keep `y`.
        push_cast at f
        have m0 := ms.2.1 f
        rw [decide_eq_false (show ¬ val (middle a (root n) (root (n+1))) < (0:Int) by omega),
          decide_eq_false (show ¬ val (middle a (root n) (root (n+1))) = (0:Int) by omega)]
        refine ⟨n, rfl, lo, hi, ?_⟩
        constructor
        rotate_left
        · grind
        obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
        have k0 : (0:Rat) ≤ k := by exact_mod_cast Nat.zero_le k
        rcases far (2*k+1) (by omega) with g | g
        · push_cast at g ⊢; grind
        · have := sq_mono A0 (y := (2*(k:Rat)+1)/2^25) (z := ((k:Rat)+1)/2^24) (by grind) (by grind)
          push_cast at g small
          grind
    · -- The residual is zero: `a*y^2` is within `2^-42` of 1, and `y` is nearest.
      have c2 : flt (residual a (root n)) 0x00000000#32 = false := by
        rw [flt_eq rs.1 f0, v0]; exact decide_eq_false hm
      rw [c2, cond_f]
      have big : 1 - 1/2^42 < rv a*((n:Rat)/2^24)*((n:Rat)/2^24) :=
        Rat.not_le.mp fun le => by have := rs.2.2 le; omega
      have small : rv a*((n:Rat)/2^24)*((n:Rat)/2^24) < 1 + 1/2^42 :=
        Rat.not_le.mp fun le => by have := rs.2.1 le; omega
      refine ⟨n, rfl, lo, hi, ?_⟩
      constructor
      · obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
        have k0 : (0:Rat) ≤ k := by exact_mod_cast Nat.zero_le k
        rcases far (2*k+1) (by omega) with g | g
        · push_cast at g ⊢; grind
        · have := sq_mono A0 (y := (2*(k:Rat)+1)/2^25) (z := ((k:Rat)+1)/2^24) (by grind) (by grind)
          push_cast at g small
          grind
      · rcases far (2*n+1) (by omega) with g | g
        · have := sq_mono A0 (y := (n:Rat)/2^24) (z := (2*(n:Rat)+1)/2^25) (by grind) (by grind)
          push_cast at g
          grind
        · push_cast at g; grind

end AsIf.Rsqrt
