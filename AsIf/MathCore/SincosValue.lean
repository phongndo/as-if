import AsIf.MathCore.SincosPoint

/-!
The distance between the unrounded result and the polynomial, in integers, and the range of the
polynomial on a run.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane Real32 Model Poly

variable {u : Run} {s : Int} {t : W} {m : Nat}

theorem in_sign {c : Int} {r : Nat} {x : Rat} (hs : s = 1 ∨ s = -1) (h : In (s*c, r) x) :
    In (c, r) (s*x) := by
  unfold In Within at *
  dsimp only at *
  rcases hs with e | e <;> subst e
  · rw [Int.one_mul] at h
    rw [show ((1:Int):Rat) = 1 from rfl]; constructor <;> grind
  · rw [show ((-1*c : Int) : Rat) = -(c:Rat) by rw [Int.neg_mul, Int.one_mul]; exact Rat.intCast_neg _] at h
    rw [show ((-1:Int):Rat) = -1 from rfl]; constructor <;> grind

/-- The sign of the sine, and 1 for the cosine. -/
def sigma (cos : Bool) (s : Int) : Int := if cos then 1 else s

def corePoly (cos : Bool) : Rat → Rat := horner (if cos then cosCoeffs else sinCoeffs)

/-- Division of natural numbers, rounded up, bounds the quotient. -/
theorem quotient_up (a : Nat) {b : Nat} (hb : 0 < b) :
    ((a : Nat) : Rat) ≤ (b : Nat)*((a/b+1 : Nat) : Rat) := by
  rw [← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_mul_div_succ a hb))

theorem sinError_up {x : Nat} {y : Rat} (h : y*unit ≤ (x : Nat)) : sinError y*unit ≤
    ((if 41*x ≤ 2^160 then 5*x/2^44+1 else 27*(x+2^157)/2^48+1 : Nat) : Rat) := by
  have up := unit_pos
  have q1 := quotient_up (5*x) (show 0 < 2^44 by decide)
  have q2 := quotient_up (27*(x+2^157)) (show 0 < 2^48 by decide)
  rw [Rat.natCast_mul, show ((5 : Nat) : Rat) = 5 from rfl,
    show ((2^44 : Nat) : Rat) = 2^44 by decide +kernel] at q1
  rw [Rat.natCast_mul, Rat.natCast_add, show ((27 : Nat) : Rat) = 27 from rfl,
    show ((2^48 : Nat) : Rat) = 2^48 by decide +kernel,
    show ((2^157 : Nat) : Rat) = 1/8*unit by decide +kernel] at q2
  have near : y ≤ 1/41 → sinError y*unit = 5/2^44*(y*unit) := fun a => by
    unfold sinError; rw [ite_eq_left a]; grind
  have far : ¬y ≤ 1/41 → sinError y*unit = 27/2^48*(y*unit + 1/8*unit) := fun a => by
    unfold sinError; rw [ite_eq_right a]; grind
  split
  · rename_i small
    have a : y ≤ 1/41 := by
      apply Rat.le_of_mul_le_mul_right _ up
      have := Rat.natCast_le_natCast.mpr small
      rw [Rat.natCast_mul, show ((2^160 : Nat) : Rat) = unit by decide +kernel,
        show ((41 : Nat) : Rat) = 41 from rfl] at this
      grind
    rw [near a]
    generalize ((5*x/2^44+1 : Nat) : Rat) = Q at *
    grind
  · by_cases a : y ≤ 1/41
    · rw [near a]
      have := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt up)
      generalize ((27*(x+2^157)/2^48+1 : Nat) : Rat) = Q at *
      generalize ((x : Nat) : Rat) = X at *
      generalize unit = U at *
      generalize y*U = Y at *
      grind
    · rw [far a]
      generalize ((27*(x+2^157)/2^48+1 : Nat) : Rat) = Q at *
      generalize ((x : Nat) : Rat) = X at *
      grind

theorem in_of_within {r : Nat} {x e : Rat} (w : Within x e) (le : e*unit ≤ (r : Nat)) :
    In (0, r) x := by
  have up := unit_pos
  unfold In Within at *
  dsimp only
  have a := Rat.mul_le_mul_of_nonneg_right w.1 (Rat.le_of_lt up)
  have b := Rat.mul_le_mul_of_nonneg_right w.2 (Rat.le_of_lt up)
  rw [show ((0:Int):Rat) = 0 from rfl]
  constructor <;> grind

theorem coreErr_eq (u : Run) : u.coreErr = if u.cos then 29*2^112 else
    if 41*(u.piMid.toNat + u.piRad) ≤ 2^160 then 5*(u.piMid.toNat + u.piRad)/2^44+1
      else 27*(u.piMid.toNat + u.piRad+2^157)/2^48+1 := rfl

theorem core_pick {r : DF} (h : Arg u r (rv t)) (rg : Ranged u) :
    let o := pick u.cos (asif_mc_sincos_reduced r)
    finite o.hi ∧ finite o.lo ∧ fadd o.hi o.lo = o.hi ∧
      In (0, u.coreErr) (sum o - corePoly u.cos (sum r)) := by
  have up := unit_pos
  have su := size_unit r.hi
  have top := h.high
  have big := Nat.le_trans h.high rg.shape.1.1.1.1.1.1.1.2
  have low := h.low
  have c := sincos_reduced h.fh h.fl (low_of_normal h.fh h.fl h.normal (by omega))
    (by
      apply Rat.le_of_mul_le_mul_right _ up
      rw [su, show 1/2^40*unit = ((2^120 : Nat) : Rat) by decide +kernel]
      exact Rat.natCast_le_natCast.mpr low)
    (by
      apply Rat.le_of_mul_le_mul_right _ up
      rw [su, show 51/64*unit = ((51*2^154 : Nat) : Rat) by decide +kernel]
      exact Rat.natCast_le_natCast.mpr big)
  rw [coreErr_eq]
  generalize asif_mc_sincos_reduced r = p at *
  cases u.cos with
  | true =>
    rw [ite_eq_left rfl]
    exact ⟨c.2.fh, c.2.fl, c.2.normal, in_of_within c.2.near (by decide +kernel)⟩
  | false =>
    have e := sinError_up (x := u.piMid.toNat + u.piRad) (y := size r.hi) (by
      rw [su]; exact Rat.natCast_le_natCast.mpr top)
    refine ⟨c.1.fh, c.1.fl, c.1.normal, in_of_within c.1.near ?_⟩
    simpa only [Bool.false_eq_true, ↓reduceIte] using e

theorem corePoly_sign (hs : s = 1 ∨ s = -1) (cos : Bool) (x : Rat) :
    corePoly cos (s*x) = sigma cos s * corePoly cos x := by
  cases cos with
  | false => exact sin_sign hs x
  | true =>
    rw [show sigma true s = 1 from rfl, show ((1:Int):Rat) = 1 from rfl, Rat.one_mul]
    exact cos_sign hs x

theorem sigma_cases (hs : s = 1 ∨ s = -1) (cos : Bool) : sigma cos s = 1 ∨ sigma cos s = -1 := by
  cases cos
  · exact hs
  · exact .inl rfl

/-- The result of the C function for `t = s*m/2^g`, before the last rounding. -/
def result (three : Bool) (cos : Bool) (t : W) : DF :=
  pick cos (asif_mc_sincos_reduced (argOf three t))

/-- Its value without the sign of the sine, in units of `2^-(200+24*g)`. -/
def total (o : DF) (cos : Bool) (s : Int) (g : Nat) : Int :=
  sigma cos s*(val o.hi + val o.lo)*((2^(51+24*g) : Nat) : Int)

theorem value_near (rg : Ranged u) (hs : s = 1 ∨ s = -1) (three : Bool) (ft : finite t)
    (lo : u.first ≤ m) (hi : m < u.m1) (e : val t = s*(m*2^(149-u.g) : Nat)) :
    let o := result three u.cos t
    finite o.hi ∧ finite o.lo ∧ fadd o.hi o.lo = o.hi ∧
      (total o u.cos s u.g - eval (line u.cos u.g) m).natAbs + 2^(120+24*u.g) <
        u.d*2^(u.unit-u.e) := by
  have A := arg_near rg hs three ft lo hi e
  have C := core_pick A rg
  unfold result
  dsimp only at C ⊢
  generalize argOf three t = r at *
  generalize pick u.cos (asif_mc_sincos_reduced r) = o at *
  refine ⟨C.1, C.2.1, C.2.2.1, ?_⟩
  have hsig := sigma_cases hs u.cos
  have g48 := rg.shape.1.1.1.1.2
  have e160 := rg.shape.1.1.1.2
  -- The three variables of the last check.
  have b0 := in_sign hs (in_box g48 lo hi e hs)
  have b1 := in_sign (c := 0) (r := u.argErr) hs (by rw [Int.mul_zero]; exact A.near)
  have b2 := in_sign (c := 0) (r := u.coreErr) hsig (by rw [Int.mul_zero]; exact C.2.2.2)
  have rel := relate_sound rg.total (v := [_, _, _]) ⟨b0, b1, b2, trivial⟩ _ (List.mem_singleton.mpr rfl)
  simp only [Ex.value, List.getD_cons_zero, List.getD_cons_succ] at rel
  have tau : (s:Rat)*rv t = (m:Int)/2^u.g := by
    have p : (2:Rat)^149 = 2^(149-u.g)*2^u.g := by rw [← two_pow]; congr 1; omega
    have q : (0:Rat) < 2^(149-u.g) := Rat.pow_pos (by decide)
    have q' : (0:Rat) < 2^u.g := Rat.pow_pos (by decide)
    have ss : (s:Rat)*s = 1 := by rcases hs with h | h <;> rw [h] <;> decide +kernel
    unfold rv
    rw [e, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_pow, p,
      show ((2:Nat):Rat) = 2 from rfl, Rat.intCast_natCast]
    generalize (2:Rat)^(149-u.g) = X at *
    generalize (2:Rat)^u.g = Y at *
    grind
  have arg : (piInt:Rat)/unit*(s*rv t) + s*(sum r - piRat*rv t) = s*sum r := by
    unfold piRat; grind
  have ev : ((eval (line u.cos u.g) m : Int) : Rat) =
      2^(200+24*u.g)*horner (piPoly u.cos) ((m:Int)/2^u.g) := by
    have := eval_lineFrom u.g 24 (taylor u.cos) (by cases u.cos <;> decide +kernel) m
    rw [Nat.mul_comm u.g 24] at this
    exact this
  rw [arg, tau] at rel
  have pol : horner (if u.cos = true then cosCoeffs else sinCoeffs) (s*sum r) =
      sigma u.cos s*corePoly u.cos (sum r) := corePoly_sign hs u.cos (sum r)
  rw [pol] at rel
  have tot : ((total o u.cos s u.g : Int) : Rat) = 2^(200+24*u.g)*(sigma u.cos s*sum o) := by
    have p : (2:Rat)^(200+24*u.g) = 2^149*2^(51+24*u.g) := by rw [← two_pow]; congr 1; omega
    unfold total sum rv
    rw [p, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast, Rat.natCast_pow,
      show ((2:Nat):Rat) = 2 from rfl]
    grind
  have diff : ((total o u.cos s u.g - eval (line u.cos u.g) m : Int) : Rat) =
      2^(40+24*u.g)*((sigma u.cos s*corePoly u.cos (sum r) + sigma u.cos s*(sum o - corePoly u.cos (sum r)) -
        horner (piPoly u.cos) ((m:Int)/2^u.g))*unit) := by
    have p : (2:Rat)^(200+24*u.g) = 2^(40+24*u.g)*unit := by
      rw [show unit = 2^160 from rfl, ← two_pow]; congr 1; omega
    rw [Rat.intCast_sub, tot, ev, p]
    grind
  generalize total o u.cos s u.g - eval (line u.cos u.g) m = X at *
  unfold In Within at rel
  dsimp only at rel
  rw [show ((0:Int):Rat) = 0 from rfl] at rel
  generalize (sigma u.cos s*corePoly u.cos (sum r) + sigma u.cos s*(sum o - corePoly u.cos (sum r)) -
        horner (piPoly u.cos) ((m:Int)/2^u.g))*unit = Y at *
  have q : (0:Rat) < 2^(40+24*u.g) := Rat.pow_pos (by decide)
  have big := rg.shape.1.1.1.1.1.2
  have n1 := Rat.mul_le_mul_of_nonneg_left rel.1 (Rat.le_of_lt q)
  have n2 := Rat.mul_le_mul_of_nonneg_left rel.2 (Rat.le_of_lt q)
  have cast : (2:Rat)^(40+24*u.g)*((u.d*2^(160-u.e) - 2^81 : Nat) : Rat) =
      (((2^(40+24*u.g)*(u.d*2^(160-u.e) - 2^81) : Nat) : Int) : Rat) := by
    rw [Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_pow]; rfl
  have m1 : -((2^(40+24*u.g)*(u.d*2^(160-u.e) - 2^81) : Nat) : Int) ≤ X := by
    rw [← Rat.intCast_le_intCast, Rat.intCast_neg, ← cast, diff]; grind
  have m2 : X ≤ ((2^(40+24*u.g)*(u.d*2^(160-u.e) - 2^81) : Nat) : Int) := by
    rw [← Rat.intCast_le_intCast, ← cast, diff]; grind
  have z1 : 2^(40+24*u.g)*(u.d*2^(160-u.e)) = u.d*2^(u.unit-u.e) := by
    unfold Run.unit
    rw [← Nat.mul_assoc, Nat.mul_comm _ u.d, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have z2 : 2^(40+24*u.g)*2^81 = 2*2^(120+24*u.g) := by
    rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
  have z3 : 0 < 2^(120+24*u.g) := Nat.pow_pos (by decide)
  have z4 := Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos (n := 40+24*u.g) (show 0 < 2 by decide))
  rw [Nat.mul_sub] at m1 m2
  rw [z1, z2] at m1 m2 z4
  generalize u.d*2^(u.unit-u.e) = D at *
  generalize 2^(120+24*u.g) = E at *
  omega

end AsIf.Sincos
