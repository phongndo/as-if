import AsIf.MathCore.CauchySum
import AsIf.MathCore.CauchyCut

/-! `as_if_cauchy_pdff_cr`: its branches, and the integers that its last step rounds. -/

namespace AsIf.Cauchy
open MathCore Real32 Model EFT EFT.Lane Alg Tanpi Grid Fused

set_option exponentiation.threshold 700

variable {x : W}

def mag (x : W) : W := x &&& 0x7fffffff#32

theorem mag_toNat (x : W) : (mag x).toNat = x.toNat % 2^31 := mag_eq x

/-- The digits for `|x| < 2^33`, and for larger inputs times `2^96`. -/
def near (x : W) : W × W × W :=
  let p := asif_df_2prod (mag x) (mag x)
  let s := asif_df_2sum p.hi 0x3f800000#32
  let t := asif_df_2sum s.lo p.lo
  digits s.hi t.hi t.lo
def far (x : W) : W × W × W :=
  let p := asif_df_2prod (fmul (mag x) 0x27800000#32) (fmul (mag x) 0x27800000#32)
  digits p.hi p.lo 0#32

/-! ### The branches -/

theorem ult_t {a b : W} (h : a.toNat < b.toNat) : BitVec.ult a b = true := decide_eq_true h
theorem ult_f {a b : W} (h : b.toNat ≤ a.toNat) : BitVec.ult a b = false :=
  decide_eq_false (Nat.not_lt.mpr h)
theorem ule_t {a b : W} (h : a.toNat ≤ b.toNat) : BitVec.ule a b = true := decide_eq_true h
theorem ule_f {a b : W} (h : b.toNat < a.toNat) : BitVec.ule a b = false :=
  decide_eq_false (Nat.not_le.mpr h)
theorem beq_f {a b : W} (h : a.toNat ≠ b.toNat) : (a == b) = false :=
  beq_eq_false_iff_ne.mpr fun e => h (congrArg BitVec.toNat e)

/-- The end of the C function, from the denominator and the scale on. -/
def tail (a d0 d1 d2 sc : W) : W :=
  let q := digits d0 d1 d2
  cond (BitVec.ule 0x5e000000#32 a)
    (asif_mc_scale_df_pow2 ⟨(asif_df_2sum q.1 q.2.1).hi, fadd (asif_df_2sum q.1 q.2.1).lo q.2.2⟩ sc)
    (cond (sc != 0#32) (fmul (asif_mc_rto_add3 q.1 q.2.1 q.2.2) 0x0f800000#32)
      (asif_mc_rto_add3 q.1 q.2.1 q.2.2))

/-- The denominators. -/
def farParts (a : W) : W × W × W × W :=
  let p := asif_df_2prod (fmul a 0x27800000#32) (fmul a 0x27800000#32)
  (p.hi, p.lo, 0#32, -96#32)
def nearParts (a : W) : W × W × W × W :=
  let p := asif_df_2prod a a
  let s := asif_df_2sum p.hi 0x3f800000#32
  let t := asif_df_2sum s.lo p.lo
  (s.hi, t.hi, t.lo, 0#32)

theorem shape (x : W) : as_if_cauchy_pdff_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) 0#32 (cond (BitVec.ult (mag x) 0x39000000#32) 0x3ea2f983#32
    (cond (BitVec.ule 0x65000000#32 (mag x)) 0#32
      (let r := cond (BitVec.ule 0x50000000#32 (mag x)) (farParts (mag x)) (nearParts (mag x))
      tail (mag x) r.1 r.2.1 r.2.2.1 r.2.2.2)))) := rfl

theorem shape_mid (lo : 0x39000000 ≤ (mag x).toNat) (hi : (mag x).toNat < 0x65000000) :
    as_if_cauchy_pdff_cr x =
      (let r := cond (BitVec.ule 0x50000000#32 (mag x)) (farParts (mag x)) (nearParts (mag x))
      tail (mag x) r.1 r.2.1 r.2.2.1 r.2.2.2) := by
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), beq_f (by change _ ≠ 0x7f800000; omega),
    ult_f (by change 0x39000000 ≤ _; omega), ule_f (by change _ < 0x65000000; omega)]
  rfl

theorem eq_near (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x50000000) :
    as_if_cauchy_pdff_cr x = asif_mc_rto_add3 (near x).1 (near x).2.1 (near x).2.2 := by
  rw [← mag_toNat] at lo hi
  rw [shape_mid lo (by omega), ule_f (by change _ < 0x50000000; omega)]
  change tail (mag x) _ _ _ 0#32 = _
  unfold tail
  rw [ule_f (by change _ < 0x5e000000; omega)]
  rfl

theorem eq_far (lo : 0x50000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x5e000000) :
    as_if_cauchy_pdff_cr x =
      fmul (asif_mc_rto_add3 (far x).1 (far x).2.1 (far x).2.2) 0x0f800000#32 := by
  rw [← mag_toNat] at lo hi
  rw [shape_mid (by omega) (by omega), ule_t (by change 0x50000000 ≤ _; omega)]
  change tail (mag x) _ _ _ (-96#32) = _
  unfold tail
  rw [ule_f (by change _ < 0x5e000000; omega)]
  rfl

theorem eq_last (lo : 0x5e000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x65000000) :
    as_if_cauchy_pdff_cr x = asif_mc_scale_df_pow2 ⟨(asif_df_2sum (far x).1 (far x).2.1).hi,
      fadd (asif_df_2sum (far x).1 (far x).2.1).lo (far x).2.2⟩ (-96#32) := by
  rw [← mag_toNat] at lo hi
  rw [shape_mid (by omega) (by omega), ule_t (by change 0x50000000 ≤ _; omega)]
  change tail (mag x) _ _ _ (-96#32) = _
  unfold tail
  rw [ule_t (by change 0x5e000000 ≤ _; omega)]
  rfl

theorem eq_small (hi : x.toNat % 2^31 < 0x39000000) : as_if_cauchy_pdff_cr x = 0x3ea2f983#32 := by
  rw [← mag_toNat] at hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), beq_f (by change _ ≠ 0x7f800000; omega),
    ult_t (by change _ < 0x39000000; omega)]
  rfl

theorem eq_large (lo : 0x65000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_cauchy_pdff_cr x = 0#32 := by
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega)]
  by_cases e : (mag x).toNat = 0x7f800000
  · rw [show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq e]; rfl
  · rw [beq_f (by change _ ≠ 0x7f800000; omega),
      ult_f (by change 0x39000000 ≤ _; omega), ule_t (by change 0x65000000 ≤ _; omega)]
    rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_cauchy_pdff_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

/-! ### The sum of the digits -/

/-- What the last step needs to know about the digits: their sum is `V/2^149`, and `2^s` times the
exact result, up to `2^-65`. -/
structure Sum (q : W × W × W) (s b m V : Nat) : Prop where
  f1 : finite q.1
  f2 : finite q.2.1
  f3 : finite q.2.2
  order : 32*((val q.2.1).natAbs + (val q.2.2).natAbs) ≤ (val q.1).natAbs
  ne : val q.1 ≠ 0
  top : (val q.1).natAbs ≤ 2^240
  sum : val q.1 + val q.2.1 + val q.2.2 = V
  pos : 0 < V
  third : 2^48*(val q.2.2).natAbs ≤ 21*V
  close : (((V*2^(51+2*(b-127)) : Nat) : Int) - (exact b m : Int)*((2^s : Nat) : Int)).natAbs ≤ 2^135*2^s

/-- The exponent field and the significand. -/
def expOf (x : W) : Nat := x.toNat % 2^31 / 2^23
def sigOf (x : W) : Nat := 2^23 + x.toNat % 2^23

theorem mag_value (h : 2^23 ≤ x.toNat % 2^31) (f : x.toNat % 2^31 < 0x7f800000) :
    finite (mag x) ∧ rv (mag x) = (sigOf x : Rat)*2^(expOf x)/2^150 := by
  have fin : finite (mag x) := by
    unfold finite; rw [F_sign, F_inf, mag_toNat, Nat.mod_mod]; exact f
  refine ⟨fin, ?_⟩
  have v : val (mag x) = ((sigOf x*2^(expOf x - 1) : Nat) : Int) := by
    have c := val_code (mag x)
    rw [mag_toNat, Nat.mod_mod, value_fields h, show x.toNat % 2^31 % 2^23 = x.toNat % 2^23 by omega] at c
    have := c.2.1 (by omega)
    unfold sigOf expOf
    omega
  unfold rv
  rw [v, Rat.intCast_natCast, Rat.natCast_mul, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl]
  have e : (2:Rat)^(expOf x) = 2^(expOf x - 1)*2 := by
    rw [← Rat.pow_succ]; congr 1; unfold expOf; omega
  rw [e]
  grind

theorem square_eq (m : Rat) (b : Nat) : m*2^b/2^150*(m*2^b/2^150) = m*m*4^b/4^150 := by
  have e : (4:Rat)^b = 2^b*2^b := by
    induction b with
    | zero => simp
    | succ b ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; grind
  rw [e]
  have : (4:Rat)^150 = 2^150*2^150 := by decide +kernel
  rw [this]
  generalize (2:Rat)^150 = z
  grind

/-- From the rational bounds to a `Sum`. -/
theorem sum_of {q : W × W × W} {s : Nat} {a : Rat} (ha : a = 1 + (sigOf x : Rat)*(sigOf x)*4^(expOf x)/4^150)
    (h : finite q.1 ∧ finite q.2.1 ∧ finite q.2.2 ∧
      32*((val q.2.1).natAbs + (val q.2.2).natAbs) ≤ (val q.1).natAbs ∧ val q.1 ≠ 0 ∧
      (val q.1).natAbs ≤ 2^240 ∧ 0 < rv q.1 + rv q.2.1 + rv q.2.2 ∧
      Within ((rv q.1 + rv q.2.1 + rv q.2.2)*(a/2^s) - (invPi:Rat)/2^200) (71/2^72) ∧
      Within (rv q.2.2) (21/2^48*(rv q.1 + rv q.2.1 + rv q.2.2))) :
    ∃ V, Sum q s (expOf x) (sigOf x) V := by
  obtain ⟨f1, f2, f3, order, ne, top, pos, near, third⟩ := h
  have e : rv q.1 + rv q.2.1 + rv q.2.2 = ((val q.1 + val q.2.1 + val q.2.2 : Int) : Rat)/2^149 := by
    rw [Rat.intCast_add, Rat.intCast_add]; unfold rv; grind
  rw [e] at near pos third
  have p : 0 < val q.1 + val q.2.1 + val q.2.2 := by
    have : (0:Rat) < ((val q.1 + val q.2.1 + val q.2.2 : Int) : Rat) := by
      generalize ((val q.1 + val q.2.1 + val q.2.2 : Int) : Rat) = z at pos
      grind
    exact_mod_cast this
  obtain ⟨V, hV⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt p)
  rw [hV, Rat.intCast_natCast] at near pos third
  refine ⟨V, f1, f2, f3, order, ne, top, hV, by omega, ?_, close_of_rat (by unfold sigOf; omega) ?_⟩
  · rw [← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_mul, show ((21 : Nat) : Rat) = 21 from rfl,
      show ((2^48 : Nat) : Rat) = 2^48 by decide +kernel]
    unfold Within rv at third
    rcases abs_cases (val q.2.2) with e | e <;> rw [e] <;> grind
  · rw [← ha]
    have t : (0:Rat) < 2^s := LogTools.pow_two_pos s
    generalize (2:Rat)^s = t at *
    have h1 := Rat.mul_le_mul_of_nonneg_left near.1 (Rat.le_of_lt t)
    have h2 := Rat.mul_le_mul_of_nonneg_left near.2 (Rat.le_of_lt t)
    constructor <;> grind

theorem pow_rat (n : Nat) : ((2^n : Nat) : Rat) = 2^n := by rw [Rat.natCast_pow]; rfl

/-- The magnitude of a word between two powers of two. -/
theorem mag_between {i j : Nat} (h : 2^23 ≤ x.toNat % 2^31) (f : x.toNat % 2^31 < 0x7f800000)
    (lo : i ≤ expOf x) (hi : expOf x < j) : 2^i*(1/2^127) ≤ rv (mag x) ∧ rv (mag x) ≤ 2^j*(1/2^127) := by
  rw [(mag_value h f).2]
  have p1 := Nat.pow_le_pow_right (show 0 < 2 by decide) lo
  have p2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.succ_le_of_lt hi)
  rw [Nat.pow_succ] at p2
  have h1 := Nat.mul_le_mul (show 2^23 ≤ sigOf x from Nat.le_add_right _ _) p1
  have h2 := Nat.mul_le_mul (show sigOf x ≤ 2^24 by unfold sigOf; omega) p2
  rw [← Rat.natCast_le_natCast] at h1 h2
  simp only [Rat.natCast_mul, pow_rat] at h1 h2
  rw [show ((2 : Nat) : Rat) = 2 from rfl] at h2
  constructor <;> grind

theorem near_sum (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x50000000) :
    ∃ V, Sum (near x) 0 (expOf x) (sigOf x) V := by
  obtain ⟨fa, va⟩ := mag_value (x := x) (by omega) (by omega)
  have b := mag_between (x := x) (i := 114) (j := 160) (by omega) (by omega) (by unfold expOf; omega)
    (by unfold expOf; omega)
  have d := denom_near fa (Rat.le_trans (by decide +kernel) b.1) (Rat.le_trans b.2 (by decide +kernel))
  dsimp only at d
  obtain ⟨g1, g2, g3, l1, l2, l3, l4, l5⟩ := d
  have sq := square_eq (sigOf x) (expOf x)
  rw [← va] at sq
  have pos : 0 ≤ rv (mag x)*rv (mag x) := Rat.mul_nonneg (by grind) (by grind)
  refine sum_of (a := 1 + rv (mag x)*rv (mag x)) (by rw [sq]) ?_
  exact digits_close g1 g2 g3 (Rat.le_trans (by decide +kernel) l1) l2 l3 l4 (by grind) (by
    rw [show (1 + rv (mag x)*rv (mag x))/2^0 = 1 + rv (mag x)*rv (mag x) by rw [Rat.pow_zero]; grind]
    refine l5.mono ?_
    generalize rv (mag x)*rv (mag x) = X at pos ⊢
    grind)

theorem far_sum (lo : 0x50000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x65000000) :
    ∃ V, Sum (far x) 96 (expOf x) (sigOf x) V := by
  obtain ⟨fa, va⟩ := mag_value (x := x) (by omega) (by omega)
  have b := mag_between (x := x) (i := 160) (j := 202) (by omega) (by omega) (by unfold expOf; omega)
    (by unfold expOf; omega)
  have low : 2^33 ≤ rv (mag x) := Rat.le_trans (by decide +kernel) b.1
  have high : rv (mag x) ≤ 2^75 := Rat.le_trans b.2 (by decide +kernel)
  obtain ⟨fm, vm⟩ := scale_down fa low
  have d := denom_scaled fm (by rw [vm]; grind) (by rw [vm]; grind)
  dsimp only at d
  obtain ⟨g1, g2, l1, l2, l3, l5⟩ := d
  have sq := square_eq (sigOf x) (expOf x)
  rw [← va] at sq
  have big : 2^66 ≤ rv (mag x)*rv (mag x) := by
    have := Rat.mul_le_mul_of_nonneg_left low (show 0 ≤ rv (mag x) by grind)
    grind
  have z : finite 0#32 ∧ rv 0#32 = 0 ∧ val 0#32 = 0 := by unfold finite; decide +kernel
  refine sum_of (a := 1 + rv (mag x)*rv (mag x)) (by rw [sq]) ?_
  rw [vm, show rv (mag x)/2^48*(rv (mag x)/2^48) = rv (mag x)*rv (mag x)/2^96 by grind] at l5
  refine digits_close g1 g2 z.1 l1 l2 l3 (by rw [z.2.2]; omega) (by grind) ?_
  rw [z.2.1]
  generalize rv (mag x)*rv (mag x) = X at *
  unfold Within at *
  constructor <;> grind

end AsIf.Cauchy
