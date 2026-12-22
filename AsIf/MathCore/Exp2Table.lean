import AsIf.MathCore.Exp2Link
import AsIf.MathCore.Exp2Near
import AsIf.MathCore.Exp2Grid

/-! The unrounded result of `exp2f` is close to the exact polynomial on the grid. -/

namespace AsIf.Exp2
open Poly Program MathCore EFT EFT.Lane Real32 Model

def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

/-- Both words of `2^(j/64)` are in range, and the error of their sum is at most
`31/64 * 2^-48`. -/
def tableOk (j : Nat) : Bool :=
  let hi := ASIF_EXP2_HI.getD j 0
  let lo := ASIF_EXP2_LO.getD j 0
  decide (hi.toNat % F.sign < F.inf) && decide (lo.toNat % F.sign < F.inf) &&
    decide (2^149 ≤ val hi) && decide (val hi ≤ 2^150) && decide ((val lo).natAbs ≤ 2^125) &&
    decide ((val hi + val lo - entry j*2^49).natAbs ≤ 31*2^95) && decide (entry j ≤ 2^101)

theorem tables : (List.range 64).all tableOk = true := by decide +kernel

theorem table {j : Nat} (h : j < 64) :
    let hi := ASIF_EXP2_HI.getD j 0
    let lo := ASIF_EXP2_LO.getD j 0
    finite hi ∧ finite lo ∧ 2^149 ≤ val hi ∧ val hi ≤ 2^150 ∧ (val lo).natAbs ≤ 2^125 ∧
      (val hi + val lo - entry j*2^49).natAbs ≤ 31*2^95 := by
  have := List.all_eq_true.mp tables j (List.mem_range.mpr h)
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2⟩

theorem series_bound {x : Rat} (h : Within x (1/2^7)) (l : List Nat) (c : ∀ a ∈ l, a ≤ 2^100) :
    Within (series l x) 2 := by
  induction l with
  | nil => simp only [series]; constructor <;> decide +kernel
  | cons a l ih =>
    have t := h.mul (ih fun b hb => c b (List.mem_cons_of_mem _ hb))
    have a1 : (a : Rat) ≤ 2^100 := by exact_mod_cast c a List.mem_cons_self
    have a0 : (0 : Rat) ≤ a := by exact_mod_cast Nat.zero_le a
    simp only [series]
    generalize series l x = y at *
    unfold Within at *
    constructor <;> grind

theorem rat_pow_add (x : Rat) (a b : Nat) : x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem pow_two_pos (a : Nat) : (0:Rat) < 2^a := by
  have : ((2^a : Nat) : Rat) = 2^a := by push_cast; rfl
  rw [← this]
  exact_mod_cast Nat.pow_pos (show 0 < 2 by decide)

/-- The polynomial in `m` is the series at `r = ±m/2^g`. -/
theorem eval_powers (T : Nat) (neg : Bool) (g m : Nat) {x : Rat} (hx : x*2^g = signed neg m)
    (l : List Nat) (i : Nat) (h : i + l.length = 9) :
    (eval (powersOf T neg g i l) m : Rat) =
      T*2^100*2^(g*(8-i)) * (if neg && i % 2 == 1 then -1 else 1) * series l x := by
  induction l generalizing i with
  | nil => simp [powersOf, eval, series]
  | cons c l ih =>
    rw [List.length_cons] at h
    simp only [powersOf, eval, series]
    rw [Rat.intCast_add, Rat.intCast_mul, ih (i+1) (by omega)]
    have flip : ((if neg && (i+1) % 2 == 1 then -1 else 1 : Rat)) * m =
        (if neg && i % 2 == 1 then -1 else 1) * (x*2^g) := by
      rw [hx]
      unfold signed
      cases neg
      · simp [Rat.intCast_natCast]
      · rcases Nat.mod_two_eq_zero_or_one i with e | e
        · simp [e, show (i+1) % 2 = 1 by omega, Rat.intCast_natCast]; grind
        · simp [e, show (i+1) % 2 = 0 by omega, Rat.intCast_natCast]; grind
    have lead : ((if neg && i % 2 == 1 then -((T*c*2^(g*(8-i)) : Nat) : Int)
        else ((T*c*2^(g*(8-i)) : Nat) : Int) : Int) : Rat) =
        T*c*2^(g*(8-i)) * (if neg && i % 2 == 1 then -1 else 1) := by
      split <;> push_cast <;> grind
    rw [lead]
    cases l with
    | nil => simp only [series]; grind
    | cons d l =>
      rw [List.length_cons] at h
      have p : (2:Rat)^(g*(8-i)) = 2^(g*(8-(i+1))) * 2^g := by
        rw [← rat_pow_add, ← Nat.mul_succ, show (8-(i+1)).succ = 8-i by omega]
      rw [p]
      generalize series (d::l) x = y at *
      generalize (2:Rat)^(g*(8-(i+1))) = q at *
      generalize (2:Rat)^g = G at *
      generalize (if neg && (i+1) % 2 == 1 then -1 else 1 : Rat) = s at *
      generalize (if neg && i % 2 == 1 then -1 else 1 : Rat) = t at *
      rw [Rat.intCast_natCast]
      have : (m:Rat)*(T*2^100*q*s*y) = T*2^100*q*y*(s*m) := by grind
      rw [this, flip]
      grind

theorem eval_line (j : Nat) (neg : Bool) (g m : Nat) {x : Rat} (hx : x*2^g = signed neg m) :
    (eval (line j neg g) m : Rat) = 2^(200+8*g) * ((entry j : Rat)/2^100 * series coeffs x) := by
  unfold line
  rw [eval_powers _ _ _ _ hx _ 0 (by decide), rat_pow_add, Nat.mul_comm 8 g]
  simp
  grind

/-- The unrounded result, in units of `2^-(200+8*g)`. -/
def total (R : List W) (g : Nat) : Int :=
  (val (get R 83) + val (get R 85))*((2^(51+8*g) : Nat) : Int)

theorem near_line {j : Nat} (hj : j < 64) {r : W} (fr : finite r) (hr : 2*(val r).natAbs ≤ 2^143)
    {neg : Bool} {g m : Nat} (hg : g ≤ 149) (e : val r = signed neg (m*2^(149-g))) :
    let R := run program [r, ASIF_EXP2_HI.getD j 0, ASIF_EXP2_LO.getD j 0]
    finite (get R 83) ∧ finite (get R 85) ∧ fadd (get R 83) (get R 85) = get R 83 ∧
      (total R g - eval (line j neg g) m).natAbs + 2^(120+8*g) < margin g := by
  obtain ⟨fh, fl, h1, h2, l1, t⟩ := table hj
  generalize ASIF_EXP2_HI.getD j 0 = hi at *
  generalize ASIF_EXP2_LO.getD j 0 = lo at *
  have cast {a b : Int} (h : a ≤ b) : (a : Rat) ≤ b := by exact_mod_cast h
  have hr' : Within (rv r) (1/2^7) := by
    have a := cast (show -(2:Int)^142 ≤ val r by omega)
    have b := cast (show val r ≤ (2:Int)^142 by omega)
    unfold rv Within
    push_cast at a b
    constructor <;> grind
  have hh : 1 ≤ rv hi ∧ rv hi ≤ 2 := by
    have a := cast h1
    have b := cast h2
    unfold rv
    push_cast at a b
    constructor <;> grind
  have hl : Within (rv lo) (1/2^24) := by
    have a := cast (show -(2:Int)^125 ≤ val lo by omega)
    have b := cast (show val lo ≤ (2:Int)^125 by omega)
    unfold rv Within
    push_cast at a b
    constructor <;> grind
  have ht : Within (rv hi + rv lo - (entry j : Rat)/2^100) (31/2^54) := by
    have a := cast (show -(31*(2:Int)^95) ≤ val hi + val lo - entry j*2^49 by omega)
    have b := cast (show val hi + val lo - entry j*2^49 ≤ 31*(2:Int)^95 by omega)
    unfold rv Within
    push_cast at a b
    constructor <;> grind
  obtain ⟨f1, f2, sum, n⟩ := near fr hr' fh hh fl hl
  refine ⟨f1, f2, sum, ?_⟩
  have x : rv r*2^g = signed neg m := by
    have p : (2:Rat)^149 = 2^(149-g)*2^g := by rw [← rat_pow_add, Nat.sub_add_cancel hg]
    have q := pow_two_pos (149-g)
    have q' := pow_two_pos g
    unfold rv
    rw [e, p]
    cases neg <;> simp only [signed] <;> push_cast <;> grind
  have ev := eval_line j neg g m x
  have s := series_bound hr' coeffs (by decide)
  have err := n.add (ht.mul s)
  generalize series coeffs (rv r) = y at *
  generalize eval (line j neg g) m = P at *
  unfold total
  generalize get (run program [r, hi, lo]) 83 = h at *
  generalize get (run program [r, hi, lo]) 85 = l at *
  have tot : (((val h + val l)*((2^(51+8*g) : Nat) : Int) : Int) : Rat) = 2^(200+8*g)*(rv h + rv l) := by
    unfold rv
    rw [show 200+8*g = 149+(51+8*g) by omega, rat_pow_add]
    push_cast
    grind
  generalize (val h + val l)*((2^(51+8*g) : Nat) : Int) = V at *
  have E : (0:Rat) < 2^(200+8*g) := pow_two_pos _
  have w : Within ((V - P : Int) : Rat) (2^(200+8*g)*(1/2^44 + 31/2^54*2)) := by
    rw [Rat.intCast_sub, tot, ev]
    have a := Rat.mul_le_mul_of_nonneg_left err.1 (Rat.le_of_lt E)
    have b := Rat.mul_le_mul_of_nonneg_left err.2 (Rat.le_of_lt E)
    constructor <;> grind
  have p : (2:Rat)^(200+8*g)*(1/2^44 + 31/2^54*2) = ((1086*2^(146+8*g) : Nat) : Int) := by
    rw [show 200+8*g = 54+(146+8*g) by omega, rat_pow_add, Rat.intCast_natCast, Rat.natCast_mul,
      Rat.natCast_pow]
    generalize (2:Rat)^(146+8*g) = q
    change (2:Rat)^54*q*(1/2^44 + 31/2^54*2) = 1086*q
    grind
  rw [p] at w
  have w1 : -((1086*2^(146+8*g) : Nat) : Int) ≤ V - P := by
    have := w.1; exact_mod_cast this
  have w2 : V - P ≤ ((1086*2^(146+8*g) : Nat) : Int) := by
    have := w.2; exact_mod_cast this
  unfold margin
  rw [show 120+8*g = (8*g)+120 by omega, show 152+8*g = (8*g)+152 by omega]
  rw [show 146+8*g = (8*g)+146 by omega] at w1 w2
  rw [Nat.pow_add] at w1 w2 ⊢
  rw [Nat.pow_add]
  have : 0 < 2^(8*g) := Nat.pow_pos (by decide)
  generalize 2^(8*g) = G at *
  omega

end AsIf.Exp2
