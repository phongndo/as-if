import AsIf.MathCore.AsinhTail
import AsIf.MathCore.LogCauchyMain

/-!
`asif_log_df` for `1+x^2`: the sum for a number close to 1, where the table entry and the exponent are 0, and the low
word for exponents above 100.
-/

namespace AsIf.LogCauchy
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Grid Alg
open AsIf.Logf (bodyC tailC tail coeffs small body_near)
open AsIf.Asinh (lowOf fields)

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 700

/-! ### Close to 1 -/

/-- The inputs of `tail` when only the polynomial is left. -/
def thin : List (Int × Nat) := [(0, 78*2^147), (0, 2^130), (0, 0), (0, 0), (0, 0)]

theorem thin_ok : analyze (2^90) tail thin (fun ms =>
    gapOk (2^90) (2^112) ms 38 40 ((at' ms 0).add (at' ms 1)) && Nat.ble (at' ms 40).size (2^131)) = true := by
  decide +kernel

theorem zero_in : finite 0#32 ∧ Within (rv 0#32*unit - ((0:Int) : Rat)) ((0:Nat) : Rat) := by
  refine ⟨by unfold finite; decide +kernel, ?_, ?_⟩ <;> decide +kernel

/-- **The logarithm close to 1.** The unit of the error is `2^-160`. -/
theorem tail_zero {z : DF} (hz : Inside [z.hi, z.lo] small) {r : DF} (hr : r = tailC (bodyC z) ⟨0#32, 0#32⟩ 0#32) :
    finite r.hi ∧ finite r.lo ∧ Within (rv r.lo*unit) (2^131 : Nat) ∧
      Within ((rv r.hi + rv r.lo - series coeffs (rv z.hi + rv z.lo))*unit) ((2^112 + 2^109 : Nat) : Rat) := by
  subst hr
  obtain ⟨x, v⟩ := z
  dsimp only at hz ⊢
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near (a := x) (b := v) hz
  rw [Logf.tail_eq, Logf.body_eq]
  dsimp only
  generalize get (run Logf.body [x, v]) 108 = p at *
  generalize get (run Logf.body [x, v]) 110 = q at *
  have ins : Inside [p, q, 0#32, 0#32, 0#32] thin := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, zero_in, zero_in, zero_in, trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound thin_ok (by decide) ins
  have old (k : Nat) (lt : k < 5) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  clear old
  rw [get_run tail (by simp)] at h0 h1
  rw [Bool.and_eq_true] at ok
  have tn := gap_sound bd f (Model.add_sound h0 h1) ok.1
  have size := reg_bound bd f ok.2
  refine ⟨(f.2 38).1, (f.2 40).1, size, ?_⟩
  clear f h0 h1 ok size
  generalize run tail [p, q, 0#32, 0#32, 0#32] = R at *
  change Within ((rv (get R 38) + rv (get R 40) - (rv p + rv q))*unit) (2^112 : Nat) at tn
  generalize get R 38 = y at *
  generalize get R 40 = o at *
  have all := tn.add pn
  rw [Rat.natCast_add]
  refine Eq.mp (congrArg (Within · _) ?_) all
  generalize series coeffs (rv x + rv v) = f
  clear all tn pn
  grind

/-- The table entry and the exponent close to 1. -/
theorem first_entry : ASIF_LOG2_INVC.getD 0 0 = 0x3f800000#32 ∧ ASIF_LOG2_HI.getD 0 0 = 0#32 ∧
    ASIF_LOG2_LO.getD 0 0 = 0#32 ∧ ofInt (BitVec.ofNat 32 0 + 0#32) = 0#32 := by decide +kernel

/-! ### The low word -/

/-- The division of a low word by a power of two keeps it below the divided high word. -/
theorem mul_shrink {l c : W} {m s j : Nat} (m23 : m < 2^23) (fl : finite l) (fc : finite c) (vc : val c = 2^(149-j))
    (hj : j ≤ s) (hj' : j ≤ 149) (hs : s-j ≤ 252) (small : (val l).natAbs ≤ (2^23+m)*2^s) :
    finite (fmul l c) ∧ (val (fmul l c)).natAbs ≤ (2^23+m)*2^(s-j) := by
  have vi : value F.n ((s-j+1)*2^23+m) = (2^23+m)*2^(s-j) := by
    rw [value_fields (by omega), show ((s-j+1)*2^23+m)%2^23 = m by omega,
      show ((s-j+1)*2^23+m)/2^23-1 = s-j by omega]
  have r := mul_result fl fc
  have sz : (val l*val c).natAbs ≤ 2^149*value F.n ((s-j+1)*2^23+m) := by
    rw [vi, vc, Int.natAbs_mul, show ((2:Int)^(149-j)).natAbs = 2^(149-j) by rw [Int.natAbs_pow]; rfl]
    have p1 : 2^s*2^(149-j) = 2^149*2^(s-j) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    refine Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_of_eq ?_)
    rw [Nat.mul_assoc, p1, Nat.mul_left_comm]
  have top : round F (Product.scale F) (val l*val c).natAbs ≤ (s-j+1)*2^23+m := by
    rw [← round_exact F (d := Product.scale F) (i := (s-j+1)*2^23+m) (by decide) (by rw [F_inf]; omega)]
    exact round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ sz)
  have fp : finite (fmul l c) := r.iff.mpr (by rw [F_inf]; omega)
  refine ⟨fp, ?_⟩
  have mg : value F.n (round F (Product.scale F) (val l*val c).natAbs) = (val (fmul l c)).natAbs := (r.spec fp).mag
  rw [← mg, ← vi]
  exact value_le.mpr top

/-- The two factors for exponents above 100. -/
theorem factors_high : ∀ i < 27, BitVec.slt 100#32 (BitVec.ofNat 32 (101+i)) = true ∧
    finite ((127#32 - 100#32) <<< 23) ∧ val ((127#32 - 100#32) <<< 23) = 2^(149-100) ∧
    finite ((127#32 - (BitVec.ofNat 32 (101+i) - 100#32)) <<< 23) ∧
    val ((127#32 - (BitVec.ofNat 32 (101+i) - 100#32)) <<< 23) = 2^(149-(1+i)) := by unfold finite; decide +kernel

/-- The low word for exponents above 100. -/
theorem low_high {y : DF} {e m : Nat} (code : y.hi.toNat = (e+127)*2^23 + m) (m23 : m < 2^23) (e1 : 100 < e)
    (e2 : e ≤ 127) (fl : finite y.lo) (small : 2^24*(val y.lo).natAbs ≤ (2^23+m)*2^(e+126)) :
    ∃ c d : W, finite c ∧ val c = 2^(149-100) ∧ finite d ∧ val d = 2^(149-(e-100)) ∧
      lowOf y = fmul (fmul y.lo c) d ∧ finite (fmul y.lo c) ∧ finite (fmul (fmul y.lo c) d) ∧
      (val (fmul (fmul y.lo c) d)).natAbs ≤ (2^23+m)*2^102 := by
  obtain ⟨i, rfl⟩ : ∃ i, e = 101+i := ⟨e-101, by omega⟩
  obtain ⟨s1, fc, vc, fd, vd⟩ := factors_high i (by omega)
  obtain ⟨he, -, -⟩ := fields code m23
  have small : (val y.lo).natAbs ≤ (2^23+m)*2^(203+i) := by
    rw [show 101+i+126 = 24 + (203+i) by omega, Nat.pow_add 2 24, Nat.mul_left_comm] at small
    exact Nat.le_of_mul_le_mul_left small (by decide)
  obtain ⟨f1, b1⟩ := mul_shrink m23 fl fc vc (by omega) (by omega) (by omega) small
  obtain ⟨f2, b2⟩ := mul_shrink m23 f1 fd vd (by omega) (by omega) (by omega) b1
  refine ⟨_, _, fc, vc, fd, by rw [vd, show 101+i-100 = 1+i by omega], ?_, f1, f2, ?_⟩
  · unfold lowOf; rw [he, s1, cond_t]
  · rwa [show 203+i-100-(1+i) = 102 by omega] at b2

/-- The square of an input below `2^57`. -/
theorem square_finite {a : W} (fa : finite a) (h : (val a).natAbs ≤ 2^206) : finite (fmul a a) := by
  have r := mul_result fa fa
  have vi : value F.n (241*2^23) = 2^263 := by decide +kernel
  have sz : (val a*val a).natAbs ≤ 2^149*value F.n (241*2^23) := by
    rw [vi, Int.natAbs_mul, ← Nat.pow_add, show 149+263 = 206+206 by decide, Nat.pow_add]
    exact Nat.mul_le_mul h h
  have top : round F (Product.scale F) (val a*val a).natAbs ≤ 241*2^23 := by
    rw [← round_exact F (d := Product.scale F) (i := 241*2^23) (by decide) (by rw [F_inf]; decide)]
    exact round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ sz)
  exact r.iff.mpr (by rw [F_inf]; omega)

end AsIf.LogCauchy
