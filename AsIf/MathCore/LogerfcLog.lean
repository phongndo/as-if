import AsIf.MathCore.LogcoshLog
import AsIf.MathCore.ErffMain
import AsIf.MathCore.AsinhTail

/-!
`asif_lgamma_log1p_df` next to 1, for `logerfcf` and `logndtrf`. The table is entered with `y` between 0.7 and 1.3, and there each
cell is checked against the logarithm of its center. The unit is `2^-160`.
-/

namespace AsIf.Logerfc
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Grid Alg Hyp
open Logcosh (logBody reduced)

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 600

/-! ### The scaled pair -/

/-- Twice a finite word, as long as it is far from the largest one. -/
theorem twice_word {a : W} (fa : finite a) (small : a.toNat % 2^31 < 0x7e800000) :
    finite (fmul a 0x40000000#32) ∧ val (fmul a 0x40000000#32) = 2*val a := by
  have c := (val_code a).1
  generalize a.toNat % 2^31 = n at *
  have two : finite 0x40000000#32 := by unfold finite; decide
  have go {m e : Nat} (h : value F.n n = m*2^e) (hm : m ≤ 2^24) (he : e + 1 ≤ 252) :
      finite (fmul a 0x40000000#32) ∧ val (fmul a 0x40000000#32) = 2*val a :=
    mul_exact fa two (by rw [show val 0x40000000#32 = 2^150 by decide +kernel]; exact Erf.twice _)
      (fits_of m (e+1) (by rw [Int.natAbs_mul, c, h, Nat.pow_succ 2 e, ← Nat.mul_assoc m]; exact Nat.mul_comm 2 _) hm he)
  by_cases h : n < 2^23
  · exact go (m := n) (e := 0) (by rw [value_low (by omega), Nat.pow_zero, Nat.mul_one]) (by omega) (by omega)
  · exact go (value_fields (by omega)) (by omega) (by omega)

/-- `(T + e)*ln 2` for the entry `j` and the exponent `w`. -/
def lead (j : Nat) (w : W) : DF :=
  let base : DF := (asif_df_add_f (DF.mk (ASIF_LOG2_HI.getD j 0) (ASIF_LOG2_LO.getD j 0)) w)
  let m : DF := (asif_df_mul base (DF.mk 0x3f317218#32 0xb102e308#32))
  ⟨m.hi, fmaf base.hi 0xa4ca86c4#32 m.lo⟩

noncomputable def leadF (j : Nat) (w : W) (f : DF → Bool) : Bool :=
  forceWord (ASIF_LOG2_HI.getD j 0) fun a => forceWord (ASIF_LOG2_LO.getD j 0) fun b =>
  dfAddWordF ⟨a, b⟩ w fun s => dfMulF s ⟨0x3f317218#32, 0xb102e308#32⟩ fun m =>
  fmaF s.hi 0xa4ca86c4#32 m.lo fun l => f ⟨m.hi, l⟩

theorem leadF_eq (j : Nat) (w : W) (f : DF → Bool) : leadF j w f = f (lead j w) := by
  simp only [leadF, lead, forceWord_eq, dfAddWordF_eq, dfMulF_eq, fmaF_eq]

theorem index_eq {h : W} {m : Nat} (code : h.toNat = 127*2^23 + m) (m23 : m < 2^23) :
    (((h &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, frac_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The parts of the logarithm of a pair in `[1/2, 1)`. -/
theorem below_one {y : DF} {m : Nat} (code : y.hi.toNat = 126*2^23 + m) (m23 : m < 2^23) (s : W)
    (hs : s = fmul y.hi 0x40000000#32) (sc : s.toNat = 127*2^23 + m) :
    asif_lgamma_log_df_pos y = asif_df_add (lead ((m+2^16)/2^17) 0xbf800000#32)
      (logBody (reduced ⟨s, fmul y.lo 0x40000000#32⟩ (ASIF_LOG2_INVC.getD ((m+2^16)/2^17) 0))) := by
  have he : (y.hi >>> 23) - 127#32 = -1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat, BitVec.reduceNeg]
    omega
  have hn : BitVec.ult y.hi 0x800000#32 = false := by
    rw [BitVec.ult, decide_eq_false]
    rw [code]; change ¬ _ < 0x800000; omega
  rw [Logcosh.log_parts he hn, show (127#32 - -1#32) <<< 23 = 0x40000000#32 by decide,
    show ofInt (-1#32) = 0xbf800000#32 by decide +kernel]
  dsimp only
  rw [← hs]
  unfold at1 lead
  rw [index_eq sc m23]

theorem lead_zero (j : Nat) : Logcosh.center j = lead j 0x00000000#32 := rfl

/-! ### One cell -/

/-- The table entry against `-log c - e*log 2`. -/
def centerOk (gap j e : Nat) (C : DF) : Bool :=
  decide (C.hi.toNat % F.sign < F.inf) && decide (C.lo.toNat % F.sign < F.inf) &&
    decide (((val C.hi + val C.lo)*2^11 - (Logf.centers.getD j 0 - e*Logf.ln2)*2^60).natAbs ≤ gap)

/-- The exponent `-e` as a word. -/
def expWord (e : Nat) : W := cond (Nat.beq e 0) 0x00000000#32 0xbf800000#32

/-- The entry of a cell is near, and at most `0.344`. -/
noncomputable def nearCell (e j : Nat) : Bool := leadF j (expWord e) fun C =>
  centerOk (2^111) j e C && decide ((val C.hi).natAbs ≤ 352*2^139) && decide (2^24*(val C.lo).natAbs ≤ 352*2^139)

/-- The cells for `y` in `[1.01, 1.29]` and in `[0.71, 0.99]`. -/
theorem cells_above : ∀ j < 19, 1 ≤ j → nearCell 0 j = true := by decide +kernel
theorem cells_below : ∀ j < 64, 27 ≤ j → nearCell 1 j = true := by decide +kernel

/-- The entry `C` of the cell `j`, for the exponent `-e`. -/
structure Entry (C : DF) (e j : Nat) : Prop where
  hi : finite C.hi
  lo : finite C.lo
  near : Within ((rv C.hi + rv C.lo - ((Logf.centers.getD j 0 : Rat)/2^100 - e*((Logf.ln2 : Rat)/2^100)))*unit) (2^111 : Nat)
  big : (val C.hi).natAbs ≤ 352*2^139
  small : 2^24*(val C.lo).natAbs ≤ 352*2^139

theorem entry_of {e j : Nat} (ok : nearCell e j = true) : Entry (lead j (expWord e)) e j := by
  unfold nearCell at ok
  rw [leadF_eq] at ok
  generalize lead j (expWord e) = C at *
  simp only [centerOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨f1, f2⟩, tab⟩, big⟩, small⟩ := ok
  refine ⟨f1, f2, ?_, big, small⟩
  have w := Log2.within_int tab
  have q : (rv C.hi + rv C.lo - ((Logf.centers.getD j 0 : Rat)/2^100 - e*((Logf.ln2 : Rat)/2^100)))*unit =
      (((val C.hi + val C.lo)*2^11 - (Logf.centers.getD j 0 - e*Logf.ln2)*2^60 : Int) : Rat) := by
    push_cast; unfold rv unit; grind
  rw [q]; exact w

/-! ### `asif_log_df` below 1 -/

section Low
open Asinh (fine tail_last)
open Logf (bodyC tailC body tail tailM wide small coeffs centers ln2 gap tailOk body_near body_eq tail_macros centers_table)
open Log2 (table)

theorem fine_table : ((List.range 26).all fun i => fine (-26+i)) = true := by decide +kernel

theorem fine_low {e : Int} (lo : -26 ≤ e) (hi : e < 0) : fine e = true := by
  have := List.all_eq_true.mp fine_table (e+26).toNat (List.mem_range.mpr (by omega))
  rwa [show -26 + ((e+26).toNat : Int) = e by omega] at this

/-- The logarithm after the reduction, for a negative exponent. -/
theorem tail_low {z : DF} (hz : Inside [z.hi, z.lo] small) {j : Nat} (hj : j < 65) {e : Int} (e1 : -26 ≤ e) (e2 : e < 0)
    (away : e = -1 → j < 63) {w : W} (fw : finite w) (vw : val w = e*2^149) :
    ∃ S c : W, tailC (bodyC z) ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ w = asif_df_fast2sum S c ∧
      finite S ∧ finite c ∧ Within (rv c*unit) (2^150 : Nat) ∧ Within (rv S*unit) (2^170 : Nat) ∧
      finite (asif_df_fast2sum S c).hi ∧ finite (asif_df_fast2sum S c).lo ∧
      Within ((rv (asif_df_fast2sum S c).hi + rv (asif_df_fast2sum S c).lo -
        (series coeffs (rv z.hi + rv z.lo) + (centers.getD j 0 : Rat)/2^100 + (e : Rat)*((ln2 : Rat)/2^100)))*unit)
        ((gap e + 2^109 + (2^110 + 2^63) : Nat) : Rat) := by
  have th : Within (rv (ASIF_LOG2_HI.getD j 0)*unit - ((wide e).getD 2 (0, 0)).1) ((wide e).getD 2 (0, 0)).2 := by
    have c := (Log2.cell hj).hi_in
    rw [Log2.rv_unit, ← Rat.intCast_sub]
    apply Log2.within_int
    unfold wide
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ite_eq_right (show ¬e = 0 by omega)]
    by_cases o : e = -1
    · rw [ite_eq_left o]; exact Logf.table_high j (away o)
    · rw [ite_eq_right o]; exact c
  have ct := centers_table j hj
  obtain ⟨fc, fhi, flo, vc, I1, I2, -, lo_in, sum, -, -⟩ := Log2.cell hj
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = l at *
  generalize table.getD j 0 = t at *
  generalize centers.getD j 0 = u at *
  clear vc I1 I2 fc
  obtain ⟨x, v⟩ := z
  dsimp only at hz ⊢
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near (a := x) (b := v) hz
  rw [tail_last, body_eq]
  dsimp only
  generalize get (run body [x, v]) 108 = p at *
  generalize get (run body [x, v]) 110 = q at *
  have ins : Inside [p, q, h, l, w] (wide e) := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, ⟨fhi, th⟩, Log2.inside_of flo lo_in, Log2.inside_of fw ?_, trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
    · rw [vw]; omega
  have ok := fine_low e1 e2
  unfold fine at ok
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyzeM_sound ok (show 5 ≤ 128 by decide) ins
  rw [show (wide e).length = 5 from rfl, tail_macros] at f
  have old (k : Nat) (lt : k < 5) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  have h4 := old 4 (by decide)
  clear old
  rw [get_run tail (by simp)] at h0 h1 h2 h3 h4
  have l2 := const_sound (ρ := ρ) (ln2*2^60)
  rw [show ((ln2*2^60 : Int) : Rat)/unit = (ln2:Rat)/2^100 by decide +kernel] at l2
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  have tn := gap_sound bd f (Model.add_sound (Model.add_sound h0 h1)
    (mul_sound bd _ (Model.add_sound (Model.add_sound h2 h3) h4) l2)) ok.1.1
  have size := reg_bound bd f ok.1.2
  have size2 := reg_bound bd f ok.2
  have last := tail_last ⟨p, q⟩ ⟨h, l⟩ w
  rw [Logf.tail_eq] at last
  have k1 := (f.2 38).1
  have k2 := (f.2 40).1
  have k3 := (f.2 35).1
  have k4 := (f.2 37).1
  dsimp only at last
  clear f h0 h1 h2 h3 h4 l2 ok
  generalize run tail [p, q, h, l, w] = R at *
  refine ⟨_, _, rfl, k3, k4, size, size2, ?_⟩
  rw [← last]
  refine ⟨k1, k2, ?_⟩
  change Within ((rv (get R 38) + rv (get R 40) - ((rv p + rv q) + ((rv h + rv l) + rv w)*((ln2:Rat)/2^100)))*unit)
    (gap e : Nat) at tn
  dsimp only
  generalize get R 38 = y at *
  generalize get R 40 = o at *
  have tab : Within ((rv h + rv l - (t:Rat)/2^100)*unit) (2^110 : Nat) := by
    have w := Log2.within_int sum
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow,
      Rat.intCast_pow] at w
    rwa [show (rv h + rv l - (t:Rat)/2^100)*unit =
      ((val h : Rat) + val l)*((2:Int) : Rat)^11 - t*((2:Int) : Rat)^60 by
        unfold rv unit; rw [show ((2:Int) : Rat) = 2 from rfl]; grind]
  have tab2 : Within (((rv h + rv l)*((ln2:Rat)/2^100) - (u:Rat)/2^100)*unit) ((2^110 + 2^63 : Nat) : Rat) := by
    have c := Log2.within_int ct
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow] at c
    have L : Within ((ln2:Rat)/2^100) ((1 : Nat) : Rat) := by constructor <;> decide +kernel
    have a := tab.mul L
    have k : ((2^102 : Nat) : Rat) = 2^63*2^39 := by decide +kernel
    have k2 : ((2^110 + 2^63 : Nat) : Rat) = ((2^110 : Nat) : Rat) + 2^63 := by decide +kernel
    have k3 : (0:Rat) < 2^63 := by decide +kernel
    have k4 : unit = 2^160 := rfl
    rw [k] at c
    rw [k2]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one] at a
    rw [show ((2:Int) : Rat) = 2 from rfl] at c
    have eq : ((rv h + rv l)*((ln2:Rat)/2^100) - (u:Rat)/2^100)*unit =
        (rv h + rv l - (t:Rat)/2^100)*unit*((ln2:Rat)/2^100) + (t*ln2 - u*2^100)/2^40 := by
      rw [k4]; grind
    rw [eq]
    clear eq tn pn th ct sum tab
    generalize (ln2 : Rat) = L at *
    generalize ((2^110 : Nat) : Rat) = K at *
    unfold Within at *
    constructor <;> grind
  have ev : rv w = (e : Rat) := by unfold rv; rw [vw]; push_cast; grind
  rw [ev] at tn
  have all := (tn.add pn).add tab2
  rw [Rat.natCast_add, Rat.natCast_add]
  refine Eq.mp (congrArg (Within · _) ?_) all
  generalize series coeffs (rv x + rv v) = f
  generalize (ln2 : Rat)/2^100 = L
  generalize (u : Rat)/2^100 = U
  clear all tn pn tab tab2
  grind

end Low

/-! The words for a pair with the exponent `-n`. -/

theorem scales : ∀ n : Nat, n < 27 → BitVec.slt 100#32 (BitVec.ofInt 32 (-(n:Int))) = false ∧
    BitVec.slt (BitVec.ofInt 32 (-(n:Int))) (-100#32) = false ∧ finite ((127#32 - BitVec.ofInt 32 (-(n:Int))) <<< 23) ∧
    val ((127#32 - BitVec.ofInt 32 (-(n:Int))) <<< 23) = ((2^(149+n) : Nat) : Int) ∧
    finite (ofInt (BitVec.ofInt 32 (-(n:Int)) + 0#32)) ∧ val (ofInt (BitVec.ofInt 32 (-(n:Int)) + 0#32)) = -(n:Int)*2^149 := by
  unfold finite; decide +kernel

/-- A finite word times `2^n`. -/
theorem shifted_word {a c : W} {n : Nat} (n26 : n < 27) (fa : finite a) (small : a.toNat % 2^31 < 0x71000000) (fc : finite c)
    (vc : val c = ((2^(149+n) : Nat) : Int)) : finite (fmul a c) ∧ val (fmul a c) = val a*((2^n : Nat) : Int) := by
  have m := (val_code a).1
  generalize a.toNat % 2^31 = k at *
  have eq : val a*val c = val a*((2^n : Nat) : Int)*2^149 := by
    rw [vc, Nat.pow_add, Int.natCast_mul, Int.mul_assoc, Int.mul_comm ((2^149 : Nat) : Int)]
    rw [show ((2^149 : Nat) : Int) = 2^149 by decide +kernel]
  have go {q e : Nat} (h : value F.n k = q*2^e) (hq : q ≤ 2^24) (he : e + n ≤ 252) :
      finite (fmul a c) ∧ val (fmul a c) = val a*((2^n : Nat) : Int) :=
    mul_exact fa fc eq (fits_of q (e+n) (by
      rw [Int.natAbs_mul, m, h, Int.natAbs_natCast, Nat.pow_add, Nat.mul_assoc]) hq he)
  by_cases h : k < 2^23
  · exact go (q := k) (e := 0) (by rw [value_low (by omega), Nat.pow_zero, Nat.mul_one]) (by omega) (by omega)
  · exact go (value_fields (by omega)) (by omega) (by omega)

/-- The parts of `asif_log_df` for a high word with the exponent `-n`. -/
theorem low_fields {h : W} {n m : Nat} (n1 : 1 ≤ n) (n26 : n < 27) (code : h.toNat = (127-n)*2^23 + m) (m23 : m < 2^23) :
    Asinh.exponent h = BitVec.ofInt 32 (-(n:Int)) ∧ Asinh.mantissa h = Log2.significand m ∧
      Asinh.cellIndex h = BitVec.ofNat 32 ((m+2^16)/2^17) := by
  have f : (h &&& 0x7fffff#32).toNat = m := by rw [frac_eq]; omega
  have man : Asinh.mantissa h = Log2.significand m := by
    apply BitVec.eq_of_toNat_eq
    unfold Asinh.mantissa Log2.significand
    rw [BitVec.or_comm, or_eq_add (k := 23) (by rw [f]; exact m23) (by decide), f, toNat_small (by omega)]
    exact (toNat_small (by omega)).symm
  refine ⟨?_, man, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    unfold Asinh.exponent
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
    simp only [BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold Asinh.cellIndex
    rw [man, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_sub,
      show (Log2.significand m).toNat = 0x3f800000+m from toNat_small (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega

theorem low_word {y : DF} {n : Nat} (n26 : n < 27) (he : Asinh.exponent y.hi = BitVec.ofInt 32 (-(n:Int))) :
    Asinh.lowOf y = fmul y.lo ((127#32 - BitVec.ofInt 32 (-(n:Int))) <<< 23) := by
  obtain ⟨a, b, -⟩ := scales n n26
  unfold Asinh.lowOf
  rw [he, a, cond_f, b, cond_f]

/-! ### The series of `asif_lgamma_log1p_df`, sharper than in `LogcoshLog.lean` -/

section Slope
open Logcosh (slopeOps slopes slope slope_eq)

theorem slope_check : check (2^90) slopeOps (start 154 130)
    (closeNeg (2^90) (700*2^106) (2^160*102/100) 68 70 71 slopes false) = true := by decide +kernel

/-- `slope t` is `1 - t/2 + t^2/3 - ...`. -/
theorem slope_sharp {t : DF} (fh : finite t.hi) (fl : finite t.lo) (hh : Within (rv t.hi) (2^154/2^160))
    (hl : Within (rv t.lo) (2^130/2^160)) : Exp.Pair (slope t).hi (slope t).lo ∧
      Within (rv (slope t).hi + rv (slope t).lo - Exp2.series slopes (-(rv t.hi + rv t.lo))) (700/64/2^48) := by
  rw [slope_eq]
  obtain ⟨h, l⟩ := t
  dsimp only at *
  have s := steps_run (p := slopeOps) (l := [h, l]) (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_neg (b := 72) (c := 73) fh fl hh hl slope_check
    (by generalize run slopeOps [h, l] = R at *
        simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run slopeOps [h, l] = R at *
        simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run slopeOps [h, l] = R at *
        simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  exact ⟨key.1, key.2.2.mono (by decide +kernel)⟩

end Slope

end AsIf.Logerfc
