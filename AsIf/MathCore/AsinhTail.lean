import AsIf.MathCore.AsinhLog

/-!
The error of the polynomial and of the last sum of `asif_log_df`, for a reduced argument that is any small pair
and for the exponents 0 to 128. The result is a normalized pair: its low word comes from a small correction.
-/

namespace AsIf.Asinh
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools
open Grid (value round round_exact round_mono)
open AsIf.Logf (bodyC tailC body tail tailM wide small coeffs centers ln2 gap tailOk body_near body_eq tail_macros
  centers_table table_low)
open AsIf.Log2 (table)

set_option maxRecDepth 10000
set_option Elab.async false

/-! The low word of the input. -/

theorem powers : ∀ e < 101, BitVec.slt 100#32 (BitVec.ofNat 32 e) = false ∧
    BitVec.slt (BitVec.ofNat 32 e) (-100#32) = false ∧ finite ((127#32 - BitVec.ofNat 32 e) <<< 23) ∧
    val ((127#32 - BitVec.ofNat 32 e) <<< 23) = 2^(149-e) := by unfold finite; decide +kernel

/-- A low word that is 0 stays 0. -/
theorem low_zero : ∀ e < 128, cond (BitVec.slt 100#32 (BitVec.ofNat 32 e))
    (fmul (fmul 0#32 ((127#32 - 100#32) <<< 23)) ((127#32 - (BitVec.ofNat 32 e - 100#32)) <<< 23))
    (cond (BitVec.slt (BitVec.ofNat 32 e) (-100#32))
      (fmul (fmul 0#32 ((127#32 + 100#32) <<< 23)) ((127#32 - (BitVec.ofNat 32 e + 100#32)) <<< 23))
      (fmul 0#32 ((127#32 - BitVec.ofNat 32 e) <<< 23))) = 0#32 := by decide +kernel

theorem scale_core {L M P Q R T : Nat} (small : 2^24*L ≤ M*P) (p : P*R = 2^24*(T*Q)) : L*R ≤ T*(M*Q) := by
  have h := Nat.mul_le_mul_right R small
  rw [Nat.mul_assoc, Nat.mul_assoc, p, Nat.mul_left_comm M, Nat.mul_left_comm M] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

/-- The low word keeps its place below the high word. -/
theorem low_scale {y : DF} {e m : Nat} (code : y.hi.toNat = (e+127)*2^23 + m) (m23 : m < 2^23) (e1 : e ≤ 100)
    (fl : finite y.lo) (small : 2^24*(val y.lo).natAbs ≤ (2^23+m)*2^(e+126)) :
    ∃ c : W, finite c ∧ val c = 2^(149-e) ∧ lowOf y = fmul y.lo c ∧ finite (fmul y.lo c) ∧
      (val (fmul y.lo c)).natAbs ≤ (2^23+m)*2^102 := by
  obtain ⟨s1, s2, fc, vc⟩ := powers e (by omega)
  obtain ⟨he, -, -⟩ := fields code m23
  refine ⟨_, fc, vc, by unfold lowOf; rw [he, s1, cond_f, s2, cond_f], ?_⟩
  generalize (127#32 - BitVec.ofNat 32 e) <<< 23 = c at *
  have vi : value F.n (103*2^23+m) = (2^23+m)*2^102 := by
    rw [value_fields (by omega), show (103*2^23+m)%2^23 = m by omega, show (103*2^23+m)/2^23-1 = 102 by omega]
  have r := mul_result fl fc
  have sz : (val y.lo*val c).natAbs ≤ 2^149*value F.n (103*2^23+m) := by
    rw [vi, vc, Int.natAbs_mul, show ((2:Int)^(149-e)).natAbs = 2^(149-e) by
      rw [Int.natAbs_pow]; rfl]
    have p1 : 2^(e+126)*2^(149-e) = 2^24*(2^149*2^102) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    exact scale_core small p1
  have top : round F (Product.scale F) (val y.lo*val c).natAbs ≤ 103*2^23+m := by
    rw [← round_exact F (d := Product.scale F) (i := 103*2^23+m) (by decide) (by rw [F_inf]; omega)]
    exact round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ sz)
  have fp : finite (fmul y.lo c) := r.iff.mpr (by rw [F_inf]; omega)
  refine ⟨fp, ?_⟩
  change (val (EFT.Lane.mul y.lo c)).natAbs ≤ _
  rw [← (r.spec fp).mag, ← vi]
  exact value_le.mpr top

/-! The polynomial and the sum. -/

/-- The analysis of `logf` for one exponent, with bounds of the last two summands. -/
noncomputable def fine (e : Int) : Bool :=
  analyzeM (2^90) tailM (wide e) fun ms => tailOk (2^90) (gap e) ms && Nat.ble (at' ms 37).size (2^150) &&
    Nat.ble (at' ms 35).size (2^170)

theorem fine0 : ((List.range 43).all fun i => fine (i : Nat)) = true := by decide +kernel
theorem fine1 : ((List.range 43).all fun i => fine (43+i : Nat)) = true := by decide +kernel
theorem fine2 : ((List.range 43).all fun i => fine (86+i : Nat)) = true := by decide +kernel

theorem fine_all {e : Nat} (h : e ≤ 128) : fine e = true := by
  have go {c : Nat} (h : ((List.range 43).all fun i => fine (c+i : Nat)) = true) (a : c ≤ e) (b : e < c+43) :
      fine e = true := by
    have := List.all_eq_true.mp h (e-c) (List.mem_range.mpr (by omega))
    rwa [show c + (e-c) = e by omega] at this
  by_cases h0 : e < 43
  · exact List.all_eq_true.mp fine0 e (List.mem_range.mpr h0)
  by_cases h1 : e < 86
  · exact go fine1 (by omega) (by omega)
  exact go fine2 (by omega) (by omega)

/-- The last step of `tailC` is a fast two-sum. -/
theorem tail_last (p T : DF) (e : W) : tailC p T e =
    asif_df_fast2sum (get (run tail [p.hi, p.lo, T.hi, T.lo, e]) 35)
      (get (run tail [p.hi, p.lo, T.hi, T.lo, e]) 37) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := T
  unfold tailC
  dsimp only
  have h := steps_run (p := tail) (l := [a, b, c, d, e])
    (by rw [show [a, b, c, d, e].length = 5 from rfl]; decide)
  have old (i : Nat) (lt : i < 5) : get [a, b, c, d, e] i = get (run tail [a, b, c, d, e]) i :=
    (get_run tail (l := [a, b, c, d, e]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  have h2 : c = _ := old 2 (by decide)
  have h3 : d = _ := old 3 (by decide)
  have h4 : e = _ := old 4 (by decide)
  have k := consts_run (p := tail) (l := [a, b, c, d, e])
  rw [show [a, b, c, d, e].length = 5 from rfl] at h k
  clear old
  generalize run tail [a, b, c, d, e] = R at *
  subst h0 h1 h2 h3 h4
  simp only [tail, Consts, width, Nat.reduceAdd, and_true] at k
  simp only [tail, Steps, Step, width, Nat.reduceAdd, and_true, true_and, k] at h
  simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

/-- **The logarithm after the reduction.** The unit of the error is `2^-160`. -/
theorem tail_near {z : DF} (hz : Inside [z.hi, z.lo] small) {j e : Nat} (hj : j < 65) (e1 : e ≤ 128)
    (away : e = 0 → 1 ≤ j) {w : W} (fw : finite w) (vw : val w = (e : Int)*2^149) :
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
    by_cases z : (e : Int) = 0
    · rw [ite_eq_left z]; exact table_low j hj (away (by omega))
    · rw [ite_eq_right z, ite_eq_right (by omega)]; exact c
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
  have ok := fine_all e1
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

end AsIf.Asinh
