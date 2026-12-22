import AsIf.MathCore.ExpCore
import AsIf.MathCore.Exp2Near
import AsIf.MathCore.Exp2Table
import AsIf.MathCore.Reduce

/-! What the error analysis of `asif_exp_df_scaled` says about words. -/

namespace AsIf.Exp
open Real32 Model Model.Model Program EFT EFT.Lane MathCore Grid
open Exp2 (series coeffs entry)

/-! Normalized pairs. -/

/-- A finite pair whose rounded sum is its high word. -/
structure Pair (h l : W) : Prop where
  hi : finite h
  lo : finite l
  sum : fadd h l = h

/-- The low word is at most half a step `2^s` of the high word. -/
theorem Pair.gap {h l : W} (p : Pair h l) : val l = 0 ∨
    ∃ s : Nat, ((2^s : Nat) : Int) ∣ val h ∧ 2*(val l).natAbs ≤ 2^s ∧ 2^s*2^23 ≤ (val h).natAbs := by
  have s : EFT.Lane.add h l = h := p.sum
  have r := (add_result p.hi p.lo).spec (by rw [s]; exact p.hi)
  rw [s] at r
  have e := r.error
  have m := r.mag
  rw [show val h + val l - val h = val l by omega] at e
  generalize round F 1 (val h + val l).natAbs = i at *
  unfold value at m
  unfold spacing at m e
  rw [F_n] at m e
  by_cases z : i/2^23 = 0
  · left
    rw [z] at e
    simp at e
    omega
  · right
    rw [ite_eq_right z] at m
    refine ⟨i/2^23-1, ?_, e, ?_⟩
    · rw [← Int.dvd_natAbs, ← m]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left _ _)
    · rw [← m, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem Pair.ratio {h l : W} (p : Pair h l) : 2^24*(val l).natAbs ≤ (val h).natAbs := by
  rcases p.gap with z | ⟨s, -, a, b⟩
  · omega
  · generalize 2^s = S at *
    omega

/-! The multiple of 1/64. -/

theorem rv_bound {w : W} {e : Nat} (h : (val w).natAbs ≤ 2^e) : Within (rv w) (2^e/2^149) := by
  have a : val w ≤ ((2^e : Nat) : Int) := by omega
  have b : -((2^e : Nat) : Int) ≤ val w := by omega
  have a := Rat.intCast_le_intCast.mpr a
  have b := Rat.intCast_le_intCast.mpr b
  push_cast at a b
  unfold rv
  generalize (2:Rat)^e = E at *
  constructor <;> grind

theorem bound_rv {w : W} {e : Nat} (h : Within (rv w) (2^e/2^149)) : (val w).natAbs ≤ 2^e := by
  unfold rv at h
  have a : (val w : Rat) ≤ ((2^e : Nat) : Int) := by
    push_cast; generalize (2:Rat)^e = E at *; have := h.2; grind
  have b : ((-((2^e : Nat) : Int) : Int) : Rat) ≤ val w := by
    push_cast; generalize (2:Rat)^e = E at *; have := h.1; grind
  have a := Rat.intCast_le_intCast.mp a
  have b := Rat.intCast_le_intCast.mp b
  omega

/-- `n/64` is nearest to `a`, the C code computes `n` and `-n/64`, and `a - n/64` is a word. -/
theorem multiple {a : W} (fa : finite a) (h : (val a).natAbs ≤ 2^157) :
    ∃ n : Int, toInt (rintf (fmul a 0x42800000#32)) = BitVec.ofInt 32 n ∧
      finite (fmul (fneg (rintf (fmul a 0x42800000#32))) 0x3c800000#32) ∧
      val (fmul (fneg (rintf (fmul a 0x42800000#32))) 0x3c800000#32) = -n*2^143 ∧
      Fits F (val a - n*2^143) ∧ 2*(val a - n*2^143).natAbs ≤ 2^143 ∧ n.natAbs ≤ 2^15 := by
  obtain ⟨n, red⟩ := reduce fa h
  have f6 : finite (0x42800000#32 : W) := by unfold finite; decide
  have r6 : rv 0x42800000#32 = 64 := by decide +kernel
  have b := rv_bound h
  have e : (2:Rat)^157/2^149 = 256 := by decide +kernel
  rw [e] at b
  have y := mul_close (B := 2^14) fa f6 (by decide +kernel) (by rw [r6]; have := b.1; grind)
    (by rw [r6]; have := b.2; grind)
  have small : u*2^14 + tiny ≤ 1 := by decide +kernel
  have big : (val (EFT.Lane.mul a 0x42800000#32)).natAbs ≤ 2^164 := by
    apply bound_rv
    have := y.2.1
    have := y.2.2
    have e : (2:Rat)^164/2^149 = 32768 := by decide +kernel
    rw [e]
    rw [r6] at *
    unfold Within at *
    constructor <;> grind
  obtain ⟨m, fk, vk, ik, lo, hi⟩ := rint_spec (a := fmul a 0x42800000#32) y.1
    (Nat.le_trans big (by decide +kernel))
  change (val (fmul a 0x42800000#32)).natAbs ≤ _ at big
  have mn : m = n := by
    have e := red.int.symm.trans ik
    have := red.bound
    have e := congrArg BitVec.toInt e
    rw [toInt_ofInt (by omega) (by omega), toInt_ofInt (by omega) (by omega)] at e
    exact e.symm
  subst mn
  generalize rintf (fmul a 0x42800000#32) = kf at *
  have c : val (0x3c800000#32 : W) = 2^143 := by decide +kernel
  have fc : finite (0x3c800000#32 : W) := by unfold finite; decide
  have vn : val (fneg kf) = -m*2^149 := by
    rw [show val (fneg kf) = -val kf from neg_val kf, vk, Int.neg_mul]
  have q := mul_exact (y := -m*2^143) (finite_neg fk) fc
    (by rw [show val (EFT.Lane.neg kf) = _ from vn, c]; omega)
    (fits_of m.natAbs 143 (by rw [Int.natAbs_mul, Int.natAbs_neg]; rfl)
      (by have := red.bound; omega) (by decide))
  refine ⟨m, ik, q.1, q.2, ?_, ?_, red.bound⟩
  · rw [← red.rest]; exact fits red.fin
  · rw [← red.rest]; exact red.small

/-- The registers of `shift` as words. -/
theorem shift_run (a b q : W) : run shift [a, b, q] =
    [a, b, q, fadd a q, residual a q, fadd (residual a q) b,
      fadd (fadd a q) (fadd (residual a q) b),
      fsub (fadd (fadd a q) (fadd (residual a q) b)) (fadd a q),
      fsub (fadd (residual a q) b) (fsub (fadd (fadd a q) (fadd (residual a q) b)) (fadd a q))] := rfl

/-- The subtraction of the multiple of 1/64 is exact. -/
theorem shift_spec {a b q : W} {n : Int} (p : Pair a b) (fq : finite q) (vq : val q = -n*2^143)
    (fit : Fits F (val a - n*2^143)) (small : 2*(val a - n*2^143).natAbs ≤ 2^143)
    (ha : (val a).natAbs ≤ 2^157) (hb : (val b).natAbs ≤ 2^133) :
    let R := run shift [a, b, q]
    finite (get R 6) ∧ finite (get R 8) ∧ val (get R 6) + val (get R 8) = val a + val b - n*2^143 ∧
      Within (rv (get R 6)) (257/2^15) ∧ Within (rv (get R 8)) (1/2^30) := by
  intro R
  have e6 : get R 6 = fadd (fadd a q) (fadd (residual a q) b) := rfl
  have e8 : get R 8 = fsub (fadd (residual a q) b) (fsub (get R 6) (fadd a q)) := rfl
  -- The difference `s`, without error.
  have eq : val a + val q = val a - n*2^143 := by rw [vq, Int.neg_mul]; omega
  have vs := (add_result p.hi fq).exact (by rw [eq]; exact fit)
  rw [eq] at vs
  have lim {w : W} {e : Nat} (h : (val w).natAbs ≤ 2^e) (he : (2:Rat)^e/2^149 ≤ 2^98) :
      -2^98 ≤ rv w ∧ rv w ≤ 2^98 := by
    have := rv_bound h
    unfold Within at this
    constructor <;> grind
  have vr := residual_exact p.hi fq (lim ha (by decide +kernel)) (lim (e := 158)
    (by omega) (by decide +kernel))
  have zero : val (residual a q) = 0 := by
    have h := vr.2
    unfold rv at h
    rw [vs.2, ← eq] at h
    have : (val (residual a q) : Rat) = ((0 : Int) : Rat) := by push_cast at h ⊢; grind
    exact Rat.intCast_inj.mp this
  have vc := (add_result vr.1 p.lo).exact (by rw [zero, Int.zero_add]; exact fits p.lo)
  rw [zero, Int.zero_add] at vc
  change finite (fadd (residual a q) b) ∧ val (fadd (residual a q) b) = _ at vc
  change finite (fadd a q) ∧ val (fadd a q) = _ at vs
  have order : val (fadd a q) = 0 ∨
      2*(val (fadd (residual a q) b)).natAbs ≤ (val (fadd a q)).natAbs := by
    rw [vs.2, vc.2]
    rcases p.gap with z | ⟨s, d, h1, h2⟩
    · omega
    · apply Decidable.or_iff_not_imp_left.mpr
      intro ne
      refine Nat.le_trans h1 ?_
      have s143 : s ≤ 134 := by
        have := Nat.le_trans h2 ha
        rw [← Nat.pow_add] at this
        have := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp this
        omega
      have dn : ((2^s : Nat) : Int) ∣ n*2^143 := by
        apply Int.dvd_mul_of_dvd_right
        have : (2^s : Nat) ∣ 2^143 := Nat.pow_dvd_pow 2 (by omega)
        exact_mod_cast this
      have := Int.natAbs_dvd_natAbs.mpr (Int.dvd_sub d dn)
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (by omega) this
  rw [show get R 6 = _ from e6] at e8 ⊢
  rw [e8]
  clear e6 e8
  clear_value R
  rw [← vs.2] at small
  rw [← vc.2] at hb
  rw [show val a + val b - n*2^143 = val (fadd a q) + val (fadd (residual a q) b) by
    rw [vs.2, vc.2]; omega]
  have fs := vs.1
  have fc := vc.1
  clear vs vc vr zero
  generalize fadd a q = s at *
  generalize fadd (residual a q) b = c at *
  have bs : Within (rv s) (1/2^7) := by
    have := rv_bound (w := s) (e := 142) (by omega)
    rwa [show (2:Rat)^142/2^149 = 1/2^7 by decide +kernel] at this
  have bc : Within (rv c) (1/2^16) := by
    have := rv_bound hb
    rwa [show (2:Rat)^133/2^149 = 1/2^16 by decide +kernel] at this
  have h := add_close (B := 1/2^7+1/2^16) fs fc (by decide +kernel) (by have := bs.1; have := bc.1; grind)
    (by have := bs.2; have := bc.2; grind)
  have err : u*(1/2^7+1/2^16) + tiny ≤ 1/2^30 := by decide +kernel
  have bh : Within (rv (fadd s c)) (257/2^15) := by
    have := h.2.1
    have := h.2.2
    unfold Within at *
    change -(257/2^15) ≤ rv (EFT.Lane.add s c) ∧ rv (EFT.Lane.add s c) ≤ 257/2^15
    constructor <;> grind
  have fh : finite (fadd s c) := h.1
  have pair : finite (fsub c (fsub (fadd s c) s)) ∧
      val (fadd s c) + val (fsub c (fsub (fadd s c) s)) = val s + val c := by
    rcases order with z | le
    · have eh := (add_result fs fc).exact (by rw [z, Int.zero_add]; exact fits fc)
      rw [z, Int.zero_add] at eh
      change finite (fadd s c) ∧ val (fadd s c) = val c at eh
      have ed := (sub_result fh fs).exact (by rw [z, Int.sub_zero]; exact fits fh)
      rw [z, Int.sub_zero, eh.2] at ed
      change finite (fsub (fadd s c) s) ∧ val (fsub (fadd s c) s) = val c at ed
      have el := (sub_result fc ed.1).exact (by rw [ed.2, Int.sub_self]; exact Fits.zero F)
      rw [ed.2, Int.sub_self] at el
      exact ⟨el.1, by rw [eh.2, z, show val (fsub c (fsub (fadd s c) s)) = 0 from el.2]; omega⟩
    · have := (ordered fs fc fh (by omega)).2
      exact ⟨this.error, this.exact⟩
  refine ⟨fh, pair.1, pair.2, bh, ?_⟩
  have value : rv (fsub c (fsub (fadd s c) s)) = rv s + rv c - rv (fadd s c) := by
    have := congrArg (fun n : Int => (n:Rat)) pair.2
    push_cast at this
    unfold rv
    grind
  rw [value]
  have := h.2.1
  have := h.2.2
  change _ ≤ rv s + rv c - rv (EFT.Lane.add s c) ∧ rv s + rv c - rv (EFT.Lane.add s c) ≤ _
  constructor <;> grind

/-! The product with `1/ln 2`. -/

theorem scaled (w : W) : rv w * unit = ((val w * 2^11 : Int) : Rat) := by
  unfold rv unit; push_cast; grind

theorem order_of_models {ρ : Nat → Rat} (bρ : Bounded ρ) {M N : Model} {v w : W}
    (hM : Holds ρ M (rv v)) (hN : Holds ρ N (rv w)) (neg : Bool)
    (h : N.size < (cond neg M.neg' M).least) :
    (val w).natAbs ≤ (val v).natAbs ∧ val v + val w ≠ 0 := by
  have up := unit_pos
  have tail := size_sound bρ hN
  have order : ((N.size : Nat) : Rat) < (((cond neg M.neg' M).least : Nat) : Rat) := by exact_mod_cast h
  have big : (((cond neg M.neg' M).least : Nat) : Rat) ≤ (cond neg (-rv v) (rv v))*unit := by
    apply Model.least_sound bρ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    cases neg
    · exact hM
    · exact neg_sound hM
  have e : (cond neg (-rv v) (rv v))*unit = ((cond neg (-(val v)) (val v) * 2^11 : Int) : Rat) := by
    cases neg
    · exact scaled v
    · simp only [Bool.cond_true]
      have := scaled v
      push_cast at this ⊢; grind
  rw [e] at big
  rw [scaled] at tail
  unfold Within at tail
  have l1 : ((val w * 2^11 : Int) : Rat) < ((cond neg (-(val v)) (val v) * 2^11 : Int) : Rat) := by grind
  have l2 : ((-(val w * 2^11) : Int) : Rat) < ((cond neg (-(val v)) (val v) * 2^11 : Int) : Rat) := by
    rw [Rat.intCast_neg]; grind
  have l1 := Rat.intCast_lt_intCast.mp l1
  have l2 := Rat.intCast_lt_intCast.mp l2
  cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at l1 l2 <;> omega

theorem natAbs_rat {x : Int} {n : Nat} (h : x.natAbs ≤ n) : Within (x : Rat) (n : Nat) := by
  have a := Rat.intCast_le_intCast.mpr (show x ≤ (n:Int) by omega)
  have b := Rat.intCast_le_intCast.mpr (show -(n:Int) ≤ x by omega)
  push_cast at a b
  exact ⟨b, a⟩

theorem product_signed (neg : Bool) {a b : W} (fa : finite a) (fb : finite b)
    (ratio : 2^24*(val b).natAbs ≤ (val a).natAbs) {A : Nat} (hA : 100 ≤ A)
    (ok : check (2^(A-70)) reduction (binade neg A) (productClose neg A) = true)
    (lo : 2^(A-1) ≤ (cond neg (-(val a)) (val a))*2^11)
    (hi : (cond neg (-(val a)) (val a))*2^11 ≤ 2^A) :
    let R := run reduction [a, b]
    Pair (get R 9) (get R 11) ∧ Within (rv (get R 9)*unit) ((2^(A+1) : Nat) : Rat) ∧
      Within ((rv (get R 9) + rv (get R 11) - (rv a + rv b)*((rate : Rat)/2^100))*unit)
        ((7*2^(A-48) : Nat) : Rat) := by
  -- `P` and `Q` are the units of the two symbols.
  have hP : (2:Nat)^A = 4*2^(A-2) := by rw [show A = 2+(A-2) by omega, Nat.pow_add]; simp
  have hP1 : (2:Nat)^(A-1) = 2*2^(A-2) := by rw [show A-1 = 1+(A-2) by omega, Nat.pow_add]
  have hQ : (2:Nat)^(A-2) = 2^22*2^(A-24) := by
    rw [← Nat.pow_add, show 22+(A-24) = A-2 by omega]
  have cA : ((2:Int)^A) = ((2^A : Nat) : Int) := by push_cast; rfl
  have cA1 : ((2:Int)^(A-1)) = ((2^(A-1) : Nat) : Int) := by push_cast; rfl
  rw [cA, hP] at hi
  rw [cA1, hP1] at lo
  have Q0 : 0 < 2^(A-24) := Nat.pow_pos (by decide)
  have hb : (val b * 2^11).natAbs ≤ 2^(A-24) := by
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at lo hi <;> omega
  have ha : (val a * 2^11 - (cond neg (-1) 1)*(3*(2^(A-2) : Nat))).natAbs ≤ 2^(A-2) := by
    cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at lo hi ⊢ <;> omega
  have ha := natAbs_rat ha
  have hb := natAbs_rat hb
  have P0 : (0:Rat) < ((2^(A-2) : Nat) : Rat) := by
    exact_mod_cast (Nat.pow_pos (by decide) : 0 < 2^(A-2))
  have Q0 : (0:Rat) < ((2^(A-24) : Nat) : Rat) := by exact_mod_cast Q0
  unfold productClose at ok
  unfold binade at ok
  generalize hPn : 2^(A-2) = P at *
  generalize hQn : 2^(A-24) = Q at *
  clear hP hP1 hQ cA cA1 lo hi
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => rv a*unit/(P:Rat) - 3*(cond neg (-1) 1)
    | 1 => rv b*unit/(Q:Rat)
    | _ => 0
  have bnd : Bounded ρ₀ := by
    intro i
    match i with
    | 0 =>
      simp only [ρ₀, scaled]
      generalize val a * 2^11 = x at *
      have e : (P:Rat)*((x:Rat)/P) = x := by grind
      unfold Within at *
      constructor <;> apply Rat.le_of_mul_le_mul_left _ P0 <;> cases neg <;>
        simp only [Bool.cond_true, Bool.cond_false] at ha ⊢ <;> push_cast at ha <;> grind
    | 1 =>
      simp only [ρ₀, scaled]
      generalize val b * 2^11 = x at *
      have e : (Q:Rat)*((x:Rat)/Q) = x := by grind
      unfold Within at *
      constructor <;> apply Rat.le_of_mul_le_mul_left _ Q0 <;> grind
    | i+2 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [a, b]) (2^(A-70)) reduction _ bnd (by
      intro ρ _ agree
      have e0 : ρ 0 = rv a*unit/(P:Rat) - 3*(cond neg (-1) 1) := agree 0 (by simp)
      have e1 : ρ 1 = rv b*unit/(Q:Rat) := agree 1 (by simp)
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fa, ?_⟩
        change Holds ρ (cond neg ⟨[(P, 1)], [(3*P, 0)], 0⟩ ⟨[(3*P, 0), (P, 1)], [], 0⟩) (rv a)
        have e : (P:Rat)*(rv a*unit/P) = rv a*unit := by grind
        cases neg <;> simp only [Bool.cond_true, Bool.cond_false] at e0 ⊢ <;>
          simp only [Holds, poly, sum, m0, e0, mono_zero] <;> push_cast <;>
          exact within_of_eq (by grind) 0
      | 1 =>
        refine ⟨fb, ?_⟩
        change Holds ρ ⟨[(Q, 64)], [], 0⟩ (rv b)
        have e : (Q:Rat)*(rv b*unit/Q) = rv b*unit := by grind
        simp only [Holds, poly, sum, m1, e1]
        exact within_of_eq (by grind) 0
      | i+2 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) ok
  have old (i : Nat) (lt : i < 2) : get (run reduction [a, b]) i = get [a, b] i :=
    get_run reduction (l := [a, b]) lt
  have h := steps_run (p := reduction) (l := [a, b])
    (by rw [show [a, b].length = 2 from rfl]; decide)
  rw [show [a, b].length = 2 from rfl] at h
  have g0 := (f.2 0).2
  have g1 := (f.2 1).2
  rw [old 0 (by decide)] at g0
  rw [old 1 (by decide)] at g1
  clear old ok
  dsimp only
  generalize run reduction [a, b] = R at *
  simp only [reduction, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h
  have h9 : fadd (get R 4) (get R 8) = get R 9 := by simp only [h]
  have h10 : fsub (get R 9) (get R 4) = get R 10 := by simp only [h]
  have h11 : fsub (get R 8) (get R 10) = get R 11 := by simp only [h]
  clear h
  simp only [forceModel_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  obtain ⟨⟨order, size⟩, last⟩ := last
  have ord := order_of_models bρ (f.2 4).2 (f.2 8).2 neg order
  have a9 : EFT.Lane.add (get R 4) (get R 8) = get R 9 := h9
  have a10 : EFT.Lane.sub (get R 9) (get R 4) = get R 10 := h10
  have a11 : EFT.Lane.sub (get R 8) (get R 10) = get R 11 := h11
  have pair := fastTwoSum_pair (f.2 4).1 (f.2 8).1 ord.1 ord.2
    (by rw [a9]; exact (f.2 9).1) (by rw [a9, a10]; exact (f.2 10).1)
    (by rw [a9, a10, a11]; exact (f.2 11).1)
  rw [a9, a10, a11] at pair
  have bound := (size_sound bρ (f.2 9).2).mono (Rat.natCast_le_natCast.mpr size)
  refine ⟨⟨(f.2 9).1, (f.2 11).1, pair.2⟩, bound, ?_⟩
  have value : rv (get R 9) + rv (get R 11) = rv (get R 4) + rv (get R 8) := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    unfold rv
    grind
  have ideal := trimmed_sound bρ (2^(A-70)) (ideal_sound bρ (2^(A-70)) f (o := .add 4 8) rfl)
  have hr : Holds ρ ⟨[(rate*2^60, 0)], [], 0⟩ ((rate:Rat)/2^100) := by
    simp only [Holds, poly, sum, mono_zero]
    unfold unit; push_cast
    exact within_of_eq (by grind) 0
  have target := trimmed_sound bρ (2^(A-70)) (mul_sound bρ (2^(A-70)) (add_sound g0 g1) hr)
  have diff := (size_sound bρ (add_sound ideal (neg_sound target))).mono
    (Rat.natCast_le_natCast.mpr last)
  change Within ((rv (get R 4) + rv (get R 8) + -((rv a + rv b)*((rate:Rat)/2^100)))*unit) _ at diff
  rw [value, Rat.sub_eq_add_neg]
  exact diff

/-! The polynomial and the product with the table entry. -/

theorem horner_sound {ρ : Nat → Rat} (bρ : Bounded ρ) (T : Nat) {R : Model} {r : Rat}
    (h : Holds ρ R r) (l : List Nat) : Holds ρ (horner T R l) (series l r) := by
  induction l with
  | nil =>
    simp only [horner, series, Holds, poly, sum]
    exact within_of_eq (by grind) 0
  | cons c l ih =>
    rw [horner, forceModel_eq, series, Rat.add_comm]
    refine trimmed_sound bρ T (add_sound (mul_sound bρ T h ih) ?_)
    simp only [Holds, poly, sum, mono_zero]
    unfold unit; push_cast
    exact within_of_eq (by grind) 0

theorem tail_near {rh rl hi lo : W} (fr : finite rh) (hr : Within (rv rh) (257/2^15))
    (fs : finite rl) (hs : Within (rv rl) (1/2^30)) (fh : finite hi)
    (hh : 1 ≤ rv hi ∧ rv hi ≤ 2) (fl : finite lo) (hl : Within (rv lo) (1/2^24)) :
    let R := run program [rh, rl, hi, lo]
    Pair (get R 87) (get R 89) ∧
      Within (rv (get R 87) + rv (get R 89) - (rv hi + rv lo)*series coeffs (rv rh + rv rl))
        (1/2^44) := by
  let ρ₀ : Nat → Rat := fun i => match i with
    | 0 => 2^15/257*rv rh
    | 1 => 2^30*rv rl
    | 2 => 2*rv hi - 3
    | 3 => 2^24*rv lo
    | _ => 0
  have b : Bounded ρ₀ := by
    intro i
    match i with
    | 0 => simp only [ρ₀, Within] at *; constructor <;> grind
    | 1 => simp only [ρ₀, Within] at *; constructor <;> grind
    | 2 => simp only [ρ₀, Within] at *; constructor <;> grind
    | 3 => simp only [ρ₀, Within] at *; constructor <;> grind
    | i+4 => simp only [ρ₀]; constructor <;> decide +kernel
  obtain ⟨ρ, ms, bρ, agree, f, last⟩ := check_sound (ws := [rh, rl, hi, lo]) (2^90) program
    (close (2^90) (2^116)) b (by
      intro ρ _ agree
      have e0 : ρ 0 = 2^15/257*rv rh := agree 0 (by simp [start])
      have e1 : ρ 1 = 2^30*rv rl := agree 1 (by simp [start])
      have e2 : ρ 2 = 2*rv hi - 3 := agree 2 (by simp [start])
      have e3 : ρ 3 = 2^24*rv lo := agree 3 (by simp [start])
      have m0 : mono ρ 1 = ρ 0 := mono_symbol (k := 0) (by decide)
      have m1 : mono ρ 64 = ρ 1 := mono_symbol (k := 1) (by decide)
      have m2 : mono ρ (64^2) = ρ 2 := mono_symbol (k := 2) (by decide)
      have m3 : mono ρ (64^3) = ρ 3 := mono_symbol (k := 3) (by decide)
      refine ⟨rfl, fun i => ?_⟩
      match i with
      | 0 =>
        refine ⟨fr, ?_⟩
        change Holds ρ ⟨[(257*2^145, 1)], [], 0⟩ (rv rh)
        simp only [Holds, poly, sum, m0, e0]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 1 =>
        refine ⟨fs, ?_⟩
        change Holds ρ ⟨[(2^130, 64)], [], 0⟩ (rv rl)
        simp only [Holds, poly, sum, m1, e1]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 2 =>
        refine ⟨fh, ?_⟩
        change Holds ρ ⟨[(3*2^159, 0), (2^159, 64^2)], [], 0⟩ (rv hi)
        simp only [Holds, poly, sum, m2, e2, mono_zero]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | 3 =>
        refine ⟨fl, ?_⟩
        change Holds ρ ⟨[(2^136, 64^3)], [], 0⟩ (rv lo)
        simp only [Holds, poly, sum, m3, e3]
        unfold unit; push_cast
        exact within_of_eq (by grind) 0
      | i+4 =>
        refine ⟨by change finite 0; unfold finite; decide, ?_⟩
        change Holds ρ ⟨[], [], 0⟩ (rv 0)
        simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
        constructor <;> decide +kernel) analysis
  have old (i : Nat) (lt : i < 4) : get (run program [rh, rl, hi, lo]) i = get [rh, rl, hi, lo] i :=
    get_run program (l := [rh, rl, hi, lo]) lt
  have h := steps_run (p := program) (l := [rh, rl, hi, lo])
    (by rw [show [rh, rl, hi, lo].length = 4 from rfl]; decide)
  rw [show [rh, rl, hi, lo].length = 4 from rfl] at h
  have g0 := (f.2 0).2
  have g1 := (f.2 1).2
  have g2 := (f.2 2).2
  have g3 := (f.2 3).2
  rw [old 0 (by decide)] at g0
  rw [old 1 (by decide)] at g1
  rw [old 2 (by decide)] at g2
  rw [old 3 (by decide)] at g3
  clear old
  dsimp only
  generalize run program [rh, rl, hi, lo] = R at *
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at h
  have h87 : fadd (get R 83) (get R 86) = get R 87 := by simp only [h]
  have h88 : fsub (get R 87) (get R 83) = get R 88 := by simp only [h]
  have h89 : fsub (get R 86) (get R 88) = get R 89 := by simp only [h]
  clear h
  simp only [close, forceModel_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  obtain ⟨order, last⟩ := last
  have up := unit_pos
  have ord := order_of_models bρ (f.2 83).2 (f.2 86).2 false order
  have a87 : EFT.Lane.add (get R 83) (get R 86) = get R 87 := h87
  have a88 : EFT.Lane.sub (get R 87) (get R 83) = get R 88 := h88
  have a89 : EFT.Lane.sub (get R 86) (get R 88) = get R 89 := h89
  have pair := fastTwoSum_pair (f.2 83).1 (f.2 86).1 ord.1 ord.2
    (by rw [a87]; exact (f.2 87).1) (by rw [a87, a88]; exact (f.2 88).1)
    (by rw [a87, a88, a89]; exact (f.2 89).1)
  rw [a87, a88, a89] at pair
  refine ⟨⟨(f.2 87).1, (f.2 89).1, pair.2⟩, ?_⟩
  have value : rv (get R 87) + rv (get R 89) = rv (get R 83) + rv (get R 86) := by
    have := congrArg (fun n : Int => (n:Rat)) pair.1
    push_cast at this
    unfold rv
    grind
  have ideal := trimmed_sound bρ (2^90) (ideal_sound bρ (2^90) f (o := Exp.last) rfl)
  have target := trimmed_sound bρ (2^90) (mul_sound bρ (2^90) (add_sound g2 g3)
    (horner_sound bρ (2^90) (add_sound g0 g1) coeffs))
  have diff := size_sound bρ (add_sound ideal (neg_sound target))
  have last : ((_ : Nat) : Rat) ≤ (2^116 : Nat) := Rat.natCast_le_natCast.mpr last
  have diff := diff.mono last
  change Within ((rv (get R 83) + rv (get R 86) +
    -((rv hi + rv lo)*series coeffs (rv rh + rv rl)))*unit) _ at diff
  rw [value]
  have c : ((2^116 : Nat) : Rat) = 1/2^44*unit := by decide +kernel
  rw [c] at diff
  unfold Within at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ up <;> grind

end AsIf.Exp
