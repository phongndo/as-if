import AsIf.MathCore.Log2p1Points
import AsIf.MathCore.AlgTools

/-!
The main branch of `as_if_log2p1f_cr`, `1/8 < |x|`: the pair `y = 1 + x` (or `x` above `2^127`), the
fields of `y.hi` and the low word `ml = y.lo*2^-E` of `asif_mc_log2_df`, which is exact.
-/

namespace AsIf.Log2p1
open Poly Program MathCore EFT EFT.Lane LogTools Grid
open Log2 (significand)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG2P1.map fun l => at1 l 0#32

/-- From `2^127` on the C function takes `x` for `1 + x`. -/
def huge (x : W) : Bool := BitVec.ule 0x7f000000#32 (x &&& 0x7fffffff#32)

def pairOf (x : W) : DF := cond (huge x) ⟨x, 0x00000000#32⟩ (asif_df_2sum 0x3f800000#32 x)

def mainC (x : W) : W := fadd (asif_mc_log2_df (pairOf x)).hi (asif_mc_log2_df (pairOf x)).lo

/-- `1 + x`, or `x` from `2^127` on, in units of `2^-149`. -/
def onePlus (x : W) : Int := cond (huge x) (val x) (2^149 + val x)

/-- The high word of the pair. -/
noncomputable def hiOf (x : W) : W := cond (huge x) x (Logf.sumCode (2^149 + val x))

/-- `1/8 < |x|`, `-1 < x` and `x` finite. -/
def inMain (x : W) : Prop :=
  (0x3e000000 < x.toNat ∧ x.toNat < 0x7f800000) ∨ (0xbe000000 < x.toNat ∧ x.toNat < 0xbf800000)

/-! The fields of `y.hi`. -/

/-- `2^-e` as the C function forms it. -/
def downWord (e : Int) : W := (127#32 - BitVec.ofInt 32 e) <<< 23

theorem exps : (List.range 254).all (fun i =>
    (BitVec.ofNat 32 (i+1) - 127#32 == BitVec.ofInt 32 ((i:Int) - 126)) &&
    (BitVec.sle (-126#32) (BitVec.ofInt 32 ((i:Int) - 126)) &&
      BitVec.sle (BitVec.ofInt 32 ((i:Int) - 126)) 127#32)) = true := by decide +kernel

theorem down_words : (List.range 253).all (fun i =>
    decide ((downWord ((i:Int) - 126)).toNat % F.sign < F.inf) &&
    decide (val (downWord ((i:Int) - 126)) = 2^(275 - i))) = true := by decide +kernel

theorem down_top : downWord 127 = 0#32 := by decide +kernel

theorem down_word {e : Int} (lo : -126 ≤ e) (hi : e ≤ 126) :
    finite (downWord e) ∧ val (downWord e) = 2^(149 - e).toNat := by
  have := List.all_eq_true.mp down_words (e+126).toNat (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [show (((e+126).toNat : Nat) : Int) - 126 = e by omega,
    show 275 - (e+126).toNat = (149 - e).toNat by omega] at this
  exact this

theorem log2_parts {y : DF} {e mant : W} (he : (y.hi >>> 23) - 127#32 = e) (hm : y.hi &&& 0x7fffff#32 = mant)
    (r : (BitVec.sle (-126#32) e && BitVec.sle e 127#32) = true) : asif_mc_log2_df y =
      Log2.tailC (Log2.bodyC (reduceC (0x3f800000#32 ||| mant) (fmul y.lo ((127#32 - e) <<< 23))
        (ASIF_LOG2_INVC.getD ((mant + 0x10000#32) >>> 17).toNat 0)))
        ⟨ASIF_LOG2_HI.getD ((mant + 0x10000#32) >>> 17).toNat 0,
          ASIF_LOG2_LO.getD ((mant + 0x10000#32) >>> 17).toNat 0⟩ (ofInt e) := by
  unfold asif_mc_log2_df
  dsimp only
  rw [he, hm, r]
  rfl

/-- **`asif_mc_log2_df` on the fields of `y.hi`.** -/
theorem log2_main {y : DF} {E : Int} {m : Nat} (code : y.hi.toNat = (E+127).toNat*2^23 + m) (m23 : m < 2^23)
    (e1 : -126 ≤ E) (e2 : E ≤ 127) :
    asif_mc_log2_df y = sumC ((m+2^16)/2^17) m (fmul y.lo (downWord E)) (Log2.expWord E) := by
  have t := List.all_eq_true.mp exps (E+126).toNat (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq] at t
  rw [show (((E+126).toNat : Nat) : Int) - 126 = E by omega, show (E+126).toNat + 1 = (E+127).toNat by omega] at t
  obtain ⟨t1, t2⟩ := t
  have sh : y.hi >>> 23 = BitVec.ofNat 32 (E+127).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, code, toNat_small (by omega)]
    omega
  have hm : y.hi &&& 0x7fffff#32 = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq
    rw [frac_eq, toNat_small (by omega)]; omega
  have hs : 0x3f800000#32 ||| BitVec.ofNat 32 m = significand m := by
    apply BitVec.eq_of_toNat_eq
    rw [or_eq_add (k := 23) (by rw [toNat_small (by omega)]; exact m23) (by decide), toNat_small (n := m) (by omega)]
    exact (toNat_small (n := 0x3f800000+m) (by omega)).symm
  have hj : ((BitVec.ofNat 32 m + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, toNat_small (by omega), Nat.shiftRight_eq_div_pow,
      show (0x10000#32 : W).toNat = 2^16 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [log2_parts (e := BitVec.ofInt 32 E) (by rw [sh]; exact t1) hm (by rw [Bool.and_eq_true]; exact t2), hs, hj]
  rfl

theorem round_of {y : DF} {E : Int} {m : Nat} (code : y.hi.toNat = (E+127).toNat*2^23 + m) (m23 : m < 2^23)
    (e1 : -126 ≤ E) (e2 : E ≤ 127) :
    fadd (asif_mc_log2_df y).hi (asif_mc_log2_df y).lo = roundC m (fmul y.lo (downWord E)) E := by
  rw [log2_main code m23 e1 e2]; rfl

/-! The low word. -/

/-- `L*2^p/2^149` is a binary32 number when `L` is a multiple of `2^G` and not much larger. -/
theorem scale_exact {lo dw : W} {L : Int} {G B C p : Nat} (fl : finite lo) (fd : finite dw) (vl : val lo = L)
    (vd : val dw = 2^p) (g : (2:Int)^G ∣ L) (gp : 149 ≤ G + p) (top : G + p ≤ 401) (b : L.natAbs ≤ 2^B)
    (bg : B ≤ G + 2) (c : L.natAbs ≤ 2^C) (cp : C + p ≤ 274) :
    finite (fmul lo dw) ∧ val (fmul lo dw) * 2^149 = L*2^p ∧ (val (fmul lo dw)).natAbs ≤ 2^125 := by
  obtain ⟨r, hr⟩ := g
  have La : L.natAbs = 2^G * r.natAbs := by rw [hr, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have rb : r.natAbs ≤ 4 := by
    have u : 2^B ≤ 2^G * 4 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) bg
      rwa [Nat.pow_add] at this
    have : 2^G * r.natAbs ≤ 2^G * 4 := by rw [← La]; exact Nat.le_trans b u
    exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by decide))
  have pw : (2:Int)^G * 2^p = 2^(G+p-149) * 2^149 := by
    rw [← Int.pow_add, ← Int.pow_add, Nat.sub_add_cancel gp]
  have e : val lo * val dw = (r*2^(G+p-149))*2^149 := by
    rw [vl, vd, hr, Int.mul_comm ((2:Int)^G) r, Int.mul_assoc, pw, ← Int.mul_assoc]
  have fit : Fits F (r*2^(G+p-149)) :=
    fits_of r.natAbs (G+p-149) (by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl) (by omega) (by omega)
  obtain ⟨fm, vm⟩ : finite (fmul lo dw) ∧ val (fmul lo dw) = _ := mul_exact fl fd e fit
  refine ⟨fm, ?_, ?_⟩
  · rw [vm, ← e, vl, vd]
  · have q : (val (fmul lo dw)).natAbs * 2^149 = L.natAbs * 2^p := by
      have := congrArg Int.natAbs (show val (fmul lo dw) * 2^149 = L*2^p by rw [vm, ← e, vl, vd])
      rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at this
    have u : L.natAbs * 2^p ≤ 2^125 * 2^149 := by
      have a1 := Nat.mul_le_mul_right (2^p) c
      have a2 : 2^C * 2^p ≤ 2^125 * 2^149 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) cp
      exact Nat.le_trans a1 a2
    rw [← q] at u
    exact Nat.le_of_mul_le_mul_right u (Nat.pow_pos (by decide))

theorem two_dvd {a b : Nat} (h : a ≤ b) : (2:Int)^a ∣ 2^b := ⟨2^(b-a), by rw [← Int.pow_add, Nat.add_sub_cancel' h]⟩

/-! The pair. -/

theorem huge_iff (x : W) : huge x = decide (0x7f000000 ≤ x.toNat % 2^31) := by
  unfold huge; rw [BitVec.ule, mag_eq]; rfl

theorem one_word : finite 0x3f800000#32 ∧ val 0x3f800000#32 = 2^149 :=
  ⟨by unfold finite; decide, by decide +kernel⟩

/-- `y = 1 + x` below `2^127`: `y.hi` is the rounded sum, at least `2^-24` and below `2^127`, and `y.lo` is at
most 1. -/
theorem pair_facts {x : W} (fx : finite x) (lo : 2^125 ≤ 2^149 + val x) (hi : val x ≤ 2^276 - 2^252) :
    let y := asif_df_2sum 0x3f800000#32 x
    y.hi = Logf.sumCode (2^149 + val x) ∧ finite y.lo ∧ val y.hi + val y.lo = 2^149 + val x ∧
      (val y.lo).natAbs ≤ 2^149 ∧ 2^125 ≤ val y.hi ∧ val y.hi < 2^276 ∧ RN F (2^149 + val x) (val y.hi) := by
  obtain ⟨f1, v1⟩ := one_word
  have fs : finite (fadd 0x3f800000#32 x) := Alg.fadd_finite f1 fx (by rw [v1]; omega)
  have rs : RN F (2^149 + val x) (val (fadd 0x3f800000#32 x)) := by
    have := (add_result f1 fx).spec fs; rwa [v1] at this
  have top : Fits F (2^276) := ⟨254*2^23, by decide, by decide +kernel⟩
  have b1 := rs.best top
  have p0 := rs.pos (by omega)
  have fv : finite (fsub (fadd 0x3f800000#32 x) 0x3f800000#32) :=
    (sub_result fs f1).iff.mpr (Alg.no_overflow_small (by rw [v1]; omega))
  have P := Alg.pair_2sum f1 fx fs fv
  rw [v1] at P
  have hw : (asif_df_2sum 0x3f800000#32 x).hi = Logf.sumCode (2^149 + val x) := by
    show fadd 0x3f800000#32 x = _
    rw [Logf.sum_word f1 fx (by rw [v1]; omega), v1]
  have bx : Fits F (val x) := ⟨x.toNat % 2^31, by have := fx; unfold finite at this; rwa [F_sign] at this,
    (val_code x).1.symm⟩
  have b2 := P.near.best bx
  have b3 := P.near.best (show Fits F (2^125) from ⟨103*2^23, by decide, by decide +kernel⟩)
  have s := P.sum
  exact ⟨hw, P.lo, s, by omega, by omega, by omega, P.near⟩

/-- What the main branch computes from: `c` is the code of `y.hi` and `l` the low word `y.lo*2^-E`. -/
structure Split (x : W) (c : Nat) (l : W) : Prop where
  round : mainC x = roundC (c % 2^23) l (((c/2^23 : Nat) : Int) - 127)
  fl : finite l
  exact : val l * 2^149 = (onePlus x - val (hiOf x)) * 2^(276 - c/2^23)
  small : (val l).natAbs ≤ 2^125
  lo : 103*2^23 ≤ c
  hi : c < 255*2^23
  vhi : val (hiOf x) = ((2^23 + c % 2^23 : Nat) : Int) * 2^(c/2^23 - 1)

theorem split_low {x : W} (fx : finite x) (nh : huge x = false) (lo : 2^125 ≤ 2^149 + val x)
    (hi : val x ≤ 2^276 - 2^252) (big : 2^146 ≤ (val x).natAbs) :
    Split x (hiOf x).toNat (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : Nat) : Int) - 127))) := by
  obtain ⟨hw, fl, s, l1, y1, y2, rn⟩ := pair_facts fx lo hi
  have py : pairOf x = asif_df_2sum 0x3f800000#32 x := by unfold pairOf; rw [nh]; rfl
  have ho : hiOf x = (asif_df_2sum 0x3f800000#32 x).hi := by unfold hiOf; rw [nh, hw]; rfl
  have op : onePlus x = 2^149 + val x := by unfold onePlus; rw [nh]; rfl
  have mc : mainC x = fadd (asif_mc_log2_df (asif_df_2sum 0x3f800000#32 x)).hi
      (asif_mc_log2_df (asif_df_2sum 0x3f800000#32 x)).lo := by unfold mainC; rw [py]
  rw [ho, py]
  generalize asif_df_2sum 0x3f800000#32 x = y at *
  -- The code of `y.hi`.
  obtain ⟨vc1, -, vc3⟩ := val_code y.hi
  generalize hc : y.hi.toNat = c at *
  have c31 : c < 2^31 := by
    apply Nat.lt_of_not_le; intro h; have := vc3 h; omega
  rw [Nat.mod_eq_of_lt c31] at vc1
  have vy : val y.hi = ((value F.n c : Nat) : Int) := by omega
  have c1 : 103*2^23 ≤ c := by
    apply value_le.mp
    rw [show value F.n (103*2^23) = 2^125 by decide +kernel]; omega
  have c2 : c < 254*2^23 := by
    apply Nat.lt_of_not_le; intro h
    have := value_le.mpr h
    rw [show value F.n (254*2^23) = 2^276 by decide +kernel] at this; omega
  have vf := value_fields (show 2^23 ≤ c by omega)
  generalize hk : c/2^23 = k at *
  generalize hm : c % 2^23 = m at *
  have ck : c = k*2^23 + m := by omega
  have k1 : 103 ≤ k := by omega
  have k2 : k ≤ 253 := by omega
  have m23 : m < 2^23 := by omega
  -- Half a unit of `y.hi`.
  have half : (val y.lo).natAbs ≤ 2^(k-2) := by
    have e := rn.error
    have r : round F 1 (2^149 + val x).natAbs = c := value_inj (by rw [rn.mag]; omega)
    rw [r, spacing, F_n, hk, show k - 1 = (k-2) + 1 by omega, Nat.pow_succ] at e
    omega
  have Q2 : 2^(k-1) = 2^(k-3)*4 := by rw [show k - 1 = (k-3) + 2 by omega, Nat.pow_add]
  have Q3 : 2^(k-2) = 2^(k-3)*2 := by rw [show k - 2 = (k-3) + 1 by omega, Nat.pow_succ]
  have vy' : val y.hi = ((2^23 + m : Nat) : Int) * 2^(k-1) := by
    rw [vy, vf, Int.natCast_mul, Int.natCast_pow]; rfl
  -- The exponent of the cut.
  obtain ⟨G, g1, g2, g3, g4, g5⟩ : ∃ G, G ≤ 149 ∧ G ≤ k - 1 ∧ (2:Int)^G ∣ val x ∧ 149 ≤ G + (276 - k) ∧
      min 149 (k-2) ≤ G + 2 := by
    have bx : Fits F (val x) := ⟨x.toNat % 2^31, by have := fx; unfold finite at this; rwa [F_sign] at this,
      (val_code x).1.symm⟩
    by_cases hk : k ≤ 127
    · refine ⟨min 123 (k-1), by omega, by omega, ?_, by omega, by omega⟩
      have d := bx.multiple (i := 0x3e000000) (by rw [show value F.n 0x3e000000 = 2^146 by decide +kernel]; exact big)
      rw [show spacing F.n 0x3e000000 = 2^123 by decide +kernel, Int.natCast_pow] at d
      exact Int.dvd_trans (two_dvd (by omega)) d
    · refine ⟨min 149 (k-3), by omega, by omega, ?_, by omega, by omega⟩
      have m0 : 2^(k-3) * 2^25 ≤ value F.n c := by
        rw [vf, Q2]
        have := Nat.mul_le_mul_right (2^(k-3)*4) (show 2^23 ≤ 2^23 + m by omega)
        have e : 2^(k-3)*2^25 = 2^23*(2^(k-3)*4) := by generalize 2^(k-3) = P; omega
        rw [e]; exact this
      have q125 : 2^125 ≤ 2^(k-3) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : (val y.lo).natAbs ≤ 2^(k-3)*2 := by rw [← Q3]; exact half
      have big' : value F.n ((k-2)*2^23) ≤ (val x).natAbs := by
        rw [value_fields (by omega), Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide), Nat.add_zero,
          show k - 2 - 1 = k - 3 by omega]
        clear Q2 Q3 half vy' vf
        generalize 2^(k-3) = P at *
        omega
      have d := bx.multiple big'
      rw [spacing, F_n, Nat.mul_div_cancel _ (by decide), show k - 2 - 1 = k - 3 by omega, Int.natCast_pow] at d
      exact Int.dvd_trans (two_dvd (by omega)) d
  have dl : (2:Int)^G ∣ val y.lo := by
    rw [show val y.lo = 2^149 + val x - val y.hi by omega]
    refine Int.dvd_sub (Int.dvd_add (two_dvd g1) g3) ?_
    rw [vy']
    exact Int.dvd_trans (two_dvd g2) (Int.dvd_mul_left _ _)
  obtain ⟨fd, vd⟩ := down_word (e := (k:Int) - 127) (by omega) (by omega)
  rw [show (149 - ((k:Int) - 127)).toNat = 276 - k by omega] at vd
  have bm : (val y.lo).natAbs ≤ 2^(min 149 (k-2)) := by
    rcases Nat.le_total 149 (k-2) with h | h
    · rw [Nat.min_eq_left h]; exact l1
    · rw [Nat.min_eq_right h]; exact half
  obtain ⟨fl', ex, sm⟩ := scale_exact fl fd rfl vd dl (by omega) (by omega) bm g5 half (by omega)
  refine ⟨?_, fl', ?_, sm, by omega, by omega, ?_⟩
  · rw [hk, hm, mc]; exact round_of (by omega) m23 (by omega) (by omega)
  · rw [hk, ex, op, ho, show 2^149 + val x - val y.hi = val y.lo by omega]
  · rw [hk, hm, ho, vy']

theorem split_huge {x : W} (lo : 0x7f000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Split x (hiOf x).toNat (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : Nat) : Int) - 127))) := by
  have hg : huge x = true := by rw [huge_iff]; simp only [decide_eq_true_eq]; omega
  have ho : hiOf x = x := by unfold hiOf; rw [hg]; rfl
  have py : pairOf x = ⟨x, 0#32⟩ := by unfold pairOf; rw [hg]; rfl
  have op : onePlus x = val x := by unfold onePlus; rw [hg]; rfl
  have k : x.toNat / 2^23 = 254 := by omega
  have l0 : fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : Nat) : Int) - 127)) = 0#32 := by
    rw [ho, py, k]; show fmul 0#32 (downWord 127) = 0#32; rw [down_top]; decide +kernel
  have mc : mainC x = fadd (asif_mc_log2_df ⟨x, 0#32⟩).hi (asif_mc_log2_df ⟨x, 0#32⟩).lo := by
    unfold mainC; rw [py]
  have vc1 := (val_code x).1
  rw [Nat.mod_eq_of_lt (show x.toNat < 2^31 by omega)] at vc1
  have vp : 0 ≤ val x := (val_code x).2.1 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mc, ho, k, py]
    exact round_of (y := ⟨x, 0#32⟩) (E := 127) (m := x.toNat % 2^23) (by show x.toNat = _; omega)
      (by omega) (by omega) (by omega)
  · rw [l0]; unfold finite; decide
  · rw [l0, ho, op, Int.sub_self, Int.zero_mul]; decide
  · rw [l0]; decide
  · rw [ho]; omega
  · rw [ho]; omega
  · have vf := value_fields (c := x.toNat) (by omega)
    have e : val x = ((value F.n x.toNat : Nat) : Int) := by omega
    rw [ho, e, vf, Int.natCast_mul, Int.natCast_pow]
    rfl

/-- **The main branch**, for `1/8 < |x|` and `-1 < x`. -/
theorem main_split {x : W} (h : inMain x) :
    Split x (hiOf x).toNat (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : Nat) : Int) - 127))) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; unfold inMain at h; omega
  obtain ⟨vc1, vc2, vc3⟩ := val_code x
  by_cases hg : 0x7f000000 ≤ x.toNat ∧ x.toNat < 0x7f800000
  · exact split_huge hg.1 hg.2
  have nh : huge x = false := by
    rw [huge_iff]; simp only [decide_eq_false_iff_not]; unfold inMain at h; omega
  have v1 : value F.n 0x3e000000 = 2^146 := by decide +kernel
  have v2 : value F.n 0x3f7fffff = 2^149 - 2^125 := by decide +kernel
  have v3 : value F.n 0x7effffff = 2^276 - 2^252 := by decide +kernel
  unfold inMain at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have b' : x.toNat < 0x7f000000 := by omega
    rw [Nat.mod_eq_of_lt (show x.toNat < 2^31 by omega)] at vc1
    have p := vc2 (by omega)
    have s1 := value_strict (show 0x3e000000 < x.toNat from a)
    have s2 := value_le.mpr (show x.toNat ≤ 0x7effffff by omega)
    exact split_low fx nh (by omega) (by omega) (by omega)
  · have q := vc3 (by omega)
    have s1 := value_strict (show 0x3e000000 < x.toNat % 2^31 by omega)
    have s2 := value_le.mpr (show x.toNat % 2^31 ≤ 0x3f7fffff by omega)
    exact split_low fx nh (by omega) (by omega) (by omega)

end AsIf.Log2p1
