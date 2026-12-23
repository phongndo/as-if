import AsIf.MathCore.SoftplusMain
import AsIf.MathCore.SiluMain

/-! The branches of the C function `as_if_invcloglogf_cr`, and `1 - e^(-e^x)` as a maker. -/

namespace AsIf.Invcloglog
open AsIf.Sweep (forceNat forceNat_eq)
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open Softplus (scaled)

/-- `-1/24 + t/120 - t^2/720 + t^3/5040` in single precision. -/
def tail (t : W) : W :=
  fmaf t (fmaf t (fmaf t 0x39500d01#32 0xbab60b61#32) 0x3c088889#32) 0xbd2aaaab#32

/-- `1/6 + t*tail`. -/
def third (t : W) : DF := asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (fmul t (tail t))

/-- `-1/2 + e/6 - ...`. -/
def second (e : DF) : DF := asif_df_add ⟨fneg 0x3f000000#32, 0x00000000#32⟩ (asif_df_mul (third e.hi) e)

/-- `1 - e/2 + e^2/6 - ...`. -/
def first (e : DF) : DF := asif_df_add_f (asif_df_mul (second e) e) 0x3f800000#32

/-- `e^x = v*2^k` times the series in `e^x`, for `e^x < 1/16`. -/
def low (v : DF) (k : W) : W := asif_mc_scale_df_pow2 (asif_df_mul v (first (scaled v k))) k

/-- `1 - v*2^k`. -/
def rest (v : DF) (k : W) : DF := asif_df_add_f ⟨fneg (scaled v k).hi, fneg (scaled v k).lo⟩ 0x3f800000#32

/-- `1 - e^(-e)`. -/
def high (e : DF) : W :=
  fadd (rest (asif_exp_df_scaled ⟨fneg e.hi, fneg e.lo⟩).1 (asif_exp_df_scaled ⟨fneg e.hi, fneg e.lo⟩).2).hi
    (rest (asif_exp_df_scaled ⟨fneg e.hi, fneg e.lo⟩).1 (asif_exp_df_scaled ⟨fneg e.hi, fneg e.lo⟩).2).lo

/-- The result from the exponential `v*2^k`. -/
def last (x : W) (v : DF) (k : W) : W :=
  cond (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x42080000#32))) (asif_mc_scale_df_pow2 v k)
    (cond (flt (scaled v k).hi 0x3d800000#32) (low v k) (high (scaled v k)))

def outcome (x : W) : W := last x (asif_exp_df_scaled ⟨x, 0x00000000#32⟩).1 (asif_exp_df_scaled ⟨x, 0x00000000#32⟩).2

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_INVCLOGLOG.map fun l => at1 l 0#32

/-- The function of `x`, where `o` is the result of the general path. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) (cond ((x &&& 0x80000000#32) != 0) 0x00000000#32 0x3f800000#32) <|
  cond ((!((x &&& 0x80000000#32) != 0)) && (fle 0x40400000#32 x)) 0x3f800000#32 <|
  cond (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x42d00000#32))) 0x00000000#32 <|
  cond (((((at1 ASIF_BLOOM1_INVCLOGLOG (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_INVCLOGLOG (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
      1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 k)) 1#32)) none) 27 with
      | some r => r
      | none => o)
    o

theorem unfolded (x : W) : as_if_invcloglogf_cr x = body x (outcome x) := by
  unfold as_if_invcloglogf_cr body outcome last high rest low first second third tail scaled scaleWord
  rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (o : W) : body x o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

/-- The tests on the class pass. -/
theorem of_finite {x : W} (h : x.toNat % 2^31 < 0x7f800000) (o : W) : body x o =
    cond ((!decide (2^31 ≤ x.toNat)) && (fle 0x40400000#32 x)) 0x3f800000#32
      (cond (decide (2^31 ≤ x.toNat) && (fle x (fneg 0x42d00000#32))) 0x00000000#32 <|
      cond (((((at1 ASIF_BLOOM1_INVCLOGLOG (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
          ((at1 ASIF_BLOOM2_INVCLOGLOG (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
          1#32) != 0#32)
        (match search (fun k => cond (x == at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 k)) 0#32)
            (some (at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 k)) 1#32)) none) 27 with
          | some r => r
          | none => o)
        o) := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, Silu.mag_inf, decide_eq_false (by omega), cond_f, sign_test]

theorem of_high {x : W} (h : x.toNat % 2^31 < 0x7f800000) (pos : x.toNat < 2^31) (hi : fle 0x40400000#32 x = true) (o : W) :
    body x o = 0x3f800000#32 := by
  rw [of_finite h, decide_eq_false (by omega), hi]; rfl

theorem of_low {x : W} (h : x.toNat % 2^31 < 0x7f800000) (neg : 2^31 ≤ x.toNat) (lo : fle x (fneg 0x42d00000#32) = true)
    (o : W) : body x o = 0#32 := by
  rw [of_finite h, decide_eq_true neg, lo]; rfl

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h : x.toNat % 2^31 < 0x7f800000) (hi : x.toNat < 2^31 → fle 0x40400000#32 x = false)
    (lo : 2^31 ≤ x.toNat → fle x (fneg 0x42d00000#32) = false) (soft : x ∉ hardWords) (o : W) : body x o = o := by
  have a : ((!decide (2^31 ≤ x.toNat)) && (fle 0x40400000#32 x)) = false := by
    by_cases c : 2^31 ≤ x.toNat
    · rw [decide_eq_true c]; rfl
    · rw [hi (by omega), Bool.and_false]
  have b : (decide (2^31 ≤ x.toNat) && (fle x (fneg 0x42d00000#32))) = false := by
    by_cases c : 2^31 ≤ x.toNat
    · rw [lo c, Bool.and_false]
    · rw [decide_eq_false c]; rfl
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 k)) 1#32)) none) 27 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 27).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_INVCLOGLOG (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [of_finite h, a, cond_f, b, cond_f, none]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def lowF (k : Int) (h l a b : W) (f : W → Bool) : Bool :=
  fmaF a 0x39500d01#32 0xbab60b61#32 fun t => fmaF a t 0x3c088889#32 fun t => fmaF a t 0xbd2aaaab#32 fun t =>
  mulF a t fun t => dfAddWordF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ t fun p => dfMulF p ⟨a, b⟩ fun p =>
  dfAddF ⟨fneg 0x3f000000#32, 0x00000000#32⟩ p fun p => dfMulF p ⟨a, b⟩ fun p => dfAddWordF p 0x3f800000#32 fun p =>
  dfMulF ⟨h, l⟩ p fun r => scaleF r.hi r.lo k f

theorem lowF_sound {v : DF} {k : W} {f : W → Bool}
    (h : lowF k.toInt v.hi v.lo (scaled v k).hi (scaled v k).lo f = true) : f (low v k) = true := by
  simp only [lowF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq] at h
  exact scaleF_sound h

noncomputable def highF (a b : W) (f : W → Bool) : Bool :=
  dfMulF ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨fneg a, fneg b⟩ fun t =>
  AsIf.Exp.powerFast t.hi t.lo fun m h l => forceInt (m/64) fun k => forceWord (scaleWord (BitVec.ofInt 32 k)) fun w =>
  mulF h w fun a => mulF l w fun b => dfAddWordF ⟨fneg a, fneg b⟩ 0x3f800000#32 fun r => addF r.hi r.lo f

theorem highF_sound {e : DF} {f : W → Bool} (h : highF e.hi e.lo f = true) : f (high e) = true := by
  rw [highF, dfMulF_eq, show asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨fneg e.hi, fneg e.lo⟩ =
    AsIf.Exp.product ⟨fneg e.hi, fneg e.lo⟩ from AsIf.Exp.product_eq _] at h
  obtain ⟨m, -, k, ok⟩ := AsIf.Exp.powerFast_sound h
  rw [forceInt_eq, ← k, forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, addF_eq, BitVec.ofInt_toInt] at ok
  unfold high
  rw [AsIf.Exp.core_eq]
  exact ok

noncomputable def lastF (x : W) (k : Int) (h l : W) (f : W → Bool) : Bool :=
  cond (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x42080000#32))) (scaleF h l k f) <|
  forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b =>
  cond (flt a 0x3d800000#32) (lowF k h l a b f) (highF a b f)

theorem lastF_sound {x : W} {v : DF} {k : W} {f : W → Bool} (h : lastF x k.toInt v.hi v.lo f = true) :
    f (last x v k) = true := by
  unfold lastF at h
  unfold last
  cases c : (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x42080000#32)))
  · rw [c, cond_f, forceWord_eq, mulF_eq, mulF_eq, BitVec.ofInt_toInt] at h
    rw [cond_f]
    change cond (flt (scaled v k).hi 0x3d800000#32) (lowF k.toInt v.hi v.lo (scaled v k).hi (scaled v k).lo f)
      (highF (scaled v k).hi (scaled v k).lo f) = true at h
    cases d : flt (scaled v k).hi 0x3d800000#32
    · rw [d, cond_f] at h; rw [cond_f]; exact highF_sound h
    · rw [d, cond_t] at h; rw [cond_t]; exact lowF_sound h
  · rw [c, cond_t] at h
    rw [cond_t]
    exact scaleF_sound h

noncomputable def ordinaryF (x : W) (f : Nat → Bool) : Bool :=
  AsIf.Exp.argFast x fun a b => AsIf.Exp.powerFast a b fun m h l => forceInt (m/64) fun k => lastF x k h l fun y => f y.toNat

theorem ordinaryF_sound {x : W} {f : Nat → Bool} (h : ordinaryF x f = true) : f (outcome x).toNat = true := by
  rw [ordinaryF, AsIf.Exp.argFast_eq] at h
  obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
  rw [forceInt_eq, ← e] at ok
  unfold outcome
  rw [AsIf.Exp.core_eq]
  exact lastF_sound (f := fun y => f y.toNat) ok

/-! The real function, as a maker. -/

/-- A model times `2^k`. -/
def grow (k : Int) (m : Near) : Near :=
  cond (decide (k ≤ 0)) (Softplus.shift k m) ⟨scaleP ((2^k.toNat : Nat) : Int) m.p, m.e*2^k.toNat⟩

/-- `1 - e^(-e^x)`: for `e^x < 2^-4` as `e^x` times the series in `-e^x` with `l+1` terms, relative to the power of 2 in `e^x`.
`d` is the number of terms of the exponentials. -/
noncomputable def cloglogAt (n d l : Nat) : Make := fun R z f =>
  Near.exp R n d (argumentAt z) fun U k => Near.hold (grow k U) fun u => Near.hold ⟨scaleP (-1) u.p, u.e⟩ fun w =>
  cond (decide (k ≤ -5))
    (forceNat (norm R w.p + w.e) fun s => Nat.ble s (2^100) && horner R n w l 2 fun S =>
      Near.hold ⟨S.p, S.e + s^(l+1)*2/(2^(100*l)*fact (l+2)) + 1⟩ fun S => U.mul R n S fun r => f r k)
    (Near.exp R n d w fun V j => decide (j ≤ 0) && Near.hold (Softplus.shift j V) fun v =>
      Near.sub (const ((2^100 : Nat) : Int)) v fun r => f r 0)

end AsIf.Invcloglog
