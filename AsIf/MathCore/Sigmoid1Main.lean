import AsIf.MathCore.Sigmoid1Model
import AsIf.MathCore.Expm1Eval
import AsIf.MathCore.Compare

/-!
The branches of the C function `as_if_sigmoidf_cr`. `siluf` has the same steps after the exponential, with
`x` instead of 1 in the numerator.
-/

namespace AsIf.Sigmoid1
open MathCore EFT EFT.Lane Grid Alg Hyp
open AsIf.Exp (power scaleOf whole back rest rest_eq power_eq powerFast powerFast_sound wordOf)

/-- `1/ln 2` as a pair. -/
def rateWords : DF := ⟨0x3fb8aa3b#32, 0x32a57060#32⟩

/-- `-x/ln 2`. -/
def argument (x : W) : DF := asif_df_mul_f rateWords (fneg x)

/-- The word for `2^k`. -/
def scaleWord (k : W) : W := (k + 127#32) <<< 23

/-- `v*2^k + 1`. -/
def lowDen (v : DF) (k : W) : DF :=
  asif_df_add_f ⟨fmul v.hi (scaleWord k), fmul v.lo (scaleWord k)⟩ 0x3f800000#32

/-- `v + 2^-k`, where the second term is left out if it is tiny. -/
def highDen (v : DF) (k : W) : DF :=
  cond (BitVec.sle k 60#32) (asif_df_add_f v ((127#32 - k) <<< 23)) v

/-- `n/(1 + v*2^k)`. -/
def quotient (n : W) (v : DF) (k : W) : W :=
  cond (BitVec.slt k 25#32) (fadd (asif_df_div ⟨n, 0#32⟩ (lowDen v k)).hi (asif_df_div ⟨n, 0#32⟩ (lowDen v k)).lo)
    (asif_mc_scale_df_pow2 (asif_df_div ⟨n, 0#32⟩ (highDen v k)) (-k))

/-- `n/(1 + e^-x)`. -/
def outcome (n x : W) : W := quotient n (power (argument x)) (scaleOf (argument x))

/-- The result for `|x| < 1/16`: `1/2 + x/4 + x^3*p(x^2)`, rounded once. -/
def small (x : W) : W :=
  let s : DF := (asif_df_2sum 0x3f000000#32 (fmul x 0x3e800000#32))
  let x2 : DF := (asif_df_2prod x x)
  let x3 : DF := (asif_df_mul_f x2 x)
  let poly : W := (fmaf x2.hi 0x37b327a4#32 0xb95d0dd1#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3b088889#32 0xaeeeeeef#32) (fmul x2.hi poly))
  let p := (asif_df_add (DF.mk 0xbcaaaaab#32 0x302aaaab#32) (asif_df_mul p x2))
  let corr : DF := (asif_df_mul p x3)
  let s2 : DF := (asif_df_2sum s.lo corr.hi)
  let tail : W := (fadd s2.lo corr.lo)
  (asif_mc_rto_add3 s.hi s2.hi tail)

/-! Fast versions for the kernel. -/

noncomputable def quotientF (n : W) (k : Int) (h l : W) (f : W → Bool) : Bool :=
  cond (decide (k < 25))
    (forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b =>
      dfAddWordF ⟨a, b⟩ 0x3f800000#32 fun d => dfDivF ⟨n, 0#32⟩ d fun q => addF q.hi q.lo f)
    (cond (decide (k ≤ 60))
      (forceWord ((127#32 - BitVec.ofInt 32 k) <<< 23) fun w => dfAddWordF ⟨h, l⟩ w fun d =>
        dfDivF ⟨n, 0#32⟩ d fun q => scaleF q.hi q.lo (-k) f)
      (dfDivF ⟨n, 0#32⟩ ⟨h, l⟩ fun q => scaleF q.hi q.lo (-k) f))

theorem toInt_neg {k : W} (h1 : -149 ≤ -k.toInt) (h2 : -k.toInt ≤ 149) : (-k).toInt = -k.toInt := by
  rw [BitVec.toInt_neg, Int.bmod_eq_of_le] <;> omega

theorem scaleF_neg {v : DF} {k : W} {f : W → Bool} (h : scaleF v.hi v.lo (-k.toInt) f = true) :
    f (asif_mc_scale_df_pow2 v (-k)) = true := by
  obtain ⟨a, b⟩ := v
  have ends : -149 ≤ -k.toInt ∧ -k.toInt ≤ 149 := by
    have h := h
    simp only [scaleF, addF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.2, h.1.2⟩
  rw [← toInt_neg ends.1 ends.2] at h
  exact scaleF_sound h

theorem quotientF_sound {n : W} {v : DF} {k : W} {f : W → Bool} (h : quotientF n k.toInt v.hi v.lo f = true) :
    f (quotient n v k) = true := by
  obtain ⟨a, b⟩ := v
  unfold quotientF at h
  unfold quotient
  rw [show BitVec.slt k 25#32 = decide (k.toInt < 25) from rfl]
  cases c : decide (k.toInt < 25)
  · rw [c, cond_f] at h
    rw [cond_f]
    unfold highDen
    rw [show BitVec.sle k 60#32 = decide (k.toInt ≤ 60) from rfl]
    cases c : decide (k.toInt ≤ 60)
    · rw [c, cond_f, dfDivF_eq] at h
      rw [cond_f]
      exact scaleF_neg h
    · rw [c, cond_t, forceWord_eq, dfAddWordF_eq, dfDivF_eq, BitVec.ofInt_toInt] at h
      rw [cond_t]
      exact scaleF_neg h
  · rw [c, cond_t, forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, dfDivF_eq, addF_eq, BitVec.ofInt_toInt] at h
    rw [cond_t]
    exact h

noncomputable def outcomeF (n x : W) (f : W → Bool) : Bool := negF x fun b => dfMulWordF rateWords b fun t =>
  powerFast t.hi t.lo fun m h l => forceInt (m/64) fun k => quotientF n k h l f

theorem outcomeF_sound {n x : W} {f : W → Bool} (h : outcomeF n x f = true) : f (outcome n x) = true := by
  unfold outcomeF at h
  rw [negF_eq, dfMulWordF_eq] at h
  obtain ⟨m, -, e, ok⟩ := powerFast_sound h
  rw [forceInt_eq, ← e] at ok
  exact quotientF_sound ok

noncomputable def smallF (x : W) (f : Nat → Bool) : Bool :=
  mulF x 0x3e800000#32 fun q => twoSumF 0x3f000000#32 q fun s => twoProdF x x fun x2 => dfMulWordF x2 x fun x3 =>
  fmaF x2.hi 0x37b327a4#32 0xb95d0dd1#32 fun poly => mulF x2.hi poly fun m =>
  dfAddWordF ⟨0x3b088889#32, 0xaeeeeeef#32⟩ m fun p => dfMulF p x2 fun p =>
  dfAddF ⟨0xbcaaaaab#32, 0x302aaaab#32⟩ p fun p => dfMulF p x3 fun corr => twoSumF s.lo corr.hi fun s2 =>
  addF s2.lo corr.lo fun tail => rtoF s.hi s2.hi tail fun y => f y.toNat

theorem smallF_eq (x : W) (f : Nat → Bool) : smallF x f = f (small x).toNat := by
  simp only [smallF, mulF_eq, twoSumF_eq, twoProdF_eq, dfMulWordF_eq, fmaF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq,
    addF_eq, rtoF_eq]
  rfl

noncomputable def ordinaryF (x : W) (f : Nat → Bool) : Bool := outcomeF 0x3f800000#32 x fun y => f y.toNat

/-! The branches. -/

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_SIGMOID.map fun l => at1 l 0#32

/-- The function of `x`. `s` is the result for a small `|x|`, and `o` the ordinary one. -/
def body (x s o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0x3f000000#32 <|
  cond (fle 0x418c0000#32 x) 0x3f800000#32 <|
  cond (fle x (fneg 0x42d00000#32)) 0x00000000#32 <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3d800000#32)
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33800000#32) 0x3f000000#32 s) <|
  cond ((((ASIF_BLOOM1_SIGMOID >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_SIGMOID >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_SIGMOID (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_SIGMOID (BitVec.ofNat 32 k)) 1#32)) none) 12 with
      | some r => r
      | none => o) o

/-- The inline exponential is `power` of the argument. -/
theorem inline_core (n x : W) :
    (let t : DF := (asif_df_mul_f (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (fneg x))
    let kf : W := (rintf (fmul t.hi 0x42800000#32))
    let ki : W := (toInt kf)
    let r : DF := (asif_df_add_f t (fmul (fneg kf) 0x3c800000#32))
    let j : W := (ki &&& 63#32)
    let k : W := ((ki - j).sshiftRight 6)
    let T : DF := (DF.mk (at1 ASIF_EXP2_HI j) (at1 ASIF_EXP2_LO j))
    let rh : W := r.hi
    let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
    let pt := (fmaf rh pt 0x3c1d955b#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
    let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
    let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
    let p := (asif_df_mul p r)
    let em : DF := (asif_df_add T (asif_df_mul T p))
    quotient n em k) = outcome n x := by
  unfold outcome argument rateWords
  dsimp only
  generalize asif_df_mul_f (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (fneg x) = t
  rw [show fmul (fneg (rintf (fmul t.hi 0x42800000#32))) 0x3c800000#32 = back t.hi from rfl, rest_eq]
  have e := power_eq ⟨Program.get (rest t) 6, Program.get (rest t) 8⟩
    ⟨at1 ASIF_EXP2_HI (toInt (whole t.hi) &&& 63#32), at1 ASIF_EXP2_LO (toInt (whole t.hi) &&& 63#32)⟩
  dsimp only at e
  first
  | exact congrArg (fun v => quotient n v (scaleOf t)) e
  | exact (congrArg (fun v => quotient n v (scaleOf t)) e).trans rfl
  | (unfold whole at e; rw [e]; rfl)

theorem unfolded (x : W) : as_if_sigmoidf_cr x = body x (small x) (outcome 0x3f800000#32 x) := by
  rw [← inline_core]
  unfold as_if_sigmoidf_cr body small quotient lowDen highDen scaleWord
  rfl

theorem nan_test (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, mag_eq]; rfl

theorem mag_below (x : W) {c : W} : BitVec.ult (x &&& 0x7fffffff#32) c = decide (x.toNat % 2^31 < c.toNat) := by
  rw [BitVec.ult, mag_eq]

theorem mag_zero (x : W) : ((x &&& 0x7fffffff#32) == 0#32) = decide (x.toNat % 2^31 = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← mag_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (s o : W) : body x s o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (s o : W) : body x s o = 0x3f000000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

theorem of_high {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) (h0 : x.toNat % 2^31 ≠ 0) (hi : fle 0x418c0000#32 x = true)
    (s o : W) : body x s o = 0x3f800000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, hi, cond_t]

theorem of_low {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) (h0 : x.toNat % 2^31 ≠ 0) (hi : fle 0x418c0000#32 x = false)
    (lo : fle x (fneg 0x42d00000#32) = true) (s o : W) : body x s o = 0#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, hi, cond_f, lo, cond_t]

theorem of_tiny {x : W} (h0 : x.toNat % 2^31 ≠ 0) (hi : fle 0x418c0000#32 x = false)
    (lo : fle x (fneg 0x42d00000#32) = false) (h : x.toNat % 2^31 < 0x33800000) (s o : W) :
    body x s o = 0x3f000000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, hi, cond_f, lo, cond_f,
    mag_below, decide_eq_true (by change _ < 0x3d800000; omega), cond_t, mag_below, decide_eq_true (by exact h), cond_t]

theorem of_small {x : W} (hi : fle 0x418c0000#32 x = false) (lo : fle x (fneg 0x42d00000#32) = false)
    (h1 : 0x33800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x3d800000) (s o : W) : body x s o = s := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, hi, cond_f, lo,
    cond_f, mag_below, decide_eq_true (by exact h2), cond_t, mag_below,
    decide_eq_false (by change ¬ _ < 0x33800000; omega), cond_f]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (hi : fle 0x418c0000#32 x = false) (lo : fle x (fneg 0x42d00000#32) = false)
    (h1 : 0x3d800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 ≤ 0x7f800000) (soft : x ∉ hardWords) (s o : W) :
    body x s o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_SIGMOID (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_SIGMOID (BitVec.ofNat 32 k)) 1#32)) none) 12 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_SIGMOID (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 12).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SIGMOID (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, hi, cond_f, lo,
    cond_f, mag_below, decide_eq_false (by change ¬ _ < 0x3d800000; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The real function, as a maker. -/

/-- The argument of the function at the distance `y` from the centre `z`. -/
def argumentAt (z : Int) : Near := ⟨[z*((2^20 : Nat) : Int), ((2^100 : Nat) : Int)], 0⟩

/-- `1/(1 + e^-x)` as `e^x/(1 + e^x)` for `x < 0`, and as `1/(1 + e^-x)` otherwise. -/
noncomputable def sigmoidAt (n d : Nat) : Make := fun R z f =>
  cond (decide (z < 0))
    (Near.exp R n d (argumentAt z) fun E k => cond (decide (k ≤ 0))
      (Near.hold ⟨divP (2^(-k).toNat) E.p, E.e/2^(-k).toNat + 1 + E.p.length⟩ fun S =>
        Near.add (const ((2^100 : Nat) : Int)) S fun S => Near.div R n E S fun q => f q k)
      false)
    (Near.exp R n d ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ fun E k => cond (decide (k ≤ 0))
      (Near.hold ⟨divP (2^(-k).toNat) E.p, E.e/2^(-k).toNat + 1 + E.p.length⟩ fun S =>
        Near.add (const ((2^100 : Nat) : Int)) S fun S => Near.div R n (const ((2^100 : Nat) : Int)) S fun q => f q 0)
      false)

end AsIf.Sigmoid1
