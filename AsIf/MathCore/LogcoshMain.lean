import AsIf.MathCore.LogcoshModel
import AsIf.MathCore.Coshm1Main
import AsIf.MathCore.LogfOdd

/-! The branches of the C function `as_if_logcoshf_cr`. -/

namespace AsIf.Logcosh
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open AsIf.LogTools (odded)
open AsIf.Sweep (forceNat forceNat_eq)

/-- `v*2^k`. -/
def scaled (v : DF) (k : W) : DF := ⟨fmul v.hi (scaleWord k), fmul v.lo (scaleWord k)⟩

/-- The reduced argument `m*c - 1` of the logarithm. -/
def reduced (m : DF) (c : W) : DF := asif_df_add_f (asif_df_mul_f m c) (fneg 0x3f800000#32)

/-- The inputs in the table of hard cases, of both signs. -/
def hardWords : List W := ASIF_HARD_LOGCOSH.map fun l => at1 l 0#32

/-- `-a^2/6*h`, or a small negative number. -/
def corr (a h : W) : W := cond (BitVec.ule 0x32800000#32 a)
  (fmul (fmul (fneg 0x3e2aaaab#32) (fmul a a)) h) (fneg 0x21800000#32)

/-- The square of the significand. -/
def square (a : W) : DF := asif_df_2prod (Coshm1.significand a) (Coshm1.significand a)

/-- The low word of the square and the correction, rounded to odd. -/
def oddLow (a : W) : W := odded (asif_df_2sum (square a).lo (fneg 0x21800000#32)).hi (asif_df_2sum (square a).lo (fneg 0x21800000#32)).lo

/-- The exponent of `a^2/2`. -/
def twice (a : W) : W := (2#32 * ((a >>> 23) - 127#32)) - 1#32

/-- The result below `2^-13`. -/
def low (a : W) : W := cond (BitVec.ult a 0x20800000#32) (asif_mc_scale_df_pow2 ⟨(square a).hi, oddLow a⟩ (twice a))
  (asif_mc_rto_add3 (square a).hi (square a).lo (corr a (square a).hi) + (twice a <<< 23))

/-- `1/2 - y/12 + y^2/45 - ...`, where `y` is the square of the argument. -/
def tail (y : DF) : DF :=
  let t : W := y.hi
  let tail : W := (fmaf t 0x39957817#32 0xba419ece#32)
  let tail := (fmaf t tail 0x3b0f52ea#32)
  let tail := (fmaf t tail 0xbbdd0dd1#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3cb60b61#32 0xb013e93f#32) (fmul t tail))
  let p := (asif_df_add (DF.mk 0xbdaaaaab#32 0x312aaaab#32) (asif_df_mul p y))
  (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul p y))

/-- The unrounded result up to `1/8`. -/
def product (a : W) : DF := asif_df_mul (asif_df_2prod a a) (tail (asif_df_2prod a a))
def near (a : W) : W := fadd (product a).hi (product a).lo

/-- `a - ln 2`. -/
def less (a : W) : DF := asif_df_add ⟨a, 0x00000000#32⟩ ⟨0xbf317218#32, 0x3102e308#32⟩

/-- The result from 18 on. -/
def top (a : W) : W := fadd (less a).hi (less a).lo

/-- `e^(-2a)`. -/
def power (a : W) : DF := scaled (core (fmul (fneg 0x40000000#32) a)).1 (core (fmul (fneg 0x40000000#32) a)).2

/-- `1 - t/2 + t^2/3 - ...` for a small `t`. -/
def slope (t : DF) : DF :=
  let th : W := t.hi
  let p : W := (fmaf th 0x3e124925#32 (fneg 0x3e2aaaab#32))
  let p := (fmaf th p 0x3e4ccccd#32)
  let r : DF := (asif_df_add_f (asif_df_mul_f (DF.mk p 0x00000000#32) th) (fneg 0x3e800000#32))
  let r := (asif_df_add (asif_df_mul r t) (DF.mk 0x3eaaaaab#32 0xb22aaaab#32))
  let r := (asif_df_add_f (asif_df_mul r t) (fneg 0x3f000000#32))
  (asif_df_add_f (asif_df_mul r t) 0x3f800000#32)

/-- `log(1 + t)` for a small `t`, by its series. -/
def bySeries (t : DF) : DF := asif_df_mul (slope t) t

def logPart (t : DF) : DF := cond (flt (fabsf t.hi) 0x3c800000#32) (bySeries t)
  (asif_lgamma_log_df_pos (asif_df_add_f t 0x3f800000#32))

/-- The unrounded result between `1/8` and 18. -/
def whole (a : W) : DF := asif_df_add (less a) (logPart (power a))
def middle (a : W) : W := fadd (whole a).hi (whole a).lo

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := cond (BitVec.ult a 0x39000000#32) (low a) (cond (BitVec.ule a 0x3e000000#32) (near a)
  (cond (BitVec.ule 0x41900000#32 a) (top a) (middle a)))

/-! The logarithm for `1 ≤ y.hi < 2`. -/

/-- `log(1 + z)` for the reduced argument. -/
def logBody (z : DF) : DF :=
  let zh : W := z.hi
  let pt : W := (fmaf zh 0x3e124925#32 (fneg 0x3e2aaaab#32))
  let pt := (fmaf zh pt 0x3e4ccccd#32)
  let pt := (fmaf zh pt (fneg 0x3e800000#32))
  let p : DF := (asif_df_add_f (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (fmul zh pt))
  let p := (asif_df_add_f (asif_df_mul p z) (fneg 0x3f000000#32))
  let p := (asif_df_add_f (asif_df_mul p z) 0x3f800000#32)
  (asif_df_mul p z)

/-- The logarithm of the center of a cell, from the table for `log2`. -/
def center (j : Nat) : DF :=
  let base : DF := (asif_df_add_f (DF.mk (ASIF_LOG2_HI.getD j 0) (ASIF_LOG2_LO.getD j 0)) 0x00000000#32)
  let m : DF := (asif_df_mul base (DF.mk 0x3f317218#32 0xb102e308#32))
  ⟨m.hi, fmaf base.hi 0xa4ca86c4#32 m.lo⟩

theorem log_parts {y : DF} {e : W} (he : (y.hi >>> 23) - 127#32 = e) (hn : BitVec.ult y.hi 0x800000#32 = false) :
    asif_lgamma_log_df_pos y =
      (let m : DF := ⟨fmul y.hi ((127#32 - e) <<< 23), fmul y.lo ((127#32 - e) <<< 23)⟩
       let j : W := ((m.hi &&& 0x7fffff#32) + 0x10000#32) >>> 17
       let base : DF := asif_df_add_f ⟨at1 ASIF_LOG2_HI j, at1 ASIF_LOG2_LO j⟩ (ofInt e)
       let p : DF := asif_df_mul base ⟨0x3f317218#32, 0xb102e308#32⟩
       asif_df_add ⟨p.hi, fmaf base.hi 0xa4ca86c4#32 p.lo⟩ (logBody (reduced m (at1 ASIF_LOG2_INVC j)))) := by
  unfold asif_lgamma_log_df_pos
  dsimp only
  rw [hn, he]
  rfl

/-- A product with 1 is exact. -/
theorem mul_one {x : W} (fx : finite x) (pos : x.toNat < 2^31) (big : 2^23 ≤ x.toNat) : fmul x 0x3f800000#32 = x := by
  have sc : Product.scale F = 2^149 := by decide
  have f1 : finite 0x3f800000#32 ∧ val 0x3f800000#32 = 2^149 := ⟨by unfold finite; decide, by decide +kernel⟩
  have lt : x.toNat < 0x7f800000 := by
    have := fx; unfold finite at this; rw [F_sign, F_inf] at this; omega
  have c := (val_code x).2.1 pos
  have m := (val_code x).1
  rw [Nat.mod_eq_of_lt pos] at m
  have r := mul_result fx f1.1
  have e : val x*val 0x3f800000#32 = ((2^149*value F.n x.toNat : Nat) : Int) := by
    rw [f1.2, Int.natCast_mul, show val x = ((value F.n x.toNat : Nat) : Int) by omega, Int.mul_comm,
      show ((2^149 : Nat) : Int) = 2^149 by decide +kernel]
  have ex : round F (2^149) (2^149*value F.n x.toNat) = x.toNat :=
    round_exact F (d := 2^149) (i := x.toNat) (by decide) (by rw [F_inf]; omega)
  rw [e] at r
  have fp : finite (mul x 0x3f800000#32) := r.iff.mpr (by rw [Int.natAbs_natCast, sc, ex, F_inf]; omega)
  have q := r.spec fp
  have mag := q.mag
  rw [Int.natAbs_natCast, sc, ex] at mag
  have d := val_code (mul x 0x3f800000#32)
  have same := value_inj (mag.trans d.1)
  have p := q.pos (Int.natCast_nonneg _)
  have v0 : 0 < value F.n x.toNat := by
    have := value_strict (show 0 < x.toNat by omega); omega
  apply BitVec.eq_of_toNat_eq
  change (mul x 0x3f800000#32).toNat = _
  have s : (mul x 0x3f800000#32).toNat < 2^31 := by
    apply Nat.lt_of_not_le
    intro h
    have := d.2.2 h
    rw [mag] at *
    omega
  omega

theorem log_low {y : DF} {m : Nat} (code : y.hi.toNat = 127*2^23 + m) (m23 : m < 2^23) :
    asif_lgamma_log_df_pos y = asif_df_add (center ((m+2^16)/2^17))
      (logBody (reduced ⟨y.hi, fmul y.lo 0x3f800000#32⟩ (ASIF_LOG2_INVC.getD ((m+2^16)/2^17) 0))) := by
  have he : (y.hi >>> 23) - 127#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hn : BitVec.ult y.hi 0x800000#32 = false := by
    rw [BitVec.ult, decide_eq_false]
    rw [code]; change ¬ _ < 0x800000; omega
  have hj : (((y.hi &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, frac_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [log_parts he hn, show (127#32 - 0#32) <<< 23 = 0x3f800000#32 by decide, show ofInt 0#32 = 0x00000000#32 by decide +kernel]
  dsimp only
  rw [mul_one (by unfold finite; rw [F_sign, F_inf]; omega) (by omega) (by omega)]
  unfold at1 center
  rw [hj]

/-! The fast evaluation. -/

noncomputable def nearF (a : W) (f : W → Bool) : Bool := twoProdF a a fun y =>
  fmaF y.hi 0x39957817#32 0xba419ece#32 fun t => fmaF y.hi t 0x3b0f52ea#32 fun t => fmaF y.hi t 0xbbdd0dd1#32 fun t =>
  mulF y.hi t fun q => dfAddWordF ⟨0x3cb60b61#32, 0xb013e93f#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0xbdaaaaab#32, 0x312aaaab#32⟩ q fun p => dfMulF p y fun q => dfAddF ⟨0x3f000000#32, 0x00000000#32⟩ q fun p =>
  dfMulF y p fun r => addF r.hi r.lo f

theorem nearF_eq (a : W) (f : W → Bool) : nearF a f = f (near a) := by
  simp only [nearF, near, product, tail, twoProdF_eq, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq, addF_eq]

noncomputable def lessF (a : W) (f : DF → Bool) : Bool := dfAddF ⟨a, 0x00000000#32⟩ ⟨0xbf317218#32, 0x3102e308#32⟩ f

theorem lessF_eq (a : W) (f : DF → Bool) : lessF a f = f (less a) := by rw [lessF, dfAddF_eq]; rfl

noncomputable def bySeriesF (t : DF) (f : DF → Bool) : Bool :=
  fmaF t.hi 0x3e124925#32 (fneg 0x3e2aaaab#32) fun p => fmaF t.hi p 0x3e4ccccd#32 fun p =>
  dfMulWordF ⟨p, 0x00000000#32⟩ t.hi fun r => dfAddWordF r (fneg 0x3e800000#32) fun r =>
  dfMulF r t fun r => dfAddF r ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ fun r =>
  dfMulF r t fun r => dfAddWordF r (fneg 0x3f000000#32) fun r => dfMulF r t fun r => dfAddWordF r 0x3f800000#32 fun r =>
  dfMulF r t f

theorem bySeriesF_eq (t : DF) (f : DF → Bool) : bySeriesF t f = f (bySeries t) := by
  simp only [bySeriesF, bySeries, slope, fmaF_eq, dfMulWordF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]

noncomputable def logBodyF (z : DF) (f : DF → Bool) : Bool :=
  fmaF z.hi 0x3e124925#32 (fneg 0x3e2aaaab#32) fun p => fmaF z.hi p 0x3e4ccccd#32 fun p =>
  fmaF z.hi p (fneg 0x3e800000#32) fun p => mulF z.hi p fun p => dfAddWordF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p fun p =>
  dfMulF p z fun p => dfAddWordF p (fneg 0x3f000000#32) fun p => dfMulF p z fun p => dfAddWordF p 0x3f800000#32 fun p =>
  dfMulF p z f

theorem logBodyF_eq (z : DF) (f : DF → Bool) : logBodyF z f = f (logBody z) := by
  simp only [logBodyF, logBody, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq]

noncomputable def centerF (j : Nat) (f : DF → Bool) : Bool :=
  forceWord (ASIF_LOG2_HI.getD j 0) fun a => forceWord (ASIF_LOG2_LO.getD j 0) fun b =>
  dfAddWordF ⟨a, b⟩ 0x00000000#32 fun s => dfMulF s ⟨0x3f317218#32, 0xb102e308#32⟩ fun m =>
  fmaF s.hi 0xa4ca86c4#32 m.lo fun l => f ⟨m.hi, l⟩

theorem centerF_eq (j : Nat) (f : DF → Bool) : centerF j f = f (center j) := by
  simp only [centerF, center, forceWord_eq, dfAddWordF_eq, dfMulF_eq, fmaF_eq]

noncomputable def byTableF (y : DF) (f : DF → Bool) : Bool :=
  Nat.beq (y.hi.toNat/2^23) 127 && forceNat ((y.hi.toNat%2^23 + 2^16)/2^17) fun j =>
  forceWord (ASIF_LOG2_INVC.getD j 0) fun c => mulF y.lo 0x3f800000#32 fun l =>
  dfMulWordF ⟨y.hi, l⟩ c fun z => dfAddWordF z (fneg 0x3f800000#32) fun z => logBodyF z fun p => centerF j fun s => dfAddF s p f

theorem byTableF_sound {y : DF} {f : DF → Bool} (h : byTableF y f = true) : f (asif_lgamma_log_df_pos y) = true := by
  rw [byTableF, Bool.and_eq_true, Nat.beq_eq, forceNat_eq, forceWord_eq, mulF_eq, dfMulWordF_eq, dfAddWordF_eq, logBodyF_eq,
    centerF_eq, dfAddF_eq] at h
  rw [log_low (m := y.hi.toNat%2^23) (by have := h.1; omega) (Nat.mod_lt _ (by decide))]
  exact h.2

noncomputable def logPartF (t : DF) (f : DF → Bool) : Bool := cond (flt (fabsf t.hi) 0x3c800000#32) (bySeriesF t f)
  (dfAddWordF t 0x3f800000#32 fun y => byTableF y f)

theorem logPartF_sound {t : DF} {f : DF → Bool} (h : logPartF t f = true) : f (logPart t) = true := by
  unfold logPartF at h
  unfold logPart
  cases c : flt (fabsf t.hi) 0x3c800000#32
  · rw [c, cond_f, dfAddWordF_eq] at h
    rw [cond_f]
    exact byTableF_sound h
  · rw [c, cond_t, bySeriesF_eq] at h
    rwa [cond_t]

noncomputable def farF (a : W) (f : W → Bool) : Bool := cond (BitVec.ule 0x41900000#32 a)
  (lessF a fun r => addF r.hi r.lo f)
  (mulF (fneg 0x40000000#32) a fun n => coreF n fun k h l => forceWord (scaleWord (BitVec.ofInt 32 k)) fun w =>
    mulF h w fun p => mulF l w fun q => logPartF ⟨p, q⟩ fun u => lessF a fun v => dfAddF v u fun r => addF r.hi r.lo f)

theorem farF_sound {a : W} {f : W → Bool} (h : farF a f = true) :
    f (cond (BitVec.ule 0x41900000#32 a) (top a) (middle a)) = true := by
  unfold farF at h
  cases c : BitVec.ule 0x41900000#32 a
  · rw [c, cond_f, mulF_eq] at h
    rw [cond_f]
    have h := coreF_sound h
    unfold middle whole power core
    generalize asif_exp_df_scaled ⟨fmul (fneg 0x40000000#32) a, 0#32⟩ = r at *
    obtain ⟨⟨p, q⟩, k⟩ := r
    dsimp only at h ⊢
    rw [forceWord_eq, mulF_eq, mulF_eq, BitVec.ofInt_toInt] at h
    have h := logPartF_sound h
    rwa [lessF_eq, dfAddF_eq, addF_eq] at h
  · rw [c, cond_t, lessF_eq, addF_eq] at h
    rwa [cond_t]

noncomputable def fast (a : W) (f : W → Bool) : Bool := cond (BitVec.ult a 0x39000000#32) (f (low a))
  (cond (BitVec.ule a 0x3e000000#32) (nearF a f) (farF a f))

theorem fast_sound {a : W} {f : W → Bool} (h : fast a f = true) : f (outcome a) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ult a 0x39000000#32 with
  | true => rw [c, cond_t] at h; rw [cond_t]; exact h
  | false =>
    rw [c, cond_f] at h
    rw [cond_f]
    cases c : BitVec.ule a 0x3e000000#32 with
    | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
    | false => rw [c, cond_f] at h; rw [cond_f]; exact farF_sound h

/-- The code of the result. -/
noncomputable def fastN (a : W) (f : Nat → Bool) : Bool := fast a fun y => f y.toNat

theorem fastN_sound {a : W} {f : Nat → Bool} (h : fastN a f = true) : f (outcome a).toNat = true := fast_sound h

/-! The branches. -/

/-- The function of `x` below the NaNs. `a` is `|x|`, and `o` the ordinary result. -/
def body (x a o : W) : W :=
  cond (a == 0x7f800000#32) 0x7f800000#32 <|
  cond (BitVec.ult a 0x1a000000#32) 0x00000000#32 <|
  cond (BitVec.ule 0x4c000000#32 a) a <|
  cond (((((at1 ASIF_BLOOM1_LOGCOSH (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&& ((at1 ASIF_BLOOM2_LOGCOSH (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOGCOSH (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_LOGCOSH (BitVec.ofNat 32 k)) 1#32)) none) 24 with
      | some r => r
      | none => o) o

/-- The result below `2^-62`, as the C code writes it. -/
def leastText (a : W) : W :=
  let e : W := ((a >>> 23) - 127#32)
  let m : W := ((127#32 <<< 23) ||| (a &&& 0x7fffff#32))
  let m2 : DF := (asif_df_2prod m m)
  let t : DF := (asif_df_2sum m2.lo (fneg 0x21800000#32))
  let t :=
    cond (!(feq t.lo 0x00000000#32))
      (let ut : W := t.hi
      let (_ut, t) :=
        cond (((ut &&& 1#32) == 0#32) && ((ut &&& 0x7fffffff#32) != 0#32))
          (let ut := (cond ((flt 0x00000000#32 t.hi) == (flt 0x00000000#32 t.lo)) (ut + 1#32) (ut - 1#32))
          let t := { t with hi := ut }
          (ut, t))
          ((ut, t))
      t)
      (t)
  (asif_mc_scale_df_pow2 (DF.mk m2.hi t.hi) ((2#32 * e) - 1#32))

theorem leastText_eq (a : W) : leastText a = asif_mc_scale_df_pow2 ⟨(square a).hi, oddLow a⟩ (twice a) := by
  unfold leastText oddLow odded square twice Coshm1.significand
  dsimp only
  generalize asif_df_2sum (asif_df_2prod ((127#32 <<< 23) ||| (a &&& 0x7fffff#32))
    ((127#32 <<< 23) ||| (a &&& 0x7fffff#32))).lo (fneg 0x21800000#32) = t
  cases (!(feq t.lo 0x00000000#32)) <;>
    cases (((t.hi &&& 1#32) == 0#32) && ((t.hi &&& 0x7fffffff#32) != 0#32)) <;>
    cases ((flt 0x00000000#32 t.hi) == (flt 0x00000000#32 t.lo)) <;> rfl

/-- The result between `2^-62` and `2^-13`, as the C code writes it. -/
def lowText (a : W) : W :=
  let e : W := ((a >>> 23) - 127#32)
  let m : W := ((127#32 <<< 23) ||| (a &&& 0x7fffff#32))
  let m2 : DF := (asif_df_2prod m m)
  let corr : W := (cond (BitVec.ule 0x32800000#32 a) (fmul (fmul (fneg 0x3e2aaaab#32) (fmul a a)) m2.hi) (fneg 0x21800000#32))
  let y : W := (asif_mc_rto_add3 m2.hi m2.lo corr)
  (y + (((2#32 * e) - 1#32) <<< 23))

theorem lowText_eq (a : W) :
    lowText a = asif_mc_rto_add3 (square a).hi (square a).lo (corr a (square a).hi) + (twice a <<< 23) := rfl

/-- The same up to `1/8`. -/
def nearText (a : W) : W :=
  let x2 : DF := (asif_df_2prod a a)
  let t : W := x2.hi
  let tail : W := (fmaf t 0x39957817#32 0xba419ece#32)
  let tail := (fmaf t tail 0x3b0f52ea#32)
  let tail := (fmaf t tail 0xbbdd0dd1#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3cb60b61#32 0xb013e93f#32) (fmul t tail))
  let p := (asif_df_add (DF.mk 0xbdaaaaab#32 0x312aaaab#32) (asif_df_mul p x2))
  let p := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul p x2))
  let r : DF := (asif_df_mul x2 p)
  (fadd r.hi r.lo)

theorem nearText_eq (a : W) : nearText a = near a := by
  unfold nearText near product tail
  rfl

/-- The same below 18. -/
def middleText (a : W) : W :=
  let _k : W := 0#32
  let (r2, k) := (asif_exp_df_scaled (DF.mk (fmul (fneg 0x40000000#32) a) 0x00000000#32))
  let eu : DF := r2
  let sc : W := ((k + 127#32) <<< 23)
  let lp : DF := (asif_lgamma_log1p_df (DF.mk (fmul eu.hi sc) (fmul eu.lo sc)))
  let r : DF := (asif_df_add (asif_df_add (DF.mk a 0x00000000#32) (DF.mk 0xbf317218#32 0x3102e308#32)) lp)
  (fadd r.hi r.lo)

theorem log_part (t : DF) : asif_lgamma_log1p_df t = logPart t := by
  unfold asif_lgamma_log1p_df logPart bySeries slope
  rfl

theorem middleText_eq (a : W) : middleText a = middle a := by
  unfold middleText middle whole less power scaled scaleWord core
  generalize asif_exp_df_scaled ⟨fmul (fneg 0x40000000#32) a, 0x00000000#32⟩ = r
  obtain ⟨v, k⟩ := r
  dsimp only
  rw [log_part]

/-- `outcome` with the tests in the order of the C code. -/
def written (a : W) : W := cond (BitVec.ult a 0x20800000#32) (leastText a) (cond (BitVec.ult a 0x39000000#32) (lowText a)
  (cond (BitVec.ule a 0x3e000000#32) (nearText a) (cond (BitVec.ule 0x41900000#32 a) (top a) (middleText a))))

theorem written_eq (a : W) : written a = outcome a := by
  unfold written outcome low
  rw [leastText_eq, lowText_eq, nearText_eq, middleText_eq]
  by_cases h : a.toNat < 0x20800000
  · have l : a.toNat < 0x39000000 := by omega
    rw [show BitVec.ult a 0x20800000#32 = true from decide_eq_true (by exact h),
      show BitVec.ult a 0x39000000#32 = true from decide_eq_true (by exact l), cond_t, cond_t, cond_t]
  · rw [show BitVec.ult a 0x20800000#32 = false from decide_eq_false (by exact h), cond_f, cond_f]

theorem as_written (x : W) : as_if_logcoshf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (written (x &&& 0x7fffffff#32))) := by
  unfold as_if_logcoshf_cr body written leastText lowText nearText middleText top less
  rfl

theorem unfolded (x : W) : as_if_logcoshf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32))) := by
  rw [as_written, written_eq]

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_logcoshf_cr x = fadd x x := by
  rw [unfolded, Coshm1.nan_test, decide_eq_true h, cond_t]

theorem of_number {x : W} (h : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_logcoshf_cr x = body x (x &&& 0x7fffffff#32) (outcome (x &&& 0x7fffffff#32)) := by
  rw [unfolded, Coshm1.nan_test, decide_eq_false (by omega), cond_f]

theorem of_infinity (x o : W) : body x 0x7f800000#32 o = 0x7f800000#32 := by
  rw [body, show (0x7f800000#32 == 0x7f800000#32 : Bool) = true by decide, cond_t]

theorem of_tiny {a : W} (h : a.toNat < 0x1a000000) (x o : W) : body x a o = 0#32 := by
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_true (by exact h), cond_t]

theorem of_high {a : W} (h : 0x4c000000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) (x o : W) : body x a o = a := by
  rw [body, Sech.below h', cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x1a000000; omega), cond_f,
    BitVec.ule, decide_eq_true (by exact h), cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x a : W} (h1 : 0x1a000000 ≤ a.toNat) (h2 : a.toNat < 0x4c000000) (soft : x ∉ hardWords) (o : W) :
    body x a o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_LOGCOSH (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_LOGCOSH (BitVec.ofNat 32 k)) 1#32)) none) 24 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_LOGCOSH (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 24).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_LOGCOSH (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, Sech.below (by omega), cond_f, BitVec.ult, decide_eq_false (by change ¬ a.toNat < 0x1a000000; omega), cond_f,
    BitVec.ule, decide_eq_false (by change ¬ 0x4c000000 ≤ a.toNat; omega), cond_f, none]
  exact Bool.cond_self _ _

/-! The table. -/

/-- The magnitudes of the table. -/
def hardMags : List W := hardWords.take 12

/-- Both signs of a magnitude are in the table. -/
theorem hard_signs : (hardMags.all fun a => hardWords.contains a && hardWords.contains (a + 0x80000000#32)) = true ∧
    (hardWords.all fun x => hardMags.contains (x &&& 0x7fffffff#32)) = true := by decide +kernel

theorem hard_mag {x : W} (h : x ∈ hardWords) : (x &&& 0x7fffffff#32) ∈ hardMags :=
  List.contains_iff_mem.mp (List.all_eq_true.mp hard_signs.2 x h)

/-- A magnitude of the table brings both of its signs. -/
theorem hard_both {x : W} (h : (x &&& 0x7fffffff#32) ∈ hardWords) : x ∈ hardWords := by
  have m := List.all_eq_true.mp hard_signs.1 _ (hard_mag h)
  have e := mag_eq x
  have idem : (x &&& 0x7fffffff#32) &&& 0x7fffffff#32 = x &&& 0x7fffffff#32 := by rw [BitVec.and_assoc]; rfl
  rw [idem, Bool.and_eq_true] at m
  have lt := x.isLt
  by_cases s : x.toNat < 2^31
  · have : x = x &&& 0x7fffffff#32 := BitVec.eq_of_toNat_eq (by rw [e]; omega)
    rw [this]; exact List.contains_iff_mem.mp m.1
  · have : x = (x &&& 0x7fffffff#32) + 0x80000000#32 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, e, show (0x80000000#32).toNat = 2^31 by rfl]; omega)
    rw [this]; exact List.contains_iff_mem.mp m.2

end AsIf.Logcosh
