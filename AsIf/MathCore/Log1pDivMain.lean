import AsIf.MathCore.InvsoftplusLog
import AsIf.MathCore.AsinhLog
import AsIf.MathCore.Sigmoid1Main
import AsIf.MathCore.SoftplusModel

/-!
The branches of the C function `as_if_log1p_div_xf_cr`, its value on one input in a form that the kernel evaluates, and
`log(1 + x)/x` as a maker.
-/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Grid Alg Hyp
open AsIf.Sweep (forceNat forceNat_eq)
open Cell (forceInts)
open Sigmoid1 (Make Near const argumentAt Span pointIs scaleP addP ln2N)
open Invsoftplus (lnF lnF_eq)

set_option maxRecDepth 100000

/-! ### Below `2^-14` -/

/-- `x^2*(1/3 - x/4)`. -/
def cubic (x : W) : DF :=
  asif_df_mul (asif_df_2prod x x) (asif_df_add_f ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ (fmul (fneg 0x3e800000#32) x))

/-- `1 - x/2`, and its low word with the high word of `cubic x`. -/
def line (x : W) : DF := asif_df_2sum 0x3f800000#32 (fmul (fneg 0x3f000000#32) x)
def join (x : W) : DF := asif_df_2sum (line x).lo (cubic x).hi
def low (x : W) : W := asif_mc_rto_add3 (line x).hi (join x).hi (fadd (join x).lo (cubic x).lo)

/-! ### Up to 1/4: `log(1+x)/x = 2/(2+x)*artanh(u)/u` with `u = x/(2+x)` -/

def twoPlus (x : W) : DF := asif_df_2sum 0x40000000#32 x
def inverse (x : W) : DF := asif_df_div ⟨0x40000000#32, 0x00000000#32⟩ (twoPlus x)
def ratio (x : W) : DF := asif_df_div ⟨x, 0x00000000#32⟩ (twoPlus x)

/-- `1/9 + t/11 + t^2/13` in single precision. -/
def tail (t : W) : W := fmaf t (fmaf t 0x3d9d89d9#32 0x3dba2e8c#32) 0x3de38e39#32

/-- `artanh(u)/u` for `t = u^2`. -/
def series (t : DF) : DF :=
  asif_df_add_f (asif_df_mul (asif_df_add ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ (asif_df_mul (asif_df_add ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩
    (asif_df_mul (asif_df_add_f ⟨0x3e124925#32, 0xb1db6db7#32⟩ (fmul t.hi (tail t.hi))) t)) t)) t) 0x3f800000#32

def mid (x : W) : DF := asif_df_mul (inverse x) (series (asif_df_mul (ratio x) (ratio x)))

/-! ### Beyond 1/4, and from `2^57` on -/

def far (x : W) : DF := asif_df_div (asif_lgamma_log_df_pos (asif_df_2sum 0x3f800000#32 x)) ⟨x, 0x00000000#32⟩

/-- The significand and the exponent of `x`. -/
def sigOf (x : W) : W := (127#32 <<< 23) ||| ((x &&& 0x7fffffff#32) &&& 0x7fffff#32)
def expOf (x : W) : W := ((x &&& 0x7fffffff#32) >>> 23) - 127#32

def big (x : W) : DF := asif_df_div (asif_log_df ⟨sigOf x, 0x00000000#32⟩ (expOf x)) ⟨sigOf x, 0x00000000#32⟩

def outcome (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x38800000#32) (low x) <|
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e800000#32) (fadd (mid x).hi (mid x).lo) <|
  cond ((!((x &&& 0x80000000#32) != 0#32)) && (BitVec.ule 0x5c000000#32 (x &&& 0x7fffffff#32))) (asif_mc_scale_df_pow2 (big x) (-(expOf x)))
    (fadd (far x).hi (far x).lo)

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG1P_DIV_X.map fun l => at1 l 0#32

/-- The bit of the two filters. -/
def bloom (x : W) : Bool :=
  (((((at1 ASIF_BLOOM1_LOG1P_DIV_X (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_LOG1P_DIV_X (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)

/-- The function with `o` for the result of the arithmetic. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (((x &&& 0x80000000#32) != 0#32) && (BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32))) 0x7fc00000#32 <|
  cond (x == 0xbf800000#32) 0x7f800000#32 <|
  cond (x == 0x7f800000#32) 0x00000000#32 <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32) 0x3f800000#32 <|
  cond (bloom x)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG1P_DIV_X (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_LOG1P_DIV_X (BitVec.ofNat 32 k)) 1#32)) none) 39 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_log1p_div_xf_cr x = body x (outcome x) := by
  unfold as_if_log1p_div_xf_cr body bloom outcome low join line cubic mid series tail ratio inverse twoPlus far big sigOf expOf
  rfl

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    (((x &&& 0x80000000#32) != 0#32) && (BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32))) = decide (0xbf800000 < x.toNat) ∧
    (x == 0xbf800000#32) = decide (x.toNat = 0xbf800000) ∧
    (x == 0x7f800000#32) = decide (x.toNat = 0x7f800000) := by
  have same (a b : W) : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩
  refine ⟨?_, ?_, same _ _, same _ _⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · have s : ((x &&& 0x80000000#32) != 0#32) = decide (2^31 ≤ x.toNat) := AsIf.Alg.sign_test x
    rw [s, BitVec.ult, mag_eq, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    change (2^31 ≤ x.toNat ∧ 0x3f800000 < x.toNat % 2^31) ↔ _
    have := x.isLt
    omega

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_log1p_div_xf_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

/-- `x < -1`, `-inf` included: the NaN `0x7fc00000`. -/
theorem of_below {x : W} (h1 : 0xbf800000 < x.toNat) (h2 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_log1p_div_xf_cr x = 0x7fc00000#32 := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h1, cond_t]

theorem of_minus_one : as_if_log1p_div_xf_cr 0xbf800000#32 = 0x7f800000#32 := by decide +kernel
theorem of_infinity : as_if_log1p_div_xf_cr 0x7f800000#32 = 0x00000000#32 := by decide +kernel

/-- Finite inputs above -1. -/
theorem inside {x : W} (h1 : x.toNat % 2^31 < 0x7f800000) (h2 : x.toNat < 0xbf800000) (o : W) :
    body x o = cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32) 0x3f800000#32
      (cond (bloom x)
      (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG1P_DIV_X (BitVec.ofNat 32 k)) 0#32)
          (some (at1 (at2 ASIF_HARD_LOG1P_DIV_X (BitVec.ofNat 32 k)) 1#32)) none) 39 with
        | some r => r
        | none => o) o) := by
  obtain ⟨c1, c2, c3, c4⟩ := tests x
  rw [body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3, decide_eq_false (by omega), cond_f, c4,
    decide_eq_false (by omega), cond_f]

/-- Below `2^-25`, and at 0, the result is 1. -/
theorem of_tiny {x : W} (h1 : x.toNat % 2^31 < 0x33000000) (h2 : x.toNat < 0xbf800000) : as_if_log1p_div_xf_cr x = 0x3f800000#32 := by
  rw [unfolded, inside (by omega) h2, BitVec.ult, mag_eq, decide_eq_true (by exact h1), cond_t]

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h1 : 0x33000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x7f800000) (h3 : x.toNat < 0xbf800000)
    (soft : x ∉ hardWords) : as_if_log1p_div_xf_cr x = outcome x := by
  have none := Alg.table_none (t := ASIF_HARD_LOG1P_DIV_X) 39 soft (by decide +kernel)
  rw [unfolded, inside h2 h3, BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x33000000; omega), cond_f, none]
  exact Bool.cond_self _ (outcome x)

theorem outcome_low {x : W} (h : x.toNat % 2^31 < 0x38800000) : outcome x = low x := by
  rw [outcome, BitVec.ult, mag_eq, decide_eq_true (by exact h), cond_t]

theorem outcome_mid {x : W} (h0 : 0x38800000 ≤ x.toNat % 2^31) (h : x.toNat % 2^31 ≤ 0x3e800000) :
    outcome x = fadd (mid x).hi (mid x).lo := by
  rw [outcome, BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x38800000; omega), cond_f, BitVec.ule, mag_eq,
    decide_eq_true (by exact h), cond_t]

theorem big_test (x : W) : ((!((x &&& 0x80000000#32) != 0#32)) && (BitVec.ule 0x5c000000#32 (x &&& 0x7fffffff#32))) =
    decide (x.toNat < 2^31 ∧ 0x5c000000 ≤ x.toNat) := by
  have s : ((x &&& 0x80000000#32) != 0#32) = decide (2^31 ≤ x.toNat) := AsIf.Alg.sign_test x
  rw [s, BitVec.ule, mag_eq, Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, decide_eq_true_eq]
  change (¬2^31 ≤ x.toNat ∧ 0x5c000000 ≤ x.toNat % 2^31) ↔ _
  omega

theorem outcome_big {x : W} (h0 : 0x5c000000 ≤ x.toNat) (h : x.toNat < 2^31) :
    outcome x = asif_mc_scale_df_pow2 (big x) (-(expOf x)) := by
  rw [outcome, BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x38800000; omega), cond_f, BitVec.ule, mag_eq,
    decide_eq_false (by change ¬ _ ≤ 0x3e800000; omega), cond_f, big_test, decide_eq_true ⟨h, h0⟩, cond_t]

theorem outcome_far {x : W} (h0 : 0x3e800000 < x.toNat % 2^31) (h : 2^31 ≤ x.toNat ∨ x.toNat < 0x5c000000) :
    outcome x = fadd (far x).hi (far x).lo := by
  rw [outcome, BitVec.ult, mag_eq, decide_eq_false (by change ¬ _ < 0x38800000; omega), cond_f, BitVec.ule, mag_eq,
    decide_eq_false (by change ¬ _ ≤ 0x3e800000; omega), cond_f, big_test, decide_eq_false (by omega), cond_f]

/-! ### Fast versions for the kernel -/

noncomputable def lowF (x : W) (f : W → Bool) : Bool :=
  mulF (fneg 0x3e800000#32) x fun a => dfAddWordF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ a fun c => twoProdF x x fun s => dfMulF s c fun t =>
  mulF (fneg 0x3f000000#32) x fun h => twoSumF 0x3f800000#32 h fun p => twoSumF p.lo t.hi fun q => addF q.lo t.lo fun r =>
  rtoF p.hi q.hi r f

theorem lowF_eq (x : W) (f : W → Bool) : lowF x f = f (low x) := by
  simp only [lowF, mulF_eq, dfAddWordF_eq, twoProdF_eq, dfMulF_eq, twoSumF_eq, addF_eq, rtoF_eq]; rfl

noncomputable def seriesF (t : DF) (f : DF → Bool) : Bool :=
  fmaF t.hi 0x3d9d89d9#32 0x3dba2e8c#32 fun p => fmaF t.hi p 0x3de38e39#32 fun p => mulF t.hi p fun p =>
  dfAddWordF ⟨0x3e124925#32, 0xb1db6db7#32⟩ p fun p => dfMulF p t fun p => dfAddF ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ p fun p =>
  dfMulF p t fun p => dfAddF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p fun p => dfMulF p t fun p => dfAddWordF p 0x3f800000#32 f

theorem seriesF_eq (t : DF) (f : DF → Bool) : seriesF t f = f (series t) := by
  simp only [seriesF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]; rfl

noncomputable def midF (x : W) (f : DF → Bool) : Bool :=
  twoSumF 0x40000000#32 x fun d => dfDivF ⟨x, 0x00000000#32⟩ d fun u => dfMulF u u fun t => seriesF t fun p =>
  dfDivF ⟨0x40000000#32, 0x00000000#32⟩ d fun i => dfMulF i p f

theorem midF_eq (x : W) (f : DF → Bool) : midF x f = f (mid x) := by
  simp only [midF, twoSumF_eq, dfDivF_eq, dfMulF_eq, seriesF_eq]; rfl

noncomputable def farF (x : W) (f : DF → Bool) : Bool :=
  twoSumF 0x3f800000#32 x fun y => lnF y fun l => dfDivF l ⟨x, 0x00000000#32⟩ f

theorem farF_eq (x : W) (f : DF → Bool) : farF x f = f (far x) := by
  simp only [farF, twoSumF_eq, lnF_eq, dfDivF_eq]; rfl

noncomputable def bigF (x : W) (f : DF → Bool) : Bool :=
  forceWord (sigOf x) fun m => forceWord (expOf x) fun e => Asinh.logF ⟨m, 0x00000000#32⟩ e fun l => dfDivF l ⟨m, 0x00000000#32⟩ f

theorem bigF_eq (x : W) (f : DF → Bool) : bigF x f = f (big x) := by
  simp only [bigF, forceWord_eq, Asinh.logF_eq, dfDivF_eq]; rfl

/-- The result of the arithmetic. The answer is `false` where the last scaling is not an ordinary one. -/
noncomputable def outcomeF (x : W) (f : W → Bool) : Bool :=
  forceNat (x.toNat % 2^31) fun a =>
  cond (Nat.blt a 0x38800000) (lowF x f) <|
  cond (Nat.ble a 0x3e800000) (midF x fun r => addF r.hi r.lo f) <|
  cond (Nat.blt x.toNat (2^31) && Nat.ble 0x5c000000 x.toNat) (bigF x fun r => scaleF r.hi r.lo (-(expOf x)).toInt f)
    (farF x fun r => addF r.hi r.lo f)

theorem outcomeF_sound {x : W} {f : W → Bool} (h : outcomeF x f = true) : f (outcome x) = true := by
  unfold outcomeF at h
  rw [forceNat_eq] at h
  by_cases c1 : x.toNat % 2^31 < 0x38800000
  · rw [Nat.blt_eq.mpr c1, cond_t, lowF_eq] at h
    rwa [outcome_low c1]
  rw [show Nat.blt (x.toNat % 2^31) 0x38800000 = false by rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact c1, cond_f] at h
  by_cases c2 : x.toNat % 2^31 ≤ 0x3e800000
  · rw [Nat.ble_eq.mpr c2, cond_t, midF_eq, addF_eq] at h
    rwa [outcome_mid (by omega) c2]
  rw [show Nat.ble (x.toNat % 2^31) 0x3e800000 = false by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact c2, cond_f] at h
  cases c3 : Nat.blt x.toNat (2^31) && Nat.ble 0x5c000000 x.toNat
  · rw [c3, cond_f, farF_eq, addF_eq] at h
    rw [Bool.and_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff, Ne, Ne, Nat.blt_eq, Nat.ble_eq] at c3
    rwa [outcome_far (by omega) (by omega)]
  · rw [c3, cond_t, bigF_eq] at h
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at c3
    rw [outcome_big c3.2 c3.1]
    exact scaleF_sound h

/-! ### The function as a maker -/

/-- `log(1 ± x)/(±x)` for `0 < x < 1`, with the minus sign when `neg`. `1 ± x` is near `[2^-c, 2^(1-c))`; `n` and `l` are the numbers
of terms of the result and of the logarithm. -/
noncomputable def smallAt (neg : Bool) (c n l : Nat) : Make := fun R z f =>
  forceInt (cond neg (-1) 1) fun s =>
  Near.hold ⟨[((2^100 : Nat) : Int) + s*(z*((2^20 : Nat) : Int)), s*((2^100 : Nat) : Int)], 0⟩ fun t =>
  AsIf.Softplus.log R n l c t fun L => Near.hold ⟨scaleP s L.p, L.e⟩ fun L => Near.div R n L (argumentAt z) fun q => f q 0

/-- `log(1 + 2^e*s)/(2^e*s)` for `1 ≤ s < 2`, from `log((s + 2^-e)/4) + (e+2)*log 2`. `(s + 2^-e)/4` is near `[2^-c, 2^(1-c))`. -/
noncomputable def wideAt (e c n l : Nat) : Make := fun R z f =>
  Near.hold ⟨[((2^98/2^e : Nat) : Int) + z*((2^18 : Nat) : Int), ((2^98 : Nat) : Int)], 1⟩ fun t =>
  AsIf.Softplus.log R n l c t fun L => Near.hold ⟨addP L.p [((e+2 : Nat) : Int)*ln2N], L.e + 2*(e+2)⟩ fun L =>
  Near.div R n L (argumentAt z) fun q => f q (-(e : Int))

/-- The maker for inputs with the exponent field `E`: from 1 on in units of the binade. -/
noncomputable def makeAt (E : Nat) (neg : Bool) (c n l : Nat) : Make :=
  cond (Nat.ble 127 E) (wideAt (E-127) c n l) (smallAt neg c n l)

/-- The numbers `s/2^g` are the arguments of the maker, for `2^23 ≤ s < 2^24`. -/
def unitOf (E : Nat) : Nat := cond (Nat.ble 127 E) 23 (150-E)

/-- The size of the argument of the logarithm. -/
def sizeOf (E : Nat) (neg : Bool) (m : Nat) : Nat :=
  cond (Nat.ble 127 E) (cond (Nat.ble (2^24*2^(E-127)) (m*2^(E-127) + 2^23)) 1 2) (cond neg (150-E - Nat.log2 (2^(150-E) - m)) 0)

/-- `y` is the code of `log(1 + x)/x`, rounded to nearest. -/
noncomputable def rightAt (x : W) (y : Nat) : Bool :=
  forceNat (x.toNat % 2^31/2^23) fun E => forceNat (2^23 + x.toNat % 2^23) fun m => Nat.ble 1 E && Nat.blt E 255 &&
  forceNat (sizeOf E (Nat.ble (2^31) x.toNat) m) fun c => pointIs (makeAt E (Nat.ble (2^31) x.toNat) c 1 14) (unitOf E) m y

/-- The arithmetic is right at `x`, or `x` is in the table. -/
noncomputable def pointOk (x : W) : Bool := hardWords.contains x || outcomeF x fun y => rightAt x y.toNat

/-! ### The sweeps -/

/-- Inputs with the exponent field `E` and one sign; `r` runs over the significands. `c` and `l` belong to the maker, and `1/2^k` is
below `1 + x` for `x < -1/4`. -/
structure Run where
  r : Sigmoid1.Span
  E : Nat
  neg : Bool
  c : Nat
  l : Nat
  k : Nat

noncomputable def Run.make (d : Run) : Make := makeAt d.E d.neg d.c d.r.n d.l

def wordOf (E : Nat) (neg : Bool) (m : Nat) : W := BitVec.ofNat 32 (cond neg (2^31) 0 + (E-1)*2^23 + m)

/-- The listed inputs `i, ..., i+n-1`. A block of a sweep may pass the end. -/
noncomputable def Run.points (d : Run) (i n : Nat) : Bool :=
  ((d.r.skip.drop i).take n).all fun j => decide (d.r.hi ≤ d.r.lo + (j : Int)) || pointOk (wordOf d.E d.neg (d.r.lo.toNat + j))

theorem Run.points_join {d : Run} {i n j p k : Nat} (h : d.points i n = true) (h' : d.points j p = true) (ej : j = i+n) (ek : k = n+p) :
    d.points i k = true := by
  subst ej ek
  unfold Run.points at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

/-- The separation exceeds the error of the arithmetic. The unit of `rel` is `2^-80` of the value, and that of the errors `2^-48`.
From 1/4 on the logarithm is off by `7.5*n + 6.16` units, and it is at least `2x/(2+x)` for `x > 0`, and `|x| + x^2/2` and `j*log 2`
for `x < 0` and `1 + x ≤ 1/2^j`. The quotient adds 7.11 units of the value. -/
def enough (E : Nat) (neg : Bool) (k a b r : Nat) : Bool :=
  let g := 150-E
  cond (Nat.ble 127 E)
    (cond (Nat.ble 184 E) (Nat.ble ((18*(E-127)+34)*2^32) (r*(E-127))) <|
      cond (Nat.ble 130 E) (Nat.ble ((18*(E-127)+20)*2^32) (r*(E-127))) (Nat.ble ((38 - 4*(E-127))*2^32) r)) <|
  cond (Nat.ble 38 g) (Nat.ble (2^12 + 2^174/2^(4*g)) r) <|
  cond (Nat.ble b (2^(g-2))) (Nat.ble (cond (neg && Nat.blt (3*2^(g-4)) b) 46 18*2^32) r) <|
  Nat.blt (2^(g-2)) a &&
  cond neg
    (Nat.ble (1001*2^g) (1000*2^k*(2^g - b)) && Nat.ble k 60 &&
      (Nat.ble (2^32*(((k+1)*750 + 606)*2^(2*g+1) + 711*(2*a*2^g + a*a))) (r*100*(2*a*2^g + a*a)) ||
        (Nat.ble ((2^g - a)*2^(k-2)) (2^g) && Nat.ble 3 k && Nat.ble (2^32*(((k+1)*750 + 606)*10000 + 711*6931*(k-2))) (r*100*6931*(k-2)))))
    (Nat.ble 1 k && Nat.ble k 2 && Nat.ble (1000*(2^g + b)) (999*2^k*2^g) &&
      Nat.ble (2^32*((750*k + 616)*(2^(g+1) + a) + 711*(2*a))) (r*100*(2*a)))

def Run.fits (d : Run) : Bool :=
  d.r.sound && Nat.beq d.r.g (unitOf d.E) && decide (2^23 ≤ d.r.lo) && decide (d.r.lo < d.r.hi) && decide (d.r.hi ≤ 2^24) &&
  Nat.ble 102 d.E && Nat.ble d.E 254 && enough d.E d.neg d.k d.r.lo.toNat (d.r.hi-1).toNat d.r.rel

/-- The ranges are adjacent, from `a` up to `z`. -/
def chain (z : Int) : List Sigmoid1.Span → Int → Bool
  | [], a => decide (a = z)
  | r::l, a => decide (r.lo = a) && chain z l r.hi

theorem chain_spec {l : List Sigmoid1.Span} {a z m : Int} (h : chain z l a = true) (lo : a ≤ m) (hi : m < z) : ∃ r ∈ l, r.lo ≤ m ∧ m < r.hi := by
  induction l generalizing a with
  | nil => have := decide_eq_true_eq.mp h; omega
  | cons r l ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases c : m < r.hi
    · exact ⟨r, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, s⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, s⟩

end AsIf.Log1pDiv
