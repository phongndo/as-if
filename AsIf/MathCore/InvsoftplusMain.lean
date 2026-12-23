import AsIf.MathCore.InvsoftplusLog
import AsIf.MathCore.ExprelMain

/-! The branches of the C function `as_if_invsoftplusf_cr`, and `log(e^x - 1)` and its inverse as makers. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open AsIf.Sweep (forceNat forceNat_eq)
open Softplus (scaled)
open AsIf.Exp (wordOf)

/-- `1/24 + x/120 + x^2/720 + x^3/5040 + x^4/40320` in single precision. -/
def tail (x : W) : W := fmaf x (Exprel.tail x) 0x3d2aaaab#32

/-- `1/6 + x*tail`. -/
def third (x : W) : DF := asif_df_add_f ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (fmul x (tail x))

/-- `1/2 + x/6 + ...`. -/
def second (x : W) : DF := asif_df_add ⟨0x3f000000#32, 0x00000000#32⟩ (asif_df_mul_f (third x) x)

/-- `1 + x/2 + x^2/6 + ...`. -/
def first (x : W) : DF := asif_df_add_f (asif_df_mul_f (second x) x) 0x3f800000#32

/-- `e^x - 1`, by its series below `1/16`. -/
def lessOne (x : W) : DF := cond (BitVec.ult x 0x3d800000#32) (asif_df_mul_f (first x) x)
  (asif_df_add_f (scaled (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2) (fneg 0x3f800000#32))

/-- `1 - t/2 + t^2/3 - ...` for a small `t`. -/
def slope (t : DF) : DF :=
  let th : W := t.hi
  let p : W := (fmaf th 0x3e124925#32 (fneg 0x3e2aaaab#32))
  let p := (fmaf th p 0x3e4ccccd#32)
  let r : DF := (asif_df_add_f (asif_df_mul_f (DF.mk p 0x00000000#32) th) (fneg 0x3e800000#32))
  let r := (asif_df_add (asif_df_mul r t) (DF.mk 0x3eaaaaab#32 0xb22aaaab#32))
  let r := (asif_df_add_f (asif_df_mul r t) (fneg 0x3f000000#32))
  (asif_df_add_f (asif_df_mul r t) 0x3f800000#32)

/-- `log(1 + t)`. -/
def logPart (t : DF) : DF := cond (flt (fabsf t.hi) 0x3c800000#32) (asif_df_mul (slope t) t)
  (asif_lgamma_log_df_pos (asif_df_add_f t 0x3f800000#32))

/-- `-v*2^k`. -/
def opposed (v : DF) (k : W) : DF := ⟨fmul (fneg v.hi) (scaleWord k), fmul (fneg v.lo) (scaleWord k)⟩

/-- The unrounded result up to `2^-26`, up to `ln 2`, and from there on. -/
def tiny (x : W) : DF := asif_df_add_f (asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩) (fmul 0x3f000000#32 x)
def low (x : W) : DF := asif_lgamma_log_df_pos (lessOne x)
def high (x : W) : DF := asif_df_add ⟨x, 0x00000000#32⟩
  (logPart (opposed (asif_exp_df_scaled ⟨fneg x, 0#32⟩).1 (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2))

def pair (x : W) : DF := cond (BitVec.ult x 0x32800000#32) (tiny x) (cond (BitVec.ule x 0x3f317218#32) (low x) (high x))
def outcome (x : W) : W := fadd (pair x).hi (pair x).lo

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_INVSOFTPLUS.map fun l => at1 l 0#32

/-- The function of `x`. `o` is the result of the arithmetic. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0xff800000#32 <|
  cond ((x &&& 0x80000000#32) != 0) 0x7fc00000#32 <|
  cond (((x &&& 0x7fffffff#32) == 0x7f800000#32) || (fle 0x41900000#32 x)) x <|
  cond (((((at1 ASIF_BLOOM1_INVSOFTPLUS (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_INVSOFTPLUS (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
      1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_INVSOFTPLUS (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_INVSOFTPLUS (BitVec.ofNat 32 k)) 1#32)) none) 46 with
      | some r => r
      | none => o) o

theorem log1p_eq (t : DF) : asif_lgamma_log1p_df t = logPart t := by
  unfold asif_lgamma_log1p_df logPart slope
  dsimp only

theorem unfolded (x : W) : as_if_invsoftplusf_cr x = body x (outcome x) := by
  unfold as_if_invsoftplusf_cr body outcome pair tiny low high lessOne first second third tail Exprel.tail opposed
    scaled scaleWord
  dsimp only
  generalize asif_exp_df_scaled ⟨x, 0#32⟩ = u
  generalize asif_exp_df_scaled ⟨fneg x, 0#32⟩ = v
  obtain ⟨a, k⟩ := u
  obtain ⟨b, l⟩ := v
  dsimp only
  rw [log1p_eq]
  cases BitVec.ult x 0x32800000#32 <;> cases BitVec.ule x 0x3f317218#32 <;> cases BitVec.ult x 0x3d800000#32 <;>
    simp only [cond_t, cond_f] <;> rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (o : W) : body x o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (o : W) : body x o = 0xff800000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

theorem of_negative {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 ≤ 0x7f800000) (neg : 2^31 ≤ x.toNat) (o : W) :
    body x o = 0x7fc00000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, sign_test,
    decide_eq_true neg, cond_t]

theorem of_high {x : W} (h0 : 0 < x.toNat) (h : x.toNat ≤ 0x7f800000)
    (hi : x.toNat = 0x7f800000 ∨ fle 0x41900000#32 x = true) (o : W) : body x o = x := by
  have t : (((x &&& 0x7fffffff#32) == 0x7f800000#32) || (fle 0x41900000#32 x)) = true := by
    rw [Silu.mag_inf]
    rcases hi with e | e
    · rw [decide_eq_true (by omega), Bool.true_or]
    · rw [e, Bool.or_true]
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, sign_test,
    decide_eq_false (by omega), cond_f, t, cond_t]

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h0 : 0 < x.toNat) (h : x.toNat < 0x7f800000) (hi : fle 0x41900000#32 x = false)
    (soft : x ∉ hardWords) (o : W) : body x o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_INVSOFTPLUS (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_INVSOFTPLUS (BitVec.ofNat 32 k)) 1#32)) none) 46 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_INVSOFTPLUS (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 46).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_INVSOFTPLUS (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, sign_test,
    decide_eq_false (by omega), cond_f, Silu.mag_inf, decide_eq_false (by omega), Bool.false_or, hi, cond_f, none]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def firstF (x : W) (f : DF → Bool) : Bool :=
  fmaF x 0x37d00d01#32 0x39500d01#32 fun t => fmaF x t 0x3ab60b61#32 fun t => fmaF x t 0x3c088889#32 fun t =>
  fmaF x t 0x3d2aaaab#32 fun t => mulF x t fun t => dfAddWordF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ t fun p => dfMulWordF p x fun p =>
  dfAddF ⟨0x3f000000#32, 0x00000000#32⟩ p fun p => dfMulWordF p x fun p => dfAddWordF p 0x3f800000#32 f

theorem firstF_eq (x : W) (f : DF → Bool) : firstF x f = f (first x) := by
  simp only [firstF, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulWordF_eq, dfAddF_eq]
  rfl

noncomputable def lessOneF (x : W) (f : DF → Bool) : Bool := cond (BitVec.ult x 0x3d800000#32)
  (firstF x fun p => dfMulWordF p x f)
  (AsIf.Exp.argFast x fun a b => AsIf.Exp.powerFast a b fun m h l => forceInt (m/64) fun k =>
    forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b =>
    dfAddWordF ⟨a, b⟩ (fneg 0x3f800000#32) f)

theorem lessOneF_sound {x : W} {f : DF → Bool} (h : lessOneF x f = true) : f (lessOne x) = true := by
  unfold lessOneF at h
  unfold lessOne
  cases c : BitVec.ult x 0x3d800000#32
  · rw [c, cond_f, AsIf.Exp.argFast_eq] at h
    obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
    rw [forceInt_eq, forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, ← e, BitVec.ofInt_toInt] at ok
    rw [cond_f, AsIf.Exp.core_eq]
    exact ok
  · rw [c, cond_t, firstF_eq, dfMulWordF_eq] at h
    rwa [cond_t]

noncomputable def logPartF (t : DF) (f : DF → Bool) : Bool := cond (flt (fabsf t.hi) 0x3c800000#32)
  (fmaF t.hi 0x3e124925#32 (fneg 0x3e2aaaab#32) fun p => fmaF t.hi p 0x3e4ccccd#32 fun p =>
    dfMulWordF ⟨p, 0x00000000#32⟩ t.hi fun r => dfAddWordF r (fneg 0x3e800000#32) fun r =>
    dfMulF r t fun r => dfAddF r ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ fun r =>
    dfMulF r t fun r => dfAddWordF r (fneg 0x3f000000#32) fun r => dfMulF r t fun r => dfAddWordF r 0x3f800000#32 fun r =>
    dfMulF r t f)
  (dfAddWordF t 0x3f800000#32 fun y => lnF y f)

theorem logPartF_eq (t : DF) (f : DF → Bool) : logPartF t f = f (logPart t) := by
  unfold logPartF logPart
  cases flt (fabsf t.hi) 0x3c800000#32
  · rw [cond_f, cond_f, dfAddWordF_eq, lnF_eq]
  · simp only [cond_t, slope, fmaF_eq, dfMulWordF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]

noncomputable def highF (x : W) (f : DF → Bool) : Bool :=
  forceWord (fneg x) fun n => AsIf.Exp.argFast n fun a b => AsIf.Exp.powerFast a b fun m h l => forceInt (m/64) fun k =>
  forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF (fneg h) w fun a => mulF (fneg l) w fun b =>
  logPartF ⟨a, b⟩ fun u => dfAddF ⟨x, 0x00000000#32⟩ u f

theorem highF_sound {x : W} {f : DF → Bool} (h : highF x f = true) : f (high x) = true := by
  rw [highF, forceWord_eq, AsIf.Exp.argFast_eq] at h
  obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
  rw [forceInt_eq, forceWord_eq, mulF_eq, mulF_eq, logPartF_eq, dfAddF_eq, ← e, BitVec.ofInt_toInt] at ok
  unfold high opposed
  rw [AsIf.Exp.core_eq]
  exact ok

noncomputable def pairF (x : W) (f : DF → Bool) : Bool := cond (BitVec.ult x 0x32800000#32)
  (mulF 0x3f000000#32 x fun h => lnF ⟨x, 0x00000000#32⟩ fun r => dfAddWordF r h f)
  (cond (BitVec.ule x 0x3f317218#32) (lessOneF x fun y => lnF y f) (highF x f))

theorem pairF_sound {x : W} {f : DF → Bool} (h : pairF x f = true) : f (pair x) = true := by
  unfold pairF at h
  unfold pair
  cases c : BitVec.ult x 0x32800000#32
  · rw [c, cond_f] at h
    rw [cond_f]
    cases d : BitVec.ule x 0x3f317218#32
    · rw [d, cond_f] at h; rw [cond_f]; exact highF_sound h
    · rw [d, cond_t] at h
      rw [cond_t]
      have h := lessOneF_sound h
      rwa [lnF_eq] at h
  · rw [c, cond_t, mulF_eq, lnF_eq, dfAddWordF_eq] at h
    rwa [cond_t]

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool := pairF x fun r => addF r.hi r.lo f

theorem outcomeF_sound {x : W} {f : W → Bool} (h : outcomeF x f = true) : f (outcome x) = true := by
  have h := pairF_sound h
  rwa [addF_eq] at h

/-! The real functions, as makers. -/

/-- `±(x + log(1 - e^-x))`, that is `|log(e^x - 1)|`: positive from `ln 2` on (`up`), negative below. `c` tells the logarithm the
size of its argument `1 - e^-x`. -/
noncomputable def sizeAt (up : Bool) (n d l c : Nat) : Make := fun R z f =>
  Near.exp R n d ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ fun U k => decide (k ≤ 0) &&
    Near.hold (Softplus.shift k U) fun u => Near.sub (const ((2^100 : Nat) : Int)) u fun v => Softplus.log R n l c v fun L =>
    Near.add (argumentAt z) L fun F => cond up (f F 0) (Near.hold ⟨scaleP (-1) F.p, F.e⟩ fun F => f F 0)

/-- `log(1 + e^t)` at `t = s/2^g - 2^-(g+1)`, the midpoint below the result `s/2^g < 0`, plus half a unit `2^u` of the last place
of the inputs. So the inputs of one binade lie at its midpoints. -/
noncomputable def backAt (g : Nat) (u : Int) (n d l : Nat) : Make := fun R z f =>
  Softplus.softplusAt n d l R (z - ((2^(79-g) : Nat) : Int)) fun m k =>
    decide (0 ≤ u + 100 - k) && Near.add m (const ((2^(u + 100 - k).toNat : Nat) : Int)) fun m => f m k

/-! The walk over the midpoints of the results, for `x < 1/4`. -/

/-- The midpoints next to the results `s/2^g` of a span, for the inputs with the half unit `2^u`. `words` lists the inputs next to
the skipped midpoints. -/
structure Walk where
  r : Sigmoid1.Span
  u : Int
  words : List W

/-- The input `x` is next to `log(1 + e^t)` for the midpoint `t` below `s/2^g`, and `y` is the word of the result on the right side
of the midpoint. -/
def beside (m : Near) (k : Int) (x : W) (y c : Nat) : Bool :=
  let h := m.p.headD 0
  let a := ((h - m.e)*((2^(k+249).toNat : Nat) : Int))
  let b := ((h + m.e)*((2^(k+249).toNat : Nat) : Int))
  let v := val x*((2^200 : Nat) : Int)
  Nat.ble m.p.length 1 && decide (0 ≤ k + 249) && decide (v*(2^28-1) ≤ a*2^28) && decide (b*2^28 ≤ v*(2^28+1)) &&
    ((decide (v < a) && Nat.beq y (c+1)) || (decide (b < v) && Nat.beq y c))

/-- The word of `s/2^g < 0` without its sign. -/
def codeOf (g : Nat) (s : Int) : Nat := (wordOf g s).toNat % 2^31

/-- The C function is right at the input next to a skipped midpoint, or the input is in the table of hard cases. -/
noncomputable def besideOk (d l : Nat) (g : Nat) (s : Int) (x : W) : Bool :=
  Nat.ble g 79 && forceNat (codeOf g s) fun c => forceInt (s*((2^(80-g) : Nat) : Int) - ((2^(79-g) : Nat) : Int)) fun z =>
  Softplus.softplusAt 1 d l 0 z fun m k => 
    cond (hardWords.contains x) (beside m k x c c || beside m k x (c+1) c)
      (outcomeF x fun y => Nat.ble (2^31) y.toNat && beside m k x (y.toNat % 2^31) c)

noncomputable def besides (d l : Nat) (w : Walk) (i n : Nat) : Bool :=
  (((w.r.skip.zip w.words).drop i).take n).all fun p => decide (w.r.hi ≤ w.r.lo + (p.1 : Int)) ||
    besideOk d l w.r.g (w.r.lo + (p.1 : Int)) p.2

theorem besides_join {d l : Nat} {w : Walk} {i n j p k : Nat} (h : besides d l w i n = true) (h' : besides d l w j p = true)
    (ej : j = i+n) (ek : k = n+p) : besides d l w i k = true := by
  subst ej ek
  unfold besides at *
  rw [List.take_add, List.all_append, h, List.drop_drop, h']
  rfl

/-- `log(1 + e^t)` at the midpoint above the code `c`, `t = -cut c`, is on the given side of `v` units, by a part `1/q`. -/
noncomputable def edgeAt (d l q : Nat) (c : Nat) (v : Nat) (over : Bool) : Bool :=
  forceNat (150 - c/2^23) fun g => Nat.ble g 79 && Nat.ble (2^23) c && Nat.ble (c/2^23) 149 &&
  forceInt (-((2^23 + c%2^23 : Nat) : Int)*((2^(80-g) : Nat) : Int) - ((2^(79-g) : Nat) : Int)) fun z =>
  Softplus.softplusAt 1 d l 0 z fun m k =>
    let h := m.p.headD 0
    let w := ((v*2^200 : Nat) : Int)
    Nat.ble m.p.length 1 && decide (0 ≤ k + 249) &&
    cond over (decide (w*(q+1) ≤ (h - m.e)*((2^(k+249).toNat : Nat) : Int)*q))
      (decide ((h + m.e)*((2^(k+249).toNat : Nat) : Int)*(q+1) ≤ w*q))

/-- The result `-y` is right at an input `x` with `v` units. -/
noncomputable def backIs (d l : Nat) (v c : Nat) : Bool :=
  edgeAt d l (2^60) c v false && edgeAt d l (2^60) (c-1) v true


/-- A sweep over inputs: the span, the side of `ln 2` and the size of `1 - e^-x`. -/
structure Direct where
  r : Sigmoid1.Span
  up : Bool
  c : Nat

/-- The magnitude of the arithmetic result, if its sign is right. -/
noncomputable def magF (up : Bool) (x : W) (f : Nat → Bool) : Bool :=
  outcomeF x fun y => cond up (Nat.blt y.toNat (2^31)) (Nat.ble (2^31) y.toNat) && f (y.toNat % 2^31)


/-- The absolute error of the result in the `i`-th binade of inputs below 1/4, in units of `2^-48`. -/
def lossOf (i : Nat) : Nat := cond (Nat.beq i 0) 1356 (cond (Nat.ble i 99) (9*(127-i) + 6) (8*(128-i) + 6 +
  cond (Nat.ble i 118) 5 ([12, 65, 488, 304, 160].getD (i-119) 0)))

end AsIf.Invsoftplus
