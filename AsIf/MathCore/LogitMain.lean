import AsIf.MathCore.LogitWalk

/-! The branches of the C function `as_if_logitf_cr`, and `log(x/(1-x))` as a maker. -/

namespace AsIf.Logit
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open AsIf.Sweep (forceNat forceNat_eq)
open Invsoftplus (logPart logPartF logPartF_eq lnF lnF_eq log1p_eq)

/-- The unrounded result below `2^-50`, below 1/4, next to 1/2, and in between. -/
def first (x : W) : DF := asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩
def low (x : W) : DF := asif_df_add (first x) ⟨fneg (logPart ⟨fneg x, 0x00000000#32⟩).hi, fneg (logPart ⟨fneg x, 0x00000000#32⟩).lo⟩

/-- `2x - 1`. -/
def double (x : W) : W := fmaf 0x40000000#32 x (fneg 0x3f800000#32)

/-- `1/7 + t/9 + t^2/11` in single precision, for `t` the square of the argument. -/
def tail (t : W) : W := fmaf t (fmaf t (fdiv 0x3f800000#32 0x41300000#32) (fdiv 0x3f800000#32 0x41100000#32)) (fdiv 0x3f800000#32 0x40e00000#32)

/-- `artanh(t)/t = 1 + t^2/3 + t^4/5 + ...`. -/
def series (t : W) : DF :=
  let t2 : DF := asif_df_2prod t t
  let p : DF := asif_df_add ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ (asif_df_mul_f t2 (tail t2.hi))
  let p : DF := asif_df_add ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ (asif_df_mul p t2)
  asif_df_add_f (asif_df_mul p t2) 0x3f800000#32

def near (x : W) : DF := asif_df_mul_f (series (double x)) (fmul 0x40000000#32 (double x))
def ratio (x : W) : DF := asif_df_div ⟨x, 0x00000000#32⟩ (asif_df_2sum 0x3f800000#32 (fneg x))
def far (x : W) : DF := asif_lgamma_log_df_pos (ratio x)

def pair (x : W) : DF := cond (BitVec.ult x 0x3e800000#32) (cond (BitVec.ult x 0x26800000#32) (first x) (low x))
  (cond (flt (fabsf (double x)) 0x3d800000#32) (near x) (far x))
def outcome (x : W) : W := fadd (pair x).hi (pair x).lo

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOGIT.map fun l => at1 l 0#32

/-- The result below 1/2. `o` is the result of the arithmetic, and `flip` changes the sign. -/
def core (x flip o : W) : W :=
  cond ((((ASIF_BLOOM1_LOGIT >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOGIT >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 k)) 0#32)
        (some ((at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 k)) 1#32) ^^^ flip)) none) 34 with
      | some r => r
      | none => o ^^^ flip) (o ^^^ flip)

/-- The function of `x`. `o` and `p` are the results of the arithmetic for `x` and for `1 - x`. -/
def body (x o p : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0xff800000#32 <|
  cond (((x &&& 0x80000000#32) != 0#32) || (BitVec.ult 0x3f800000#32 x)) 0x7fc00000#32 <|
  cond (x == 0x3f800000#32) 0x7f800000#32 <|
  cond (x == 0x3f000000#32) 0x00000000#32 <|
  cond (BitVec.ult 0x3f000000#32 x) (core (fsub 0x3f800000#32 x) 0x80000000#32 p) (core x 0#32 o)

theorem unfolded (x : W) : as_if_logitf_cr x = body x (outcome x) (outcome (fsub 0x3f800000#32 x)) := by
  unfold as_if_logitf_cr body
  dsimp only
  have go (x flip : W) : core x flip (outcome x) = core x flip
      (let res : DF := cond (BitVec.ult x 0x3e800000#32)
        (cond (BitVec.ult x 0x26800000#32) (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
          (asif_df_add (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
            (DF.mk (fneg (asif_lgamma_log1p_df (DF.mk (fneg x) 0x00000000#32)).hi) (fneg (asif_lgamma_log1p_df (DF.mk (fneg x) 0x00000000#32)).lo))))
        (cond (flt (fabsf (double x)) 0x3d800000#32) (near x) (far x))
      fadd res.hi res.lo) := by
    rw [log1p_eq]; rfl
  cases BitVec.ult 0x3f000000#32 x
  · simp only [cond_f]
    rw [go]
    unfold core near far ratio series tail double
    dsimp only
    cases BitVec.ult x 0x3e800000#32 <;> cases BitVec.ult x 0x26800000#32 <;> simp only [cond_t, cond_f] <;> rfl
  · simp only [cond_t]
    rw [go]
    generalize fsub 0x3f800000#32 x = x
    unfold core near far ratio series tail double
    dsimp only
    cases BitVec.ult x 0x3e800000#32 <;> cases BitVec.ult x 0x26800000#32 <;> simp only [cond_t, cond_f] <;> rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (o p : W) : body x o p = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (o p : W) : body x o p = 0xff800000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

theorem sign_bit (x : W) : ((x &&& 0x80000000#32) != 0#32) = decide (2^31 ≤ x.toNat) := sign_test x

theorem above_no {x c : W} (h : x.toNat ≤ c.toNat) : BitVec.ult c x = false := decide_eq_false (Nat.not_lt.mpr h)
theorem above_yes {x c : W} (h : c.toNat < x.toNat) : BitVec.ult c x = true := decide_eq_true h
theorem word_ne {x c : W} (h : x.toNat ≠ c.toNat) : (x == c) = false := by
  rw [beq_eq_false_iff_ne]; intro e; exact h (by rw [e])

theorem of_outside {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 ≤ 0x7f800000) (out : 2^31 ≤ x.toNat ∨ 0x3f800000 < x.toNat)
    (o p : W) : body x o p = 0x7fc00000#32 := by
  have t : (((x &&& 0x80000000#32) != 0#32) || (BitVec.ult 0x3f800000#32 x)) = true := by
    rw [sign_bit]
    rcases out with e | e
    · rw [decide_eq_true e, Bool.true_or]
    · rw [above_yes (show (0x3f800000#32 : W).toNat < x.toNat from e), Bool.or_true]
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, t, cond_t]

theorem inside {x : W} (h0 : 0 < x.toNat) (h : x.toNat < 0x3f800000) (o p : W) : body x o p =
    cond (x == 0x3f000000#32) 0x00000000#32
      (cond (BitVec.ult 0x3f000000#32 x) (core (fsub 0x3f800000#32 x) 0x80000000#32 p) (core x 0#32 o)) := by
  have t : (((x &&& 0x80000000#32) != 0#32) || (BitVec.ult 0x3f800000#32 x)) = false := by
    rw [sign_bit, decide_eq_false (by omega), Bool.false_or]
    exact above_no (x := x) (c := 0x3f800000#32) (show x.toNat ≤ 0x3f800000 from Nat.le_of_lt h)
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, t, cond_f,
    word_ne (x := x) (c := 0x3f800000#32) (show x.toNat ≠ 0x3f800000 from by omega), cond_f]

theorem of_half (o p : W) : body 0x3f000000#32 o p = 0x00000000#32 := by
  rw [inside (by decide) (by decide), beq_self_eq_true, cond_t]

theorem of_low {x : W} (h0 : 0 < x.toNat) (h : x.toNat < 0x3f000000) (o p : W) : body x o p = core x 0#32 o := by
  rw [inside h0 (by omega), word_ne (x := x) (c := 0x3f000000#32) (show x.toNat ≠ 0x3f000000 from by omega), cond_f,
    above_no (x := x) (c := 0x3f000000#32) (show x.toNat ≤ 0x3f000000 from Nat.le_of_lt h), cond_f]

theorem of_high {x : W} (h0 : 0x3f000000 < x.toNat) (h : x.toNat < 0x3f800000) (o p : W) :
    body x o p = core (fsub 0x3f800000#32 x) 0x80000000#32 p := by
  rw [inside (by omega) h, word_ne (x := x) (c := 0x3f000000#32) (show x.toNat ≠ 0x3f000000 from by omega), cond_f,
    above_yes (x := x) (c := 0x3f000000#32) (show 0x3f000000 < x.toNat from h0), cond_t]

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (soft : x ∉ hardWords) (flip o : W) : core x flip o = o ^^^ flip := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 k)) 0#32)
      (some ((at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 k)) 1#32) ^^^ flip)) none) 34 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 34).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [core, none]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def lowF (x : W) (f : DF → Bool) : Bool :=
  forceWord (fneg x) fun n => logPartF ⟨n, 0x00000000#32⟩ fun v => dfNegF v fun v => lnF ⟨x, 0x00000000#32⟩ fun u => dfAddF u v f

theorem lowF_eq (x : W) (f : DF → Bool) : lowF x f = f (low x) := by
  simp only [lowF, forceWord_eq, logPartF_eq, dfNegF_eq, lnF_eq, dfAddF_eq]
  rfl

noncomputable def tailF (t : W) (f : W → Bool) : Bool :=
  fmaF t 0x3dba2e8c#32 0x3de38e39#32 fun p => fmaF t p 0x3e124925#32 f

theorem tailF_eq (t : W) (f : W → Bool) : tailF t f = f (tail t) := by
  unfold tailF tail
  rw [fmaF_eq, fmaF_eq, show fdiv 0x3f800000#32 0x41300000#32 = 0x3dba2e8c#32 by decide +kernel,
    show fdiv 0x3f800000#32 0x41100000#32 = 0x3de38e39#32 by decide +kernel,
    show fdiv 0x3f800000#32 0x40e00000#32 = 0x3e124925#32 by decide +kernel]

noncomputable def nearF (t : W) (f : DF → Bool) : Bool :=
  twoProdF t t fun t2 => tailF t2.hi fun q => dfMulWordF t2 q fun p => dfAddF ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ p fun p =>
  dfMulF p t2 fun p => dfAddF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p fun p => dfMulF p t2 fun p => dfAddWordF p 0x3f800000#32 fun p =>
  mulF 0x40000000#32 t fun u => dfMulWordF p u f

theorem nearF_eq (x : W) (f : DF → Bool) : nearF (double x) f = f (near x) := by
  simp only [nearF, twoProdF_eq, tailF_eq, dfMulWordF_eq, dfAddF_eq, dfMulF_eq, dfAddWordF_eq, mulF_eq]
  rfl

noncomputable def farF (x : W) (f : DF → Bool) : Bool :=
  forceWord (fneg x) fun n => twoSumF 0x3f800000#32 n fun d => dfDivF ⟨x, 0x00000000#32⟩ d fun q => lnF q f

theorem farF_eq (x : W) (f : DF → Bool) : farF x f = f (far x) := by
  simp only [farF, forceWord_eq, twoSumF_eq, dfDivF_eq, lnF_eq]
  rfl

noncomputable def pairF (x : W) (f : DF → Bool) : Bool := cond (BitVec.ult x 0x3e800000#32)
  (cond (BitVec.ult x 0x26800000#32) (lnF ⟨x, 0x00000000#32⟩ f) (lowF x f))
  (fmaF 0x40000000#32 x (fneg 0x3f800000#32) fun t => cond (flt (fabsf t) 0x3d800000#32) (nearF t f) (farF x f))

theorem pairF_eq (x : W) (f : DF → Bool) : pairF x f = f (pair x) := by
  unfold pairF pair
  rw [fmaF_eq, lnF_eq, lowF_eq, farF_eq, show fmaf 0x40000000#32 x (fneg 0x3f800000#32) = double x from rfl, nearF_eq]
  cases BitVec.ult x 0x3e800000#32 <;> cases BitVec.ult x 0x26800000#32 <;> cases flt (fabsf (double x)) 0x3d800000#32 <;> rfl

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool := pairF x fun r => addF r.hi r.lo f

theorem outcomeF_eq (x : W) (f : W → Bool) : outcomeF x f = f (outcome x) := by
  rw [outcomeF, pairF_eq, addF_eq]
  rfl

/-- The magnitude of the arithmetic result, if it is negative. -/
noncomputable def magF (x : W) (f : Nat → Bool) : Bool := outcomeF x fun y => Nat.ble (2^31) y.toNat && f (y.toNat % 2^31)

/-! The real functions, as makers. -/

/-- `-log(x/(1-x))` for `0 < x < 1/2`. `c` tells the logarithm the size of the quotient. -/
noncomputable def oddsAt (n l c : Nat) : Make := fun R z f =>
  Near.sub (const ((2^100 : Nat) : Int)) (argumentAt z) fun u => Near.div R n (argumentAt z) u fun q =>
  Softplus.log R n l c q fun L => Near.hold ⟨scaleP (-1) L.p, L.e⟩ fun L => f L 0

/-- `oddsAt` with one coefficient, for a single input. -/
noncomputable def oddsOne (c : Nat) : Make := oddsAt 1 14 c

/-- The error in the `i`-th binade of inputs below 1/4. -/
def lossOf (i : Nat) : Nat := cond (Nat.beq i 0) 1132 (cond (Nat.ble i 75) (8*(127-i) + 7) (10*(127-i) + cond (Nat.ble i 119) 8 30))

/-- The inverse of the function is the sigmoid. -/
noncomputable def job : Job := ⟨fun n d _ => sigmoidAt n d, hardWords, outcomeF, lossOf⟩

/-- Inputs `s/2^25` from 1/4 on. `c` tells the logarithm the size of the quotient. -/
structure Direct where
  r : Sigmoid1.Span
  c : Nat

/-- The separation exceeds the error of the arithmetic: `35.7*2^-48` before `|2x-1| = 1/16`, where the value is at least
`2*(1-2x)`, and a part `4*2^-48` of the value after it. -/
def Direct.fits (d : Direct) : Bool :=
  d.r.sound && Nat.beq d.r.g 25 && decide (8388608 ≤ d.r.lo) && cond (decide (15728641 ≤ d.r.lo))
    (Nat.ble (4*2^32) d.r.rel && decide (d.r.hi ≤ 16775168))
    (decide (d.r.hi ≤ 15728641) && decide (357*2^57 ≤ 20*(d.r.rel : Int)*(2^25 - 2*(d.r.hi - 1))))

/-- The entry of the table, if there is one. -/
def found (x flip : W) : Option W :=
  cond ((((ASIF_BLOOM1_LOGIT >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOGIT >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (search (fun k => cond (x == at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 k)) 0#32)
        (some ((at1 (at2 ASIF_HARD_LOGIT (BitVec.ofNat 32 k)) 1#32) ^^^ flip)) none) 34) none

theorem of_found {x flip r : W} (h : found x flip = some r) (o : W) : core x flip o = r := by
  unfold found at h
  unfold core
  generalize ((((ASIF_BLOOM1_LOGIT >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOGIT >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64) = b at *
  cases b
  · cases h
  · rw [cond_t] at h ⊢
    rw [h]

end AsIf.Logit
