import AsIf.MathCore.LogitMain
import AsIf.MathCore.InvcloglogMain

/-! The branches of the C function `as_if_cloglogf_cr`, and `log(-log(1 - x))` and its inverse as makers. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open AsIf.Sweep (forceNat forceNat_eq)
open Invsoftplus (tiny logPart logPartF logPartF_eq lnF lnF_eq log1p_eq)
open Logit (Job sign_bit above_no above_yes word_ne)

/-- `log(1 - x)`, and its negative. -/
def rest (x : W) : DF := cond (BitVec.ule x 0x3f000000#32) (logPart ⟨fneg x, 0x00000000#32⟩)
  (asif_lgamma_log_df_pos ⟨fsub 0x3f800000#32 x, 0x00000000#32⟩)
def minus (x : W) : DF := ⟨fneg (rest x).hi, fneg (rest x).lo⟩

/-- The unrounded result below `2^-26`, and from there on. -/
def pair (x : W) : DF := cond (BitVec.ult x 0x32800000#32) (tiny x) (asif_lgamma_log_df_pos (minus x))
def outcome (x : W) : W := fadd (pair x).hi (pair x).lo

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_CLOGLOG.map fun l => at1 l 0#32

/-- The function of `x`. `o` is the result of the arithmetic. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0xff800000#32 <|
  cond (((x &&& 0x80000000#32) != 0#32) || (BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32))) 0x7fc00000#32 <|
  cond (x == 0x3f800000#32) 0x7f800000#32 <|
  cond (((((at1 ASIF_BLOOM1_CLOGLOG (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_CLOGLOG (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
      1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 k)) 1#32)) none) 41 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_cloglogf_cr x = body x (outcome x) := by
  unfold as_if_cloglogf_cr body outcome pair minus rest tiny
  dsimp only
  rw [log1p_eq]
  cases BitVec.ult x 0x32800000#32 <;> cases BitVec.ule x 0x3f000000#32 <;> simp only [cond_t, cond_f] <;> rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (o : W) : body x o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (o : W) : body x o = 0xff800000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

theorem one_test (x : W) : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = decide (0x3f800000 < x.toNat % 2^31) := by
  rw [BitVec.ult, AsIf.MathCore.mag_eq]; rfl

theorem of_outside {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 ≤ 0x7f800000) (out : 2^31 ≤ x.toNat ∨ 0x3f800000 < x.toNat)
    (o : W) : body x o = 0x7fc00000#32 := by
  have t : (((x &&& 0x80000000#32) != 0#32) || (BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32))) = true := by
    rw [sign_bit, one_test]
    by_cases c : 2^31 ≤ x.toNat
    · rw [decide_eq_true c, Bool.true_or]
    · rw [decide_eq_true (show 0x3f800000 < x.toNat % 2^31 by omega), Bool.or_true]
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, t, cond_t]

theorem inside {x : W} (h0 : 0 < x.toNat) (h : x.toNat ≤ 0x3f800000) (o : W) : body x o =
    cond (x == 0x3f800000#32) 0x7f800000#32
      (cond (((((at1 ASIF_BLOOM1_CLOGLOG (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
          ((at1 ASIF_BLOOM2_CLOGLOG (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
          1#32) != 0#32)
        (match search (fun k => cond (x == at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 k)) 0#32)
            (some (at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 k)) 1#32)) none) 41 with
          | some r => r
          | none => o) o) := by
  have t : (((x &&& 0x80000000#32) != 0#32) || (BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32))) = false := by
    rw [sign_bit, one_test, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, t, cond_f]

theorem of_one (o : W) : body 0x3f800000#32 o = 0x7f800000#32 := by
  rw [inside (by decide) (by decide), beq_self_eq_true, cond_t]

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h0 : 0 < x.toNat) (h : x.toNat < 0x3f800000) (soft : x ∉ hardWords) (o : W) : body x o = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 k)) 1#32)) none) 41 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 41).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_CLOGLOG (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [inside h0 (Nat.le_of_lt h), word_ne (x := x) (c := 0x3f800000#32) (show x.toNat ≠ 0x3f800000 from by omega), cond_f, none]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def restF (x : W) (f : DF → Bool) : Bool := cond (BitVec.ule x 0x3f000000#32)
  (forceWord (fneg x) fun n => logPartF ⟨n, 0x00000000#32⟩ f) (forceWord (fsub 0x3f800000#32 x) fun n => lnF ⟨n, 0x00000000#32⟩ f)

theorem restF_eq (x : W) (f : DF → Bool) : restF x f = f (rest x) := by
  unfold restF rest
  rw [forceWord_eq, forceWord_eq, logPartF_eq, lnF_eq]
  cases BitVec.ule x 0x3f000000#32 <;> simp only [cond_t, cond_f]

noncomputable def pairF (x : W) (f : DF → Bool) : Bool := cond (BitVec.ult x 0x32800000#32)
  (mulF 0x3f000000#32 x fun h => lnF ⟨x, 0x00000000#32⟩ fun r => dfAddWordF r h f) (restF x fun r => dfNegF r fun r => lnF r f)

theorem pairF_eq (x : W) (f : DF → Bool) : pairF x f = f (pair x) := by
  unfold pairF pair minus tiny
  rw [mulF_eq, lnF_eq, dfAddWordF_eq, restF_eq, dfNegF_eq, lnF_eq]
  cases BitVec.ult x 0x32800000#32 <;> simp only [cond_t, cond_f]

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool := pairF x fun r => addF r.hi r.lo f

theorem outcomeF_eq (x : W) (f : W → Bool) : outcomeF x f = f (outcome x) := by
  rw [outcomeF, pairF_eq, addF_eq]
  rfl

/-- The magnitude of the arithmetic result, if its sign is right. -/
noncomputable def magF (up : Bool) (x : W) (f : Nat → Bool) : Bool :=
  outcomeF x fun y => cond up (Nat.blt y.toNat (2^31)) (Nat.ble (2^31) y.toNat) && f (y.toNat % 2^31)

/-! The real functions, as makers. -/

/-- `|log(-log(1 - x))|` for `0 < x < 1`: positive from `1 - 1/e` on (`up`), negative below. `c` and `c'` tell the logarithms the
sizes of `1 - x` and of `-log(1 - x)` or its reciprocal, which is below 1. -/
noncomputable def sizeAt (up : Bool) (n l c c' : Nat) : Make := fun R z f =>
  Near.sub (const ((2^100 : Nat) : Int)) (argumentAt z) fun u => Softplus.log R n l c u fun L =>
  Near.hold ⟨scaleP (-1) L.p, L.e⟩ fun L =>
  let last := fun q => Softplus.log R n l c' q fun M => Near.hold ⟨scaleP (-1) M.p, M.e⟩ fun M => f M 0
  cond up (Near.div R n (const ((2^100 : Nat) : Int)) L last) (last L)

/-- `sizeAt` with one coefficient, for a single input. -/
noncomputable def sizeOne (up : Bool) (c c' : Nat) : Make := sizeAt up 1 14 c c'

/-- The error in the `i`-th binade of inputs below 1/4. -/
def lossOf (i : Nat) : Nat := cond (Nat.beq i 0) 1357 (cond (Nat.ble i 99) (9*(127-i) + 7) (cond (Nat.ble i 119) (8*(127-i) + 44)
  ([1508, 780, 412, 225].getD (i-120) 0)))

/-- The inverse of the function is `1 - e^(-e^t)`. -/
noncomputable def job : Job := ⟨Invcloglog.cloglogAt, hardWords, outcomeF, lossOf⟩

/-- Inputs `s/2^g` from 1/4 on, on one side of the zero. -/
structure Direct where
  r : Sigmoid1.Span
  up : Bool
  c : Nat
  c' : Nat

/-- The inputs `s/2^g` with `lo ≤ s < hi` lie on the given side of the zero, because `|log(-log(1-x))|` is at least `|1 - e*(1-x)|`: `low` is
this bound in units of `2^-g/10^10`. -/
def low (up : Bool) (g : Nat) (lo hi : Int) : Int :=
  cond up (10^10*2^g - 27182818286*(2^g - lo)) (27182818283*(2^g - (hi - 1)) - 10^10*2^g)

/-- The separation exceeds the error of the arithmetic: `110*2^-48`, and `71*2^-48` from 13/32 on. -/
def Direct.fits (d : Direct) : Bool :=
  d.r.sound && Nat.ble d.r.g 25 && decide (2^d.r.g ≤ 4*d.r.lo) && decide (d.r.hi ≤ 2^d.r.g) &&
  decide (cond (decide (13*2^d.r.g ≤ 32*d.r.lo)) 71 110*2^32*10^10*2^d.r.g ≤ (d.r.rel : Int)*low d.up d.r.g d.r.lo d.r.hi)

/-- Inputs `s/2^24` that are computed one by one, `lo ≤ s < hi`: next to the zero, and next to 1. -/
structure Close where
  lo : Nat
  hi : Nat
  up : Bool
  c : Nat
  c' : Nat
deriving Inhabited

noncomputable def Close.part (b : Close) (i n : Nat) : Bool :=
  pointRange (sizeOne b.up b.c b.c') hardWords (magF b.up) 24 b.lo b.hi (List.range (b.hi - b.lo)) i n

def Close.fits (b : Close) : Bool := decide (0 < low b.up 24 b.lo b.hi) && Nat.ble b.hi (2^24)

/-- The range of a block, for `coverOk`. -/
def Close.span (b : Close) : Sigmoid1.Span := ⟨24, b.lo, b.hi, 0, 0, 0, 0, 0, 0, 0, true, []⟩

end AsIf.Cloglog
