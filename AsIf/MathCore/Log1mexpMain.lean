import AsIf.MathCore.LogitMain

/-! The branches of the C function `as_if_log1mexpf_cr`, and `log(1 - e^-x)` and its inverse as makers. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open AsIf.Sweep (forceNat forceNat_eq)
open Softplus (scaled)
open Invsoftplus (logPart logPartF logPartF_eq lnF lnF_eq log1p_eq)
open Logit (first Job sign_bit)

/-- `x^2/24 - x^4/2880 + x^6/181440 - x/2`. -/
def small (x : W) : DF :=
  let x2 : DF := asif_df_2prod x x
  let p : W := fmaf x2.hi (fdiv 0x3f800000#32 0x48313000#32) (fdiv (fneg 0x3f800000#32) 0x45340000#32)
  let c : DF := asif_df_add ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ (asif_df_mul_f x2 p)
  asif_df_add_f (asif_df_mul c x2) (fmul (fneg 0x3f000000#32) x)

def low (x : W) : DF := asif_df_add (first x) (small x)

/-- `e^-x`, and `-e^-x`. -/
def power (x : W) : DF := scaled (asif_exp_df_scaled ⟨fneg x, 0#32⟩).1 (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2
def minus (x : W) : DF := ⟨fneg (power x).hi, fneg (power x).lo⟩

/-- `log(1 - e^-x)` from the logarithm of the difference. -/
def middle (x : W) : DF := asif_lgamma_log_df_pos (asif_df_add_f (minus x) 0x3f800000#32)

def pair (x : W) : DF := cond (BitVec.ult x 0x26800000#32) (first x) (cond (BitVec.ult x 0x3d800000#32) (low x)
  (cond (flt x 0x3f400000#32) (middle x) (logPart (minus x))))
def outcome (x : W) : W := fadd (pair x).hi (pair x).lo

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG1MEXP.map fun l => at1 l 0#32

/-- The function of `x`. `o` is the result of the arithmetic, `p` the one of the exponential. -/
def body (x o p : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0xff800000#32 <|
  cond ((x &&& 0x80000000#32) != 0#32) 0x7fc00000#32 <|
  cond (BitVec.ule 0x42d00000#32 x) 0x80000000#32 <|
  cond (BitVec.ule 0x42180000#32 x) p <|
  cond ((((ASIF_BLOOM1_LOG1MEXP >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOG1MEXP >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 k)) 1#32)) none) 41 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_log1mexpf_cr x = body x (outcome x) (fneg (as_if_expf_cr (fneg x))) := by
  unfold as_if_log1mexpf_cr body outcome pair low small middle minus power scaled scaleWord first
  dsimp only
  generalize asif_exp_df_scaled ⟨fneg x, 0#32⟩ = u
  obtain ⟨a, k⟩ := u
  dsimp only
  rw [log1p_eq]
  cases BitVec.ult x 0x3d800000#32 <;> cases BitVec.ult x 0x26800000#32 <;> cases flt x 0x3f400000#32 <;>
    simp only [cond_t, cond_f] <;> rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (o p : W) : body x o p = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (o p : W) : body x o p = 0xff800000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

theorem of_negative {x : W} (h0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 ≤ 0x7f800000) (neg : 2^31 ≤ x.toNat) (o p : W) :
    body x o p = 0x7fc00000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, sign_bit,
    decide_eq_true neg, cond_t]

theorem least_test (x c : W) : BitVec.ule c x = decide (c.toNat ≤ x.toNat) := rfl

theorem inside {x : W} (h0 : 0 < x.toNat) (h : x.toNat ≤ 0x7f800000) (o p : W) : body x o p =
    cond (decide (0x42d00000 ≤ x.toNat)) 0x80000000#32 (cond (decide (0x42180000 ≤ x.toNat)) p
      (cond ((((ASIF_BLOOM1_LOG1MEXP >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_LOG1MEXP >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
        (match search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 k)) 0#32)
            (some (at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 k)) 1#32)) none) 41 with
          | some r => r
          | none => o) o)) := by
  have t : ((x &&& 0x80000000#32) != 0#32) = false := by rw [sign_bit, decide_eq_false (by omega)]
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, t, cond_f, least_test, least_test]
  rfl

theorem of_huge {x : W} (h0 : 0x42d00000 ≤ x.toNat) (h : x.toNat ≤ 0x7f800000) (o p : W) : body x o p = 0x80000000#32 := by
  rw [inside (by omega) h, decide_eq_true h0, cond_t]

theorem of_large {x : W} (h0 : 0x42180000 ≤ x.toNat) (h : x.toNat < 0x42d00000) (o p : W) : body x o p = p := by
  rw [inside (by omega) (by omega), decide_eq_false (by omega), cond_f, decide_eq_true h0, cond_t]

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h0 : 0 < x.toNat) (h : x.toNat < 0x42180000) (soft : x ∉ hardWords) (o p : W) : body x o p = o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 k)) 1#32)) none) 41 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 41).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_LOG1MEXP (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [inside h0 (by omega), decide_eq_false (by omega), cond_f, decide_eq_false (by omega), cond_f, none]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def smallF (x : W) (f : DF → Bool) : Bool :=
  twoProdF x x fun x2 => fmaF x2.hi 0x36b8ef1d#32 0xb9b60b61#32 fun p => dfMulWordF x2 p fun m =>
  dfAddF ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ m fun c => dfMulF c x2 fun c => mulF 0xbf000000#32 x fun h => dfAddWordF c h f

theorem smallF_eq (x : W) (f : DF → Bool) : smallF x f = f (small x) := by
  simp only [smallF, twoProdF_eq, fmaF_eq, dfMulWordF_eq, dfAddF_eq, dfMulF_eq, mulF_eq, dfAddWordF_eq]
  unfold small
  rw [show fdiv 0x3f800000#32 0x48313000#32 = 0x36b8ef1d#32 by decide +kernel,
    show fdiv (fneg 0x3f800000#32) 0x45340000#32 = 0xb9b60b61#32 by decide +kernel, show fneg 0x3f000000#32 = 0xbf000000#32 by decide]

noncomputable def lowF (x : W) (f : DF → Bool) : Bool := smallF x fun s => lnF ⟨x, 0x00000000#32⟩ fun l => dfAddF l s f

theorem lowF_eq (x : W) (f : DF → Bool) : lowF x f = f (low x) := by
  simp only [lowF, smallF_eq, lnF_eq, dfAddF_eq]
  rfl

noncomputable def minusF (x : W) (f : DF → Bool) : Bool :=
  forceWord (fneg x) fun n => AsIf.Exp.argFast n fun a b => AsIf.Exp.powerFast a b fun m h l => forceInt (m/64) fun k =>
  forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b => dfNegF ⟨a, b⟩ f

theorem minusF_sound {x : W} {f : DF → Bool} (h : minusF x f = true) : f (minus x) = true := by
  rw [minusF, forceWord_eq, AsIf.Exp.argFast_eq] at h
  obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
  rw [forceInt_eq, forceWord_eq, mulF_eq, mulF_eq, dfNegF_eq, ← e, BitVec.ofInt_toInt] at ok
  unfold minus power scaled
  rw [AsIf.Exp.core_eq]
  exact ok

noncomputable def pairF (x : W) (f : DF → Bool) : Bool := cond (BitVec.ult x 0x26800000#32) (lnF ⟨x, 0x00000000#32⟩ f)
  (cond (BitVec.ult x 0x3d800000#32) (lowF x f)
    (minusF x fun t => cond (flt x 0x3f400000#32) (dfAddWordF t 0x3f800000#32 fun y => lnF y f) (logPartF t f)))

theorem pairF_sound {x : W} {f : DF → Bool} (h : pairF x f = true) : f (pair x) = true := by
  unfold pairF at h
  unfold pair
  cases c : BitVec.ult x 0x26800000#32
  · rw [c, cond_f] at h
    rw [cond_f]
    cases d : BitVec.ult x 0x3d800000#32
    · rw [d, cond_f] at h
      rw [cond_f]
      have h := minusF_sound h
      rw [dfAddWordF_eq, lnF_eq, logPartF_eq] at h
      cases d : flt x 0x3f400000#32
      · rwa [d, cond_f] at h
      · rwa [d, cond_t] at h
    · rwa [d, cond_t, lowF_eq] at h
  · rwa [c, cond_t, lnF_eq] at h

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool := pairF x fun r => addF r.hi r.lo f

theorem outcomeF_sound {x : W} {f : W → Bool} (h : outcomeF x f = true) : f (outcome x) = true := by
  have h := pairF_sound h
  rwa [addF_eq] at h

/-- The magnitude of the arithmetic result, if it is negative. -/
noncomputable def magF (x : W) (f : Nat → Bool) : Bool := outcomeF x fun y => Nat.ble (2^31) y.toNat && f (y.toNat % 2^31)

/-! The real functions, as makers. -/

/-- `-log(1 - e^t)`: for `e^t < 2^-4` as `e^t` times the series in `-e^t`, relative to the power of 2 in `e^t`. `c` tells the logarithm
the size of `1 - e^t`. -/
noncomputable def lessNear (n d l c : Nat) (R : Nat) (t : Near) (f : Near → Int → Bool) : Bool :=
  Near.exp R n d t fun U k => decide (k ≤ 0) && Near.hold (Softplus.shift k U) fun u =>
  cond (decide (k ≤ -5))
    (Near.hold ⟨scaleP (-1) u.p, u.e⟩ fun w => forceNat (norm R u.p + u.e) fun s => Nat.ble s (2^99) &&
      Softplus.logSeries R n w l fun S => U.mul R n S fun r =>
      Near.hold ⟨r.p, r.e + (s^l*(norm R U.p + U.e)*2/2^(100*l) + 1)⟩ fun r => f r k)
    (Near.sub (const ((2^100 : Nat) : Int)) u fun v => Softplus.log R n l c v fun L =>
      Near.hold ⟨scaleP (-1) L.p, L.e⟩ fun L => f L 0)

/-- The inverse of the function, which is the function itself. -/
noncomputable def lessAt (n d l : Nat) : Make := fun R z f => lessNear n d l 1 R (argumentAt z) f

/-- `-log(1 - e^-x)`. -/
noncomputable def sizeAt (n d l c : Nat) : Make := fun R z f => lessNear n d l c R ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ f

/-- `sizeAt` with one coefficient, for a single input. -/
noncomputable def sizeOne (c : Nat) : Make := sizeAt 1 12 14 c

/-- The error in the `i`-th binade of inputs below 1/4, with the factor 1.16 of the inverse. -/
def lossOf (i : Nat) : Nat := cond (Nat.beq i 0) 1313 (cond (Nat.ble i 75) (9*(127-i) + 8) (cond (Nat.ble i 121) (12*(127-i) + 2)
  (cond (Nat.beq i 122) 390 215)))

noncomputable def job : Job := ⟨lessAt, hardWords, outcomeF, lossOf⟩

/-- Inputs `s/2^g` from 1/4 on. `c` tells the logarithm the size of `1 - e^-x`. -/
structure Direct where
  r : Sigmoid1.Span
  c : Nat

/-- The error of the result up to 17/4, in units of `2^-48` of the value: `(a, b, e)` stands for `a ≤ 4x < b`. -/
def zones : List (Nat × Nat × Nat) := [(1, 2, 115), (2, 3, 95), (3, 4, 90), (4, 6, 142), (6, 8, 200), (8, 10, 310), (10, 12, 485),
  (12, 14, 780), (14, 16, 1260), (16, 17, 1630)]

/-- The separation exceeds the error of the arithmetic: as in `zones`, or `48 + 2.15*x` units from 17/4 on. -/
def Direct.fits (d : Direct) : Bool :=
  d.r.sound && Nat.ble d.r.g 25 && decide (0 < d.r.lo) &&
    (zones.any (fun z => decide ((z.1*2^d.r.g : Nat) ≤ 4*d.r.lo) && decide (4*(d.r.hi - 1) < (z.2.1*2^d.r.g : Nat)) && Nat.ble (z.2.2*2^32) d.r.rel) ||
      decide ((17*2^d.r.g : Nat) ≤ 4*d.r.lo) && decide ((960*2^d.r.g + 43*(d.r.hi - 1))*2^32 ≤ 20*(d.r.rel : Int)*2^d.r.g))

end AsIf.Log1mexp
