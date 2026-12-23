import AsIf.MathCore.ErfcfPatch
import AsIf.MathCore.NormcdfMain

/-!
Patches of `Φ(-x) = T(x)` and `Φ(x) = 1 - T(x)` with an absolute bound for the errors, where `T` is a tail of the
Gaussian. The code of `as_if_normcdff_cr` for the kernel, and the places where it changes its branch.
-/

namespace AsIf.Mills
open MathCore EFT EFT.Lane Alg Packed Sweep Poly Erf
set_option exponentiation.threshold 20000

variable {α : Type}

/-- The polynomial `T` or `1 - T`, in units of `2^-U`. -/
def sideOf (neg : Bool) (U : Nat) (L : List Int) : List Int := cond neg L (plus [2^U] (scaled (-1) L))
noncomputable def sideOfI (neg : Bool) (U : Nat) (L : List Int) (f : List Int → α) : α :=
  cond neg (f L) (scaledI (-1) L fun M => forceInt (2^U) fun A => plusI [A] M f)

theorem sideOfI_eq (neg : Bool) (U : Nat) (L : List Int) (f : List Int → α) : sideOfI neg U L f = f (sideOf neg U L) := by
  cases neg
  · simp only [sideOfI, sideOf, Bool.cond_false, scaledI_eq, forceInt_eq, plusI_eq]
  · rfl

def sideScale (c i g : Nat) : Nat := tailScale g + (gaussAt c i).2
def sideLine (neg : Bool) (c K i g : Nat) : List Int := sideOf neg (sideScale c i g) (tailLine c K i g)
noncomputable def sideLineI (neg : Bool) (c K i g : Nat) (f : List Int → Nat → α) : α :=
  tailLineI c K i g fun L => forceNat (tailScale g + (gaussAt c i).2) fun U => sideOfI neg U L fun L => f L U

theorem sideLineI_eq (neg : Bool) (c K i g : Nat) (f : List Int → Nat → α) :
    sideLineI neg c K i g f = f (sideLine neg c K i g) (sideScale c i g) := by
  simp only [sideLineI, tailLineI_eq, forceNat_eq, sideOfI_eq, sideLine, sideScale]

/-- The errors take up to `slope*x + flat` units of `2^-60`. -/
noncomputable def Patch.sideClear (ok : Test) (neg : Bool) (c K slope flat g : Nat) (p : Patch) : Bool :=
  Nat.ble (p.i*2^(g-5)) (p.first+2^(g-5)) && Nat.ble p.last ((p.i+1)*2^(g-5)) && chain p.last p.pieces p.first &&
  sideLineI neg c K p.i g fun L U => p.pieces.all fun u => Nat.beq u.g g &&
    ok L U ((p.i*2^(g-5) : Nat) : Int) 0 (slope*(u.band.lo+u.band.n) + flat*2^g) u

noncomputable def Patch.sideRuns (neg : Bool) (c K g : Nat) (hard : List W) (code : W → (W → Bool) → Bool) (p : Patch) : Bool :=
  sideLineI neg c K p.i g fun L U => forceNat (2^(tailScale g-77)) fun R => p.pieces.all fun u => u.band.skip.all fun m =>
    Nat.ble (u.band.lo+u.band.n) m || forceWord (wordOf g m) fun a => hard.contains a || code a fun y =>
      Arc.evalI L ((m:Int)-(p.i*2^(g-5) : Nat)) fun S => inside U S R y.toNat

/-- The value at `m/2^g` is between the midpoints next to `y`. -/
noncomputable def sideAt (neg : Bool) (c K i g m : Nat) (y : W) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) &&
  sideLineI neg c K i g fun L U => forceNat (2^(tailScale g-77)) fun R =>
    Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S => inside U S R y.toNat

theorem Patch.sideClear_spec {ok : Test} (sound : ok.Sound) {neg : Bool} {c K slope flat g : Nat} {p : Patch} (h : p.sideClear ok neg c K slope flat g = true) :
    p.i*2^(g-5) ≤ p.first+2^(g-5) ∧ p.last ≤ (p.i+1)*2^(g-5) ∧ chain p.last p.pieces p.first = true ∧
    ∀ u ∈ p.pieces, u.g = g ∧ u.Fine (sideLine neg c K p.i g) (sideScale c p.i g) ((p.i*2^(g-5) : Nat) : Int) 0
      (slope*(u.band.lo+u.band.n) + flat*2^g) := by
  simp only [Patch.sideClear, sideLineI_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun u hu => ⟨(h.2 u hu).1, sound (h.2 u hu).2⟩⟩

theorem Patch.sideRuns_spec {neg : Bool} {c K g : Nat} {hard : List W} {code : W → (W → Bool) → Bool} {p : Patch}
    (h : p.sideRuns neg c K g hard code = true) {u : Piece} (hu : u ∈ p.pieces) {m : Nat} (hm : m ∈ u.band.skip)
    (lt : m < u.band.lo+u.band.n) (soft : wordOf g m ∉ hard) :
    code (wordOf g m) (fun y => inside (sideScale c p.i g) (eval (sideLine neg c K p.i g) ((m:Int)-(p.i*2^(g-5) : Nat)))
      (2^(tailScale g-77) : Nat) y.toNat) = true := by
  simp only [Patch.sideRuns, sideLineI_eq, forceNat_eq, forceWord_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, List.contains_iff_mem] at h
  rcases h u hu m hm with le | h | h
  · omega
  · exact absurd h soft
  · exact h

theorem sideAt_spec {neg : Bool} {c K i g m : Nat} {y : W} (h : sideAt neg c K i g m y = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧
    inside (sideScale c i g) (eval (sideLine neg c K i g) ((m:Int)-(i*2^(g-5) : Nat))) (2^(tailScale g-77) : Nat) y.toNat = true := by
  simp only [sideAt, sideLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem sideLine_length (neg : Bool) (c K i g : Nat) : (sideLine neg c K i g).length ≤ 28 := by
  have h : (tailLine c K i g).length = 28 := by
    rw [tailLine, show ∀ g n l, (Arc.lineFrom g n l).length = l.length from fun g n l => by
      induction l generalizing n with
      | nil => rfl
      | cons a l ih => rw [Arc.lineFrom, List.length_cons, ih, List.length_cons], scaled_length, tailPoly_length]
  unfold sideLine sideOf
  cases neg
  · generalize tailLine c K i g = L at *
    cases L with
    | nil => cases h
    | cons a l => rw [Bool.cond_false, scaled, plus, plus, List.length_cons, scaled_length, ← List.length_cons (a := a), h]; exact Nat.le_refl _
  · rw [Bool.cond_true, h]; exact Nat.le_refl _

end AsIf.Mills

namespace AsIf.Ncdf
open MathCore EFT.Lane Alg Erf Mills Grid Sweep
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### The code for the kernel -/

noncomputable def halveF (neg : Bool) (r : DF) (k : DF → α) : α :=
  forceWord (cond neg 0xbf000000#32 0x3f000000#32) fun c => mulF c r.hi fun h => mulF c r.lo fun l => k ⟨h, l⟩
noncomputable def aroundF (h : DF) (k : W → Bool) : Bool := twoSumF 0x3f000000#32 h.hi fun s => Hyp.rtoF s.hi s.lo h.lo k

theorem halveF_eq (neg : Bool) (r : DF) (k : DF → α) : halveF neg r k = k (halve neg r) := by
  have : fneg 0x3f000000#32 = 0xbf000000#32 := by decide +kernel
  cases neg <;> simp only [halveF, forceWord_eq, mulF_eq, halve, Bool.cond_true, Bool.cond_false, this]
theorem aroundF_eq (h : DF) (k : W → Bool) : aroundF h k = k (around h) := by
  simp only [aroundF, twoSumF_eq, Hyp.rtoF_eq, around]

/-- `main`, one branch after the other. -/
noncomputable def mainF (neg : Bool) (a : W) (k : W → Bool) : Bool :=
  dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun t =>
  cond (flt t.hi 0x3f000000#32)
    (dfMulF t t fun q => hornerF (fun p k => dfMulF p q k) headT fun p => dfMulF p t fun r => halveF neg r fun h => aroundF h k)
  (cond (!neg || flt t.hi 0x3fc00000#32)
    (cond (fle 0x40800000#32 t.hi) (k 0x3f800000#32)
      (forceNat (segNo t.hi).toNat fun s => Nat.ble s 6 && forceWord (fneg (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) fun c =>
        dfAddWordF t c fun u => hornerF (fun p k => dfMulF p u k) (segT s) fun p => halveF neg p fun h => aroundF h k))
  (dfAddWordF t 0x40000000#32 fun s => dfDivF (DF.mk 0x3f800000#32 0x00000000#32) s fun w => negF 0x3e400000#32 fun c =>
    dfAddWordF w c fun u => hornerF (fun p k => dfMulF p u k) tailT fun p => dfDivF p t fun v =>
    twoProdF a a fun q => halveF true q fun q => expF q fun n h l => decide (-200 ≤ n) && decide (n ≤ 200) &&
      dfMulF v ⟨h, l⟩ fun r => Hyp.scaleF r.hi r.lo (n-1) k))

theorem rowErf_eq {s : Nat} (h : s ≤ 6) (u : DF) :
    rowErf (BitVec.ofNat 32 s) u = horner (fun p => asif_df_mul p u) (segT s) := by
  match s, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_mc_rto_add3 toInt flt fle

theorem mainF_sound {neg : Bool} {a : W} {k : W → Bool} (h : mainF neg a k = true) : k (main neg a) = true := by
  unfold mainF at h
  rw [dfMulWordF_eq, show asif_df_mul_f (DF.mk 0x3f3504f3#32 0x324fe77a#32) a = arg a from rfl] at h
  unfold main
  revert h
  cases flt (arg a).hi 0x3f000000#32 with
  | true =>
    intro h
    simp only [Bool.cond_true, dfMulF_eq, halveF_eq, aroundF_eq,
      hornerF_eq (f := fun p k => k (asif_df_mul p (asif_df_mul (arg a) (arg a)))) (g := fun p => asif_df_mul p (asif_df_mul (arg a) (arg a)))
        fun _ _ => rfl] at h
    rw [Bool.cond_true, headErf]
    exact h
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases !neg || flt (arg a).hi 0x3fc00000#32 with
    | true =>
      rw [Bool.cond_true, Bool.cond_true]
      cases fle 0x40800000#32 (arg a).hi with
      | true => exact fun h => h
      | false =>
        intro h
        rw [Bool.cond_false, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
        obtain ⟨s6, h⟩ := h
        rw [Bool.cond_false, segErf]
        have e : segNo (arg a).hi = BitVec.ofNat 32 (segNo (arg a).hi).toNat := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (segNo (arg a).hi).isLt).symm
        generalize (segNo (arg a).hi).toNat = s at *
        rw [e, rowErf_eq s6]
        simp only [forceWord_eq, dfAddWordF_eq, halveF_eq, aroundF_eq,
          hornerF_eq (g := fun p => asif_df_mul p (asif_df_add_f (arg a) (fneg (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)))))
            fun p k => dfMulF_eq p _ k] at h
        exact h
    | false =>
      intro h
      simp only [Bool.cond_false, dfDivF_eq, negF_eq, dfAddWordF_eq, twoProdF_eq, halveF_eq,
        hornerF_eq (g := fun p => asif_df_mul p (asif_df_add_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32)
          (asif_df_add_f (arg a) 0x40000000#32)) (fneg 0x3e400000#32))) fun p k => dfMulF_eq p _ k] at h
      change expF (halfSq a) _ = true at h
      have h := expF_sound h
      simp only [dfMulF_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨n0, n1⟩, h⟩ := h
      rw [Bool.cond_false, tailOut]
      unfold tailProd tailRatio tailArg
      refine Hyp.scaleF_sound (k := (asif_exp_df_scaled (halfSq a)).2 - 1#32) ?_
      have e : ((asif_exp_df_scaled (halfSq a)).2 - 1#32).toInt = (asif_exp_df_scaled (halfSq a)).2.toInt - 1 := by
        rw [BitVec.toInt_sub, show (1#32 : W).toInt = 1 by decide, Int.bmod_def]; omega
      rw [e]
      exact h

/-! ### Where the branches change -/

/-- The first input whose quotient by `√2` is rounded to at least `k/2`. -/
def crossWord (k : Nat) : Nat :=
  [0, 0x3f3504f3, 0x3fb504f3, 0x4007c3b7, 0x403504f3, 0x40624630, 0x4087c3b7, 0x409e6455, 0x40b504f3].getD k 0
/-- The inputs whose quotient is below `k/2` but rounded to it. -/
def specials : List Nat := [0x3f3504f3, 0x3fb504f3, 0x403504f3, 0x40624630]
/-- The word `k/2`. -/
def halfWord (k : Nat) : W :=
  [0#32, 0x3f000000#32, 0x3f800000#32, 0x3fc00000#32, 0x40000000#32, 0x40200000#32, 0x40400000#32, 0x40600000#32, 0x40800000#32].getD k 0#32

/-- The same comparisons, with the fast product. -/
theorem cross_fast : ((List.range 8).all fun k => (List.range 8).all fun i => forceWord (BitVec.ofNat 32 (crossWord (k+1) + i - 4)) fun a =>
    dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun t => flt t.hi (halfWord (k+1)) == decide (i < 4)) = true := by decide +kernel

theorem cross_near : ∀ k < 8, ∀ i < 8,
    flt (arg (BitVec.ofNat 32 (crossWord (k+1) + i - 4))).hi (halfWord (k+1)) = decide (i < 4) := by
  intro k hk i hi
  have h := List.all_eq_true.mp (List.all_eq_true.mp cross_fast k (List.mem_range.mpr hk)) i (List.mem_range.mpr hi)
  rw [forceWord_eq, dfMulWordF_eq, beq_iff_eq] at h
  rw [arg]
  exact h
theorem half_words : ∀ k < 8, finite (halfWord (k+1)) ∧ val (halfWord (k+1)) = ((k+1)*2^148 : Nat) := by
  unfold finite; decide +kernel
/-- Farther away the bound for the low word is enough. -/
theorem cross_far : ∀ k < 8, 2*(value F.n (crossWord (k+1) - 5)*(2^24+3))^2 < ((k+1)*2^149*2^24)^2 ∧
    ((k+1)*2^149*2^24)^2 < 2*(value F.n (crossWord (k+1) + 4)*(2^24-3))^2 := by decide +kernel
/-- The exact quotients. -/
theorem cross_exact : ∀ k < 8, 2*(value F.n (crossWord (k+1) - 1)*(2^40+1))^2 ≤ ((k+1)*2^149*2^40)^2 ∧
    ((k+1)*2^149*2^40)^2 ≤ 2*(value F.n (crossWord (k+1) + 1)*(2^40-1))^2 ∧
    (crossWord (k+1) ∈ specials ∨ k = 7 ∨ ((k+1)*2^149*2^40)^2 ≤ 2*(value F.n (crossWord (k+1))*(2^40-1))^2) := by decide +kernel

/-! ### The errors of Horner's scheme -/

/-- Relative errors of a product with the argument, in units of `2^-48`. -/
def segRel (s : Nat) : Rat := 49/8 + 81/10*((s+2)/2)
def segErr2 : List Nat := [27134, 21548, 15555, 13001, 12430, 12358, 12353]

theorem head_reach2 : (reach (251/1000) (49/4) headT).1 = true ∧ (reach (251/1000) (49/4) headT).2.1 ≤ 12304/10000 ∧
    1 ≤ (reach (251/1000) (49/4) headT).2.1 ∧ (reach (251/1000) (49/4) headT).2.2 ≤ 22075/2^60 := by decide +kernel
theorem seg_reach2 : ∀ s ≤ 6, (reach (251/1000) (segRel s) (segT s)).1 = true ∧ (reach (251/1000) (segRel s) (segT s)).2.1 ≤ 2 ∧
    (reach (251/1000) (segRel s) (segT s)).2.2 ≤ (segErr2.getD s 0 : Nat)/2^60 := by decide +kernel

/-! ### The table -/

/-- The magnitudes of the inputs of the table. All of them are negative. -/
def hardAbs (neg : Bool) : List W := cond neg (ASIF_HARD_NORMCDF.map fun l => at1 l 0#32 ^^^ 0x80000000#32) []

end AsIf.Ncdf
