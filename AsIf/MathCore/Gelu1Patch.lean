import AsIf.MathCore.NormcdfRuns
import AsIf.MathCore.Gelu1Main
import AsIf.MathCore.ErfcxFast

/-!
Patches of `x*Φ(x)` at `x = ±m/2^g`: the polynomials of `Φ` times `m`. Around its maximum `a*Φ(-a)` is not
monotone, but all its values from 3/4 to 1 have the same exponent.
-/

namespace AsIf.Gelu
open MathCore EFT EFT.Lane Alg Packed Sweep Poly Erf Mills Ncdf
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### The polynomials -/

/-- `(o+t)*L(t)`. -/
def times (o : Nat) (L : List Int) : List Int := plus (scaled o L) (0::L)
noncomputable def timesI (o : Nat) (L : List Int) (f : List Int → α) : α := scaledI o L fun M => plusI M (0::L) f

theorem timesI_eq (o : Nat) (L : List Int) (f : List Int → α) : timesI o L f = f (times o L) := by
  simp only [timesI, scaledI_eq, plusI_eq, times]

/-- `m*Φ(±m/2^g)` in units of `2^-(sideScale+24)`. -/
def bellLine (neg : Bool) (i g : Nat) : List Int := times (i*2^(g-5)) (sideLine neg 1 rootInv i g)
noncomputable def bellLineI (neg : Bool) (i g : Nat) (f : List Int → Nat → α) : α :=
  sideLineI neg 1 rootInv i g fun L U => timesI (i*2^(g-5)) L fun L => f L U

theorem bellLineI_eq (neg : Bool) (i g : Nat) (f : List Int → Nat → α) :
    bellLineI neg i g f = f (bellLine neg i g) (sideScale 1 i g) := by
  simp only [bellLineI, sideLineI_eq, timesI_eq, bellLine]

/-- The same for the tail alone. Its scale does not grow with the exponent of the Gaussian. -/
def fallLine (i g : Nat) : List Int := times (i*2^(g-5)) (tailLine 1 rootInv i g)
noncomputable def fallLineI (i g : Nat) (f : List Int → α) : α :=
  tailLineI 1 rootInv i g fun L => timesI (i*2^(g-5)) L f

theorem fallLineI_eq (i g : Nat) (f : List Int → α) : fallLineI i g f = f (fallLine i g) := by
  simp only [fallLineI, tailLineI_eq, timesI_eq, fallLine]

theorem bell_fall (i g : Nat) : bellLine true i g = fallLine i g := rfl

/-! ### The checks -/

/-- The ends of a piece decide its exponent, or the piece is inside `[3/4, 1)`. -/
def shaped (neg : Bool) (g : Nat) (u : Piece) : Bool :=
  !neg || Nat.ble (4*u.band.last) (3*2^g) || Nat.ble g 23 ||
  (Nat.beq g 24 && Nat.ble (3*2^g) (4*u.band.lo) && Nat.beq u.j 3)

/-- The errors take up to `slope*x + flat` units of `2^-60`, times the input. -/
def bellNeed (slope flat g M : Nat) : Nat := (slope*M + flat*2^g)*M/2^24 + 1

noncomputable def bellClear (ok : Many) (neg : Bool) (slope flat g : Nat) (p : Patch) : Bool :=
  Nat.ble (2^23) p.first && Nat.ble p.last (2^24) &&
  Nat.ble (p.i*2^(g-5)) (p.first+2^(g-5)) && Nat.ble p.last ((p.i+1)*2^(g-5)) && chain p.last p.pieces p.first &&
  p.pieces.all (fun u => Nat.beq u.g g && shaped neg g u) && bellLineI neg p.i g fun L U => forceNat (U+24) fun U =>
    ok L U ((p.i*2^(g-5) : Nat) : Int) ((24:Int)-g) (2^(g-5)) (fun u _ _ => bellNeed slope flat g (u.band.lo+u.band.n)) p.pieces

/-- `x*Φ(x)` at `m/2^g` is between the midpoints next to `y`. -/
noncomputable def bellAt (neg : Bool) (i g m : Nat) (y : W) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) &&
  bellLineI neg i g fun L U => forceNat (U+g) fun T => forceNat (2^(tailScale g-53)) fun R =>
    Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S => inside T S R y.toNat

noncomputable def bellRuns (neg : Bool) (g : Nat) (hard : List W) (code : W → (W → Bool) → Bool) (p : Patch) : Bool :=
  bellLineI neg p.i g fun L U => forceNat (U+g) fun T => forceNat (2^(tailScale g-53)) fun R =>
  p.pieces.all fun u => u.band.skip.all fun m =>
    Nat.ble (u.band.lo+u.band.n) m || forceWord (wordOf g m) fun a => hard.contains a || code a fun y =>
      Arc.evalI L ((m:Int)-(p.i*2^(g-5) : Nat)) fun S => inside T S R y.toNat

/-- A relative error of `(base + 5*2^e)*2^-48`. -/
noncomputable def fallClear (ok : Many) (base g : Nat) (p : Patch) : Bool :=
  Nat.ble (2^23) p.first && Nat.ble p.last (2^24) &&
  Nat.ble p.e 7 && Nat.ble (p.last^2) (2^(p.e+1+2*g)) && Nat.ble (p.i*2^(g-5)) (p.first+2^(g-5)) &&
  Nat.ble p.last ((p.i+1)*2^(g-5)) && chain p.last p.pieces p.first && p.pieces.all (fun u => Nat.beq u.g g) &&
  fallLineI p.i g fun L => forceNat (tailScale g+24) fun U => forceNat (base+5*2^p.e) fun eps => forceNat (2^(g-5)) fun r =>
    ok L U ((p.i*2^(g-5) : Nat) : Int) ((24:Int)-g-(gaussAt 1 p.i).2) r (fun _ A _ => needOf eps U g A) p.pieces

/-- The magnitude at `m` is below `2^-150`, also with a relative error of `eps*2^-48`. -/
noncomputable def fallGone (eps i g m : Nat) : Bool :=
  Nat.ble (i*2^(g-5)) (m+2^(g-5)) && Nat.ble m ((i+1)*2^(g-5)) &&
  bellLineI true i g fun L U => forceNat (U+g+48) fun T => Arc.evalI L ((m:Int)-(i*2^(g-5) : Nat)) fun S =>
    decide ((S+(2^(tailScale g-53) : Nat))*(2^48+eps : Nat)*2^150 < ((2^T : Nat) : Int))

theorem bellClear_spec {ok : Many} (sound : ok.Sound) {neg : Bool} {slope flat g : Nat} {p : Patch} (h : bellClear ok neg slope flat g p = true) :
    2^23 ≤ p.first ∧ p.last ≤ 2^24 ∧
    p.i*2^(g-5) ≤ p.first+2^(g-5) ∧ p.last ≤ (p.i+1)*2^(g-5) ∧ chain p.last p.pieces p.first = true ∧
    ∀ u ∈ p.pieces, u.g = g ∧ shaped neg g u = true ∧ u.Fine (bellLine neg p.i g) (sideScale 1 p.i g+24)
      ((p.i*2^(g-5) : Nat) : Int) ((24:Int)-g) (bellNeed slope flat g (u.band.lo+u.band.n)) := by
  simp only [bellClear, bellLineI_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, s⟩, k⟩ := h
  exact ⟨a, b, c, d, e, fun u hu => ⟨(s u hu).1, (s u hu).2, sound k u hu⟩⟩

theorem bellAt_spec {neg : Bool} {i g m : Nat} {y : W} (h : bellAt neg i g m y = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧
    inside (sideScale 1 i g+g) (eval (bellLine neg i g) ((m:Int)-(i*2^(g-5) : Nat))) (2^(tailScale g-53) : Nat) y.toNat = true := by
  simp only [bellAt, bellLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem bellRuns_spec {neg : Bool} {g : Nat} {hard : List W} {code : W → (W → Bool) → Bool} {p : Patch}
    (h : bellRuns neg g hard code p = true) {u : Piece} (hu : u ∈ p.pieces) {m : Nat} (hm : m ∈ u.band.skip)
    (lt : m < u.band.lo+u.band.n) (soft : wordOf g m ∉ hard) :
    code (wordOf g m) (fun y => inside (sideScale 1 p.i g+g) (eval (bellLine neg p.i g) ((m:Int)-(p.i*2^(g-5) : Nat)))
      (2^(tailScale g-53) : Nat) y.toNat) = true := by
  simp only [bellRuns, bellLineI_eq, forceNat_eq, forceWord_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, List.contains_iff_mem] at h
  rcases h u hu m hm with le | h | h
  · omega
  · exact absurd h soft
  · exact h

theorem fallClear_spec {ok : Many} (sound : ok.Sound) {base g : Nat} {p : Patch} (h : fallClear ok base g p = true) :
    2^23 ≤ p.first ∧ p.last ≤ 2^24 ∧
    p.e ≤ 7 ∧ p.last^2 ≤ 2^(p.e+1+2*g) ∧ p.i*2^(g-5) ≤ p.first+2^(g-5) ∧ p.last ≤ (p.i+1)*2^(g-5) ∧
    chain p.last p.pieces p.first = true ∧ ∀ u ∈ p.pieces, u.g = g ∧
      u.Fine (fallLine p.i g) (tailScale g+24) ((p.i*2^(g-5) : Nat) : Int) ((24:Int)-g-(gaussAt 1 p.i).2)
        (needOf (base+5*2^p.e) (tailScale g+24) g (eval (fallLine p.i g) ((u.band.lo:Int)-(p.i*2^(g-5) : Nat)))) := by
  simp only [fallClear, fallLineI_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p, q⟩, a⟩, b⟩, c⟩, d⟩, e⟩, s⟩, f⟩ := h
  exact ⟨p, q, a, b, c, d, e, fun u hu => ⟨s u hu, sound f u hu⟩⟩

theorem fallGone_spec {eps i g m : Nat} (h : fallGone eps i g m = true) :
    i*2^(g-5) ≤ m+2^(g-5) ∧ m ≤ (i+1)*2^(g-5) ∧
    (eval (bellLine true i g) ((m:Int)-(i*2^(g-5) : Nat)) + (2^(tailScale g-53) : Nat))*(2^48+eps : Nat)*2^150 <
      ((2^(sideScale 1 i g+g+48) : Nat) : Int) := by
  simp only [fallGone, bellLineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ### The code for the kernel -/

noncomputable def factorF (neg : Bool) (p : DF) (k : DF → α) : α :=
  cond neg (negF p.hi fun h => negF p.lo fun l => dfAddWordF ⟨h, l⟩ 0x3f800000#32 k) (dfAddWordF p 0x3f800000#32 k)

theorem factorF_eq (neg : Bool) (p : DF) (k : DF → α) : factorF neg p k = k (factor neg p) := by
  cases neg <;> simp only [factorF, factor, Bool.cond_true, Bool.cond_false, negF_eq, dfAddWordF_eq]

/-- `main`, one branch after the other. -/
noncomputable def mainF (neg : Bool) (a : W) (k : W → Bool) : Bool :=
  dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun t => forceWord (signed neg a) fun x => mulF x 0x3f000000#32 fun q =>
  cond (BitVec.ult a 0x3f3504f3#32)
    (mulF a 0x3f000000#32 fun q' => dfMulF t t fun w => hornerF (fun p k => dfMulF p w k) headT fun p => dfMulF p t fun r =>
      dfMulWordF r q' fun d => twoSumF q d.hi fun s => Hyp.rtoF s.hi s.lo d.lo k)
  (cond (!neg || BitVec.ult a 0x4007c5db#32)
    (forceNat (segNo t.hi).toNat fun s => Nat.ble s 6 && forceWord (fneg (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) fun c =>
      dfAddWordF t c fun u => hornerF (fun p k => dfMulF p u k) (segT s) fun p => factorF neg p fun f =>
        dfMulWordF f q fun r => addF r.hi r.lo k)
  (dfAddWordF t 0x40000000#32 fun s => dfDivF (DF.mk 0x3f800000#32 0x00000000#32) s fun w => negF 0x3e400000#32 fun c =>
    dfAddWordF w c fun u => hornerF (fun p k => dfMulF p u k) tailT fun p => dfMulF (DF.mk 0x3f3504f3#32 0x324fe77a#32) p fun v =>
    twoProdF a a fun q => halveF true q fun q => expF q fun n h l => dfMulF v ⟨h, l⟩ fun r =>
      negF r.hi fun h => negF r.lo fun l => Hyp.scaleF h l n k))

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_mc_rto_add3 toInt flt fle

theorem mainF_sound {neg : Bool} {a : W} {k : W → Bool} (h : mainF neg a k = true) : k (main neg a) = true := by
  unfold mainF at h
  rw [dfMulWordF_eq, show asif_df_mul_f (DF.mk 0x3f3504f3#32 0x324fe77a#32) a = arg a from rfl, forceWord_eq, mulF_eq] at h
  unfold main
  revert h
  cases BitVec.ult a 0x3f3504f3#32 with
  | true =>
    intro h
    simp only [Bool.cond_true, mulF_eq, dfMulF_eq, dfMulWordF_eq, twoSumF_eq, Hyp.rtoF_eq,
      hornerF_eq (f := fun p k => k (asif_df_mul p (asif_df_mul (arg a) (arg a)))) (g := fun p => asif_df_mul p (asif_df_mul (arg a) (arg a)))
        fun _ _ => rfl] at h
    rw [Bool.cond_true]
    unfold headAdd headDelta headErf
    exact h
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases !neg || BitVec.ult a 0x4007c5db#32 with
    | true =>
      intro h
      rw [Bool.cond_true, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨s6, h⟩ := h
      rw [Bool.cond_true]
      unfold segProd segErf
      have e : segNo (arg a).hi = BitVec.ofNat 32 (segNo (arg a).hi).toNat := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (segNo (arg a).hi).isLt).symm
      generalize (segNo (arg a).hi).toNat = s at *
      rw [e, rowErf_eq s6]
      simp only [forceWord_eq, dfAddWordF_eq, factorF_eq, dfMulWordF_eq, addF_eq,
        hornerF_eq (g := fun p => asif_df_mul p (asif_df_add_f (arg a) (fneg (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)))))
          fun p k => dfMulF_eq p _ k] at h
      unfold last
      exact h
    | false =>
      intro h
      simp only [Bool.cond_false, dfDivF_eq, negF_eq, dfAddWordF_eq, twoProdF_eq, halveF_eq, dfMulF_eq,
        hornerF_eq (f := fun p k => k (asif_df_mul p (asif_df_add_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32)
          (asif_df_add_f (arg a) 0x40000000#32)) (fneg 0x3e400000#32))))
          (g := fun p => asif_df_mul p (asif_df_add_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32)
          (asif_df_add_f (arg a) 0x40000000#32)) (fneg 0x3e400000#32))) fun _ _ => rfl] at h
      change expF (halfSq a) _ = true at h
      have h := expF_sound h
      rw [Bool.cond_false]
      unfold negate tailAll tailQuot tailArg
      exact Hyp.scaleF_sound h

/-- The magnitude of the word. -/
noncomputable def magF (neg : Bool) (a : W) (k : W → Bool) : Bool :=
  mainF neg a fun w => forceWord (w &&& 0x7fffffff#32) k

theorem magF_sound {neg : Bool} {a : W} {k : W → Bool} (h : magF neg a k = true) :
    k (main neg a &&& 0x7fffffff#32) = true := by
  have h := mainF_sound h
  rwa [forceWord_eq] at h

/-- The inputs of the table, without their signs. All of them are negative. -/
def hardAbs (neg : Bool) : List W := cond neg (ASIF_HARD_GELU.map fun l => at1 l 0#32 ^^^ 0x80000000#32) []

end AsIf.Gelu
