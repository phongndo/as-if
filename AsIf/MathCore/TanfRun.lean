import AsIf.MathCore.SinfRun
import AsIf.MathCore.TanfBin
import AsIf.MathCore.TanfShape
import AsIf.MathCore.Cut

/-!
The inputs whose tangent lies too close to a midpoint for the error analysis: the C code runs on each of them, and its result has to be the
word around the exact tangent.
-/

namespace AsIf.Tanf
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT.Lane AsIf.BesselJ.Run AsIf.Trig.Reduce

set_option exponentiation.threshold 600
set_option maxRecDepth 20000
set_option Elab.async false

/-! ### The C code -/

/-- `tanBody x`: `k` gets the value of the result in units of `2^-149`. -/
noncomputable def runR (x : W) (k : Int → Bool) : Bool :=
  Sinf.Run.trigR x fun q h l e => sincosR h l e fun sh sl se ch cl ce => cond (Nat.beq (Nat.mod q 2) 1)
    (negK ch cl fun nh nl => divD nh nl ce sh sl se fun h l e => addV h l (Nat.add e 1) fun p _ => k p)
    (divD sh sl se ch cl ce fun h l e => addV h l (Nat.add e 1) fun p _ => k p)

theorem runR_sound {x : W} {k : Int → Bool} (ok : runR x k = true) : ∃ p, Is (tanBody x) p ∧ k p = true := by
  unfold runR at ok
  obtain ⟨q, h, l, e, q4, hq, hr, ok⟩ := Sinf.Run.trigR_sound ok
  obtain ⟨sh, sl, se, ch, cl, ce, hs, hc, ok⟩ := sincosR_sound hr ok
  have odd : ((quadOf x &&& 1#32) != 0) = Nat.beq (Nat.mod q 2) 1 := by
    unfold quadOf
    rw [hq]
    exact (by decide : ∀ q < 4, ((BitVec.ofNat 32 q &&& 1#32) != 0) = Nat.beq (Nat.mod q 2) 1) q q4
  change IsD (wavesOf x).1 sh sl at hs
  change IsD (wavesOf x).2 ch cl at hc
  unfold tanBody tanPair
  rw [odd]
  cases c : Nat.beq (Nat.mod q 2) 1 with
  | true =>
    rw [c, Bool.cond_true, negK_eq] at ok
    obtain ⟨_, _, _, hd, ok⟩ := divD_sound hc.neg hs ok
    obtain ⟨p, _, hp, ok⟩ := addV_sound hd.hi hd.lo ok
    exact ⟨p, hp, ok⟩
  | false =>
    rw [c, Bool.cond_false] at ok
    obtain ⟨_, _, _, hd, ok⟩ := divD_sound hs hc ok
    obtain ⟨p, _, hp, ok⟩ := addV_sound hd.hi hd.lo ok
    exact ⟨p, hp, ok⟩

/-! ### The exact tangent -/

/-- The magnitude `T*2^-110` of `tan (X*2^(t-35))`, and `true` if the tangent is negative. -/
noncomputable def exactR (t X : Nat) (k : Bool → Nat → Bool) : Bool :=
  forceNat (Nat.mod (Nat.mul X (Nat.pow 2 (Nat.add 296 t))) (Nat.mul 2 P)) fun F =>
  cond (Nat.blt P F)
    (forceNat (Nat.sub (Nat.mul 2 P) F) fun φ => cond (Nat.blt P (Nat.mul 2 φ)) (tanG ⟨true, 0, 0, 0, 0, 145⟩ φ (k true)) (tanG ⟨false, 0, 0, 0, 0, 145⟩ φ (k true)))
    (cond (Nat.blt P (Nat.mul 2 F)) (tanG ⟨true, 0, 0, 0, 0, 145⟩ F (k false)) (tanG ⟨false, 0, 0, 0, 0, 145⟩ F (k false)))

/-- The word with the magnitude `c` has the value `p*2^-149` with the sign `neg`, and all numbers within `2^-58` of `T*2^-110` lie strictly
between the midpoints next to it. -/
noncomputable def cellR (neg : Bool) (T : Nat) (p : Int) : Bool :=
  and (cond neg (decide (p < 0)) (decide (0 < p)))
  (forceNat p.natAbs fun m => forceNat (Nat.sub (topE m 200) 23) fun s =>
    forceNat (Nat.sub (Nat.add (Nat.mul (Nat.add s 1) (2^23)) (Nat.shiftRight m s)) (2^23)) fun c =>
  forceNat (Nat.mul T (2^40)) fun u => forceNat (Nat.add (Nat.shiftRight u 58) 1) fun r =>
  and (and (Nat.beq (value F.n c) m) (and (Nat.ble 1 c) (Nat.blt c 0x7f800000)))
    (and (Nat.blt (Nat.add (mid (Nat.sub c 1)) r) u) (Nat.blt (Nat.add u r) (mid c))))

theorem cellR_spec {neg : Bool} {T : Nat} {p : Int} (ok : cellR neg T p = true) : cond neg (p < 0) (0 < p) ∧ ∃ c, 1 ≤ c ∧ c < 0x7f800000 ∧
    value F.n c = p.natAbs ∧ mid (c-1) + (T*2^40/2^58 + 1) < T*2^40 ∧ T*2^40 + (T*2^40/2^58 + 1) < mid c := by
  unfold cellR at ok
  simp only [forceNat_eq] at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq,
    show ∀ u, Nat.shiftRight u 58 = u/2^58 from fun u => Nat.shiftRight_eq_div_pow u 58] at ok
  obtain ⟨sign, ⟨v, c0, c1⟩, l, u⟩ := ok
  refine ⟨?_, _, c0, c1, v, l, u⟩
  cases neg
  · exact of_decide_eq_true sign
  · exact of_decide_eq_true sign

/-! ### The lists -/

/-- The inputs of the table. -/
def keys : List Nat := [0x3e19205e, 0x408174dd, 0x43f683ab, 0x48632aa3, 0x4872b9fa, 0x4c0a82a3, 0x4d7913ba, 0x505b24ec, 0x520b67a9, 0x575852f8, 0x577b61e6, 0x57ddad01, 0x5a848ab9, 0x5ba19165, 0x5d5873ae, 0x5ef23c3f, 0x613d28d9, 0x6187688a, 0x61fe289f, 0x65eb435b, 0x670d6012, 0x6a70270c, 0x6e398443, 0x77b68a9f, 0x783b4e9c, 0x7945a734, 0x79c42c65, 0x7a98d2c2, 0x7c9c3490, 0x7dae7426]

/-- The word of `X*2^(t-35)`. -/
def codeOf (t X : Nat) : Nat := Nat.sub (Nat.add (Nat.mul (Nat.add 115 t) (2^23)) X) (2^23)

/-- One input on which the code runs. -/
noncomputable def runOk (t X : Nat) : Bool := exactR t X fun neg T => runR (BitVec.ofNat 32 (codeOf t X)) (cellR neg T)

/-- The inputs `X` that the sweep leaves are in the table or right. -/
noncomputable def skipOk (keys : List Nat) (t : Nat) (l : List Nat) : Bool :=
  l.all fun X => or (keys.any fun n => Nat.beq n (codeOf t X)) (runOk t X)

/-- An entry of the table: `X`, `t`, and the word of the result. -/
noncomputable def hardOk (a y : Nat) : Bool :=
  exactR (Nat.sub (Nat.div a (2^23)) 115) (Nat.add (Nat.mod a (2^23)) (2^23)) fun neg T => wordK (BitVec.ofNat 32 y) fun p _ => cellR neg T p

/-- The lists are checked in pieces. -/
theorem skipOk_split {keys : List Nat} {t : Nat} {l : List Nat} (n : Nat) (a : skipOk keys t (l.take n) = true) (b : skipOk keys t (l.drop n) = true) :
    skipOk keys t l = true := by
  unfold skipOk at a b ⊢
  rw [← List.take_append_drop n l, List.all_append, a, b]
  rfl

end AsIf.Tanf
