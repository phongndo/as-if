import AsIf.MathCore.SinfWaves
import AsIf.MathCore.SinfMain
import AsIf.MathCore.TanfRun

/-!
The inputs whose sine or cosine lies too close to a midpoint for the error analysis: the C code runs on each of them, and its
result has to be the word around the exact value.
-/

namespace AsIf.Sinf
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT.Lane AsIf.BesselJ.Run AsIf.Trig.Reduce
open AsIf.Tanf (P codeOf cellR)

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

/-! ### The C code -/

/-- The result for a magnitude that is not in the table. -/
def body (cos : Bool) (x : W) : W := cond cos (cosBody x) (sinBody x)

/-- `body cos x`: `k` gets the value of the result in units of `2^-149`. -/
noncomputable def runR (cos : Bool) (x : W) (k : Int → Bool) : Bool :=
  Run.trigR x fun q h l e => sincosR h l e fun sh sl se ch cl ce =>
  cond (xor (Nat.beq (Nat.mod q 2) 1) cos)
    (addV ch cl (Nat.add ce 1) fun p _ => cond (cond cos (or (Nat.beq q 1) (Nat.beq q 2)) (Nat.ble 2 q)) (forceInt (-p) k) (k p))
    (addV sh sl (Nat.add se 1) fun p _ => cond (cond cos (or (Nat.beq q 1) (Nat.beq q 2)) (Nat.ble 2 q)) (forceInt (-p) k) (k p))

theorem runR_sound {cos : Bool} {x : W} {k : Int → Bool} (ok : runR cos x k = true) : ∃ p, Is (body cos x) p ∧ k p = true := by
  unfold runR at ok
  obtain ⟨q, h, l, e, q4, hq, hr, ok⟩ := Run.trigR_sound ok
  obtain ⟨sh, sl, se, ch, cl, ce, hs, hc, ok⟩ := sincosR_sound hr ok
  obtain ⟨wave, hw⟩ : ∃ wave, wave = xor (Nat.beq (Nat.mod q 2) 1) cos := ⟨_, rfl⟩
  obtain ⟨neg, hn⟩ : ∃ neg, neg = cond cos (or (Nat.beq q 1) (Nat.beq q 2)) (Nat.ble 2 q) := ⟨_, rfl⟩
  rw [← hw, ← hn] at ok
  have shape : body cos x = cond neg (fneg (fadd (cond wave (wavesOf x).2 (wavesOf x).1).hi (cond wave (wavesOf x).2 (wavesOf x).1).lo))
      (fadd (cond wave (wavesOf x).2 (wavesOf x).1).hi (cond wave (wavesOf x).2 (wavesOf x).1).lo) := by
    have e1 : ((BitVec.ofNat 32 q &&& 1#32) != 0) = Nat.beq (Nat.mod q 2) 1 :=
      (by decide : ∀ q < 4, ((BitVec.ofNat 32 q &&& 1#32) != 0) = Nat.beq (Nat.mod q 2) 1) q q4
    have e2 : ((BitVec.ofNat 32 q &&& 2#32) != 0) = Nat.ble 2 q :=
      (by decide : ∀ q < 4, ((BitVec.ofNat 32 q &&& 2#32) != 0) = Nat.ble 2 q) q q4
    have e3 : ((BitVec.ofNat 32 q == 1#32) || (BitVec.ofNat 32 q == 2#32)) = or (Nat.beq q 1) (Nat.beq q 2) :=
      (by decide : ∀ q < 4, ((BitVec.ofNat 32 q == 1#32) || (BitVec.ofNat 32 q == 2#32)) = or (Nat.beq q 1) (Nat.beq q 2)) q q4
    unfold body sinBody cosBody wavesOf
    dsimp only
    rw [hq, hw, hn, e1, e2, e3]
    generalize asif_mc_sincos_reduced (asif_mc_trig_reduce x).2 = w
    generalize Nat.beq (Nat.mod q 2) 1 = o
    generalize Nat.ble 2 q = n2
    generalize or (Nat.beq q 1) (Nat.beq q 2) = n12
    cases cos <;> cases o <;> rfl
  change IsD (wavesOf x).1 sh sl at hs
  change IsD (wavesOf x).2 ch cl at hc
  rw [shape]
  have last {a b : W} {p : Int} (hp : Is (fadd a b) p) (ok : cond neg (forceInt (-p) k) (k p) = true) :
      ∃ p, Is (cond neg (fneg (fadd a b)) (fadd a b)) p ∧ k p = true := by
    cases neg with
    | true => rw [Bool.cond_true, forceInt_eq] at ok; exact ⟨_, hp.neg, ok⟩
    | false => exact ⟨_, hp, ok⟩
  cases wave with
  | true =>
    rw [Bool.cond_true] at ok
    obtain ⟨p, _, hp, ok⟩ := addV_sound hc.hi hc.lo ok
    exact last hp ok
  | false =>
    rw [Bool.cond_false] at ok
    obtain ⟨p, _, hp, ok⟩ := addV_sound hs.hi hs.lo ok
    exact last hp ok

/-! ### The exact value -/

/-- The magnitude `Y*2^-120` of the sine or cosine of `X*2^(t-35)`, and `true` if it is negative. -/
noncomputable def exactR (cos : Bool) (t X : Nat) (k : Bool → Nat → Bool) : Bool :=
  forceNat (Nat.mul X (Nat.pow 2 (Nat.add 296 t))) fun A => forceNat (Nat.mul 2 P) fun D => forceNat (Nat.mod A D) fun F =>
  cond (Nat.blt P F)
    (both (Nat.sub D F) fun s c => cond cos (k (not (Nat.beq (Nat.mod (Nat.div A D) 2) 1)) c)
      (k (Nat.beq (Nat.mod (Nat.div A D) 2) 1) s))
    (both F fun s c => k (Nat.beq (Nat.mod (Nat.div A D) 2) 1) (cond cos c s))

/-- One input on which the code runs. -/
noncomputable def runOk (cos : Bool) (t X : Nat) : Bool :=
  exactR cos t X fun neg Y => runR cos (BitVec.ofNat 32 (codeOf t X)) (cellR neg (Nat.shiftRight Y 10))

/-- The inputs of the tables. -/
def keys (cos : Bool) : List Nat := (cond cos cosHard sinHard).map BitVec.toNat

/-- The inputs `X` that the sweep leaves are below `π/4`, in the table, or right. -/
noncomputable def skipOk (cos : Bool) (t : Nat) (l : List Nat) : Bool :=
  l.all fun X => or (Nat.blt (codeOf t X) 0x3f490fdb) (or ((keys cos).any fun n => Nat.beq n (codeOf t X)) (runOk cos t X))

end AsIf.Sinf
