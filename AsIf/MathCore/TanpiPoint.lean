import AsIf.MathCore.Exp2Points
import AsIf.MathCore.TanpiNear

/-! The kernel runs the arithmetic of `tanpif` on the inputs that the sweeps skip. -/

namespace AsIf.Tanpi
open MathCore Stage Program EFT.Lane Real32 Model Poly Sincos Alg

/-- Evaluate four words before `f` uses them. -/
noncomputable def force4 (f : W → W → W → W → Bool) (a b c d : W) : Bool :=
  forceWord a fun a => forceWord b fun b => forceWord c fun c => forceWord d fun d => f a b c d

theorem force4_eq (f : W → W → W → W → Bool) (a b c d : W) : force4 f a b c d = f a b c d := by
  simp only [force4, forceWord_eq]

/-- Both results of the core, like `corePoint`. -/
noncomputable def corePair (h l : W) (f : W → W → W → W → Bool) : Bool :=
  forceInt (val h * 2^11) fun x => forceInt (cellOf x) fun n =>
  decide (x.natAbs ≤ 51*2^154) && decide ((x - n*turn).natAbs < turn.toNat - halfCell) &&
  force2 (fun jh jl => runFast 13 15 addOps [jl, jh, l, h] 4 <| force2 fun dh dl =>
  runFast 7 9 squareOps [dl, dh] 2 <| force2 fun qh ql =>
  runFast 61 63 sinOps [ql, qh, dl, dh] 4 <| force2 fun sh sl =>
  runFast 52 54 cosOps [ql, qh] 2 <| force2 fun ch cl =>
  force4 (fun Sh Sl Ch Cl => runFast 33 35 combineOps [cl, ch, sl, sh, Cl, Ch, Sl, Sh] 8 <|
    force2 fun a b => forceWord (fneg Sh) fun Nh => forceWord (fneg Sl) fun Nl =>
    runFast 33 35 combineOps [cl, ch, sl, sh, Nl, Nh, Cl, Ch] 8 <| force2 fun c d => f a b c d)
      (sinHi n) (sinLo n) (cosHi n) (cosLo n)) (stepHi n) (stepLo n)

theorem corePair_sound {h l : W} {f : W → W → W → W → Bool} (fh : finite h)
    (ok : corePair h l f = true) :
    let r := asif_mc_sincos_reduced ⟨h, l⟩
    f r.1.hi r.1.lo r.2.hi r.2.lo = true := by
  unfold corePair at ok
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨small, cell⟩, ok⟩ := ok
  obtain ⟨k, ix⟩ := nearest_spec fh (in_iff.mpr (by omega))
  have e := cell_unique cell (in_iff.mp ix.cell)
  rw [← e] at ok
  clear cell small e
  rw [core_eq]
  unfold core
  rw [step_eq ix, (entry_eq ix).1, (entry_eq ix).2]
  rw [force2_eq, fast4 addOps _ (by decide) (by decide) (by decide), force2_eq,
    fast2 squareOps _ (by decide) (by decide) (by decide), force2_eq,
    fast4 sinOps _ (by decide) (by decide) (by decide), force2_eq,
    fast2 cosOps _ (by decide) (by decide) (by decide), force2_eq, force4_eq,
    fast8 combineOps _ (by decide) (by decide) (by decide), force2_eq, forceWord_eq, forceWord_eq,
    fast8 combineOps _ (by decide) (by decide) (by decide), force2_eq] at ok
  dsimp only
  rw [add_run, square_run, sin_run, cos_run]
  generalize get (run addOps _) 13 = dh at *
  generalize get (run addOps _) 15 = dl at *
  generalize get (run squareOps _) 7 = qh at *
  generalize get (run squareOps _) 9 = ql at *
  generalize get (run sinOps _) 61 = sh at *
  generalize get (run sinOps _) 63 = sl at *
  generalize get (run cosOps _) 52 = ch at *
  generalize get (run cosOps _) 54 = cl at *
  simp only [negate, combine_run]
  exact ok

/-! ### One input -/

noncomputable def quotientF (flip : Bool) (sh sl ch cl : W) (k : DF → Bool) : Bool :=
  cond flip (negF ch fun a => negF cl fun b => dfDivF ⟨a, b⟩ ⟨sh, sl⟩ k) (dfDivF ⟨sh, sl⟩ ⟨ch, cl⟩ k)

/-- The magnitudes of `t` that need the table of `tanpif`. -/
def hardOf (flip : Bool) : List Nat := if flip then [0x3e093bfe] else
  [0x34145060, 0x344a79fe, 0x37c8dd2a, 0x37fb3117, 0x3980c199, 0x3bd91ee5, 0x3d68fef2]

/-- The comparison of one input with sign `s` with its two midpoints. -/
noncomputable def signPoint (t : Tile) (s : Int) (c : Nat) (P : Int) : Bool :=
  forceWord (BitVec.ofNat 32 (c + (if s = 1 then 0 else 2^31))) fun x =>
  argPoint false x <| force2 fun h l => corePair h l fun sh sl ch cl =>
  quotientF t.flip sh sl ch cl fun r =>
  forceInt (signOf t.flip s*(val r.hi + val r.lo)*((2^(51+24*t.g) : Nat) : Int)) fun V =>
  Exp2.between P V (t.half*2^t.p) ((2^(120+24*t.g+t.p) : Nat) : Int)

/-- Inputs of the tangent that are not a multiple of `2^-24` are positive. -/
def signed (t : Tile) (m : Nat) : Bool := t.flip || Nat.beq (m % 2^(t.g-24)) 0

noncomputable def pointOk (t : Tile) (m : Nat) : Bool :=
  Nat.ble t.m1 m || forceNat (codeOf 23 t.g m) fun c =>
  Nat.beq (Grid.value F.n c) (m*2^(149-t.g)) && Nat.blt c 0x7f800000 &&
  ((hardOf t.flip).contains c || forceInt (t.target m*2^t.p) fun P =>
    signPoint t 1 c P && (!signed t m || signPoint t (-1) c P))

noncomputable def pointsOk (t : Tile) : Bool := t.points.all (pointOk t)

/-- The kernel frees its memory between two checks. -/
theorem split_points {t : Tile} (n : Nat) (a : (t.points.take n).all (pointOk t) = true)
    (b : (t.points.drop n).all (pointOk t) = true) : pointsOk t = true := by
  unfold pointsOk
  rw [← List.take_append_drop n t.points, List.all_append, a, b]
  rfl

theorem signPoint_sound {t : Tile} {s : Int} {x : W} {c : Nat} {P : Int}
    (w : BitVec.ofNat 32 (c + (if s = 1 then 0 else 2^31)) = x)
    (fin : finite (argOf false x).hi) (ok : signPoint t s c P = true) {z : Int} (hz : z % 2 = 1) :
    Agree P (sumOf t s x) (t.half*2^t.p) ((2^(120+24*t.g+t.p) : Nat) : Int) z := by
  unfold signPoint at ok
  rw [forceWord_eq, w, argPoint_eq, force2_eq] at ok
  have a := corePair_sound fin ok
  have H : 0 < t.half*2^t.p := Int.mul_pos Tile.half_pos (Int.pow_pos (by decide))
  refine Exp2.between_sound H ?_ hz
  unfold sumOf tanOf
  dsimp only at a ⊢
  generalize asif_mc_sincos_reduced _ = r at *
  unfold quotientF at a
  cases hf : t.flip with
  | false =>
    rw [hf, Bool.cond_false, dfDivF_eq, forceInt_eq] at a
    simpa only [Bool.false_eq_true, ↓reduceIte] using a
  | true =>
    rw [hf, Bool.cond_true, negF_eq, negF_eq, dfDivF_eq, forceInt_eq] at a
    simpa only [↓reduceIte] using a

end AsIf.Tanpi
