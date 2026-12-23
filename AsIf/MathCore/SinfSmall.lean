import AsIf.MathCore.SinfMain
import AsIf.MathCore.SincosPoint
import AsIf.MathCore.TrigRound
import AsIf.MathCore.TrigBin

/-!
Inputs `2^-12 ≤ x < π/4` of `sinf` and `cosf`: the reduction returns `(x, 0)`. The point checks of
single inputs, and the check that the sweeps list every input they leave out.
-/

namespace AsIf.Sinf
open MathCore Real32 EFT EFT.Lane Grid AsIf.Trig AsIf.Sincos

theorem reduce_small {a : W} (h : a.toNat < 0x3f490fdb) : asif_mc_trig_reduce a = (0#32, ⟨a, 0#32⟩) := by
  have m : a &&& 0x7fffffff#32 = a := by
    apply BitVec.eq_of_toNat_eq; rw [mag_eq]; omega
  unfold asif_mc_trig_reduce
  dsimp only
  rw [m, show BitVec.ult a 0x3f490fdb#32 = true from by rw [BitVec.ult]; exact decide_eq_true h, cond_t]

theorem sinMag_small {a : W} (h : a.toNat < 0x3f490fdb) :
    sinMag a = fadd (asif_mc_sincos_reduced ⟨a, 0#32⟩).1.hi (asif_mc_sincos_reduced ⟨a, 0#32⟩).1.lo := by
  unfold sinMag; rw [reduce_small h]; rfl

theorem cosMag_small {a : W} (h : a.toNat < 0x3f490fdb) :
    cosMag a = fadd (asif_mc_sincos_reduced ⟨a, 0#32⟩).2.hi (asif_mc_sincos_reduced ⟨a, 0#32⟩).2.lo := by
  unfold cosMag; rw [reduce_small h]; rfl

/-- The angle of a positive normal word, in units of `2^-330`. -/
def angleOf (a : W) : Nat := (2^23 + a.toNat % 2^23) * 2^(a.toNat / 2^23 + 180)

/-- One input of the small range: the core and the last addition give `y`, and `y` is the rounded
cosine (or sine). -/
noncomputable def smallPoint (cos : Bool) (a y : W) : Bool :=
  corePoint cos a 0#32 (fun h l => fadd h l == y) && roundOk (angleOf a) 0 cos y.toNat

theorem smallPoint_sound {cos : Bool} {a y : W} (fa : finite a) (h : smallPoint cos a y = true) :
    fadd (pick cos (asif_mc_sincos_reduced ⟨a, 0#32⟩)).hi (pick cos (asif_mc_sincos_reduced ⟨a, 0#32⟩)).lo = y ∧
      roundOk (angleOf a) 0 cos y.toNat = true := by
  unfold smallPoint at h
  rw [Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp (corePoint_sound fa h.1), h.2⟩

/-- The word of `M*2^(ex-150)`, `2^23 ≤ M < 2^24`. -/
def wordOf (ex M : Nat) : W := BitVec.ofNat 32 (ex * 2^23 + (M - 2^23))

/-- The chunk `c` of a binade in the layout for small exponents: lanes step 256, rows step 1. -/
def trShape (e c : Nat) (L : Layout) (p : Piece) : Bool :=
  L.e == e && L.m0 == 2^23 + 64*c && L.step == 256 && L.d == 1 && p.n == 64 && p.ws.length == 15

/-- Every exception below `π/4` is a listed point or a word of the hard table; the rows of an unstable
lane are listed for both functions. -/
def coverOk (ex : Nat) (L : Layout) (p : Piece) (sinPts cosPts : List W) : Bool :=
  let at_ := fun i k => wordOf ex (L.m0 + i*L.step + k*L.d)
  let has := fun (pts hard : List W) i k =>
    Nat.ble 0x3f490fdb (at_ i k).toNat || pts.contains (at_ i k) || hard.contains (at_ i k)
  p.sin.exc.all (fun e => e.2.all fun i => has sinPts sinHard i e.1) &&
  p.cos.exc.all (fun e => e.2.all fun i => has cosPts cosHard i e.1) &&
  (p.sin.unstable ++ p.cos.unstable).all (fun i => (List.range p.n).all fun k =>
    has sinPts sinHard i k && has cosPts cosHard i k)

end AsIf.Sinf
