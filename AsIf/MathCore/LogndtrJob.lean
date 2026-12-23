import AsIf.MathCore.LogndtrMain
import AsIf.MathCore.LogerfcJob

/-! The spans of `logndtrf`: which maker belongs to a span, and the code of the C function for its inputs. -/

namespace AsIf.Logndtr
open MathCore EFT.Lane Sweep Sigmoid1
open AsIf.Logerfc (fallAt lossAt farAt Job backOf)

/-- `q = 1/√(2π)`, in units of `2^-98`. -/
def rootInv : Nat := 126429855301823683234482078976
/-- `1/q`, in units of `2^-100`. -/
def invRoot : Nat := 3177528836885038836381393352142

/-- The maker of a kind, for `|log (Φ x)|` at `x = -X` (kind 1), `x = X` (kind 2) or `x = -2^j*X` (kind 3). -/
noncomputable def makeOf (kind j n l : Nat) : Make :=
  cond (Nat.beq kind 1) (fallAt 1 rootInv n l) (cond (Nat.beq kind 2) (lossAt rootInv n (l+4)) (farAt 1 invRoot (2^48) j n l))

/-- The magnitudes of the inputs in the table, for one sign. -/
def hardAbs (neg : Bool) : List W := cond neg
  [0x382ff0e8#32, 0x393eb031#32, 0x39c27da1#32, 0x3ac184b9#32, 0x3b060838#32, 0x3c2b73b2#32, 0x3dcb99a5#32, 0x40050ebf#32,
    0x422075bf#32, 0x43b83031#32, 0x443b84a6#32, 0x4658c325#32, 0x478bf1ca#32, 0x478c185f#32, 0x48624de3#32, 0x48a4b8b7#32]
  [0x33162bec#32, 0x3445f795#32, 0x38c1b7ae#32, 0x3a88273e#32, 0x3dc9fb66#32, 0x3e66f4ba#32, 0x3eb5a512#32, 0x3fd1130c#32,
    0x3fee28f9#32, 0x403a474d#32, 0x40e38fb9#32, 0x41385351#32, 0x413be4ee#32, 0x4144a258#32, 0x414588d0#32, 0x4145bc28#32]

theorem hard_split : (ASIF_HARD_LOGNDTR.map fun l => at1 l 0#32) = hardAbs false ++ (hardAbs true).map (· ||| 0x80000000#32) := by
  decide +kernel

/-- The magnitude of the C function's value at the input for the word `x` of `X`, unless the table has the input. -/
noncomputable def codeF (kind : Nat) (neg : Bool) (j : Nat) (x : W) (f : Nat → Bool) : Bool :=
  forceWord (BitVec.ofNat 32 (backOf kind j x.toNat)) fun a => (hardAbs neg).contains a || mainF neg a f

theorem codeF_sound {kind j : Nat} {neg : Bool} {x a : W} {f : Nat → Bool} (h : codeF kind neg j x f = true)
    (ha : backOf kind j x.toNat = a.toNat) : a ∈ hardAbs neg ∨ f (outcome neg a).toNat = true := by
  unfold codeF at h
  rw [forceWord_eq, ha, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.or_eq_true] at h
  exact h.imp List.contains_iff_mem.mp mainF_sound

/-- What the kernel checks for a job. -/
structure Checked (u : Job) : Prop where
  clear : u.r.part (makeOf u.kind u.j u.r.n 8) 0 u.r.count = true
  points : u.r.points (makeOf u.kind u.j 1 14) [] (codeF u.kind u.neg u.j) 0 u.r.skip.length = true

end AsIf.Logndtr
