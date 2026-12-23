import AsIf.MathCore.LogerfcMain
import AsIf.MathCore.LogerfcModel

/-! The spans of `logerfcf`: which maker belongs to a span, and the code of the C function for its inputs. -/

namespace AsIf.Logerfc
open MathCore EFT.Lane Sweep Sigmoid1
open AsIf.Erf (kappa)

/-- `c/q` for `q = 2/√π`, in units of `2^-100`. -/
def invKappa : Nat := 2246852187977214016886831128792

/-- Inputs `x` with the sign `neg` and the magnitude `X/2^j` (kind 0), `2^j*X` (kind 3) or `X`, where `X = s/2^g` for the
integers `s` of the span. -/
structure Job where
  kind : Nat
  neg : Bool
  j : Nat
  r : Span

/-- The maker of a kind, for `|log (erfc x)|`. -/
noncomputable def makeOf (kind : Nat) (neg : Bool) (j n l : Nat) : Make :=
  cond (Nat.beq kind 0) (tinyAt neg kappa j n) (cond (Nat.beq kind 1) (fallAt 2 kappa n l)
    (cond (Nat.beq kind 2) (riseAt kappa n (l+5)) (farAt 2 invKappa (2^48) j n l)))

/-- The code of `|x|` from the code of `X`. -/
def backOf (kind j c : Nat) : Nat := cond (Nat.beq kind 0) (c - j*2^23) (cond (Nat.beq kind 3) (c + j*2^23) c)

/-- The magnitudes of the inputs in the table, for one sign. -/
def hardAbs (neg : Bool) : List W := cond neg
  [0x2b4bebc6#32, 0x2c602ecd#32, 0x2dc1ba70#32, 0x2dfe83cf#32, 0x2ffacf7a#32, 0x3a6251e2#32, 0x3c69ce92#32, 0x3c6dfe6e#32,
    0x3c7affd3#32, 0x3c823c98#32, 0x3c89ec8d#32, 0x3c92d925#32, 0x3ce1e0c7#32, 0x3cf82b3e#32, 0x3d144824#32, 0x3d40a8d1#32,
    0x3d45785e#32, 0x3d69749b#32, 0x3da65501#32, 0x3e637e97#32, 0x3f5c8d7f#32]
  [0x272a320c#32, 0x282ea3d2#32, 0x29d23202#32, 0x2b078e17#32, 0x311972ca#32, 0x33dda987#32, 0x365de59a#32, 0x3963aae0#32,
    0x3a7d5224#32, 0x3abb7aef#32, 0x3b769298#32, 0x3ba91468#32, 0x3c3b1dda#32, 0x3cb047e7#32, 0x3cd0a5ae#32, 0x3cd1de58#32,
    0x3cdd29e9#32, 0x3dabf143#32, 0x3f221aca#32, 0x4276e6ce#32, 0x4342b6c0#32, 0x43e440d9#32, 0x456e03d8#32, 0x4a74843e#32]

theorem hard_split : (ASIF_HARD_LOGERFC.map fun l => at1 l 0#32) = hardAbs false ++ (hardAbs true).map (· ||| 0x80000000#32) := by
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
structure Job.Ok (u : Job) : Prop where
  clear : u.r.part (makeOf u.kind u.neg u.j u.r.n 8) 0 u.r.count = true
  points : u.r.points (makeOf u.kind u.neg u.j 1 14) [] (codeF u.kind u.neg u.j) 0 u.r.skip.length = true

/-- The exponent field of the magnitudes in a job. -/
def Job.field (u : Job) : Nat := backOf u.kind u.j ((150 - u.r.g)*2^23) / 2^23

/-- The words with the sign `neg` and a magnitude from `lo` to `hi-1` lie in the jobs. -/
def coverAll (jobs : List Job) (neg : Bool) (lo hi : Nat) : Bool :=
  (List.range (hi/2^23 + 1 - lo/2^23)).all fun i =>
    let e := lo/2^23 + i
    let a : Int := 2^23 + cond (Nat.beq i 0) ((lo%2^23 : Nat) : Int) 0
    let b : Int := cond (Nat.beq e (hi/2^23)) (2^23 + ((hi%2^23 : Nat) : Int)) (2^24)
    Hyp.covers ((jobs.filter fun u => (u.neg == neg) && Nat.beq u.field e).map fun u => (u.r.lo, u.r.hi)) a b

theorem coverAll_sound {jobs : List Job} {neg : Bool} {lo hi c : Nat} (h : coverAll jobs neg lo hi = true) (h1 : lo ≤ c) (h2 : c < hi) :
    ∃ u ∈ jobs, u.neg = neg ∧ u.field = c/2^23 ∧ u.r.lo ≤ ((2^23 + c%2^23 : Nat) : Int) ∧ ((2^23 + c%2^23 : Nat) : Int) < u.r.hi := by
  have ends : lo/2^23 ≤ c/2^23 ∧ c/2^23 ≤ hi/2^23 := ⟨Nat.div_le_div_right h1, Nat.div_le_div_right (Nat.le_of_lt h2)⟩
  unfold coverAll at h
  have t := List.all_eq_true.mp h (c/2^23 - lo/2^23) (List.mem_range.mpr (by omega))
  dsimp only at t
  rw [show lo/2^23 + (c/2^23 - lo/2^23) = c/2^23 by omega] at t
  obtain ⟨u, mem, a, b⟩ := Hyp.covers_sound (f := fun u : Job => (u.r.lo, u.r.hi)) t (s := ((2^23 + c%2^23 : Nat) : Int)) (by
    cases z : Nat.beq (c/2^23 - lo/2^23) 0
    · simp only [Bool.cond_false]; omega
    · have := Nat.eq_of_beq_eq_true z
      simp only [Bool.cond_true]; omega) (by
    cases z : Nat.beq (c/2^23) (hi/2^23)
    · simp only [Bool.cond_false]; omega
    · have := Nat.eq_of_beq_eq_true z
      simp only [Bool.cond_true]; omega)
  obtain ⟨mem, k⟩ := List.mem_filter.mp mem
  rw [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at k
  exact ⟨u, mem, k.1, k.2, a, b⟩

end AsIf.Logerfc
