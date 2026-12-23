import AsIf.MathCore.ErfInvRuns

/-! The branches of `normcdfinvf`, and its code for the kernel. The result is `√2` times the inverse of `erfc` at `2*p`. -/

namespace AsIf.NormcdfInv
open MathCore EFT EFT.Lane Alg Packed Grid Mills ErfInv
open Sincos (splitOf)

set_option exponentiation.threshold 20000

/-- `√2`. -/
def rootTwo : DF := ⟨0x3fb504f3#32, 0x32cfe77a#32⟩

/-- `1 - 2*p` for `p < 1/2`, and `2*p - 1` for the others. -/
def argOf (p : W) : DF := cond (BitVec.ult p 0x3f000000#32) (asif_df_2sum 0x3f800000#32 (fmul (fneg 0x40000000#32) p))
  (asif_df_2sum (fmul 0x40000000#32 p) (fneg 0x3f800000#32))

def nCenter (X : DF) : DF := asif_df_mul rootTwo (centerAny X)
/-- The branch for a small `r`, the distance from 0 or 1. -/
def nTail (r : W) : DF := asif_df_mul rootTwo (tail (splitOf r).1 ((splitOf r).2 + 1#32))

def farOf (p : W) : W := cond (BitVec.ult p 0x3f000000#32) p (fsub 0x3f800000#32 p)

/-- The magnitude of the result, before the table is consulted. -/
def nMain (p : W) : W :=
  cond (BitVec.ule 0x3e000000#32 p && BitVec.ule p 0x3f600000#32) (fadd (nCenter (argOf p)).hi (nCenter (argOf p)).lo)
    (fadd (nTail (farOf p)).hi (nTail (farOf p)).lo)

def nSign (p : W) : W := cond (BitVec.ult p 0x3f000000#32) 0x80000000#32 0#32

def nBloom (p : W) : Bool :=
  (((ASIF_BLOOM1_NDTRI >>> ((p * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_NDTRI >>> ((p * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def nLookup (p : W) : Option W :=
  search (fun k => cond (p == at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_NDTRI (BitVec.ofNat 32 k)) 1#32)) none) 25

/-- The text of the C function after its table. -/
def nRaw (p : W) : W :=
  let up : W := p
  let sign : W := (cond (BitVec.ult up 0x3f000000#32) 0x80000000#32 0#32)
  let s2 : DF := (DF.mk 0x3fb504f3#32 0x32cfe77a#32)
  cond ((BitVec.ule 0x3e000000#32 up) && (BitVec.ule up 0x3f600000#32))
      (let fx_df : DF := (cond (BitVec.ult up 0x3f000000#32) (asif_df_2sum 0x3f800000#32 (fmul (fneg 0x40000000#32) p)) (asif_df_2sum (fmul 0x40000000#32 p) (fneg 0x3f800000#32)))
      let ev :=
        cond (BitVec.ult fx_df.hi 0x39800000#32)
          (let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
          let ev := (asif_df_mul half_spi fx_df)
          let ev :=
            cond (BitVec.ule 0x33000000#32 fx_df.hi)
              (let t : W := (fmul (fmul fx_df.hi fx_df.hi) 0x3e860a92#32)
              let ev := (asif_df_add ev (asif_df_mul_f ev t))
              ev)
              (ev)
          ev)
          (let ev := (asif_erfinv_central_df fx_df)
          ev)
      let res : DF := (asif_df_mul s2 ev)
      let mag : W := (fadd res.hi res.lo)
      (sign ||| mag))
    <|
  let r : W := (cond (BitVec.ult up 0x3f000000#32) p (fsub 0x3f800000#32 p))
  let ur : W := r
  let (eq, mq) :=
    cond (BitVec.ult ur 0x800000#32)
      (let lz : W := ((clz ur) - 8#32)
      let eq := (((-126#32) - lz) + 1#32)
      let mq := (((ur <<< lz.toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
      (eq, mq))
      (let eq := (((ur >>> 23) - 127#32) + 1#32)
      let mq := ((ur &&& 0x7fffff#32) ||| 0x3f800000#32)
      (eq, mq))
  let t : DF := (asif_erfcinv_tail_df mq eq)
  let res : DF := (asif_df_mul s2 t)
  let mag : W := (fadd res.hi res.lo)
  (sign ||| mag)

theorem split_up (q : W) : (cond (BitVec.ult q 0x800000#32)
      ((((-126#32) - ((clz q) - 8#32)) + 1#32), (((q <<< ((clz q) - 8#32).toNat) &&& 0x7fffff#32) ||| 0x3f800000#32))
      ((((q >>> 23) - 127#32) + 1#32), ((q &&& 0x7fffff#32) ||| 0x3f800000#32)) : W × W) = ((splitOf q).2 + 1#32, (splitOf q).1) := by
  unfold splitOf
  rw [or_one, or_one]
  cases BitVec.ult q 0x800000#32 <;> rfl

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv sqrtf flt fle ofInt asif_df_add asif_df_add_f asif_df_mul
  asif_df_mul_f asif_df_2prod asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 toInt as_if_logf_cr

theorem nRaw_eq (p : W) : nRaw p = nSign p ||| nMain p := by
  unfold nRaw nMain
  dsimp only
  rw [center_eq]
  cases BitVec.ule 0x3e000000#32 p && BitVec.ule p 0x3f600000#32 with
  | true => rfl
  | false =>
    dsimp only [Bool.cond_false]
    rw [split_up, tail_eq]
    rfl

theorem nShape (p : W) : as_if_normcdfinvf_cr p = cond ((p &&& 0x7fffffff#32) == 0#32) 0xff800000#32
    (cond (BitVec.ult 0x3f800000#32 p) 0x7fc00000#32
    (cond (p == 0x3f800000#32) 0x7f800000#32
    (cond (p == 0x3f000000#32) 0#32
    (cond (nBloom p) (match nLookup p with
      | some r => r
      | none => nSign p ||| nMain p) (nSign p ||| nMain p))))) := by
  rw [← nRaw_eq]
  rfl

/-! ### The code for the kernel -/

/-- The product of `√2` and a pair of numbers, as a word. -/
noncomputable def rootK (h l : Nat) (k : W → Bool) : Bool :=
  Lam.dfMulK 1942668892225729070919461906823518906643416055556812754156225203014648527575935090688
    1942668892225729070919461906823518906642406839069411526886548083262471180686129627136 h l fun h l => outK h l k
theorem rootK_sound {a b : Nat} {r : DF} {k : W → Bool} (t : Lam.Two a b r) (h : rootK a b k = true) :
    k (fadd (asif_df_mul rootTwo r).hi (asif_df_mul rootTwo r).lo) = true := by
  obtain ⟨_, _, p, h⟩ := Lam.dfMulK_sound (u := rootTwo) ⟨Lam.is_word (by decide +kernel), Lam.is_word (by decide +kernel)⟩ t h
  exact outK_sound p h

noncomputable def nCenterF (X : DF) (k : W → Bool) : Bool := centerAnyF X fun h l => rootK h l k
theorem nCenterF_sound {X : DF} {k : W → Bool} (h : nCenterF X k = true) : k (fadd (nCenter X).hi (nCenter X).lo) = true := by
  obtain ⟨_, _, t, h⟩ := centerAnyF_sound h
  exact rootK_sound t h

noncomputable def nTailF (r : W) (k : W → Bool) : Bool :=
  forceWord (splitOf r).1 fun m => forceWord ((splitOf r).2 + 1#32) fun e => tailF m e fun h l => rootK h l k
theorem nTailF_sound (lib : Logs) {r : W} {k : W → Bool} (h : nTailF r k = true) : k (fadd (nTail r).hi (nTail r).lo) = true := by
  unfold nTailF at h
  rw [forceWord_eq, forceWord_eq] at h
  obtain ⟨_, _, t, h⟩ := tailF_sound lib h
  exact rootK_sound t h

/-- The result for the distance `z/2^H`, if it is not in the table. -/
noncomputable def nTailCode (hard : List W) (H z : Nat) (k : W → Bool) : Bool :=
  onWord H z fun r => hard.any (· == r) || nTailF r k

theorem nTailCode_sound (lib : Logs) {hard : List W} {H z : Nat} {k : W → Bool} (h : nTailCode hard H z k = true) {r : W}
    (hr : r.toNat < 0x7f800000) (e : val r = ((z*2^(149-H) : Nat) : Int)) (tab : ∀ w ∈ hard, w ≠ r) :
    k (fadd (nTail r).hi (nTail r).lo) = true := by
  have h := onWord_sound h hr e
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨w, hw, e⟩ := List.any_eq_true.mp h
    exact absurd (eq_of_beq e) (tab w hw)
  · exact nTailF_sound lib h

/-- The result for the inputs `z/2^H` and `1 - z/2^H` near 1/2, if they are not in the table. -/
noncomputable def nMidCode (hard : List W) (H z : Nat) (k : W → Bool) : Bool :=
  onWord H z (fun p => hard.any (· == p) || negF 0x40000000#32 fun c => mulF c p fun q => twoSumF 0x3f800000#32 q fun X => nCenterF X k) &&
  onWord H (2^H-z) (fun p => mulF 0x40000000#32 p fun q => negF 0x3f800000#32 fun n => twoSumF q n fun X => nCenterF X k)

theorem nMidCode_low {hard : List W} {H z : Nat} {k : W → Bool} (h : nMidCode hard H z k = true) {p : W} (hp : p.toNat < 0x3f000000)
    (e : val p = ((z*2^(149-H) : Nat) : Int)) (tab : ∀ w ∈ hard, w ≠ p) :
    k (fadd (nCenter (argOf p)).hi (nCenter (argOf p)).lo) = true := by
  have h := onWord_sound (Bool.and_eq_true _ _ ▸ h).1 (by omega) e
  unfold argOf
  rw [Atan.ult_t (by exact hp), Bool.cond_true]
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨w, hw, e⟩ := List.any_eq_true.mp h
    exact absurd (eq_of_beq e) (tab w hw)
  · rw [negF_eq, mulF_eq, twoSumF_eq] at h
    exact nCenterF_sound h

theorem nMidCode_high {hard : List W} {H z : Nat} {k : W → Bool} (h : nMidCode hard H z k = true) {p : W} (h0 : 0x3f000000 ≤ p.toNat)
    (h1 : p.toNat < 0x7f800000) (e : val p = (((2^H-z)*2^(149-H) : Nat) : Int)) :
    k (fadd (nCenter (argOf p)).hi (nCenter (argOf p)).lo) = true := by
  have h := onWord_sound (Bool.and_eq_true _ _ ▸ h).2 h1 e
  unfold argOf
  rw [Atan.ult_f (by exact h0), Bool.cond_false]
  rw [mulF_eq, negF_eq, twoSumF_eq] at h
  exact nCenterF_sound h

end AsIf.NormcdfInv
