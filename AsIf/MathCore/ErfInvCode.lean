import AsIf.MathCore.ErfcInvTable
import AsIf.MathCore.ErfInvTiny
import AsIf.MathCore.Expm1Eval

/-! The code of `erfinvf`: its branches, and the text that the kernel runs at the midpoints of the center. -/

namespace AsIf.ErfInv
open MathCore EFT EFT.Lane Alg Packed Grid Mills
open Atan (mag sign mag_toNat ult_f)
open Sincos (splitOf)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

variable {x : W}

/-- `1 - a` as a significand and an exponent. -/
def farArg (a : W) : W × W :=
  (((fsub 0x3f800000#32 a) &&& 0x7fffff#32) ||| 0x3f800000#32, ((fsub 0x3f800000#32 a) >>> 23) - 127#32)

/-- The magnitude below `2^-12`. -/
def smallOut (a : W) : W := asif_mc_scale_df_pow2 (cubic (asif_df_mul_f halfSpi (splitOf a).1) a) (splitOf a).2

/-- The magnitude of the result for `0 < a < 1`, before the table is consulted. -/
def iMain (a : W) : W :=
  cond (BitVec.ult a 0x39800000#32) (smallOut a)
    (fadd (cond (BitVec.ule a 0x3f400000#32) (center ⟨a, 0#32⟩) (tail (farArg a).1 (farArg a).2)).hi
      (cond (BitVec.ule a 0x3f400000#32) (center ⟨a, 0#32⟩) (tail (farArg a).1 (farArg a).2)).lo)

def iBloom (a : W) : Bool :=
  (((ASIF_BLOOM1_ERFINV >>> ((a * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_ERFINV >>> ((a * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def iLookup (s a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32)
    (some (s ||| at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 1#32)) none) 6

/-- The text of the C function after its table. -/
def iRaw (sign ax : W) : W :=
    cond (BitVec.ult ax 0x39800000#32)
        (let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
        let (ex, mx) :=
          cond (BitVec.ult ax 0x800000#32)
            (let lz : W := ((clz ax) - 8#32)
            let ex := ((-126#32) - lz)
            let mx := (((ax <<< lz.toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
            (ex, mx))
            (let ex := ((ax >>> 23) - 127#32)
            let mx := ((ax &&& 0x7fffff#32) ||| 0x3f800000#32)
            (ex, mx))
        let v : DF := (asif_df_mul_f half_spi mx)
        let v :=
          cond (BitVec.ule 0x33000000#32 ax)
            (let fx : W := ax
            let t : W := (fmul (fmul fx fx) 0x3e860a92#32)
            let v := (asif_df_add v (asif_df_mul_f v t))
            v)
            (v)
        let mag : W := (asif_mc_scale_df_pow2 v ex)
        (sign ||| mag))
      <|
    let fx : W := ax
    let res :=
      cond (BitVec.ule ax 0x3f400000#32)
        (let res := (asif_erfinv_central_df (DF.mk fx 0x00000000#32))
        res)
        (let q : W := (fsub 0x3f800000#32 fx)
        let uq : W := q
        let eq : W := ((uq >>> 23) - 127#32)
        let mq : W := ((uq &&& 0x7fffff#32) ||| 0x3f800000#32)
        let res := (asif_erfcinv_tail_df mq eq)
        res)
    let mag : W := (fadd res.hi res.lo)
    (sign ||| mag)

theorem iRaw_eq (s a : W) : iRaw s a = s ||| iMain a := by
  unfold iRaw iMain smallOut
  dsimp only
  rw [center_eq]
  cases BitVec.ult a 0x39800000#32 with
  | true =>
    dsimp only [Bool.cond_true]
    rw [split_two]
    rfl
  | false =>
    dsimp only [Bool.cond_false]
    rw [tail_eq]
    rfl

theorem iShape (x : W) : as_if_erfinvf_cr x = cond (BitVec.ult 0x3f800000#32 (mag x)) 0x7fc00000#32
    (cond (mag x == 0x3f800000#32) (sign x ||| 0x7f800000#32)
    (cond (mag x == 0#32) x
    (cond (iBloom (mag x)) (match iLookup (sign x) (mag x) with
      | some r => r
      | none => sign x ||| iMain (mag x)) (sign x ||| iMain (mag x))))) := by
  rw [← iRaw_eq]
  rfl

/-- The inputs of the table of `erfinvf`. -/
def iHard : List W := ASIF_HARD_ERFINV.map fun l => at1 l 0#32

/-! ### The code for the kernel -/

noncomputable def smallF (a : W) (k : W → Bool) : Bool :=
  forceWord (splitOf a).1 fun m => forceWord (splitOf a).2 fun e => dfMulWordF halfSpi m fun v => cubicF v a fun r =>
  Hyp.scaleF r.hi r.lo e.toInt k

theorem smallF_sound {a : W} {k : W → Bool} (h : smallF a k = true) : k (smallOut a) = true := by
  simp only [smallF, forceWord_eq, dfMulWordF_eq, cubicF_eq] at h
  exact Hyp.scaleF_sound h

/-- The result for the input `1 - z/2^H` of the center, if it is not in the table. -/
noncomputable def iCode (H z : Nat) (k : W → Bool) : Bool :=
  onWord H (2^H-z) fun a => iHard.any (· == a) || cond (BitVec.ult a 0x39800000#32) (smallF a k)
    (centerF ⟨a, 0#32⟩ fun h l => outK h l k)

theorem iCode_sound {H z : Nat} {k : W → Bool} (h : iCode H z k = true) {a : W} (ha : a.toNat ≤ 0x3f400000)
    (e : val a = (((2^H-z)*2^(149-H) : Nat) : Int)) (tab : ∀ w ∈ iHard, w ≠ a) : k (iMain a) = true := by
  have h := onWord_sound h (by omega) e
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨w, hw, e⟩ := List.any_eq_true.mp h
    exact absurd (eq_of_beq e) (tab w hw)
  · unfold iMain
    cases c : BitVec.ult a 0x39800000#32 with
    | true => rw [c, Bool.cond_true] at h; exact smallF_sound h
    | false =>
      rw [c, Bool.cond_false] at h
      rw [Bool.cond_false, Atan.ule_t (by exact ha)]
      obtain ⟨_, _, t, h⟩ := centerF_sound h
      exact outK_sound t h

end AsIf.ErfInv
