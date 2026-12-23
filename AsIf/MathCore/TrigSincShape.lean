import AsIf.MathCore.Source

/-!
The shape of `sincf`: NaN, `|x| ≥ 2^23`, `|x| < 2^-13`, the table, and `sincBody` of the magnitude.
The C code computes the normalized sinc `sin(πx)/(πx)`, from `|x|` only.
-/

namespace AsIf.TrigSinc
open AsIf.MathCore

/-- The two bit tables that `sincf` asks before it searches. -/
def bloom (ax : W) : Bool :=
  ((((ASIF_BLOOM1_SINC >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_SINC >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)

/-- The result of the table, if any. -/
def sincHit (ax : W) : Option W := cond (bloom ax)
  (search (fun k => let i : W := BitVec.ofNat 32 k
    cond (ax == (at1 (at2 ASIF_HARD_SINC i) 0#32)) (some (at1 (at2 ASIF_HARD_SINC i) 1#32)) none) 12) none

/-- `π` as a pair. -/
def piDF : DF := DF.mk 0x40490fdb#32 0xb3bbbd2e#32

/-- The branch `2^-13 ≤ |x| < 2^-5`: a polynomial in `(πx)^2`. -/
def smallBody (fx : W) : W :=
  let t : DF := (asif_df_mul_f piDF fx)
  let t2 : DF := (asif_df_mul t t)
  let p : DF := (asif_df_add_f (asif_df_mul_f t2 (fneg 0x39500d01#32)) 0x3c088889#32)
  let p := (asif_df_add (asif_df_mul p t2) (DF.mk 0xbe2aaaab#32 0x31aaaab0#32))
  let res : DF := (asif_df_add_f (asif_df_mul p t2) 0x3f800000#32)
  (fadd res.hi res.lo)

/-- `sin(π|r|)` with the sign of `sin(πx)`. -/
def signedSin (fx : W) : DF :=
  let nf : W := (rintf fx)
  let r : W := (fsub fx nf)
  let n_odd : W := ((toInt nf) &&& 1#32)
  let r_neg : W := (r &&& 0x80000000#32)
  let ar : W := (fabsf r)
  let sv : DF := (asif_lgamma_sinpi_half_df ar)
  cond (((n_odd <<< 31) ^^^ r_neg) != 0) ⟨fneg sv.hi, fneg sv.lo⟩ sv

/-- The branch `2^-5 ≤ |x| < 2^23`: `sin(πr)`, `r = x - rint(x)`, over `π*x`. -/
def mainBody (fx : W) : W :=
  cond (feq (fsub fx (rintf fx)) 0x00000000#32) 0x00000000#32
    (let q : DF := (asif_df_div (signedSin fx) (asif_df_mul_f piDF fx))
    (fadd q.hi q.lo))

def sincBody (ax : W) : W := cond (BitVec.ult ax 0x3d000000#32) (smallBody ax) (mainBody ax)

theorem hit_or (b : Bool) (s : Option W) (v : W) : cond b (match s with | some r => r | none => v) v = (cond b s none).getD v := by
  cases b
  · rfl
  · cases s <;> rfl

/-- **The whole of `sincf`.** -/
theorem sincf_shape (x : W) : as_if_sincf_cr x = cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x)
    (cond (BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32)) 0x00000000#32
      (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32) 0x3f800000#32
        ((sincHit (x &&& 0x7fffffff#32)).getD (sincBody (x &&& 0x7fffffff#32))))) := by
  unfold sincHit
  rw [← hit_or]
  rfl

end AsIf.TrigSinc
