import AsIf.MathCore.TrigReduceShape

/-!
`tanBody` is what `as_if_tanf_cr` computes from the magnitude when the table of exceptions does not hold it.
-/

namespace AsIf.Tanf
open AsIf.MathCore AsIf.Trig.Reduce

/-- The tangent as a pair of words, before the last rounding. -/
def tanPair (x : W) : DF := cond ((quadOf x &&& 1#32) != 0) (asif_df_div ⟨fneg (wavesOf x).2.hi, fneg (wavesOf x).2.lo⟩ (wavesOf x).1)
  (asif_df_div (wavesOf x).1 (wavesOf x).2)

def tanBody (x : W) : W := fadd (tanPair x).hi (tanPair x).lo

/-- The two bit tables that the function asks before it searches. -/
def filter (ax : W) : Bool := ((((ASIF_BLOOM1_TAN >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_TAN >>> ((ax * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)

/-- The result of the table, if any. -/
def tanHit (sign ax : W) : Option W := cond (filter ax)
  (search (fun k => let i : W := BitVec.ofNat 32 k
    cond (ax == (at1 (at2 ASIF_HARD_TAN i) 0#32)) (some (sign ^^^ (at1 (at2 ASIF_HARD_TAN i) 1#32))) none) 30) none

/-- **The whole of `tanf`**: infinities and NaN, `|x| < 2^-12`, the table, and `tanBody` of the magnitude with the sign of the input. -/
theorem tanf_shape (x : W) : as_if_tanf_cr x = cond (BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32)) (fsub x x)
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32) x
      ((tanHit (x &&& 0x80000000#32) (x &&& 0x7fffffff#32)).getD (tanBody (x &&& 0x7fffffff#32) ^^^ (x &&& 0x80000000#32)))) := by
  unfold tanHit
  rw [← hit_or]
  rfl

end AsIf.Tanf
