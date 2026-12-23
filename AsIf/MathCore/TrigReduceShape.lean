import AsIf.MathCore.TrigReduce

/-!
`sinBody` and `cosBody` are what the functions compute from the magnitude when the table of exceptions does not hold it.
-/

namespace AsIf.Trig.Reduce
open AsIf.MathCore

/-- The two bit tables that the functions ask before they search. -/
def filter (one two : List W64) (ax : W) : Bool :=
  (((((at64 one ((ax * 0x9e3779b1#32) >>> 30)) >>> (((ax * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&&
    ((at64 two ((ax * 0x85ebca6b#32) >>> 30)) >>> (((ax * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)

/-- The result of the table for `sinf`, if any. -/
def sinHit (sign ax : W) : Option W := cond (filter ASIF_BLOOM1_SIN ASIF_BLOOM2_SIN ax)
  (search (fun k => let i : W := BitVec.ofNat 32 k
    cond (ax == (at1 (at2 ASIF_HARD_SIN i) 0#32)) (some (sign ^^^ (at1 (at2 ASIF_HARD_SIN i) 1#32))) none) 44) none

def cosHit (ax : W) : Option W := cond (filter ASIF_BLOOM1_COS ASIF_BLOOM2_COS ax)
  (search (fun k => let i : W := BitVec.ofNat 32 k
    cond (ax == (at1 (at2 ASIF_HARD_COS i) 0#32)) (some (at1 (at2 ASIF_HARD_COS i) 1#32)) none) 46) none

theorem hit_or (b : Bool) (s : Option W) (v : W) : cond b (match s with | some r => r | none => v) v = (cond b s none).getD v := by
  cases b
  · rfl
  · cases s <;> rfl

/-- **The whole of `sinf`**: infinities and NaN, `|x| < 2^-12`, the table, and `sinBody` of the magnitude with the sign of the input. -/
theorem sinf_shape (x : W) : as_if_sinf_cr x = cond (BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32)) (fsub x x)
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32) x
      ((sinHit (x &&& 0x80000000#32) (x &&& 0x7fffffff#32)).getD (sinBody (x &&& 0x7fffffff#32) ^^^ (x &&& 0x80000000#32)))) := by
  unfold sinHit
  rw [← hit_or]
  rfl

/-- **The whole of `cosf`.** -/
theorem cosf_shape (x : W) : as_if_cosf_cr x = cond (BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32)) (fsub x x)
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32) 0x3f800000#32
      ((cosHit (x &&& 0x7fffffff#32)).getD (cosBody (x &&& 0x7fffffff#32)))) := by
  unfold cosHit
  rw [← hit_or]
  rfl

theorem sincosf_shape (x : W) : as_if_sincosf_cr x = (as_if_sinf_cr x, as_if_cosf_cr x) := rfl

end AsIf.Trig.Reduce
