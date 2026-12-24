import AsIf.MathCore.Source

/-!
# The parts of `as_if_dawsnf_cr`

The program of `as_if_dawsnf_cr` comes to the evaluation of the function on several ways: the Bloom
filters exclude `x`, or the search finds no case. `source` is the definition with that evaluation
(`last`) as a parameter, so that a proof needs it only once.
-/

namespace AsIf.Machine.Math32.Dawsn

open AsIf.MathCore

/-- The asymptotic series, for `a` from 8 on. -/
def tail (a : W) : DF :=
  let a2 : DF := (asif_df_2prod a a)
  let w : DF := (asif_df_div (DF.mk 0x3f000000#32 0x00000000#32) a2)
  let s : DF × DF := loop (fun k (term, sum) =>
      let k : W := 1#32 + BitVec.ofNat 32 k
      let term := (asif_df_mul_f (asif_df_mul term w) (ofInt ((2#32 * k) - 1#32)))
      let sum := (asif_df_add sum term)
      (term, sum)) 15 (DF.mk 0x3f800000#32 0x00000000#32, DF.mk 0x3f800000#32 0x00000000#32)
  asif_df_div s.2 (DF.mk (fmul 0x40000000#32 a) 0x00000000#32)

/-- The function for a positive `a`, before the last addition. -/
def value (a : W) : DF :=
  cond (fle a 0x3fa00000#32)
    (asif_df_mul_f (asif_dawsn_eval_df_poly ASIF_DAWSN_M0 20#32 (asif_df_2prod a a)) a) <|
  cond (flt a 0x40100000#32)
    (asif_dawsn_eval_df_poly ASIF_DAWSN_P1 18#32 ⟨fsub a 0x3fe00000#32, 0#32⟩) <|
  cond (flt a 0x40600000#32)
    (asif_dawsn_eval_df_poly ASIF_DAWSN_P2 18#32 ⟨fsub a 0x40380000#32, 0#32⟩) <|
  cond (flt a 0x40a80000#32)
    (asif_dawsn_eval_df_poly ASIF_DAWSN_P3 18#32 ⟨fsub a 0x408c0000#32, 0#32⟩) <|
  cond (flt a 0x41000000#32)
    (asif_dawsn_eval_df_poly ASIF_DAWSN_P4 18#32 ⟨fsub a 0x40d40000#32, 0#32⟩) <|
  tail a

def last (x : W) : W :=
  (x &&& 0x80000000#32) ||| fadd (value (x &&& 0x7fffffff#32)).hi (value (x &&& 0x7fffffff#32)).lo

/-- The cases without a series. The result in the last case is `r`. -/
def outer (x r : W) : W :=
  let ax : W := x &&& 0x7fffffff#32
  let sgn : W := x &&& 0x80000000#32
  cond (BitVec.ult 0x7f800000#32 ax) (fadd x x) <|
  cond (ax == 0#32) x <|
  cond (ax == 0x7f800000#32) sgn <|
  cond (BitVec.ult ax 0x39000000#32) x <|
  cond (BitVec.ule 0x46800000#32 ax)
    (cond (BitVec.ult ax 0x7e000000#32)
      (sgn ||| (asif_mc_dawson_tail ax (fdiv 0x3f000000#32 ax)))
      (sgn ||| (asif_mc_scale_df_pow2
        (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨(127#32 <<< 23) ||| (ax &&& 0x7fffff#32), 0#32⟩)
        ((-((ax >>> 23) - 127#32)) - 1#32)))) <|
  let h1 : W := (x * 0x9e3779b1#32) >>> 24
  let h2 : W := (x * 0x85ebca6b#32) >>> 24
  cond (((((at1 ASIF_BLOOM1_DAWSN (h1 >>> 5)) >>> (h1 &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_DAWSN (h2 >>> 5)) >>> (h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k =>
        cond (x == at1 (at2 ASIF_HARD_DAWSN (BitVec.ofNat 32 k)) 0#32)
          (some (at1 (at2 ASIF_HARD_DAWSN (BitVec.ofNat 32 k)) 1#32)) none) 30 with
      | some r => r
      | none => r)
    r

/-- The definition in Source.lean. -/
theorem source (x : W) : as_if_dawsnf_cr x = outer x (last x) := by
  unfold as_if_dawsnf_cr outer last value tail
  rfl

end AsIf.Machine.Math32.Dawsn
