import AsIf.MathCore.Source

/-!
# The parts of `as_if_j0f_cr` and `as_if_j1f_cr`

The programs of `as_if_j0f_cr` and `as_if_j1f_cr` come to their last part on two ways: the Bloom
filters exclude `x`, or the search finds no case. Each `source` is the definition with that part
(`last`) as a parameter, so that a proof needs it only once.
-/

namespace AsIf.Machine.Math32

open AsIf.MathCore

namespace J0f

/-- The function without the special values and the table of cases. -/
def last (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let xf : W := ax
  cond (BitVec.ule ax 0x40000000#32)
      (let x2 : DF := (asif_df_2prod xf xf)
      let r : DF := (asif_bessel_eval_df_poly ASIF_J0_S0_HI ASIF_J0_S0_LO 12#32 x2)
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ule ax 0x40866666#32)
      (let d : DF := (asif_df_2sum xf (fneg 0x4019e8a9#32))
      let d := (asif_df_add_f d (fneg 0x33e971b4#32))
      let d := (asif_df_add_f d (fneg 0xa507a9cf#32))
      let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J0_S1_HI ASIF_J0_S1_LO 16#32 d))
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ult ax 0x41000000#32)
      (let d : DF := (asif_df_2sum xf (fneg 0x40b0a47b#32))
      let d := (asif_df_add_f d (fneg 0xb39a7a37#32))
      let d := (asif_df_add_f d (fneg 0xa73a2beb#32))
      let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J0_S2_HI ASIF_J0_S2_LO 20#32 d))
      (fadd r.hi r.lo))
    <|
  let (r2, r) := (asif_bessel_payne_hanek xf)
  let q : W := r2
  let (sv, cv) := (asif_mc_sincos_reduced r)
  let (cchi, schi) :=
    cond (q == 0#32)
      (let cchi := cv
      let schi := sv
      (cchi, schi))
      (let (cchi, schi) :=
        cond (q == 1#32)
          (let cchi := (DF.mk (fneg sv.hi) (fneg sv.lo))
          let schi := cv
          (cchi, schi))
          (let (cchi, schi) :=
            cond (q == 2#32)
              (let cchi := (DF.mk (fneg cv.hi) (fneg cv.lo))
              let schi := (DF.mk (fneg sv.hi) (fneg sv.lo))
              (cchi, schi))
              (let cchi := sv
              let schi := (DF.mk (fneg cv.hi) (fneg cv.lo))
              (cchi, schi))
          (cchi, schi))
      (cchi, schi))
  let invx :=
    cond (BitVec.ult ax 0x7e000000#32)
      (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xf 0x00000000#32))
      invx)
      (let xs : W := (fmul xf 0x1f800000#32)
      let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32)
          (DF.mk xs 0x00000000#32)) 0x1f800000#32)
      invx)
  let (P, Q) :=
    cond (BitVec.ult ax 0x5c000000#32)
      (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
      let P := (asif_bessel_eval_df_poly ASIF_J0_P_HI ASIF_J0_P_LO 12#32 u)
      let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J0_Q_HI ASIF_J0_Q_LO 12#32 u) invx)
      (P, Q))
      (let P := (DF.mk 0x3f800000#32 0x00000000#32)
      let Q := (asif_df_mul_f invx (fneg 0x3e000000#32))
      (P, Q))
  let osc : DF := (asif_df_add (asif_df_mul P cchi) (asif_df_mul
      (DF.mk (fneg Q.hi) (fneg Q.lo)) schi))
  let e : W := ((ax >>> 23) - 127#32)
  let k : W := (e.sshiftRight 1)
  let em : W := (e - (2#32 * k))
  let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
  let isq : DF := (asif_bessel_inv_sqrt_norm xm)
  let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
  let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
  (asif_mc_scale_df_pow2 res (-k))

/-- The special values and the table of cases. The result in the last case is `r`. -/
def outer (x r : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          (0x7fc00000#32)
        <|
      0x00000000#32)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (0x3f800000#32)
    <|
  cond (((((at64 ASIF_BLOOM1_J0 ((ax * 0x9e3779b1#32) >>> 30)) >>>
      (((ax * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&&
      ((at64 ASIF_BLOOM2_J0 ((ax * 0x85ebca6b#32) >>> 30)) >>>
      (((ax * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_J0 _hi) 0#32)) (some
              (at1 (at2 ASIF_HARD_J0 _hi) 1#32)) none) 54
      match found3 with
      | some r => r
      | none =>
        r)
    <|
  r

theorem source (x : W) : as_if_j0f_cr x = outer x (last x) := by
  unfold as_if_j0f_cr outer last
  rfl

end J0f

namespace J1f

/-- The function without the special values and the table of cases. -/
def last (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  let xf : W := ax
  let mag :=
    cond (BitVec.ule ax 0x40000000#32)
      (let x2 : DF := (asif_df_2prod xf xf)
      let r : DF := (asif_df_mul_f
          (asif_bessel_eval_df_poly ASIF_J1_S0_HI ASIF_J1_S0_LO 12#32 x2) xf)
      let mag := (fadd r.hi r.lo)
      mag)
      (let mag :=
        cond (BitVec.ule ax 0x40b00000#32)
          (let d : DF := (asif_df_2sum xf (fneg 0x40753aac#32))
          let d := (asif_df_add_f d (fneg 0xb3a5090f#32))
          let d := (asif_df_add_f d (fneg 0xa76b00ab#32))
          let r : DF := (asif_df_mul d
              (asif_bessel_eval_df_poly ASIF_J1_S1_HI ASIF_J1_S1_LO 18#32 d))
          let mag := (fadd r.hi r.lo)
          mag)
          (let mag :=
            cond (BitVec.ult ax 0x41000000#32)
              (let d : DF := (asif_df_2sum xf (fneg 0x40e07fb0#32))
              let d := (asif_df_add_f d (fneg 0xb444b8db#32))
              let d := (asif_df_add_f d (fneg 0xa4d9136d#32))
              let r : DF := (asif_df_mul d
                  (asif_bessel_eval_df_poly ASIF_J1_S2_HI ASIF_J1_S2_LO 17#32 d))
              let mag := (fadd r.hi r.lo)
              mag)
              (let (r2, r) := (asif_bessel_payne_hanek xf)
              let q : W := ((r2 - 1#32) &&& 3#32)
              let (sv, cv) := (asif_mc_sincos_reduced r)
              let (cchi, schi) :=
                cond (q == 0#32)
                  (let cchi := cv
                  let schi := sv
                  (cchi, schi))
                  (let (cchi, schi) :=
                    cond (q == 1#32)
                      (let cchi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                      let schi := cv
                      (cchi, schi))
                      (let (cchi, schi) :=
                        cond (q == 2#32)
                          (let cchi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                          let schi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                          (cchi, schi))
                          (let cchi := sv
                          let schi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                          (cchi, schi))
                      (cchi, schi))
                  (cchi, schi))
              let invx :=
                cond (BitVec.ult ax 0x7e000000#32)
                  (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32)
                      (DF.mk xf 0x00000000#32))
                  invx)
                  (let xs : W := (fmul xf 0x1f800000#32)
                  let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32)
                      (DF.mk xs 0x00000000#32)) 0x1f800000#32)
                  invx)
              let (P, Q) :=
                cond (BitVec.ult ax 0x5c000000#32)
                  (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
                  let P := (asif_bessel_eval_df_poly ASIF_J1_P_HI ASIF_J1_P_LO 12#32 u)
                  let Q := (asif_df_mul
                      (asif_bessel_eval_df_poly ASIF_J1_Q_HI ASIF_J1_Q_LO 12#32 u) invx)
                  (P, Q))
                  (let P := (DF.mk 0x3f800000#32 0x00000000#32)
                  let Q := (asif_df_mul_f invx 0x3ec00000#32)
                  (P, Q))
              let osc : DF := (asif_df_add (asif_df_mul P cchi)
                  (asif_df_mul (DF.mk (fneg Q.hi) (fneg Q.lo)) schi))
              let e : W := ((ax >>> 23) - 127#32)
              let k : W := (e.sshiftRight 1)
              let em : W := (e - (2#32 * k))
              let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
              let isq : DF := (asif_bessel_inv_sqrt_norm xm)
              let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
              let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
              let mag := (asif_mc_scale_df_pow2 res (-k))
              mag)
          mag)
      mag)
  (mag ^^^ sign)

/-- The special values and the table of cases. The result in the last case is `r`. -/
def outer (x r : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          (0x7fc00000#32)
        <|
      sign)
    <|
  cond (BitVec.ult ax 0x39000000#32)
      (cond (ax == 0#32)
          (x)
        <|
      cond (BitVec.ult ax 0x1000000#32)
          ((sign ||| (ax >>> 1)))
        <|
      (sign ||| (ax - 0x800000#32)))
    <|
  cond (((((at64 ASIF_BLOOM1_J1 ((ax * 0x9e3779b1#32) >>> 30)) >>>
      (((ax * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&&
      ((at64 ASIF_BLOOM2_J1 ((ax * 0x85ebca6b#32) >>> 30)) >>>
      (((ax * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_J1 _hi) 0#32)) (some
              (sign ^^^ (at1 (at2 ASIF_HARD_J1 _hi) 1#32))) none) 49
      match found3 with
      | some r => r
      | none =>
        r)
    <|
  r

theorem source (x : W) : as_if_j1f_cr x = outer x (last x) := by
  unfold as_if_j1f_cr outer last
  rfl

end J1f

end AsIf.Machine.Math32
