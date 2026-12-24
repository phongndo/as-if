import AsIf.Machine.Math32.Lists

/-!
# `as_if_y0f_cr`, `as_if_y1f_cr` and `as_if_i1ef_cr` in pieces

These functions look for the argument in a table of hard cases if two Bloom filters say that it may
be there, and evaluate after that. From 8 on `y0` and `y1` have four cases for the quadrant of the
phase, and the rest is behind each of them. So a proof that follows all paths meets the same code
two and eight times. The proofs cut the program behind the table and behind the quadrant. Here are
the definitions of Source.lean, split at the same places. `source` says that nothing has changed.
-/

namespace AsIf.Machine.Math32

open AsIf.MathCore

namespace Y0f

/-- The cosine and the sine of the phase, from 8 on. -/
def turn (x : W) : DF × DF :=
  let (r2, r) := (asif_bessel_payne_hanek x)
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
  (cchi, schi)

/-- The function from 8 on, for the cosine and the sine `c` of the phase. -/
def rest (x : W) (c : DF × DF) : W :=
  let ux : W := x
  let (cchi, schi) := c
  let invx :=
    cond (BitVec.ult ux 0x7e000000#32)
      (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
      invx)
      (let xs : W := (fmul x 0x1f800000#32)
      let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xs
          0x00000000#32)) 0x1f800000#32)
      invx)
  let (P, Q) :=
    cond (BitVec.ult ux 0x5c000000#32)
      (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
      let P := (asif_bessel_eval_df_poly ASIF_J0_P_HI ASIF_J0_P_LO 12#32 u)
      let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J0_Q_HI ASIF_J0_Q_LO 12#32 u) invx)
      (P, Q))
      (let P := (DF.mk 0x3f800000#32 0x00000000#32)
      let Q := (asif_df_mul_f invx (fneg 0x3e000000#32))
      (P, Q))
  let osc : DF := (asif_df_add (asif_df_mul P schi) (asif_df_mul Q cchi))
  let e : W := ((ux >>> 23) - 127#32)
  let k : W := (e.sshiftRight 1)
  let em : W := (e - (2#32 * k))
  let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
  let isq : DF := (asif_bessel_inv_sqrt_norm xm)
  let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
  let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
  (asif_mc_scale_df_pow2 res (-k))

/-- The function where the table has no result. -/
def main (x : W) : W :=
  let ux : W := x
  let two_o_pi : DF := (DF.mk 0x3f22f983#32 0x32dc9c88#32)
  cond (BitVec.ule ux 0x3f400000#32)
      (let lnx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
      let (j0_v, ry0) :=
        cond (BitVec.ult ux 0x32800000#32)
          (let j0_v := (DF.mk 0x3f800000#32 0x00000000#32)
          let ry0 := (DF.mk (at1 ASIF_Y0_S0_HI 0#32) (at1 ASIF_Y0_S0_LO 0#32))
          (j0_v, ry0))
          (let x2 : DF := (asif_df_2prod x x)
          let j0_v := (asif_bessel_eval_df_poly ASIF_J0_S0_HI ASIF_J0_S0_LO 12#32 x2)
          let ry0 := (asif_bessel_eval_df_poly ASIF_Y0_S0_HI ASIF_Y0_S0_LO 10#32 x2)
          (j0_v, ry0))
      let t : DF := (asif_df_mul two_o_pi (asif_df_mul lnx j0_v))
      let t := { t with lo := (fmaf (fmul lnx.hi j0_v.hi) 0x25a94fe1#32 t.lo) }
      let r : DF := (asif_df_add t ry0)
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ule ux 0x3fb00000#32)
      (let d : DF := (asif_df_2sum x (fneg 0x3f64c176#32))
      let d := (asif_df_add_f d (fneg 0xb2657d03#32))
      let d := (asif_df_add_f d (fneg 0x258f54e9#32))
      let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y0_S1_HI ASIF_Y0_S1_LO 21#32 d))
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ule ux 0x40400000#32)
      (let d : DF := (asif_df_2sum x (fneg 0x400c0000#32))
      let r : DF := (asif_bessel_eval_df_poly ASIF_Y0_S2_HI ASIF_Y0_S2_LO 22#32 d)
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ule ux 0x40b00000#32)
      (let d : DF := (asif_df_2sum x (fneg 0x407d4a9a#32))
      let d := (asif_df_add_f d (fneg 0x33d9856a#32))
      let d := (asif_df_add_f d (fneg 0xa707c1ac#32))
      let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y0_S3_HI ASIF_Y0_S3_LO 19#32 d))
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ult ux 0x41000000#32)
      (let d : DF := (asif_df_2sum x (fneg 0x40e2c0ee#32))
      let d := (asif_df_add_f d (fneg 0x339ce420#32))
      let d := (asif_df_add_f d (fneg 0x2739a22d#32))
      let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y0_S4_HI ASIF_Y0_S4_LO 16#32 d))
      (fadd r.hi r.lo))
    <|
  rest x (turn x)

/-- The cases before that, and the table. The result in the last case is `r`. -/
def start (x r : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ule 0x7f800000#32 ux)
      (cond (ux == 0x7f800000#32)
          (0x00000000#32)
        <|
      0x7fc00000#32)
    <|
  let next1 := fun (_ : Unit) => r
  cond (((((at64 ASIF_BLOOM1_Y0 ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24)
      &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_Y0 ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux *
      0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_Y0 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_Y0 _hi) 1#32))
              none) 93
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

theorem source (x : W) : as_if_y0f_cr x = start x (main x) := by
  unfold as_if_y0f_cr start main turn rest; rfl

simproc_decl cases (start _ _) := Cases.hardCases

end Y0f

namespace Y1f

/-- The cosine and the sine of the phase, from 8 on. -/
def turn (x : W) : DF × DF :=
  let (r2, r) := (asif_bessel_payne_hanek x)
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
  (cchi, schi)

/-- The function from 8 on, for the cosine and the sine `c` of the phase. -/
def rest (x : W) (c : DF × DF) : W :=
  let ux : W := x
  let (cchi, schi) := c
  let invx :=
    cond (BitVec.ult ux 0x7e000000#32)
      (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
      invx)
      (let xs : W := (fmul x 0x1f800000#32)
      let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xs
          0x00000000#32)) 0x1f800000#32)
      invx)
  let (P, Q) :=
    cond (BitVec.ult ux 0x5c000000#32)
      (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
      let P := (asif_bessel_eval_df_poly ASIF_J1_P_HI ASIF_J1_P_LO 12#32 u)
      let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J1_Q_HI ASIF_J1_Q_LO 12#32 u) invx)
      (P, Q))
      (let P := (DF.mk 0x3f800000#32 0x00000000#32)
      let Q := (asif_df_mul_f invx 0x3ec00000#32)
      (P, Q))
  let osc : DF := (asif_df_add (asif_df_mul P schi) (asif_df_mul Q cchi))
  let e : W := ((ux >>> 23) - 127#32)
  let k : W := (e.sshiftRight 1)
  let em : W := (e - (2#32 * k))
  let xm : W := (((em + 127#32) <<< 23) ||| (ux &&& 0x7fffff#32))
  let isq : DF := (asif_bessel_inv_sqrt_norm xm)
  let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
  let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
  (asif_mc_scale_df_pow2 res (-k))

/-- The function where the table has no result. -/
def main (x : W) : W :=
  let ux : W := x
  let two_o_pi : DF := (DF.mk 0x3f22f983#32 0x32dc9c88#32)
  cond (BitVec.ult ux 0x32800000#32)
      (let (ex, m_bits) :=
        cond (BitVec.ult ux 0x800000#32)
          (let lz : W := ((clz ux) - 8#32)
          let ex := ((-126#32) - lz)
          let m_bits := ((ux <<< lz.toNat) &&& 0x7fffff#32)
          (ex, m_bits))
          (let ex := ((ux >>> 23) - 127#32)
          let m_bits := (ux &&& 0x7fffff#32)
          (ex, m_bits))
      cond (m_bits == 0x40a608#32)
          (cond (BitVec.sle 130#32 (-ex))
              (0xff800000#32)
            <|
          (0xbed89169#32 + ((-ex) <<< 23)))
        <|
      let mx : W := (0x3f800000#32 ||| m_bits)
      let neg_t : DF := (DF.mk (fneg two_o_pi.hi) (fneg two_o_pi.lo))
      let q : DF := (asif_df_div neg_t (DF.mk mx 0x00000000#32))
      (asif_mc_scale_df_pow2 q (-ex)))
    <|
  cond (BitVec.ule ux 0x3fc00000#32)
      (let x2 : DF := (asif_df_2prod x x)
      let lnx : DF := (asif_lgamma_log_df_pos (DF.mk x 0x00000000#32))
      let j1_v : DF := (asif_df_mul_f (asif_bessel_eval_df_poly ASIF_J1_S0_HI ASIF_J1_S0_LO 12#32
          x2) x)
      let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
      let inner : DF := (asif_df_add (asif_df_mul lnx j1_v) (DF.mk (fneg invx.hi) (fneg invx.lo)))
      let lead : DF := (asif_df_mul two_o_pi inner)
      let lead := { lead with lo := (fmaf inner.hi 0x25a94fe1#32 lead.lo) }
      let ry1 : DF := (asif_df_mul_f (asif_bessel_eval_df_poly ASIF_Y1_S0_HI ASIF_Y1_S0_LO 12#32
          x2) x)
      let r : DF := (asif_df_add lead ry1)
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ule ux 0x40500000#32)
      (let d : DF := (asif_df_2sum x (fneg 0x400c9df7#32))
      let d := (asif_df_add_f d (fneg 0xb3b200dc#32))
      let d := (asif_df_add_f d (fneg 0x26b90b87#32))
      let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y1_S1_HI ASIF_Y1_S1_LO 22#32 d))
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ule ux 0x40900000#32)
      (let d : DF := (asif_df_2sum x (fneg 0x40780000#32))
      let r : DF := (asif_bessel_eval_df_poly ASIF_Y1_S2_HI ASIF_Y1_S2_LO 15#32 d)
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ult ux 0x41000000#32)
      (let d : DF := (asif_df_2sum x (fneg 0x40adbff2#32))
      let d := (asif_df_add_f d (fneg 0x34687b03#32))
      let d := (asif_df_add_f d (fneg 0xa6c40309#32))
      let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_Y1_S3_HI ASIF_Y1_S3_LO 19#32 d))
      (fadd r.hi r.lo))
    <|
  rest x (turn x)

/-- The cases before that, and the table. The result in the last case is `r`. -/
def start (x r : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (0xff800000#32)
    <|
  cond (BitVec.ule 0x7f800000#32 ux)
      (cond (ux == 0x7f800000#32)
          (0x00000000#32)
        <|
      0x7fc00000#32)
    <|
  let next1 := fun (_ : Unit) => r
  cond (((((at64 ASIF_BLOOM1_Y1 ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>> 24)
      &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_Y1 ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux *
      0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_Y1 _hi) 0#32)) (some (at1 (at2 ASIF_HARD_Y1 _hi) 1#32))
              none) 67
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

theorem source (x : W) : as_if_y1f_cr x = start x (main x) := by
  unfold as_if_y1f_cr start main turn rest; rfl

simproc_decl cases (start _ _) := Cases.hardCases

end Y1f

namespace I1ef

/-- The result without the sign, for the argument without the sign. -/
def mag (ax : W) : W :=
  let fx : W := ax
  cond (flt fx 0x41000000#32)
    (let v :=
      cond (flt fx 0x40800000#32)
        (let t : DF := (asif_df_2prod fx fx)
        let u : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
        let v := (asif_df_mul_f (asif_ibessel_eval_df ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO 12#32 u) fx)
        v)
        (let v :=
          cond (flt fx 0x40c00000#32)
            (let v := (asif_ibessel_eval_df ASIF_I1_4_6_HI ASIF_I1_4_6_LO 14#32 (DF.mk (fsub fx
                0x40a00000#32) 0x00000000#32))
            v)
            (let v := (asif_ibessel_eval_df ASIF_I1_6_8_HI ASIF_I1_6_8_LO 14#32 (DF.mk (fsub fx
                0x40e00000#32) 0x00000000#32))
            v)
        v)
    let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg fx) 0x00000000#32))
    let ev : DF := r2
    let mag := (asif_mc_scale_df_pow2 (asif_df_mul v ev) ke)
    mag)
    (let e : W := ((ax >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let P :=
      cond (flt fx 0x4c800000#32)
        (let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
        let P :=
          cond (fle 0x41800000#32 fx)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x3f800000#32))
            let P := (asif_ibessel_eval_df ASIF_P1_0_16_HI ASIF_P1_0_16_LO 11#32 u)
            P)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x40400000#32))
            let P := (asif_ibessel_eval_df ASIF_P1_16_8_HI ASIF_P1_16_8_LO 12#32 u)
            P)
        P)
        (let P :=
          cond (BitVec.ult ax 0x57800000#32)
            (let P := (asif_df_fast2sum 0x3f800000#32 (fdiv (fneg 0x3ec00000#32) fx))
            P)
            (let P := (DF.mk 0x3f800000#32 0x00000000#32)
            P)
        P)
    let mag := (asif_mc_scale_df_pow2 (asif_df_mul P (asif_df_mul isq s2opi)) ((-k) - 1#32))
    mag)

/-- The function where the table has no result. -/
def main (x : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  (sign ||| mag ax)

/-- The cases before that, and the table. The result in the last case is `r`. -/
def start (x r : W) : W :=
  let ux : W := x
  let sign : W := (ux &&& 0x80000000#32)
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (ax == 0#32)
      (x)
    <|
  cond (BitVec.ule 0x7f800000#32 ax)
      ((cond (BitVec.ult 0x7f800000#32 ax) (fadd x x) sign))
    <|
  cond (BitVec.ult ax 0x1000000#32)
      (cond (BitVec.ult ax 0x800000#32)
          ((sign ||| (ax >>> 1)))
        <|
      (sign ||| ((0x800000#32 ||| (ax &&& 0x7fffff#32)) >>> 1)))
    <|
  cond ((BitVec.ule 0x58800000#32 ax) && ((ax &&& 0xffffff#32) == 0xd36d77#32))
      ((sign ||| (0x3f1eedec#32 - ((ax - 0x3ed36d77#32) >>> 1))))
    <|
  let next1 := fun (_ : Unit) => r
  cond ((((ASIF_BLOOM1_I1E >>> ((ax * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_I1E >>> ((ax *
      0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ax == (at1 (at2 ASIF_HARD_I1E _hi) 0#32)) (some (sign ||| (at1 (at2 ASIF_HARD_I1E
              _hi) 1#32))) none) 17
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

theorem source (x : W) : as_if_i1ef_cr x = start x (main x) := by
  unfold as_if_i1ef_cr start main mag; rfl

end I1ef

end AsIf.Machine.Math32
