import AsIf.Machine.Math32.Lists

/-!
# Functions with a table of hard cases

`as_if_tgammaf_cr`, `as_if_digammaf_cr` and `as_if_lgammaf_cr` look for the argument in a table if
two Bloom filters say that it may be there. The evaluation (`main`) follows in both cases. `source`
is the definition with the evaluation as a parameter, so that a proof needs it only once.
-/

namespace AsIf.Machine.Math32

open AsIf.MathCore

namespace Tgammaf

/-- The function where the table has no result. -/
def main (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sx : W := (ux >>> 31)
  cond (BitVec.ult ax 0x32800000#32)
      (cond (BitVec.ult ax 0x25000000#32)
          (let (ex, mx) :=
            cond (BitVec.ult ax 0x800000#32)
              (let lz : W := ((clz ax) - 8#32)
              let ex := ((-126#32) - lz)
              let mx := (((sx <<< 31) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32)) ||| 0x3f800000#32)
              (ex, mx))
              (let ex := ((ax >>> 23) - 127#32)
              let mx := (((sx <<< 31) ||| (ax &&& 0x7fffff#32)) ||| 0x3f800000#32)
              (ex, mx))
          let q : W := (fdiv 0x3f800000#32 mx)
          let uq : W := q
          (uq + ((-ex) <<< 23)))
        <|
      let xs : W := (fmul x 0x5f800000#32)
      let q : W := (fdiv 0x3f800000#32 xs)
      let r : W := (fmaf (fneg q) xs 0x3f800000#32)
      let eg : DF := (DF.mk 0x3f13c468#32 0x32127677#32)
      let egx : DF := (asif_df_mul_f eg x)
      let c2x2 : DF := (asif_df_2prod (fmul 0x3f7d32c6#32 x) x)
      let num : DF := (asif_df_add (asif_df_add (asif_df_2sum r (fneg egx.hi)) (DF.mk (fneg egx.lo)
          0x00000000#32)) c2x2)
      let uq : W := q
      let uq_mag : W := (uq &&& 0x7fffffff#32)
      let uq_sgn : W := (uq &&& 0x80000000#32)
      let eq : W := (((uq_mag >>> 23) &&& 255#32) - 127#32)
      let half_up : W := (((eq - 24#32) + 127#32) <<< 23)
      let half_dn : W := (cond ((uq_mag &&& 0x7fffff#32) == 0#32) (fmul half_up 0x3f000000#32)
          half_up)
      let a_xs : W := (fabsf xs)
      let dup : DF := (asif_df_add_f num (fneg (fmul half_up a_xs)))
      let ddn : DF := (asif_df_add_f num (fmul half_dn a_xs))
      let res_mag : W := (uq_mag + (64#32 <<< 23))
      let res_mag :=
        cond ((flt 0x00000000#32 dup.hi) || ((feq dup.hi 0x00000000#32) && (flt 0x00000000#32
            dup.lo)))
          (let res_mag := (res_mag + 1#32)
          res_mag)
          (let res_mag :=
            cond ((flt ddn.hi 0x00000000#32) || ((feq ddn.hi 0x00000000#32) && (flt ddn.lo
                0x00000000#32)))
              (let res_mag := (res_mag - 1#32)
              res_mag)
              (res_mag)
          res_mag)
      (uq_sgn ||| res_mag))
    <|
  cond (BitVec.ult ax 0x3f000000#32)
      (cond (!(sx != 0))
          (let t : DF := (asif_df_2sum (fneg 0x3f000000#32) x)
          let g : DF := (asif_tgamma_25_df t)
          let d : DF := (asif_df_mul_f (asif_df_2sum 0x3f800000#32 x) x)
          let r : DF := (asif_df_div g d)
          (fadd r.hi r.lo))
        <|
      let t : DF := (asif_df_2sum 0x3f000000#32 x)
      let g : DF := (asif_tgamma_25_df t)
      let d : DF := (asif_df_mul_f (asif_df_mul (asif_df_2sum 0x3f800000#32 x) (asif_df_2sum
          0x40000000#32 x)) x)
      let r : DF := (asif_df_div g d)
      (fadd r.hi r.lo))
    <|
  cond (!(sx != 0))
      (let (r3, sc) := (asif_tgamma_pos_df (DF.mk x 0x00000000#32))
      let g : DF := r3
      (asif_mc_scale_df_pow2 g sc))
    <|
  let nf : W := (floorf (fadd x 0x3f000000#32))
  let n : W := (toInt nf)
  let r : W := (fsub x nf)
  let s : DF := (asif_tgamma_sinpi_half_df r)
  let s :=
    cond ((n &&& 1#32) != 0)
      (let s := { s with hi := (fneg s.hi) }
      let s := { s with lo := (fneg s.lo) }
      s)
      (s)
  let (r4, sc) := (asif_tgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x)))
  let gp : DF := r4
  let pi : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
  let res : DF := (asif_df_div pi (asif_df_mul s gp))
  (asif_mc_scale_df_pow2 res (-sc))

/-- The cases before that, and the table. The result in the last case is `r`. -/
def start (x r : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sx : W := (ux >>> 31)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond ((BitVec.ult 0x7f800000#32 ax) || (sx != 0))
          (0x7fc00000#32)
        <|
      0x7f800000#32)
    <|
  cond (ax == 0#32)
      (((sx <<< 31) ||| 0x7f800000#32))
    <|
  let next1 := fun _ =>
    let next2 := fun (_ : Unit) => r
    cond ((((ASIF_BLOOM1_TGAMMA >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&& (ASIF_BLOOM2_TGAMMA
        >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
        (let found5 := search (fun k =>
            let _hi : W := BitVec.ofNat 32 k
            cond (ux == (at1 (at2 ASIF_HARD_TGAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_TGAMMA
                _hi) 1#32)) none) 32
        match found5 with
        | some r => r
        | none =>
          next2 ())
      <|
    next2 ()
  cond (!(sx != 0))
      (cond ((BitVec.ule 0x420c2910#32 ux) || (BitVec.ule ux 0x200000#32))
          (0x7f800000#32)
        <|
      next1 ())
    <|
  cond (BitVec.ule ax 0x200000#32)
      (0xff800000#32)
    <|
  cond (BitVec.ule 0x4b000000#32 ax)
      (0x7fc00000#32)
    <|
  let next6 := fun _ =>
    next1 ()
  cond (BitVec.ule 0x3f800000#32 ax)
      (let fl : W := (floorf x)
      cond (feq fl x)
          (0x7fc00000#32)
        <|
      cond (fle x (fneg 0x42280000#32))
          ((cond (((toInt fl) &&& 1#32) != 0) 0x80000000#32 0#32))
        <|
      next6 ())
    <|
  next6 ()

theorem source (x : W) : as_if_tgammaf_cr x = start x (main x) := by
  unfold as_if_tgammaf_cr start main; rfl

simproc_decl cases (start _ _) := Cases.hardCases

end Tgammaf

namespace Digammaf

/-- The function where the table has no result. -/
def main (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult ax 0x32800000#32)
      (cond (BitVec.ule ax 0x200000#32)
          ((cond (sgn != 0) 0x7f800000#32 0xff800000#32))
        <|
      let (sx, k_shift) :=
        cond (BitVec.ult ax 0x800000#32)
          (let lz : W := ((clz ax) - 8#32)
          let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
          let k_shift := ((-126#32) - lz)
          (sx, k_shift))
          (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
          let k_shift := ((ax >>> 23) - 127#32)
          (sx, k_shift))
      let invs : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk sx 0x00000000#32))
      let invs :=
        cond (!(sgn != 0))
          (let invs := { invs with hi := (fneg invs.hi) }
          let invs := { invs with lo := (fneg invs.lo) }
          invs)
          (invs)
      let invs :=
        cond (BitVec.ule 0x26800000#32 ax)
          (let sc : W := ((k_shift + 127#32) <<< 23)
          let neg_g : DF := (DF.mk 0xbf13c468#32 0x31e4127a#32)
          let invs := (asif_df_add invs (asif_df_mul_f neg_g sc))
          invs)
          (invs)
      (asif_mc_scale_df_pow2 invs (-k_shift)))
    <|
  cond (!(sgn != 0))
      (cond (BitVec.ule 0x57800000#32 ux)
          ((as_if_logf_cr x))
        <|
      let r : DF := (asif_digamma_pos_df (DF.mk x 0x00000000#32))
      (fadd r.hi r.lo))
    <|
  let nf : W := (rintf x)
  let r : W := (fsub x nf)
  cond (feq r 0x00000000#32)
      (0x7fc00000#32)
    <|
  let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
  let ar : W := (fabsf r)
  let (sv, cv) :=
    cond (fle ar 0x3e800000#32)
      (let th : DF := (asif_df_mul_f pi_df ar)
      let (sv, cv) := (asif_mc_sincos_reduced th)
      (sv, cv))
      (let th : DF := (asif_df_mul_f pi_df (fsub 0x3f000000#32 ar))
      let (cv, sv) := (asif_mc_sincos_reduced th)
      (sv, cv))
  let picot : DF := (asif_df_mul pi_df (asif_df_div cv sv))
  let picot :=
    cond (flt r 0x00000000#32)
      (let picot := { picot with hi := (fneg picot.hi) }
      let picot := { picot with lo := (fneg picot.lo) }
      picot)
      (picot)
  let psi1mx : DF := (asif_digamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x)))
  let res : DF := (asif_df_add psi1mx (DF.mk (fneg picot.hi) (fneg picot.lo)))
  (fadd res.hi res.lo)

/-- The cases before that, and the table. The result in the last case is `r`. -/
def start (x r : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sgn : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (ax == 0#32)
      ((cond (sgn != 0) 0x7f800000#32 0xff800000#32))
    <|
  cond (ax == 0x7f800000#32)
      ((cond (sgn != 0) 0x7fc00000#32 x))
    <|
  cond ((sgn != 0) && (BitVec.ule 0x4b000000#32 ax))
      (0x7fc00000#32)
    <|
  let _h1 : W := ((ux * 0x9e3779b1#32) >>> 24)
  let _h2 : W := ((ux * 0x85ebca6b#32) >>> 24)
  let next1 := fun (_ : Unit) => r
  cond (((((at1 ASIF_BLOOM1_DIGAMMA (_h1 >>> 5)) >>> (_h1 &&& 31#32).toNat) &&& ((at1
      ASIF_BLOOM2_DIGAMMA (_h2 >>> 5)) >>> (_h2 &&& 31#32).toNat)) &&& 1#32) != 0#32)
      (let found2 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_DIGAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_DIGAMMA
              _hi) 1#32)) none) 102
      match found2 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

theorem source (x : W) : as_if_digammaf_cr x = start x (main x) := by
  unfold as_if_digammaf_cr start main; rfl

simproc_decl cases (start _ _) := Cases.hardCases

end Digammaf

namespace Lgammaf

/-- The function where the table has no result. -/
def main (x : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sx : W := (ux >>> 31)
  cond (!(sx != 0))
      (cond (BitVec.ule 0x7c44af8e#32 ux)
          (0x7f800000#32)
        <|
      cond ((ux == 0x3f800000#32) || (ux == 0x40000000#32))
          (0x00000000#32)
        <|
      let r : DF := (asif_lgamma_pos_df (DF.mk x 0x00000000#32))
      (fadd r.hi r.lo))
    <|
  cond (BitVec.ule 0x4b000000#32 ax)
      (0x7f800000#32)
    <|
  let next2 := fun _ =>
    cond (BitVec.ult ax 0x3f000000#32)
        (let xdf : DF := (DF.mk x 0x00000000#32)
        let lg2 : DF := (asif_df_mul xdf (asif_lgamma_2_div_t xdf))
        let lnax : DF := (asif_lgamma_log_df_pos (DF.mk (fneg x) 0x00000000#32))
        let lnxp1 : DF := (asif_lgamma_log1p_df xdf)
        let r : DF := (asif_df_add (asif_df_add lg2 (DF.mk (fneg lnax.hi) (fneg lnax.lo))) (DF.mk
            (fneg lnxp1.hi) (fneg lnxp1.lo)))
        (fadd r.hi r.lo))
      <|
    let nf : W := (floorf (fadd x 0x3f000000#32))
    let r : W := (fabsf (fsub x nf))
    let sr : DF := (asif_lgamma_sinpi_half_df r)
    let lns : DF := (asif_lgamma_log_df_pos sr)
    let lg1mx : DF := (asif_lgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x)))
    let lnpi : DF := (DF.mk 0x3f928682#32 0x330e7a1c#32)
    let res : DF := (asif_df_add (asif_df_add lnpi (DF.mk (fneg lns.hi) (fneg lns.lo))) (DF.mk
        (fneg lg1mx.hi) (fneg lg1mx.lo)))
    (fadd res.hi res.lo)
  cond (BitVec.ule 0x3f800000#32 ax)
      (let fl : W := (floorf x)
      cond (feq fl x)
          (0x7f800000#32)
        <|
      next2 ())
    <|
  next2 ()

/-- The cases before that, and the table. The result in the last case is `r`. -/
def start (x r : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  cond (BitVec.ule 0x7f800000#32 ax)
      (cond (BitVec.ult 0x7f800000#32 ax)
          (0x7fc00000#32)
        <|
      0x7f800000#32)
    <|
  cond (ax == 0#32)
      (0x7f800000#32)
    <|
  let next1 := fun (_ : Unit) => r
  cond (((((at64 ASIF_BLOOM1_LGAMMA ((ux * 0x9e3779b1#32) >>> 30)) >>> (((ux * 0x9e3779b1#32) >>>
      24) &&& 63#32).toNat) &&& ((at64 ASIF_BLOOM2_LGAMMA ((ux * 0x85ebca6b#32) >>> 30)) >>> (((ux
          * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_LGAMMA _hi) 0#32)) (some (at1 (at2 ASIF_HARD_LGAMMA _hi)
              1#32)) none) 105
      match found3 with
      | some r => r
      | none =>
        next1 ())
    <|
  next1 ()

theorem source (x : W) : as_if_lgammaf_cr x = start x (main x) := by
  unfold as_if_lgammaf_cr start main; rfl

simproc_decl cases (start _ _) := Cases.hardCases

end Lgammaf

end AsIf.Machine.Math32
