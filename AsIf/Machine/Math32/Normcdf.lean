import AsIf.MathCore.Source

/-!
# The parts of `as_if_normcdff_cr`

The program of `as_if_normcdff_cr` comes to its last part on two ways: the Bloom filters exclude
`x`, or the search finds no case. `source` is the definition with that part (`last`) as a parameter,
so that a proof needs it only once.
-/

namespace AsIf.Machine.Math32.Normcdf

open AsIf.MathCore

/-- The function without the special values and the table of cases. -/
def last (x : W) : W :=
  let ax : W := (x &&& 0x7fffffff#32)
  let sign : W := (x &&& 0x80000000#32)
  let inv_s2 : DF := (DF.mk 0x3f3504f3#32 0x324fe77a#32)
  let fx : W := ax
  let t : DF := (asif_df_mul_f inv_s2 fx)
  cond (flt t.hi 0x3f000000#32)
      (let t2 : DF := (asif_df_mul t t)
      let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
      let p := loop (fun k p =>
          let i : W := 9#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i))
              (asif_df_mul p t2))
          p
        ) 10 p
      let et : DF := (asif_df_mul p t)
      let h_et : DF := (cond (sign != 0)
        (DF.mk (fmul (fneg 0x3f000000#32) et.hi) (fmul (fneg 0x3f000000#32) et.lo))
        (DF.mk (fmul 0x3f000000#32 et.hi) (fmul 0x3f000000#32 et.lo)))
      let s : DF := (asif_df_2sum 0x3f000000#32 h_et.hi)
      (asif_mc_rto_add3 s.hi s.lo h_et.lo))
    <|
  cond ((!(sign != 0)) || (flt t.hi 0x3fc00000#32))
      (cond (fle 0x40800000#32 t.hi)
          (0x3f800000#32)
        <|
      let seg : W := ((toInt (fmul t.hi 0x40000000#32)) - 1#32)
      let seg :=
        cond (BitVec.slt seg 0#32)
          (let seg := 0#32
          seg)
          (seg)
      let seg :=
        cond (BitVec.slt 6#32 seg)
          (let seg := 6#32
          seg)
          (seg)
      let u : DF := (asif_df_add_f t (fneg (at1 ASIF_ERF_SEG_M seg)))
      let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32)
        (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
      let p := loop (fun k p =>
          let i : W := 10#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i)
            (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul p u))
          p
        ) 11 p
      let h_p : DF := (cond (sign != 0)
        (DF.mk (fmul (fneg 0x3f000000#32) p.hi) (fmul (fneg 0x3f000000#32) p.lo))
        (DF.mk (fmul 0x3f000000#32 p.hi) (fmul 0x3f000000#32 p.lo)))
      let s : DF := (asif_df_2sum 0x3f000000#32 h_p.hi)
      (asif_mc_rto_add3 s.hi s.lo h_p.lo))
    <|
  let tp2 : DF := (asif_df_add_f t 0x40000000#32)
  let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) tp2)
  let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
  let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
  let gp := loop (fun k gp =>
      let i : W := 12#32 - BitVec.ofNat 32 k
      let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i))
          (asif_df_mul gp u))
      gp
    ) 13 gp
  let erfcx_v : DF := (asif_df_div gp t)
  let x2 : DF := (asif_df_2prod fx fx)
  let neg_half_x2 : DF := (DF.mk (fmul (fneg 0x3f000000#32) x2.hi)
    (fmul (fneg 0x3f000000#32) x2.lo))
  let (r2, k) := (asif_exp_df_scaled neg_half_x2)
  let em : DF := r2
  let mag : DF := (asif_df_mul erfcx_v em)
  (asif_mc_scale_df_pow2 mag (k - 1#32))

/-- The special values and the table of cases. The result in the last case is `r`. -/
def outer (x r : W) : W :=
  let ux : W := x
  let ax : W := (ux &&& 0x7fffffff#32)
  let sign : W := (ux &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 ax)
      ((fadd x x))
    <|
  cond (BitVec.ult ax 0x32800000#32)
      (0x3f000000#32)
    <|
  cond ((!(sign != 0)) && (fle 0x40c00000#32 x))
      (0x3f800000#32)
    <|
  cond ((sign != 0) && (fle x (fneg 0x41680000#32)))
      (0x00000000#32)
    <|
  cond ((((ASIF_BLOOM1_NORMCDF >>> ((ux * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_NORMCDF >>> ((ux * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
      (let found3 := search (fun k =>
          let _hi : W := BitVec.ofNat 32 k
          cond (ux == (at1 (at2 ASIF_HARD_NORMCDF _hi) 0#32))
            (some (at1 (at2 ASIF_HARD_NORMCDF _hi) 1#32)) none) 7
      match found3 with
      | some r => r
      | none =>
        r)
    <|
  r

/-- The definition in Source.lean. -/
theorem source (x : W) : as_if_normcdff_cr x = outer x (last x) := by
  unfold as_if_normcdff_cr outer last
  rfl

end AsIf.Machine.Math32.Normcdf
