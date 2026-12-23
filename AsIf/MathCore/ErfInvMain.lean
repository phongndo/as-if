import AsIf.MathCore.ErfcfMain
import AsIf.MathCore.SinpiTiny

/-!
The inverse error functions of the math core: the parts that `as_if_erfinvf_cr`, `as_if_erfcinvf_cr` and
`as_if_normcdfinvf_cr` share, and the branches of the first two. A polynomial gives a first value `y`, and one
step of Halley's method with a double-word correction gives the result.
-/

namespace AsIf.ErfInv
open MathCore EFT.Lane Erf Erfc
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)
open Sincos (splitOf)

variable {x : W}

/-! ### The first value -/

/-- `p := p*u + c` for the constants of a list. -/
def fold (u : W) : List W → W → W
  | [], p => p
  | c::l, p => fold u l (fmaf p u c)

/-- `sqrt (-l - e*ln 2)`. -/
def rootOf (l e : W) : W := sqrtf (fsub (fneg l) (fmul (ofInt e) 0x3f317218#32))

def nearT : List W := [0x393fa072#32, fneg 0x39d9ec25#32, 0x3a819c61#32, fneg 0x3b0f9380#32, 0x3b869a93#32,
  fneg 0x3bb726c0#32, fneg 0x3a3db389#32, 0x3f86580c#32, 0x3fe0f292#32]
def farT : List W := [fneg 0x422bb871#32, 0x41123785#32, fneg 0x405adb27#32, 0x3fc2d678#32, fneg 0x3f66f573#32,
  0x3f35cb3a#32, fneg 0x3ead08b7#32, fneg 0x3eb6626c#32, 0x3f7322da#32]
def midT : List W := [0x3f19c5d2#32, 0x3eb143e3#32, 0x3e9664dc#32, 0x3e888ca8#32, 0x3e776f9f#32, 0x3e6e1959#32,
  0x3e7ee7eb#32, 0x3eaa2728#32, 0x3f76ca1f#32]

/-- The first value of the tail, from the root. -/
def startOf (s : W) : W :=
  cond (fle s 0x40400000#32) (fold (fsub s 0x400570a4#32) nearT (fneg 0x3862fe33#32))
    (fmul (fold (fsub (fdiv 0x3f800000#32 s) 0x3e5eb852#32) farT 0x43084d13#32) s)

/-- The first value of the center. -/
def midStart (a : W) : W := fmul a (fold (fsub (fmul a a) 0x3e900000#32) midT 0x3f3e1c68#32)

/-! ### The correction -/

/-- `√π/2`. -/
def halfSpi : DF := ⟨0x3f62dfc5#32, 0xb2e4b109#32⟩
def neg2 (r : DF) : DF := ⟨fneg r.hi, fneg r.lo⟩
/-- `2^e`. -/
def powWord (e : W) : W := (e + 127#32) <<< 23
def lift (r : DF) (e : W) : DF := ⟨fmul r.hi (powWord e), fmul r.lo (powWord e)⟩

/-- `d*(1 + d*y) + y`. -/
def halley (d : DF) (y : W) : DF := asif_df_add_f (asif_df_mul d (asif_df_add_f (asif_df_mul_f d y) 0x3f800000#32)) y

/-- `exp (y^2)`, a pair and an exponent. -/
def expSq (y : W) : DF × W := asif_exp_df_scaled (asif_df_2prod y y)

/-- `erf y`. -/
def erfOf (y : W) : DF := cond (flt y 0x3f000000#32) (headSum y) (segSum (segNo y) y)

/-- `√π/2*exp(y^2)*(erfc y - m*2^e)` for `y < 3/2`. -/
def nearD (y m e : W) : DF :=
  lift (asif_df_mul halfSpi (asif_df_mul (expSq y).1
    (asif_df_add_f (asif_df_add_f (neg2 (erfOf y)) 0x3f800000#32) (fneg (fmul m (powWord e)))))) (expSq y).2

/-- The same, from `erfcx`. -/
def farD (y m e : W) : DF :=
  asif_df_mul halfSpi (asif_df_add (asif_eval_erfcx_pos_df y) (neg2 (lift (asif_df_mul_f (expSq y).1 m) (e + (expSq y).2))))

def tailD (y m e : W) : DF := cond (flt y 0x3fc00000#32) (nearD y m e) (farD y m e)

/-- The inverse of `erfc` at `m*2^e`. -/
def tail (m e : W) : DF := halley (tailD (startOf (rootOf (as_if_logf_cr m) e)) m e) (startOf (rootOf (as_if_logf_cr m) e))

/-- `√π/2*exp(y^2)*(X - erf y)`. -/
def midD (X : DF) (y : W) : DF :=
  lift (asif_df_mul halfSpi (asif_df_mul (expSq y).1 (asif_df_add X (neg2 (erfOf y))))) (expSq y).2

/-- The inverse of `erf` at a pair. -/
def center (X : DF) : DF := halley (midD X (midStart X.hi)) (midStart X.hi)

/-- `v*(1 + π/12*a^2)`, for `v` near `√π/2*a`. -/
def cubic (v : DF) (a : W) : DF :=
  cond (BitVec.ule 0x33000000#32 a) (asif_df_add v (asif_df_mul_f v (fmul (fmul a a) 0x3e860a92#32))) v

/-- The inverse of `erf` at a pair that comes from a subtraction. -/
def centerAny (X : DF) : DF :=
  cond (BitVec.ult X.hi 0x39800000#32) (cubic (asif_df_mul halfSpi X) X.hi) (center X)

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv sqrtf flt fle ofInt asif_df_add asif_df_add_f asif_df_mul
  asif_df_mul_f asif_df_2prod asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 toInt as_if_logf_cr

theorem erf_pos_eq (y : W) : asif_eval_erf_pos_df y = erfOf y := by
  unfold asif_eval_erf_pos_df erfOf
  cases flt y 0x3f000000#32 with
  | true =>
    dsimp only [Bool.cond_true]
    rw [head_loop]
    rfl
  | false => rfl

theorem guess_eq (m e : W) : asif_erfcinv_guess m e = startOf (rootOf (as_if_logf_cr m) e) := rfl

theorem tail_eq (m e : W) : asif_erfcinv_tail_df m e = tail m e := by
  unfold asif_erfcinv_tail_df tail
  dsimp only
  rw [guess_eq]
  generalize startOf (rootOf (as_if_logf_cr m) e) = y
  unfold tailD nearD farD expSq
  rw [erf_pos_eq]
  generalize asif_eval_erfcx_pos_df y = c
  generalize asif_exp_df_scaled (asif_df_2prod y y) = r
  obtain ⟨em, k⟩ := r
  cases flt y 0x3fc00000#32 <;> rfl

/-- The text of the C function after its first value. -/
def midRaw (fx_df : DF) (y0 : W) : DF :=
  let half_spi : DF := (DF.mk 0x3f62dfc5#32 0xb2e4b109#32)
  let erf_y : DF := (asif_eval_erf_pos_df y0)
  let diff : DF := (asif_df_add fx_df (DF.mk (fneg erf_y.hi) (fneg erf_y.lo)))
  let y0_2 : DF := (asif_df_2prod y0 y0)
  let (r1, k) := (asif_exp_df_scaled y0_2)
  let em : DF := r1
  let sc : W := ((k + 127#32) <<< 23)
  let d : DF := (asif_df_mul half_spi (asif_df_mul em diff))
  let d := { d with hi := (fmul d.hi sc) }
  let d := { d with lo := (fmul d.lo sc) }
  let h : DF := (asif_df_mul d (asif_df_add_f (asif_df_mul_f d y0) 0x3f800000#32))
  (asif_df_add_f h y0)

theorem midRaw_eq (X : DF) (y : W) : midRaw X y = halley (midD X y) y := by
  unfold midRaw midD expSq
  rw [erf_pos_eq]
  dsimp only
  generalize asif_exp_df_scaled (asif_df_2prod y y) = r
  obtain ⟨em, k⟩ := r
  rfl

theorem center_eq (X : DF) : asif_erfinv_central_df X = center X :=
  Eq.trans (show asif_erfinv_central_df X = midRaw X (midStart X.hi) from rfl) (midRaw_eq X _)

/-! ### `erfcinvf` -/

/-- The magnitude of the result for `0 < x < 2`, before the table is consulted. -/
def cMain (x : W) : W :=
  cond (BitVec.ule 0x3e800000#32 x && BitVec.ule x 0x3fe00000#32)
    (let X := cond (BitVec.ult x 0x3f800000#32) (asif_df_2sum 0x3f800000#32 (fneg x)) (asif_df_2sum x (fneg 0x3f800000#32))
     fadd (centerAny X).hi (centerAny X).lo)
    (let q := cond (BitVec.ult x 0x3f800000#32) x (fsub 0x40000000#32 x)
     fadd (tail (splitOf q).1 (splitOf q).2).hi (tail (splitOf q).1 (splitOf q).2).lo)

def cSign (x : W) : W := cond (BitVec.ult 0x3f800000#32 x) 0x80000000#32 0#32

def cBloom (x : W) : Bool :=
  (((ASIF_BLOOM1_ERFCINV >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_ERFCINV >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def cLookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_ERFCINV (BitVec.ofNat 32 k)) 1#32)) none) 32

/-- The text of the C function after its table. -/
def cRaw (x : W) : W :=
  let ux : W := x
  let sign : W := (cond (BitVec.ult 0x3f800000#32 ux) 0x80000000#32 0#32)
  cond ((BitVec.ule 0x3e800000#32 ux) && (BitVec.ule ux 0x3fe00000#32))
      (let fx_df : DF := (cond (BitVec.ult ux 0x3f800000#32) (asif_df_2sum 0x3f800000#32 (fneg x)) (asif_df_2sum x (fneg 0x3f800000#32)))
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
      let mag : W := (fadd ev.hi ev.lo)
      (sign ||| mag))
    <|
  let q : W := (cond (BitVec.ult ux 0x3f800000#32) x (fsub 0x40000000#32 x))
  let uq : W := q
  let (eq, mq) :=
    cond (BitVec.ult uq 0x800000#32)
      (let lz : W := ((clz uq) - 8#32)
      let eq := ((-126#32) - lz)
      let mq := (((uq <<< lz.toNat) &&& 0x7fffff#32) ||| 0x3f800000#32)
      (eq, mq))
      (let eq := ((uq >>> 23) - 127#32)
      let mq := ((uq &&& 0x7fffff#32) ||| 0x3f800000#32)
      (eq, mq))
  let res : DF := (asif_erfcinv_tail_df mq eq)
  let mag : W := (fadd res.hi res.lo)
  (sign ||| mag)

theorem or_one (a : W) : a ||| 0x3f800000#32 = (127#32 <<< 23) ||| a := by rw [BitVec.or_comm]; rfl

theorem split_two (q : W) : (cond (BitVec.ult q 0x800000#32)
      (((-126#32) - ((clz q) - 8#32)), (((q <<< ((clz q) - 8#32).toNat) &&& 0x7fffff#32) ||| 0x3f800000#32))
      (((q >>> 23) - 127#32), ((q &&& 0x7fffff#32) ||| 0x3f800000#32)) : W × W) = ((splitOf q).2, (splitOf q).1) := by
  unfold splitOf
  rw [or_one, or_one]
  cases BitVec.ult q 0x800000#32 <;> rfl

theorem cRaw_eq (x : W) : cRaw x = cSign x ||| cMain x := by
  unfold cRaw cMain
  dsimp only
  rw [center_eq]
  cases BitVec.ule 0x3e800000#32 x && BitVec.ule x 0x3fe00000#32 with
  | true => rfl
  | false =>
    dsimp only [Bool.cond_false]
    rw [split_two, tail_eq]
    rfl

theorem cShape (x : W) : as_if_erfcinvf_cr x = cond ((x &&& 0x7fffffff#32) == 0#32) 0x7f800000#32
    (cond (BitVec.ult 0x40000000#32 x) 0x7fc00000#32
    (cond (x == 0x40000000#32) 0xff800000#32
    (cond (x == 0x3f800000#32) 0#32
    (cond (cBloom x) (match cLookup x with
      | some r => r
      | none => cSign x ||| cMain x) (cSign x ||| cMain x))))) := by
  rw [← cRaw_eq]
  rfl

end AsIf.ErfInv
