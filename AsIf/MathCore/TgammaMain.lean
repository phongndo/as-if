import AsIf.MathCore.AsinCore

/-!
The branches of `as_if_tgammaf_cr`, each as a function of its own.
-/

namespace AsIf.Tgamma
open MathCore

/-- `|x| < 2^-53`: the quotient `1/x` with its exponent moved. -/
def branchTiny (x : W) : W :=
  let sx := x >>> 31
  let ax := x &&& 0x7fffffff#32
  let (ex, mx) := cond (BitVec.ult ax 0x800000#32)
    (let lz : W := clz ax - 8#32; ((-126#32) - lz, ((sx <<< 31) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32)) ||| 0x3f800000#32))
    ((ax >>> 23) - 127#32, ((sx <<< 31) ||| (ax &&& 0x7fffff#32)) ||| 0x3f800000#32)
  fdiv 0x3f800000#32 mx + ((-ex) <<< 23)

/-- `1/x - γ + c*x` against the midpoints next to `q`, as `x` times the difference. -/
def rest (x : W) : DF :=
  let xs := fmul x 0x5f800000#32
  let q := fdiv 0x3f800000#32 xs
  let r := fmaf (fneg q) xs 0x3f800000#32
  let egx := asif_df_mul_f ⟨0x3f13c468#32, 0x32127677#32⟩ x
  asif_df_add (asif_df_add (asif_df_2sum r (fneg egx.hi)) ⟨fneg egx.lo, 0#32⟩) (asif_df_2prod (fmul 0x3f7d32c6#32 x) x)

/-- The step of the last bit from `q = 1/(x*2^64)` and the rest `num`. -/
def bump (xs q : W) (num : DF) : W :=
  let mag := q &&& 0x7fffffff#32
  let up := (((((mag >>> 23) &&& 255#32) - 127#32) - 24#32) + 127#32) <<< 23
  let dn := cond ((mag &&& 0x7fffff#32) == 0#32) (fmul up 0x3f000000#32) up
  let dup := asif_df_add_f num (fneg (fmul up (fabsf xs)))
  let ddn := asif_df_add_f num (fmul dn (fabsf xs))
  let res := mag + (64#32 <<< 23)
  (q &&& 0x80000000#32) |||
    cond (flt 0#32 dup.hi || (feq dup.hi 0#32 && flt 0#32 dup.lo)) (res + 1#32)
      (cond (flt ddn.hi 0#32 || (feq ddn.hi 0#32 && flt ddn.lo 0#32)) (res - 1#32) res)

/-- `2^-53 <= |x| < 2^-26`. -/
def branchSmall (x : W) : W := let xs := fmul x 0x5f800000#32; bump xs (fdiv 0x3f800000#32 xs) (rest x)

/-- `2^-26 <= x < 1/2`. -/
def nearPlus (x : W) : W :=
  let r := asif_df_div (asif_tgamma_25_df (asif_df_2sum (fneg 0x3f000000#32) x)) (asif_df_mul_f (asif_df_2sum 0x3f800000#32 x) x)
  fadd r.hi r.lo

/-- `-1/2 < x <= -2^-26`. -/
def nearMinus (x : W) : W :=
  let r := asif_df_div (asif_tgamma_25_df (asif_df_2sum 0x3f000000#32 x))
    (asif_df_mul_f (asif_df_mul (asif_df_2sum 0x3f800000#32 x) (asif_df_2sum 0x40000000#32 x)) x)
  fadd r.hi r.lo

/-- `x >= 1/2`. -/
def plus (x : W) : W := asif_mc_scale_df_pow2 (asif_tgamma_pos_df ⟨x, 0#32⟩).1 (asif_tgamma_pos_df ⟨x, 0#32⟩).2

/-- `x <= -1/2`. -/
def minus (x : W) : W :=
  let nf := floorf (fadd x 0x3f000000#32)
  let s := asif_tgamma_sinpi_half_df (fsub x nf)
  let s := cond ((toInt nf &&& 1#32) != 0) ⟨fneg s.hi, fneg s.lo⟩ s
  let g := asif_tgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x))
  asif_mc_scale_df_pow2 (asif_df_div ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (asif_df_mul s g.1)) (-g.2)

def body (x : W) : W :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x32800000#32) (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x25000000#32) (branchTiny x) (branchSmall x))
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x3f000000#32) (cond (!(x >>> 31 != 0)) (nearPlus x) (nearMinus x))
      (cond (!(x >>> 31 != 0)) (plus x) (minus x)))

/-- The 32 inputs of the table. -/
def hardInputs : List W := (List.range 32).map fun k => at1 (at2 ASIF_HARD_TGAMMA (BitVec.ofNat 32 k)) 0#32

theorem miss {x : W} (h : x ∉ hardInputs) : search (fun k => cond (x == at1 (at2 ASIF_HARD_TGAMMA (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_TGAMMA (BitVec.ofNat 32 k)) 1#32)) none) 32 = none := by
  apply search_none
  intro k hk
  have : (x == at1 (at2 ASIF_HARD_TGAMMA (BitVec.ofNat 32 k)) 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    exact h (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, e.symm⟩)
  rw [this]; rfl

theorem same (b : Bool) (y : W) : cond b y y = y := by cases b <;> rfl

theorem code {x : W} (h : x ∉ hardInputs) : as_if_tgammaf_cr x =
    cond (BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32))
      (cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) || (x >>> 31 != 0)) 0x7fc00000#32 0x7f800000#32)
      (cond ((x &&& 0x7fffffff#32) == 0#32) (((x >>> 31) <<< 31) ||| 0x7f800000#32)
        (cond (!(x >>> 31 != 0)) (cond (BitVec.ule 0x420c2910#32 x || BitVec.ule x 0x200000#32) 0x7f800000#32 (body x))
          (cond (BitVec.ule (x &&& 0x7fffffff#32) 0x200000#32) 0xff800000#32
            (cond (BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32)) 0x7fc00000#32
              (cond (BitVec.ule 0x3f800000#32 (x &&& 0x7fffffff#32))
                (cond (feq (floorf x) x) 0x7fc00000#32
                  (cond (fle x (fneg 0x42280000#32)) (cond ((toInt (floorf x) &&& 1#32) != 0) 0x80000000#32 0#32) (body x)))
                (body x)))))) := by
  unfold as_if_tgammaf_cr
  dsimp only
  rw [miss h]
  dsimp only
  simp only [same]
  rfl

end AsIf.Tgamma
