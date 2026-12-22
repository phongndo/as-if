import AsIf.MathCore.ExpCore
import AsIf.MathCore.Reduce

/-! The C definition of `asif_exp_df_scaled` computes the registers of the three programs. -/

namespace AsIf.Exp
open MathCore Program EFT.Lane

/-- `kf`, the integer nearest to `64*t.hi`, as a float. -/
def whole (t : W) : W := rintf (fmul t 0x42800000#32)

/-- `-n/64`. -/
def back (t : W) : W := fmul (fneg (whole t)) 0x3c800000#32

/-- All registers for the double word `2^t`: the remainder `r` first. -/
def rest (t : DF) : List W := run shift [t.hi, t.lo, back t.hi]

def registers (t : DF) : List W := run program [get (rest t) 6, get (rest t) 8,
  at1 ASIF_EXP2_HI (toInt (whole t.hi) &&& 63#32), at1 ASIF_EXP2_LO (toInt (whole t.hi) &&& 63#32)]

/-- `2^t` without its binary exponent. `exp10f` has the same statements inline. -/
def power (t : DF) : DF := ⟨get (registers t) 87, get (registers t) 89⟩

/-- The binary exponent. -/
def scaleOf (t : DF) : W := (toInt (whole t.hi) - (toInt (whole t.hi) &&& 63#32)).sshiftRight 6

/-- `arg/ln 2`. -/
def product (a : DF) : DF := ⟨get (run reduction [a.hi, a.lo]) 9, get (run reduction [a.hi, a.lo]) 11⟩

theorem product_eq (a : DF) : asif_df_mul (DF.mk 0x3fb8aa3b#32 0x32a57060#32) a = product a := rfl

theorem rest_eq (t : DF) : asif_df_add_f t (back t.hi) = ⟨get (rest t) 6, get (rest t) 8⟩ := rfl

theorem power_eq (r T : DF) :
    let rh : W := r.hi
    let pt : W := (fmaf rh 0x39218489#32 0x3aaec3ff#32)
    let pt := (fmaf rh pt 0x3c1d955b#32)
    let p : DF := (asif_df_add_f (DF.mk 0x3d635847#32 0xb08fb5f4#32) (fmul rh pt))
    let p := (asif_df_add (DF.mk 0x3e75fdf0#32 0xaf7a74e3#32) (asif_df_mul p r))
    let p := (asif_df_add (DF.mk 0x3f317218#32 0xb102e308#32) (asif_df_mul p r))
    let p := (asif_df_mul p r)
    asif_df_add T (asif_df_mul T p) = ⟨get (run program [r.hi, r.lo, T.hi, T.lo]) 87,
      get (run program [r.hi, r.lo, T.hi, T.lo]) 89⟩ := by
  obtain ⟨rh, rl⟩ := r
  obtain ⟨hi, lo⟩ := T
  dsimp only
  have h := steps_run (p := program) (l := [rh, rl, hi, lo])
    (by rw [show [rh, rl, hi, lo].length = 4 from rfl]; decide)
  have old (i : Nat) (lt : i < 4) : get [rh, rl, hi, lo] i = get (run program [rh, rl, hi, lo]) i :=
    (get_run program (l := [rh, rl, hi, lo]) lt).symm
  have h0 : rh = get (run program [rh, rl, hi, lo]) 0 := old 0 (by decide)
  have h1 : rl = get (run program [rh, rl, hi, lo]) 1 := old 1 (by decide)
  have h2 : hi = get (run program [rh, rl, hi, lo]) 2 := old 2 (by decide)
  have h3 : lo = get (run program [rh, rl, hi, lo]) 3 := old 3 (by decide)
  have c := consts_run (p := program) (l := [rh, rl, hi, lo])
  rw [show [rh, rl, hi, lo].length = 4 from rfl] at h c
  clear old
  generalize run program [rh, rl, hi, lo] = R at *
  subst h0 h1 h2 h3
  simp only [program, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

theorem core_eq (a : DF) : asif_exp_df_scaled a = (power (product a), scaleOf (product a)) := by
  unfold asif_exp_df_scaled
  dsimp only
  rw [product_eq]
  generalize product a = t
  rw [show fmul (fneg (rintf (fmul t.hi 0x42800000#32))) 0x3c800000#32 = back t.hi from rfl,
    rest_eq]
  exact Prod.ext (power_eq ⟨get (rest t) 6, get (rest t) 8⟩
    ⟨at1 ASIF_EXP2_HI (toInt (whole t.hi) &&& 63#32), at1 ASIF_EXP2_LO (toInt (whole t.hi) &&& 63#32)⟩) rfl

end AsIf.Exp
