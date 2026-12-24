import AsIf.GPU.PTX64.Lift

/-!
Where the PTX functions have their arguments and results: the registers `inSlot` and `retSlot` of
Text.lean, in the order of the C code. The tags are those of AsIf/X86/Calls64.lean, so a
contract from AsIf/Machine/Math64 serves all architectures. Two numbers of 32 bits that the CPUs
return in one register are two results here. `quits` says that `asif_ptx_abort` can end the thread.
Written by `python3 -B tools/ptx64_text.py lean`.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine AsIf.Machine.Sym

namespace Calls64

/-- `asif_m64_more(n)`. Reaches abort. -/
abbrev asif_m64_more (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .word, 64)] g (quits := true)

/-- `asif_m64_limbs(n)`. Reaches abort. -/
abbrev asif_m64_limbs (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .word, 64)] g (quits := true)

/-- `asif_m64_free(p)`. -/
abbrev asif_m64_free (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [] g

/-- `asif_m64_nearest(v#low, v#high, e)`. -/
abbrev asif_m64_nearest (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .word), (8, .half)] [(387, .word, 64)] g

/-- `asif_m64_dd_code(p.hi, p.lo, k, bits)`. -/
abbrev asif_m64_dd_code (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d), (8, .half), (16, .half)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_dd_near(p.hi, p.lo, bits)`. -/
abbrev asif_m64_dd_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d), (8, .half)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_normalize(u)`. -/
abbrev asif_m64_normalize (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .word, 64), (395, .word, 64)] g

/-- `asif_m64_atan_unit(q.hi, q.lo)`. -/
abbrev asif_m64_atan_unit (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_atan_core(y.hi, y.lo, x.hi, x.lo, left)`. -/
abbrev asif_m64_atan_core (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d), (8, .d), (10, .d), (16, .half)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_atan_word(v)`. -/
abbrev asif_m64_atan_word (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_atan_leg(v)`. -/
abbrev asif_m64_atan_leg (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_atan_half_turns(a.hi, a.lo)`. -/
abbrev asif_m64_atan_half_turns (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_atanpi_tiny(u)`. -/
abbrev asif_m64_atanpi_tiny (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_copy(r, a, n)`. -/
abbrev asif_m64_copy (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [] g

/-- `asif_m64_mul_limb(r, n, c)`. -/
abbrev asif_m64_mul_limb (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [(387, .word, 64)] g

/-- `asif_m64_div_limb(r, n, d)`. -/
abbrev asif_m64_div_limb (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [(387, .word, 64)] g

/-- `asif_m64_add(r, a, n)`. -/
abbrev asif_m64_add (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [(387, .word, 64)] g

/-- `asif_m64_sub(r, a, n)`. -/
abbrev asif_m64_sub (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [(387, .word, 64)] g

/-- `asif_m64_shr(r, n, s)`. -/
abbrev asif_m64_shr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .half)] [] g

/-- `asif_m64_mul(r, a, b, n)`. -/
abbrev asif_m64_mul (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .word)] [] g

/-- `asif_m64_part(r, a, low, n)`. -/
abbrev asif_m64_part (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .word)] [] g

/-- `asif_m64_whole(r, c, n)`. -/
abbrev asif_m64_whole (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [] g

/-- `asif_m64_order(a, b, n)`. Reaches abort. -/
abbrev asif_m64_order (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [(387, .half, 32)] g (quits := true)

/-- `asif_m64_arctan(s, q2, terms, n)`. Reaches abort. -/
abbrev asif_m64_arctan (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .word)] [] g (quits := true)

/-- `asif_m64_pi(p, n)`. Reaches abort. -/
abbrev asif_m64_pi (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [] g (quits := true)

/-- `asif_m64_tail(w, q, e, n)`. Reaches abort. -/
abbrev asif_m64_tail (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .word)] [] g (quits := true)

/-- `asif_m64_cos_rest(r, t, n)`. Reaches abort. -/
abbrev asif_m64_cos_rest (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [] g (quits := true)

/-- `asif_m64_sin_rest(r, t, n)`. Reaches abort. -/
abbrev asif_m64_sin_rest (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [] g (quits := true)

/-- `asif_m64_angle_side(cosine, t, ym, yk, n)`. Reaches abort. -/
abbrev asif_m64_angle_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .word), (24, .half), (32, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_sinpi_side(cosine, m, k, ym, yk, n)`. Reaches abort. -/
abbrev asif_m64_sinpi_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .word), (32, .half), (40, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_quarter(t, m, up, down, n)`. Reaches abort. -/
abbrev asif_m64_quarter (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .half), (24, .half), (32, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_trig_side(cosine, m, up, down, ym, yk, n)`. Reaches abort. -/
abbrev asif_m64_trig_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .half), (32, .word), (40, .half), (48, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_atan2_side(b, kb, a, ka, left, ym, yk, n)`. Reaches abort. -/
abbrev asif_m64_atan2_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word), (24, .half), (32, .half), (40, .word),
    (48, .half), (56, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_sinpi_above(cosine, m, k, ym, yk)`. Reaches abort. -/
abbrev asif_m64_sinpi_above (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .word), (32, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_trig_above(cosine, m, up, down, ym, yk)`. Reaches abort. -/
abbrev asif_m64_trig_above (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .half), (32, .word), (40, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_atan2_above(b, kb, a, ka, left, ym, yk)`. Reaches abort. -/
abbrev asif_m64_atan2_above (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word), (24, .half), (32, .half), (40, .word), (48, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_acos_near(u, left, c)`. Reaches abort. -/
abbrev asif_m64_acos_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_acos_cr(x)`. Reaches abort. -/
abbrev as_if_acos_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_ln_two_sum(p, n)`. Reaches abort. -/
abbrev asif_m64_ln_two_sum (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [] g (quits := true)

/-- `asif_m64_ln_two(p, n)`. Reaches abort. -/
abbrev asif_m64_ln_two (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [] g (quits := true)

/-- `asif_m64_ln_split(r, n)`. Reaches abort. -/
abbrev asif_m64_ln_split (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .half, 32)] g (quits := true)

/-- `asif_m64_exp_limbs(w, r, minus, n)`. Reaches abort. -/
abbrev asif_m64_exp_limbs (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .half), (24, .word)] [] g (quits := true)

/-- `asif_m64_hyper_side(kind, m, s, zm, ze, n)`. Reaches abort. -/
abbrev asif_m64_hyper_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .word), (32, .half), (40, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_hyper_above(kind, m, s, zm, ze)`. Reaches abort. -/
abbrev asif_m64_hyper_above (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .word), (32, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_ln(n.m, n.e)`. -/
abbrev asif_m64_ln (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .word)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_log_dd(s.hi, s.lo)`. -/
abbrev asif_m64_log_dd (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_arc_near(kind, u, c)`. Reaches abort. -/
abbrev asif_m64_arc_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `asif_m64_acosh_core(x)`. -/
abbrev asif_m64_acosh_core (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `as_if_acosh_cr(x)`. Reaches abort. -/
abbrev as_if_acosh_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_acospi_near(u, left, c)`. Reaches abort. -/
abbrev asif_m64_acospi_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_acospi_cr(x)`. Reaches abort. -/
abbrev as_if_acospi_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_asin_near(u, c)`. Reaches abort. -/
abbrev asif_m64_asin_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_asin_cr(x)`. Reaches abort. -/
abbrev as_if_asin_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_asinh_core(x)`. -/
abbrev asif_m64_asinh_core (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `as_if_asinh_cr(x)`. Reaches abort. -/
abbrev as_if_asinh_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_asinpi_near(u, c)`. Reaches abort. -/
abbrev asif_m64_asinpi_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_asinpi_cr(x)`. Reaches abort. -/
abbrev as_if_asinpi_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_atan2_fast(b, a, left)`. -/
abbrev asif_m64_atan2_fast (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (8, .d), (16, .half)] [(387, .d, 64)] g

/-- `asif_m64_atan2_slow(b, a, left, c)`. Reaches abort. -/
abbrev asif_m64_atan2_slow (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .half), (24, .half)] [(387, .half, 32)] g (quits := true)

/-- `as_if_atan2f_cr(y, x)`. Reaches abort. -/
abbrev as_if_atan2f_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .half)] [(387, .s, 32)] g (quits := true)

/-- `asif_m64_atan2_near(m, d, k, left, c)`. Reaches abort. -/
abbrev asif_m64_atan2_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .half), (24, .half), (32, .word)]
    [(387, .word, 64)] g (quits := true)

/-- `asif_m64_atan2_tiny(m, d, k)`. -/
abbrev asif_m64_atan2_tiny (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .half)] [(387, .word, 64)] g

/-- `asif_m64_atan2_angle(m, d, k, left)`. Reaches abort. -/
abbrev asif_m64_atan2_angle (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .half), (24, .half)] [(387, .word, 64)] g (quits := true)

/-- `as_if_atan2_cr(y, x)`. Reaches abort. -/
abbrev as_if_atan2_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .d, 64)] g (quits := true)

/-- `as_if_atan_cr(x)`. Reaches abort. -/
abbrev as_if_atan_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_atanh_core(x)`. -/
abbrev asif_m64_atanh_core (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `as_if_atanh_cr(x)`. Reaches abort. -/
abbrev as_if_atanh_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_atanpi_side(b, kb, a, ka, ym, yk, n)`. Reaches abort. -/
abbrev asif_m64_atanpi_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word), (24, .half), (32, .word), (40, .half), (48, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_atanpi_above(b, kb, a, ka, ym, yk)`. Reaches abort. -/
abbrev asif_m64_atanpi_above (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word), (24, .half), (32, .word), (40, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_atanpi_near(u, c)`. Reaches abort. -/
abbrev asif_m64_atanpi_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_atanpi_cr(x)`. Reaches abort. -/
abbrev as_if_atanpi_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_cbrt_guess(m, r)`. -/
abbrev asif_m64_cbrt_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .word, 64)] g

/-- `asif_m64_cbrt_search(m)`. -/
abbrev asif_m64_cbrt_search (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .word, 64)] g

/-- `as_if_cbrt_cr(x)`. -/
abbrev as_if_cbrt_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g

/-- `asif_m64_sine_core(x, y, j)`. -/
abbrev asif_m64_sine_core (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (8, .d), (16, .half)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_sine_hard(p.hi, p.lo, k)`. -/
abbrev asif_m64_sine_hard (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d), (8, .half)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_sine_round(p.hi, p.lo)`. -/
abbrev asif_m64_sine_round (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_quarter_turns(cosine, u)`. -/
abbrev asif_m64_quarter_turns (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word)] [(387, .d, 64), (395, .d, 64), (403, .half, 32), (407, .half, 32)] g

/-- `asif_m64_trig_near(cosine, u, c)`. Reaches abort. -/
abbrev asif_m64_trig_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_cos_cr(x)`. Reaches abort. -/
abbrev as_if_cos_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_exp_core(rh, rl, j)`. -/
abbrev asif_m64_exp_core (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (8, .d), (16, .half)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_exp_parts(x)`. -/
abbrev asif_m64_exp_parts (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64), (403, .half, 32)] g

/-- `asif_m64_exp_dd(x)`. -/
abbrev asif_m64_exp_dd (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_expm1_ratio(x)`. -/
abbrev asif_m64_expm1_ratio (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_expm1_core(x)`. -/
abbrev asif_m64_expm1_core (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_hyper_near(kind, u, c)`. Reaches abort. -/
abbrev asif_m64_hyper_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `asif_m64_exp_far(x, d)`. -/
abbrev asif_m64_exp_far (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (8, .half)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_cosh_dd(a)`. -/
abbrev asif_m64_cosh_dd (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `as_if_cosh_cr(x)`. Reaches abort. -/
abbrev as_if_cosh_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_sinpi_near(cosine, g, c)`. Reaches abort. -/
abbrev asif_m64_sinpi_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `asif_m64_sinpi_tiny(g)`. -/
abbrev asif_m64_sinpi_tiny (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_sinpi_guess(cosine, g)`. -/
abbrev asif_m64_sinpi_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .d)] [(387, .word, 64), (395, .half, 32)] g

/-- `as_if_cospi_cr(x)`. Reaches abort. -/
abbrev as_if_cospi_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_two_atanh(r, a, b, terms, n)`. Reaches abort. -/
abbrev asif_m64_two_atanh (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .word), (32, .word)] [] g (quits := true)

/-- `asif_m64_ln_ratio(r, c, n)`. Reaches abort. -/
abbrev asif_m64_ln_ratio (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [] g (quits := true)

/-- `asif_m64_ln_mantissa(r, m, n)`. Reaches abort. -/
abbrev asif_m64_ln_mantissa (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [] g (quits := true)

/-- `asif_m64_ln_term(pos, neg, v, c, d, s, minus, n)`. Reaches abort. -/
abbrev asif_m64_ln_term (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .word), (32, .word), (40, .half),
    (48, .half), (56, .word)]
    [] g (quits := true)

/-- `asif_m64_ln_try(minus, y, s, mb, eb, mz, ez, n)`. Reaches abort. -/
abbrev asif_m64_ln_try (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .word), (32, .half), (40, .word),
    (48, .half), (56, .word)]
    [(387, .word, 64)] g (quits := true)

/-- `asif_m64_ln_side(minus, y, s, mb, eb, mz, ez)`. Reaches abort. -/
abbrev asif_m64_ln_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .half), (24, .word), (32, .half), (40, .word), (48, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_power_near(c, y, mb, eb)`. Reaches abort. -/
abbrev asif_m64_power_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .half)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_power_hard(p.hi, p.lo, k, y, mb, eb)`. Reaches abort. -/
abbrev asif_m64_power_hard (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d), (8, .half), (16, .word), (24, .word), (32, .half)]
    [(387, .d, 64)] g (quits := true)

/-- `asif_m64_power_round(p.hi, p.lo, k, y, mb, eb)`. Reaches abort. -/
abbrev asif_m64_power_round (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d), (8, .half), (16, .word), (24, .word), (32, .half)]
    [(387, .d, 64)] g (quits := true)

/-- `as_if_exp10_cr(x)`. Reaches abort. -/
abbrev as_if_exp10_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `as_if_exp2_cr(x)`. Reaches abort. -/
abbrev as_if_exp2_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `as_if_exp_cr(x)`. Reaches abort. -/
abbrev as_if_exp_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_expm1_guess(x)`. -/
abbrev asif_m64_expm1_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .word, 64), (395, .half, 32)] g

/-- `as_if_expm1_cr(x)`. Reaches abort. -/
abbrev as_if_expm1_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `as_if_fmaf_cr(x, y, z)`. -/
abbrev as_if_fmaf_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .s), (8, .s), (16, .s)] [(387, .s, 32)] g

/-- `asif_m64_round_even(m#low, m#high, e)`. -/
abbrev asif_m64_round_even (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .word), (8, .word)] [(387, .word, 64)] g

/-- `as_if_fma_cr(x, y, z)`. -/
abbrev as_if_fma_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [(387, .d, 64)] g

/-- `as_if_fmodf_cr(x, y)`. -/
abbrev as_if_fmodf_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .half)] [(387, .s, 32)] g

/-- `as_if_fmod_cr(x, y)`. -/
abbrev as_if_fmod_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .d, 64)] g

/-- `as_if_hypotf_cr(x, y)`. -/
abbrev as_if_hypotf_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .half)] [(387, .s, 32)] g

/-- `asif_m64_hypot_guess(m, n, d, g)`. -/
abbrev asif_m64_hypot_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (24, .word)] [(387, .word, 64)] g

/-- `asif_m64_hypot_search(t.p#low, t.p#high, t.rest, t.g)`. -/
abbrev asif_m64_hypot_search (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .word), (4, .word), (6, .word)] [(387, .word, 64)] g

/-- `as_if_hypot_cr(x, y)`. -/
abbrev as_if_hypot_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .d, 64)] g

/-- `asif_m64_log_special(u)`. -/
abbrev asif_m64_log_special (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g

/-- `asif_m64_log_exact(hi, lo, n.m, n.e, mb, eb)`. Reaches abort. -/
abbrev asif_m64_log_exact (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word), (18, .word), (24, .word), (32, .half)]
    [(387, .d, 64)] g (quits := true)

/-- `as_if_log10_cr(x)`. Reaches abort. -/
abbrev as_if_log10_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_log1p_dd(x)`. -/
abbrev asif_m64_log1p_dd (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_log1p_guess(x)`. -/
abbrev asif_m64_log1p_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_log1p_near(minus, u, c)`. Reaches abort. -/
abbrev asif_m64_log1p_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_log1p_cr(x)`. Reaches abort. -/
abbrev as_if_log1p_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `as_if_log2_cr(x)`. Reaches abort. -/
abbrev as_if_log2_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `as_if_log_cr(x)`. Reaches abort. -/
abbrev as_if_log_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_powf_tie(x.m, x.e, minus, y.m, y.e, z.m, z.e)`. Reaches abort. -/
abbrev asif_m64_powf_tie (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .half), (8, .half), (16, .word), (18, .half), (24, .word), (26, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_powf_near(c, ux, uy)`. Reaches abort. -/
abbrev asif_m64_powf_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .half), (16, .half)] [(387, .half, 32)] g (quits := true)

/-- `asif_m64_parity32(u)`. -/
abbrev asif_m64_parity32 (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half)] [(387, .half, 32)] g

/-- `as_if_powf_cr(x, y)`. Reaches abort. -/
abbrev as_if_powf_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .half)] [(387, .s, 32)] g (quits := true)

/-- `asif_m64_pow_ln(n.m, n.e)`. -/
abbrev asif_m64_pow_ln (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .word)] [(387, .d, 64), (395, .d, 64)] g

/-- `asif_m64_pow_exp(t.hi, t.lo)`. -/
abbrev asif_m64_pow_exp (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (2, .d)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_pow_tie(x.m, x.e, minus, y.m, y.e, z.m, z.e)`. Reaches abort. -/
abbrev asif_m64_pow_tie (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (2, .half), (8, .half), (16, .word), (18, .half), (24, .word), (26, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_pow_near(c, ux, uy)`. Reaches abort. -/
abbrev asif_m64_pow_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word), (16, .word)] [(387, .word, 64)] g (quits := true)

/-- `asif_m64_parity64(u)`. -/
abbrev asif_m64_parity64 (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .half, 32)] g

/-- `as_if_pow_cr(x, y)`. Reaches abort. -/
abbrev as_if_pow_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_rsqrt_guess(m, r)`. -/
abbrev asif_m64_rsqrt_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .word, 64)] g

/-- `asif_m64_rsqrt_search(m)`. -/
abbrev asif_m64_rsqrt_search (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .word, 64)] g

/-- `as_if_rsqrt_cr(x)`. -/
abbrev as_if_rsqrt_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g

/-- `as_if_sin_cr(x)`. Reaches abort. -/
abbrev as_if_sin_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_sinh_dd(a)`. -/
abbrev asif_m64_sinh_dd (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `as_if_sinh_cr(x)`. Reaches abort. -/
abbrev as_if_sinh_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `as_if_sinpi_cr(x)`. Reaches abort. -/
abbrev as_if_sinpi_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_ratio_side(flip, t, ym, k, n)`. Reaches abort. -/
abbrev asif_m64_ratio_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .half), (8, .word), (16, .word), (24, .half), (32, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_tan_side(m, up, down, ym, k, n)`. Reaches abort. -/
abbrev asif_m64_tan_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .half), (24, .word), (32, .half), (40, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_tanpi_side(m, s, ym, k, n)`. Reaches abort. -/
abbrev asif_m64_tanpi_side (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word), (24, .half), (32, .word)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_tan_above(m, up, down, ym, k)`. Reaches abort. -/
abbrev asif_m64_tan_above (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .half), (24, .word), (32, .half)]
    [(387, .half, 32)] g (quits := true)

/-- `asif_m64_tanpi_above(m, s, ym, k)`. Reaches abort. -/
abbrev asif_m64_tanpi_above (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .half), (16, .word), (24, .half)] [(387, .half, 32)] g (quits := true)

/-- `asif_m64_tan_guess(x, y, j)`. -/
abbrev asif_m64_tan_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d), (8, .d), (16, .half)] [(387, .word, 64), (395, .half, 32)] g

/-- `asif_m64_tan_near(u, c)`. Reaches abort. -/
abbrev asif_m64_tan_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .word, 64)] g (quits := true)

/-- `as_if_tan_cr(x)`. Reaches abort. -/
abbrev as_if_tan_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_tanh_dd(a)`. -/
abbrev asif_m64_tanh_dd (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .d, 64), (395, .d, 64)] g

/-- `as_if_tanh_cr(x)`. Reaches abort. -/
abbrev as_if_tanh_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

/-- `asif_m64_tanpi_near(g, c)`. Reaches abort. -/
abbrev asif_m64_tanpi_near (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word), (8, .word)] [(387, .word, 64)] g (quits := true)

/-- `asif_m64_tanpi_guess(g)`. -/
abbrev asif_m64_tanpi_guess (g : Call → Sym.Callee) : Spec :=
  .of [(0, .d)] [(387, .word, 64), (395, .half, 32)] g

/-- `as_if_tanpi_cr(x)`. Reaches abort. -/
abbrev as_if_tanpi_cr (g : Call → Sym.Callee) : Spec :=
  .of [(0, .word)] [(387, .d, 64)] g (quits := true)

end Calls64

end AsIf.GPU.PTX64
