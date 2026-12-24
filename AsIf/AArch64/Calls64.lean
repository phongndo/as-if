import AsIf.Machine.Config

/-! Written by `tools/image64.py calls` from the library and from what Clang does with the
declarations in `kernels/math64_image/boundary.h`. Do not edit: the tags are in
`tools/image64_calls.py`, and a proof can use `{ f with args := .. }`.

The registers and the stack of each function of the image for macOS on Apple silicon. An argument of
type double or float has the tag `word` or `half` if its bits count, and else `d` or `s`. The
frame has all callees in it. ASSUMED, not measured: `calloc` and `free` use at most 65536 bytes
of the stack, which is `importFrame`, and `abort` counts as 0. -/

namespace AsIf.AArch64.Calls64

open AsIf.Machine AsIf.Machine.Sym

/-- `asif_m64_acos_near(u, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_acos_near : Call :=
  A64.call Image64.asif_m64_acos_near.offset [(0, .word), (1, .half), (2, .word)] [(0, .word, 64)]
    65984

/-- `asif_m64_acosh_core(x)`. -/
abbrev asif_m64_acosh_core : Call :=
  A64.call Image64.asif_m64_acosh_core.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 48

/-- `asif_m64_acospi_near(u, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_acospi_near : Call :=
  A64.call Image64.asif_m64_acospi_near.offset [(0, .word), (1, .half), (2, .word)]
    [(0, .word, 64)] 65968

/-- `asif_m64_arc_near(kind, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_arc_near : Call :=
  A64.call Image64.asif_m64_arc_near.offset [(0, .half), (1, .word), (2, .word)] [(0, .word, 64)]
    65888

/-- `asif_m64_asin_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_asin_near : Call :=
  A64.call Image64.asif_m64_asin_near.offset [(0, .word), (1, .word)] [(0, .word, 64)] 65984

/-- `asif_m64_asinh_core(x)`. -/
abbrev asif_m64_asinh_core : Call :=
  A64.call Image64.asif_m64_asinh_core.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 48

/-- `asif_m64_asinpi_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_asinpi_near : Call :=
  A64.call Image64.asif_m64_asinpi_near.offset [(0, .word), (1, .word)] [(0, .word, 64)] 65968

/-- `asif_m64_atan2_tiny(m, d, k)`. -/
abbrev asif_m64_atan2_tiny : Call :=
  A64.call Image64.asif_m64_atan2_tiny.offset [(0, .word), (1, .word), (2, .half)] [(0, .word, 64)]
    32

/-- `asif_m64_atan2_angle(m, d, k, left)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_angle : Call :=
  A64.call Image64.asif_m64_atan2_angle.offset [(0, .word), (1, .word), (2, .half), (3, .half)]
    [(0, .word, 64)] 65984

/-- `asif_m64_atan2_fast(b, a, left)`. -/
abbrev asif_m64_atan2_fast : Call :=
  A64.call Image64.asif_m64_atan2_fast.offset [(32, .d), (34, .d), (0, .half)] [(32, .d, 64)] 0

/-- `asif_m64_atan2_slow(b, a, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_slow : Call :=
  A64.call Image64.asif_m64_atan2_slow.offset [(32, .word), (34, .word), (0, .half), (1, .half)]
    [(0, .half, 32)] 65936

/-- `asif_m64_atan_unit(q.hi, q.lo)`. -/
abbrev asif_m64_atan_unit : Call :=
  A64.call Image64.asif_m64_atan_unit.offset [(32, .d), (34, .d)] [(32, .d, 64), (34, .d, 64)] 0

/-- `asif_m64_atan_core(y.hi, y.lo, x.hi, x.lo, left)`. -/
abbrev asif_m64_atan_core : Call :=
  A64.call Image64.asif_m64_atan_core.offset [(32, .d), (34, .d), (36, .d), (38, .d), (0, .half)]
    [(32, .d, 64), (34, .d, 64)] 48

/-- `asif_m64_atan_word(v)`. -/
abbrev asif_m64_atan_word : Call :=
  A64.call Image64.asif_m64_atan_word.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 48

/-- `asif_m64_atan_leg(v)`. -/
abbrev asif_m64_atan_leg : Call :=
  A64.call Image64.asif_m64_atan_leg.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 0

/-- `asif_m64_atan_half_turns(a.hi, a.lo)`. -/
abbrev asif_m64_atan_half_turns : Call :=
  A64.call Image64.asif_m64_atan_half_turns.offset [(32, .d), (34, .d)] [(32, .d, 64),
    (34, .d, 64)] 0

/-- `asif_m64_atanpi_tiny(u)`. -/
abbrev asif_m64_atanpi_tiny : Call :=
  A64.call Image64.asif_m64_atanpi_tiny.offset [(0, .word)] [(0, .word, 64), (1, .half, 32)] 80

/-- `asif_m64_atan2_near(m, d, k, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_near : Call :=
  A64.call Image64.asif_m64_atan2_near.offset [(0, .word), (1, .word), (2, .half), (3, .half),
    (4, .word)] [(0, .word, 64)] 65936

/-- `asif_m64_atanpi_side(b, kb, a, ka, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atanpi_side : Call :=
  A64.call Image64.asif_m64_atanpi_side.offset [(0, .word), (1, .half), (2, .word), (3, .half),
    (4, .word), (5, .half), (6, .word)] [(0, .half, 32)] 65824

/-- `asif_m64_atanpi_above(b, kb, a, ka, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atanpi_above : Call :=
  A64.call Image64.asif_m64_atanpi_above.offset [(0, .word), (1, .half), (2, .word), (3, .half),
    (4, .word), (5, .half)] [(0, .half, 32)] 65904

/-- `asif_m64_atanh_core(x)`. -/
abbrev asif_m64_atanh_core : Call :=
  A64.call Image64.asif_m64_atanh_core.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 48

/-- `asif_m64_atanpi_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atanpi_near : Call :=
  A64.call Image64.asif_m64_atanpi_near.offset [(0, .word), (1, .word)] [(0, .word, 64)] 65936

/-- `asif_m64_more(n)`. Reaches abort. -/
abbrev asif_m64_more : Call :=
  A64.call Image64.asif_m64_more.offset [(0, .word)] [(0, .word, 64)] 16

/-- `asif_m64_limbs(n)`. Reaches abort, calloc. -/
abbrev asif_m64_limbs : Call :=
  A64.call Image64.asif_m64_limbs.offset [(0, .word)] [(0, .word, 64)] 65552

/-- `asif_m64_free(p)`. Reaches free. -/
abbrev asif_m64_free : Call :=
  A64.call Image64.asif_m64_free.offset [(0, .word)] [] 65552

/-- `asif_m64_cbrt_guess(m, r)`. -/
abbrev asif_m64_cbrt_guess : Call :=
  A64.call Image64.asif_m64_cbrt_guess.offset [(0, .word), (1, .word)] [(0, .word, 64)] 0

/-- `asif_m64_cbrt_search(m)`. -/
abbrev asif_m64_cbrt_search : Call :=
  A64.call Image64.asif_m64_cbrt_search.offset [(0, .word)] [(0, .word, 64)] 0

/-- `asif_m64_cosh_dd(a)`. -/
abbrev asif_m64_cosh_dd : Call :=
  A64.call Image64.asif_m64_cosh_dd.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 64

/-- `asif_m64_dd_code(p.hi, p.lo, k, bits)`. -/
abbrev asif_m64_dd_code : Call :=
  A64.call Image64.asif_m64_dd_code.offset [(32, .d), (34, .d), (0, .half), (1, .half)]
    [(0, .word, 64), (1, .half, 32)] 64

/-- `asif_m64_dd_near(p.hi, p.lo, bits)`. OPEN: `c` comes from a double, so `word` needs a proof
that this is no NaN. -/
abbrev asif_m64_dd_near : Call :=
  A64.call Image64.asif_m64_dd_near.offset [(32, .d), (34, .d), (0, .half)] [(0, .word, 64),
    (1, .half, 32)] 80

/-- `asif_m64_exp_core(rh, rl, j)`. -/
abbrev asif_m64_exp_core : Call :=
  A64.call Image64.asif_m64_exp_core.offset [(32, .d), (34, .d), (0, .half)] [(32, .d, 64),
    (34, .d, 64)] 0

/-- `asif_m64_expm1_guess(x)`. -/
abbrev asif_m64_expm1_guess : Call :=
  A64.call Image64.asif_m64_expm1_guess.offset [(32, .d)] [(0, .word, 64), (1, .half, 32)] 128

/-- `asif_m64_exp_parts(x)`. -/
abbrev asif_m64_exp_parts : Call :=
  A64.call Image64.asif_m64_exp_parts.offset [(32, .d)] [(32, .d, 64), (34, .d, 64),
    (0, .half, 32)] 32

/-- `asif_m64_exp_dd(x)`. -/
abbrev asif_m64_exp_dd : Call :=
  A64.call Image64.asif_m64_exp_dd.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 48

/-- `asif_m64_expm1_ratio(x)`. -/
abbrev asif_m64_expm1_ratio : Call :=
  A64.call Image64.asif_m64_expm1_ratio.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 0

/-- `asif_m64_expm1_core(x)`. -/
abbrev asif_m64_expm1_core : Call :=
  A64.call Image64.asif_m64_expm1_core.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 64

/-- `asif_m64_round_even(m#low, m#high, e)`. -/
abbrev asif_m64_round_even : Call :=
  A64.call Image64.asif_m64_round_even.offset [(0, .word), (1, .word), (2, .word)] [(0, .word, 64)]
    0

/-- `asif_m64_hyper_near(kind, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_hyper_near : Call :=
  A64.call Image64.asif_m64_hyper_near.offset [(0, .half), (1, .word), (2, .word)] [(0, .word, 64)]
    65888

/-- `asif_m64_exp_far(x, d)`. -/
abbrev asif_m64_exp_far : Call :=
  A64.call Image64.asif_m64_exp_far.offset [(32, .d), (0, .half)] [(0, .word, 64), (1, .half, 32)]
    96

/-- `asif_m64_ln_two_sum(p, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_two_sum : Call :=
  A64.call Image64.asif_m64_ln_two_sum.offset [(0, .word), (1, .word)] [] 65616

/-- `asif_m64_ln_two(p, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_two : Call :=
  A64.call Image64.asif_m64_ln_two.offset [(0, .word), (1, .word)] [] 65632

/-- `asif_m64_ln_split(r, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_split : Call :=
  A64.call Image64.asif_m64_ln_split.offset [(0, .word), (1, .word)] [(0, .half, 32)] 65680

/-- `asif_m64_exp_limbs(w, r, minus, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_exp_limbs : Call :=
  A64.call Image64.asif_m64_exp_limbs.offset [(0, .word), (1, .word), (2, .half), (3, .word)] []
    65632

/-- `asif_m64_hyper_side(kind, m, s, zm, ze, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_hyper_side : Call :=
  A64.call Image64.asif_m64_hyper_side.offset [(0, .half), (1, .word), (2, .half), (3, .word),
    (4, .half), (5, .word)] [(0, .half, 32)] 65792

/-- `asif_m64_hyper_above(kind, m, s, zm, ze)`. Reaches abort, calloc, free. -/
abbrev asif_m64_hyper_above : Call :=
  A64.call Image64.asif_m64_hyper_above.offset [(0, .half), (1, .word), (2, .half), (3, .word),
    (4, .half)] [(0, .half, 32)] 65856

/-- `asif_m64_hypot_guess(m, n, d, g)`. -/
abbrev asif_m64_hypot_guess : Call :=
  A64.call Image64.asif_m64_hypot_guess.offset [(0, .word), (1, .word), (2, .word), (3, .word)]
    [(0, .word, 64)] 0

/-- `asif_m64_hypot_search(t.p#low, t.p#high, t.rest, t.g)`. -/
abbrev asif_m64_hypot_search : Call :=
  A64.call Image64.asif_m64_hypot_search.offset [(0, .word), (1, .word), (2, .word), (3, .word)]
    [(0, .word, 64)] 0

/-- `asif_m64_copy(r, a, n)`. -/
abbrev asif_m64_copy : Call :=
  A64.call Image64.asif_m64_copy.offset [(0, .word), (1, .word), (2, .word)] [] 0

/-- `asif_m64_mul_limb(r, n, c)`. -/
abbrev asif_m64_mul_limb : Call :=
  A64.call Image64.asif_m64_mul_limb.offset [(0, .word), (1, .word), (2, .word)] [(0, .word, 64)] 0

/-- `asif_m64_div_limb(r, n, d)`. -/
abbrev asif_m64_div_limb : Call :=
  A64.call Image64.asif_m64_div_limb.offset [(0, .word), (1, .word), (2, .word)] [(0, .word, 64)]
    48

/-- `asif_m64_add(r, a, n)`. -/
abbrev asif_m64_add : Call :=
  A64.call Image64.asif_m64_add.offset [(0, .word), (1, .word), (2, .word)] [(0, .word, 64)] 0

/-- `asif_m64_sub(r, a, n)`. -/
abbrev asif_m64_sub : Call :=
  A64.call Image64.asif_m64_sub.offset [(0, .word), (1, .word), (2, .word)] [(0, .word, 64)] 0

/-- `asif_m64_shr(r, n, s)`. -/
abbrev asif_m64_shr : Call :=
  A64.call Image64.asif_m64_shr.offset [(0, .word), (1, .word), (2, .half)] [] 0

/-- `asif_m64_mul(r, a, b, n)`. -/
abbrev asif_m64_mul : Call :=
  A64.call Image64.asif_m64_mul.offset [(0, .word), (1, .word), (2, .word), (3, .word)] [] 0

/-- `asif_m64_two_atanh(r, a, b, terms, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_two_atanh : Call :=
  A64.call Image64.asif_m64_two_atanh.offset [(0, .word), (1, .word), (2, .word), (3, .word),
    (4, .word)] [] 65648

/-- `asif_m64_ln_ratio(r, c, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_ratio : Call :=
  A64.call Image64.asif_m64_ln_ratio.offset [(0, .word), (1, .word), (2, .word)] [] 65664

/-- `asif_m64_ln_mantissa(r, m, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_mantissa : Call :=
  A64.call Image64.asif_m64_ln_mantissa.offset [(0, .word), (1, .word), (2, .word)] [] 65712

/-- `asif_m64_ln_term(pos, neg, v, c, d, s, minus, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_term : Call :=
  A64.call Image64.asif_m64_ln_term.offset [(0, .word), (1, .word), (2, .word), (3, .word),
    (4, .word), (5, .half), (6, .half), (7, .word)] [] 65648

/-- `asif_m64_ln_try(minus, y, s, mb, eb, mz, ez, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_try : Call :=
  A64.call Image64.asif_m64_ln_try.offset [(0, .half), (1, .word), (2, .half), (3, .word),
    (4, .half), (5, .word), (6, .half), (7, .word)] [(0, .word, 64)] 65840

/-- `asif_m64_ln_side(minus, y, s, mb, eb, mz, ez)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_side : Call :=
  A64.call Image64.asif_m64_ln_side.offset [(0, .half), (1, .word), (2, .half), (3, .word),
    (4, .half), (5, .word), (6, .half)] [(0, .half, 32)] 65920

/-- `asif_m64_log1p_dd(x)`. -/
abbrev asif_m64_log1p_dd : Call :=
  A64.call Image64.asif_m64_log1p_dd.offset [(32, .word)] [(32, .d, 64), (34, .d, 64)] 48

/-- `asif_m64_log1p_guess(x)`. -/
abbrev asif_m64_log1p_guess : Call :=
  A64.call Image64.asif_m64_log1p_guess.offset [(32, .word)] [(0, .word, 64), (1, .half, 32)] 112

/-- `asif_m64_log1p_near(minus, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_log1p_near : Call :=
  A64.call Image64.asif_m64_log1p_near.offset [(0, .half), (1, .word), (2, .word)] [(0, .word, 64)]
    65888

/-- `asif_m64_ln(n.m, n.e)`. -/
abbrev asif_m64_ln : Call :=
  A64.call Image64.asif_m64_ln.offset [(0, .word), (1, .word)] [(32, .d, 64), (34, .d, 64)] 0

/-- `asif_m64_log_dd(s.hi, s.lo)`. -/
abbrev asif_m64_log_dd : Call :=
  A64.call Image64.asif_m64_log_dd.offset [(32, .word), (34, .d)] [(32, .d, 64), (34, .d, 64)] 32

/-- `asif_m64_log_special(u)`. -/
abbrev asif_m64_log_special : Call :=
  A64.call Image64.asif_m64_log_special.offset [(0, .word)] [(32, .d, 64)] 0

/-- `asif_m64_log_exact(hi, lo, n.m, n.e, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_log_exact : Call :=
  A64.call Image64.asif_m64_log_exact.offset [(32, .word), (34, .word), (0, .word), (1, .word),
    (2, .word), (3, .half)] [(32, .d, 64)] 66016

/-- `asif_m64_parity64(u)`. -/
abbrev asif_m64_parity64 : Call :=
  A64.call Image64.asif_m64_parity64.offset [(0, .word)] [(0, .half, 32)] 0

/-- `asif_m64_pow_ln(n.m, n.e)`. -/
abbrev asif_m64_pow_ln : Call :=
  A64.call Image64.asif_m64_pow_ln.offset [(0, .word), (1, .word)] [(32, .d, 64), (34, .d, 64)] 0

/-- `asif_m64_pow_exp(t.hi, t.lo)`. -/
abbrev asif_m64_pow_exp : Call :=
  A64.call Image64.asif_m64_pow_exp.offset [(32, .d), (34, .d)] [(0, .word, 64), (1, .half, 32)]
    112

/-- `asif_m64_pow_tie(x.m, x.e, minus, y.m, y.e, z.m, z.e)`. Reaches abort, calloc, free. -/
abbrev asif_m64_pow_tie : Call :=
  A64.call Image64.asif_m64_pow_tie.offset [(0, .word), (1, .half), (2, .half), (3, .word),
    (4, .half), (5, .word), (6, .half)] [(0, .half, 32)] 65616

/-- `asif_m64_pow_near(c, ux, uy)`. Reaches abort, calloc, free. -/
abbrev asif_m64_pow_near : Call :=
  A64.call Image64.asif_m64_pow_near.offset [(0, .word), (1, .word), (2, .word)] [(0, .word, 64)]
    66016

/-- `asif_m64_power_near(c, y, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_power_near : Call :=
  A64.call Image64.asif_m64_power_near.offset [(0, .word), (32, .word), (1, .word), (2, .half)]
    [(32, .d, 64)] 65952

/-- `asif_m64_power_hard(p.hi, p.lo, k, y, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_power_hard : Call :=
  A64.call Image64.asif_m64_power_hard.offset [(32, .d), (34, .d), (0, .half), (36, .word),
    (1, .word), (2, .half)] [(32, .d, 64)] 66032

/-- `asif_m64_power_round(p.hi, p.lo, k, y, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_power_round : Call :=
  A64.call Image64.asif_m64_power_round.offset [(32, .d), (34, .d), (0, .half), (36, .word),
    (1, .word), (2, .half)] [(32, .d, 64)] 66048

/-- `asif_m64_parity32(u)`. -/
abbrev asif_m64_parity32 : Call :=
  A64.call Image64.asif_m64_parity32.offset [(0, .half)] [(0, .half, 32)] 0

/-- `asif_m64_powf_tie(x.m, x.e, minus, y.m, y.e, z.m, z.e)`. Reaches abort, calloc, free. -/
abbrev asif_m64_powf_tie : Call :=
  A64.call Image64.asif_m64_powf_tie.offset [(0, .word), (1, .half), (2, .half), (3, .word),
    (4, .half), (5, .word), (6, .half)] [(0, .half, 32)] 65616

/-- `asif_m64_powf_near(c, ux, uy)`. Reaches abort, calloc, free. -/
abbrev asif_m64_powf_near : Call :=
  A64.call Image64.asif_m64_powf_near.offset [(0, .half), (1, .half), (2, .half)] [(0, .half, 32)]
    66000

/-- `asif_m64_nearest(v#low, v#high, e)`. -/
abbrev asif_m64_nearest : Call :=
  A64.call Image64.asif_m64_nearest.offset [(0, .word), (1, .word), (2, .half)] [(0, .word, 64)] 0

/-- `asif_m64_rsqrt_guess(m, r)`. -/
abbrev asif_m64_rsqrt_guess : Call :=
  A64.call Image64.asif_m64_rsqrt_guess.offset [(0, .word), (1, .word)] [(0, .word, 64)] 0

/-- `asif_m64_rsqrt_search(m)`. -/
abbrev asif_m64_rsqrt_search : Call :=
  A64.call Image64.asif_m64_rsqrt_search.offset [(0, .word)] [(0, .word, 64)] 0

/-- `asif_m64_sinh_dd(a)`. -/
abbrev asif_m64_sinh_dd : Call :=
  A64.call Image64.asif_m64_sinh_dd.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 80

/-- `asif_m64_tan_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tan_near : Call :=
  A64.call Image64.asif_m64_tan_near.offset [(0, .word), (1, .word)] [(0, .word, 64)] 65984

/-- `asif_m64_tan_guess(x, y, j)`. -/
abbrev asif_m64_tan_guess : Call :=
  A64.call Image64.asif_m64_tan_guess.offset [(32, .d), (34, .d), (0, .half)] [(0, .word, 64),
    (1, .half, 32)] 144

/-- `asif_m64_ratio_side(flip, t, ym, k, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ratio_side : Call :=
  A64.call Image64.asif_m64_ratio_side.offset [(0, .half), (1, .word), (2, .word), (3, .half),
    (4, .word)] [(0, .half, 32)] 65808

/-- `asif_m64_tan_side(m, up, down, ym, k, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tan_side : Call :=
  A64.call Image64.asif_m64_tan_side.offset [(0, .word), (1, .half), (2, .half), (3, .word),
    (4, .half), (5, .word)] [(0, .half, 32)] 65888

/-- `asif_m64_tanpi_side(m, s, ym, k, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tanpi_side : Call :=
  A64.call Image64.asif_m64_tanpi_side.offset [(0, .word), (1, .half), (2, .word), (3, .half),
    (4, .word)] [(0, .half, 32)] 65872

/-- `asif_m64_tan_above(m, up, down, ym, k)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tan_above : Call :=
  A64.call Image64.asif_m64_tan_above.offset [(0, .word), (1, .half), (2, .half), (3, .word),
    (4, .half)] [(0, .half, 32)] 65952

/-- `asif_m64_tanpi_above(m, s, ym, k)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tanpi_above : Call :=
  A64.call Image64.asif_m64_tanpi_above.offset [(0, .word), (1, .half), (2, .word), (3, .half)]
    [(0, .half, 32)] 65936

/-- `asif_m64_tanh_dd(a)`. -/
abbrev asif_m64_tanh_dd : Call :=
  A64.call Image64.asif_m64_tanh_dd.offset [(32, .d)] [(32, .d, 64), (34, .d, 64)] 80

/-- `asif_m64_tanpi_near(g, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tanpi_near : Call :=
  A64.call Image64.asif_m64_tanpi_near.offset [(32, .word), (0, .word)] [(0, .word, 64)] 65968

/-- `asif_m64_tanpi_guess(g)`. -/
abbrev asif_m64_tanpi_guess : Call :=
  A64.call Image64.asif_m64_tanpi_guess.offset [(32, .d)] [(0, .word, 64), (1, .half, 32)] 160

/-- `asif_m64_sine_core(x, y, j)`. -/
abbrev asif_m64_sine_core : Call :=
  A64.call Image64.asif_m64_sine_core.offset [(32, .d), (34, .d), (0, .half)] [(32, .d, 64),
    (34, .d, 64)] 0

/-- `asif_m64_sine_hard(p.hi, p.lo, k)`. -/
abbrev asif_m64_sine_hard : Call :=
  A64.call Image64.asif_m64_sine_hard.offset [(32, .d), (34, .d), (0, .half)] [(0, .word, 64),
    (1, .half, 32)] 64

/-- `asif_m64_sine_round(p.hi, p.lo)`. OPEN: `c` comes from a double, so `word` needs a proof that
this is no NaN. -/
abbrev asif_m64_sine_round : Call :=
  A64.call Image64.asif_m64_sine_round.offset [(32, .d), (34, .d)] [(0, .word, 64), (1, .half, 32)]
    80

/-- `asif_m64_quarter_turns(cosine, u)`. One result is `j + q * 2^32`. -/
abbrev asif_m64_quarter_turns : Call :=
  A64.call Image64.asif_m64_quarter_turns.offset [(0, .half), (1, .word)] [(32, .d, 64),
    (34, .d, 64), (0, .word, 64)] 0

/-- `asif_m64_trig_near(cosine, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_trig_near : Call :=
  A64.call Image64.asif_m64_trig_near.offset [(0, .half), (1, .word), (2, .word)] [(0, .word, 64)]
    65984

/-- `asif_m64_part(r, a, low, n)`. -/
abbrev asif_m64_part : Call :=
  A64.call Image64.asif_m64_part.offset [(0, .word), (1, .word), (2, .word), (3, .word)] [] 0

/-- `asif_m64_whole(r, c, n)`. -/
abbrev asif_m64_whole : Call :=
  A64.call Image64.asif_m64_whole.offset [(0, .word), (1, .word), (2, .word)] [] 0

/-- `asif_m64_order(a, b, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_order : Call :=
  A64.call Image64.asif_m64_order.offset [(0, .word), (1, .word), (2, .word)] [(0, .half, 32)]
    65616

/-- `asif_m64_arctan(s, q2, terms, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_arctan : Call :=
  A64.call Image64.asif_m64_arctan.offset [(0, .word), (1, .word), (2, .word), (3, .word)] [] 65616

/-- `asif_m64_pi(p, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_pi : Call :=
  A64.call Image64.asif_m64_pi.offset [(0, .word), (1, .word)] [] 65664

/-- `asif_m64_tail(w, q, e, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tail : Call :=
  A64.call Image64.asif_m64_tail.offset [(0, .word), (1, .word), (2, .word), (3, .word)] [] 65632

/-- `asif_m64_cos_rest(r, t, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_cos_rest : Call :=
  A64.call Image64.asif_m64_cos_rest.offset [(0, .word), (1, .word), (2, .word)] [] 65696

/-- `asif_m64_sin_rest(r, t, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sin_rest : Call :=
  A64.call Image64.asif_m64_sin_rest.offset [(0, .word), (1, .word), (2, .word)] [] 65712

/-- `asif_m64_angle_side(cosine, t, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_angle_side : Call :=
  A64.call Image64.asif_m64_angle_side.offset [(0, .half), (1, .word), (2, .word), (3, .half),
    (4, .word)] [(0, .half, 32)] 65792

/-- `asif_m64_sinpi_side(cosine, m, k, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sinpi_side : Call :=
  A64.call Image64.asif_m64_sinpi_side.offset [(0, .half), (1, .word), (2, .half), (3, .word),
    (4, .half), (5, .word)] [(0, .half, 32)] 65872

/-- `asif_m64_quarter(t, m, up, down, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_quarter : Call :=
  A64.call Image64.asif_m64_quarter.offset [(0, .word), (1, .word), (2, .half), (3, .half),
    (4, .word)] [(0, .half, 32)] 65760

/-- `asif_m64_trig_side(cosine, m, up, down, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_trig_side : Call :=
  A64.call Image64.asif_m64_trig_side.offset [(0, .half), (1, .word), (2, .half), (3, .half),
    (4, .word), (5, .half), (6, .word)] [(0, .half, 32)] 65872

/-- `asif_m64_atan2_side(b, kb, a, ka, left, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_side : Call :=
  A64.call Image64.asif_m64_atan2_side.offset [(0, .word), (1, .half), (2, .word), (3, .half),
    (4, .half), (5, .word), (6, .half), (7, .word)] [(0, .half, 32)] 65824

/-- `asif_m64_sinpi_above(cosine, m, k, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sinpi_above : Call :=
  A64.call Image64.asif_m64_sinpi_above.offset [(0, .half), (1, .word), (2, .half), (3, .word),
    (4, .half)] [(0, .half, 32)] 65936

/-- `asif_m64_trig_above(cosine, m, up, down, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_trig_above : Call :=
  A64.call Image64.asif_m64_trig_above.offset [(0, .half), (1, .word), (2, .half), (3, .half),
    (4, .word), (5, .half)] [(0, .half, 32)] 65952

/-- `asif_m64_atan2_above(b, kb, a, ka, left, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_above : Call :=
  A64.call Image64.asif_m64_atan2_above.offset [(0, .word), (1, .half), (2, .word), (3, .half),
    (4, .half), (5, .word), (6, .half)] [(0, .half, 32)] 65904

/-- `asif_m64_sinpi_near(cosine, g, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sinpi_near : Call :=
  A64.call Image64.asif_m64_sinpi_near.offset [(0, .half), (32, .word), (1, .word)]
    [(0, .word, 64)] 65968

/-- `asif_m64_sinpi_tiny(g)`. -/
abbrev asif_m64_sinpi_tiny : Call :=
  A64.call Image64.asif_m64_sinpi_tiny.offset [(32, .d)] [(0, .word, 64), (1, .half, 32)] 80

/-- `asif_m64_sinpi_guess(cosine, g)`. -/
abbrev asif_m64_sinpi_guess : Call :=
  A64.call Image64.asif_m64_sinpi_guess.offset [(0, .half), (32, .d)] [(0, .word, 64),
    (1, .half, 32)] 96

/-- `asif_m64_normalize(u)`. -/
abbrev asif_m64_normalize : Call :=
  A64.call Image64.asif_m64_normalize.offset [(0, .word)] [(0, .word, 64), (1, .word, 64)] 0

/-- `as_if_acos_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_acos_cr : Call :=
  A64.call Image64.as_if_acos_cr.offset [(32, .word)] [(32, .d, 64)] 66032

/-- `as_if_acosh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_acosh_cr : Call :=
  A64.call Image64.as_if_acosh_cr.offset [(32, .word)] [(32, .d, 64)] 65920

/-- `as_if_acospi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_acospi_cr : Call :=
  A64.call Image64.as_if_acospi_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `as_if_asin_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_asin_cr : Call :=
  A64.call Image64.as_if_asin_cr.offset [(32, .word)] [(32, .d, 64)] 66032

/-- `as_if_asinh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_asinh_cr : Call :=
  A64.call Image64.as_if_asinh_cr.offset [(32, .word)] [(32, .d, 64)] 65936

/-- `as_if_asinpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_asinpi_cr : Call :=
  A64.call Image64.as_if_asinpi_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `as_if_atan_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_atan_cr : Call :=
  A64.call Image64.as_if_atan_cr.offset [(32, .word)] [(32, .d, 64)] 65984

/-- `as_if_atan2_cr(y, x)`. Reaches abort, calloc, free. -/
abbrev as_if_atan2_cr : Call :=
  A64.call Image64.as_if_atan2_cr.offset [(32, .word), (34, .word)] [(32, .d, 64)] 66048

/-- `as_if_atan2f_cr(y, x)`. Reaches abort, calloc, free. -/
abbrev as_if_atan2f_cr : Call :=
  A64.call Image64.as_if_atan2f_cr.offset [(32, .half), (34, .half)] [(32, .s, 32)] 65984

/-- `as_if_atanh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_atanh_cr : Call :=
  A64.call Image64.as_if_atanh_cr.offset [(32, .word)] [(32, .d, 64)] 65936

/-- `as_if_atanpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_atanpi_cr : Call :=
  A64.call Image64.as_if_atanpi_cr.offset [(32, .word)] [(32, .d, 64)] 65968

/-- `as_if_cbrt_cr(x)`. -/
abbrev as_if_cbrt_cr : Call :=
  A64.call Image64.as_if_cbrt_cr.offset [(32, .word)] [(32, .d, 64)] 48

/-- `as_if_cos_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_cos_cr : Call :=
  A64.call Image64.as_if_cos_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `as_if_cosh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_cosh_cr : Call :=
  A64.call Image64.as_if_cosh_cr.offset [(32, .word)] [(32, .d, 64)] 65920

/-- `as_if_cospi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_cospi_cr : Call :=
  A64.call Image64.as_if_cospi_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `as_if_exp_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_exp_cr : Call :=
  A64.call Image64.as_if_exp_cr.offset [(32, .word)] [(32, .d, 64)] 66096

/-- `as_if_exp10_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_exp10_cr : Call :=
  A64.call Image64.as_if_exp10_cr.offset [(32, .word)] [(32, .d, 64)] 66096

/-- `as_if_exp2_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_exp2_cr : Call :=
  A64.call Image64.as_if_exp2_cr.offset [(32, .word)] [(32, .d, 64)] 66096

/-- `as_if_expm1_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_expm1_cr : Call :=
  A64.call Image64.as_if_expm1_cr.offset [(32, .word)] [(32, .d, 64)] 65920

/-- `as_if_fma_cr(x, y, z)`. -/
abbrev as_if_fma_cr : Call :=
  A64.call Image64.as_if_fma_cr.offset [(32, .word), (34, .word), (36, .word)] [(32, .d, 64)] 80

/-- `as_if_fmaf_cr(x, y, z)`. -/
abbrev as_if_fmaf_cr : Call :=
  A64.call Image64.as_if_fmaf_cr.offset [(32, .s), (34, .s), (36, .s)] [(32, .s, 32)] 0

/-- `as_if_fmod_cr(x, y)`. -/
abbrev as_if_fmod_cr : Call :=
  A64.call Image64.as_if_fmod_cr.offset [(32, .word), (34, .word)] [(32, .d, 64)] 64

/-- `as_if_fmodf_cr(x, y)`. -/
abbrev as_if_fmodf_cr : Call :=
  A64.call Image64.as_if_fmodf_cr.offset [(32, .half), (34, .half)] [(32, .s, 32)] 0

/-- `as_if_hypot_cr(x, y)`. -/
abbrev as_if_hypot_cr : Call :=
  A64.call Image64.as_if_hypot_cr.offset [(32, .word), (34, .word)] [(32, .d, 64)] 64

/-- `as_if_hypotf_cr(x, y)`. -/
abbrev as_if_hypotf_cr : Call :=
  A64.call Image64.as_if_hypotf_cr.offset [(32, .half), (34, .half)] [(32, .s, 32)] 0

/-- `as_if_log_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log_cr : Call :=
  A64.call Image64.as_if_log_cr.offset [(32, .word)] [(32, .d, 64)] 66048

/-- `as_if_log10_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log10_cr : Call :=
  A64.call Image64.as_if_log10_cr.offset [(32, .word)] [(32, .d, 64)] 66048

/-- `as_if_log1p_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log1p_cr : Call :=
  A64.call Image64.as_if_log1p_cr.offset [(32, .word)] [(32, .d, 64)] 65936

/-- `as_if_log2_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log2_cr : Call :=
  A64.call Image64.as_if_log2_cr.offset [(32, .word)] [(32, .d, 64)] 66048

/-- `as_if_pow_cr(x, y)`. Reaches abort, calloc, free. -/
abbrev as_if_pow_cr : Call :=
  A64.call Image64.as_if_pow_cr.offset [(32, .word), (34, .word)] [(32, .d, 64)] 66096

/-- `as_if_powf_cr(x, y)`. Reaches abort, calloc, free. -/
abbrev as_if_powf_cr : Call :=
  A64.call Image64.as_if_powf_cr.offset [(32, .half), (34, .half)] [(32, .s, 32)] 66080

/-- `as_if_rsqrt_cr(x)`. -/
abbrev as_if_rsqrt_cr : Call :=
  A64.call Image64.as_if_rsqrt_cr.offset [(32, .word)] [(32, .d, 64)] 32

/-- `as_if_sin_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_sin_cr : Call :=
  A64.call Image64.as_if_sin_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `as_if_sinh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_sinh_cr : Call :=
  A64.call Image64.as_if_sinh_cr.offset [(32, .word)] [(32, .d, 64)] 65920

/-- `as_if_sinpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_sinpi_cr : Call :=
  A64.call Image64.as_if_sinpi_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `as_if_tan_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_tan_cr : Call :=
  A64.call Image64.as_if_tan_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `as_if_tanh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_tanh_cr : Call :=
  A64.call Image64.as_if_tanh_cr.offset [(32, .word)] [(32, .d, 64)] 65920

/-- `as_if_tanpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_tanpi_cr : Call :=
  A64.call Image64.as_if_tanpi_cr.offset [(32, .word)] [(32, .d, 64)] 66016

/-- `__udivti3(a#low, a#high, d#low, d#high)`. -/
abbrev __udivti3 : Call :=
  A64.call Image64.__udivti3.offset [(0, .word), (1, .word), (2, .word), (3, .word)]
    [(0, .word, 64), (1, .word, 64)] 0

/-- `__umodti3(a#low, a#high, d#low, d#high)`. -/
abbrev __umodti3 : Call :=
  A64.call Image64.__umodti3.offset [(0, .word), (1, .word), (2, .word), (3, .word)]
    [(0, .word, 64), (1, .word, 64)] 0

end AsIf.AArch64.Calls64
