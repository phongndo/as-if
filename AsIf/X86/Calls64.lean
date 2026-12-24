import AsIf.Machine.Config

/-! Written by `tools/image64.py calls` from the library and from what Clang does with the
declarations in `kernels/math64_image/boundary.h`. Do not edit: the tags are in
`tools/image64_calls.py`, and a proof can use `{ f with args := .. }`.

The registers and the stack of each function of the image for x86-64 Linux. An argument of
type double or float has the tag `word` or `half` if its bits count, and else `d` or `s`. The
frame has all callees in it. ASSUMED, not measured: `calloc` and `free` use at most 65536 bytes
of the stack, which is `importFrame`, and `abort` counts as 0. -/

namespace AsIf.X86.Calls64

open AsIf.Machine AsIf.Machine.Sym

/-- `asif_m64_acos_near(u, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_acos_near : Call :=
  X64.call Image64.asif_m64_acos_near.offset [(7, .word), (6, .half), (2, .word)] [(0, .word, 64)]
    65920

/-- `asif_m64_acosh_core(x)`. -/
abbrev asif_m64_acosh_core : Call :=
  X64.call Image64.asif_m64_acosh_core.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 48

/-- `asif_m64_acospi_near(u, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_acospi_near : Call :=
  X64.call Image64.asif_m64_acospi_near.offset [(7, .word), (6, .half), (2, .word)]
    [(0, .word, 64)] 65920

/-- `asif_m64_arc_near(kind, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_arc_near : Call :=
  X64.call Image64.asif_m64_arc_near.offset [(7, .half), (6, .word), (2, .word)] [(0, .word, 64)]
    65872

/-- `asif_m64_asin_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_asin_near : Call :=
  X64.call Image64.asif_m64_asin_near.offset [(7, .word), (6, .word)] [(0, .word, 64)] 65904

/-- `asif_m64_asinh_core(x)`. -/
abbrev asif_m64_asinh_core : Call :=
  X64.call Image64.asif_m64_asinh_core.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 48

/-- `asif_m64_asinpi_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_asinpi_near : Call :=
  X64.call Image64.asif_m64_asinpi_near.offset [(7, .word), (6, .word)] [(0, .word, 64)] 65904

/-- `asif_m64_atan2_tiny(m, d, k)`. -/
abbrev asif_m64_atan2_tiny : Call :=
  X64.call Image64.asif_m64_atan2_tiny.offset [(7, .word), (6, .word), (2, .half)] [(0, .word, 64)]
    16

/-- `asif_m64_atan2_angle(m, d, k, left)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_angle : Call :=
  X64.call Image64.asif_m64_atan2_angle.offset [(7, .word), (6, .word), (2, .half), (1, .half)]
    [(0, .word, 64)] 65920

/-- `asif_m64_atan2_fast(b, a, left)`. -/
abbrev asif_m64_atan2_fast : Call :=
  X64.call Image64.asif_m64_atan2_fast.offset [(16, .d), (20, .d), (7, .half)] [(16, .d, 64)] 0

/-- `asif_m64_atan2_slow(b, a, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_slow : Call :=
  X64.call Image64.asif_m64_atan2_slow.offset [(16, .word), (20, .word), (7, .half), (6, .half)]
    [(0, .half, 32)] 65872

/-- `asif_m64_atan_unit(q.hi, q.lo)`. -/
abbrev asif_m64_atan_unit : Call :=
  X64.call Image64.asif_m64_atan_unit.offset [(16, .d), (20, .d)] [(16, .d, 64), (20, .d, 64)] 0

/-- `asif_m64_atan_core(y.hi, y.lo, x.hi, x.lo, left)`. -/
abbrev asif_m64_atan_core : Call :=
  X64.call Image64.asif_m64_atan_core.offset [(16, .d), (20, .d), (24, .d), (28, .d), (7, .half)]
    [(16, .d, 64), (20, .d, 64)] 32

/-- `asif_m64_atan_word(v)`. -/
abbrev asif_m64_atan_word : Call :=
  X64.call Image64.asif_m64_atan_word.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 32

/-- `asif_m64_atan_leg(v)`. -/
abbrev asif_m64_atan_leg : Call :=
  X64.call Image64.asif_m64_atan_leg.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 0

/-- `asif_m64_atan_half_turns(a.hi, a.lo)`. -/
abbrev asif_m64_atan_half_turns : Call :=
  X64.call Image64.asif_m64_atan_half_turns.offset [(16, .d), (20, .d)] [(16, .d, 64),
    (20, .d, 64)] 0

/-- `asif_m64_atanpi_tiny(u)`. -/
abbrev asif_m64_atanpi_tiny : Call :=
  X64.call Image64.asif_m64_atanpi_tiny.offset [(7, .word)] [(0, .word, 64), (2, .half, 32)] 80

/-- `asif_m64_atan2_near(m, d, k, left, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_near : Call :=
  X64.call Image64.asif_m64_atan2_near.offset [(7, .word), (6, .word), (2, .half), (1, .half),
    (8, .word)] [(0, .word, 64)] 65872

/-- `asif_m64_atanpi_side(b, kb, a, ka, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atanpi_side : Call :=
  { X64.call Image64.asif_m64_atanpi_side.offset [(12, .word), (13, .half), (14, .word),
    (15, .half), (7, .word), (6, .half), (2, .word)] [(0, .half, 32)] 65744 with keep := [5] }

/-- `asif_m64_atanpi_above(b, kb, a, ka, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atanpi_above : Call :=
  X64.call Image64.asif_m64_atanpi_above.offset [(7, .word), (6, .half), (2, .word), (1, .half),
    (8, .word), (9, .half)] [(0, .half, 32)] 65840

/-- `asif_m64_atanh_core(x)`. -/
abbrev asif_m64_atanh_core : Call :=
  X64.call Image64.asif_m64_atanh_core.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 48

/-- `asif_m64_atanpi_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atanpi_near : Call :=
  X64.call Image64.asif_m64_atanpi_near.offset [(7, .word), (6, .word)] [(0, .word, 64)] 65856

/-- `asif_m64_more(n)`. Reaches abort. -/
abbrev asif_m64_more : Call :=
  X64.call Image64.asif_m64_more.offset [(7, .word)] [(0, .word, 64)] 16

/-- `asif_m64_limbs(n)`. Reaches abort, calloc. -/
abbrev asif_m64_limbs : Call :=
  X64.call Image64.asif_m64_limbs.offset [(7, .word)] [(0, .word, 64)] 65552

/-- `asif_m64_free(p)`. Reaches free. -/
abbrev asif_m64_free : Call :=
  X64.call Image64.asif_m64_free.offset [(7, .word)] [] 65552

/-- `asif_m64_cbrt_guess(m, r)`. -/
abbrev asif_m64_cbrt_guess : Call :=
  X64.call Image64.asif_m64_cbrt_guess.offset [(7, .word), (6, .word)] [(0, .word, 64)] 0

/-- `asif_m64_cbrt_search(m)`. -/
abbrev asif_m64_cbrt_search : Call :=
  X64.call Image64.asif_m64_cbrt_search.offset [(7, .word)] [(0, .word, 64)] 8

/-- `asif_m64_cosh_dd(a)`. -/
abbrev asif_m64_cosh_dd : Call :=
  X64.call Image64.asif_m64_cosh_dd.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 48

/-- `asif_m64_dd_code(p.hi, p.lo, k, bits)`. -/
abbrev asif_m64_dd_code : Call :=
  X64.call Image64.asif_m64_dd_code.offset [(16, .d), (20, .d), (7, .half), (6, .half)]
    [(0, .word, 64), (2, .half, 32)] 64

/-- `asif_m64_dd_near(p.hi, p.lo, bits)`. OPEN: `c` comes from a double, so `word` needs a proof
that this is no NaN. -/
abbrev asif_m64_dd_near : Call :=
  X64.call Image64.asif_m64_dd_near.offset [(16, .d), (20, .d), (7, .half)] [(0, .word, 64),
    (2, .half, 32)] 80

/-- `asif_m64_exp_core(rh, rl, j)`. -/
abbrev asif_m64_exp_core : Call :=
  X64.call Image64.asif_m64_exp_core.offset [(16, .d), (20, .d), (7, .half)] [(16, .d, 64),
    (20, .d, 64)] 0

/-- `asif_m64_expm1_guess(x)`. -/
abbrev asif_m64_expm1_guess : Call :=
  X64.call Image64.asif_m64_expm1_guess.offset [(16, .d)] [(0, .word, 64), (2, .half, 32)] 96

/-- `asif_m64_exp_parts(x)`. -/
abbrev asif_m64_exp_parts : Call :=
  X64.call Image64.asif_m64_exp_parts.offset [(16, .d)] [(16, .d, 64), (20, .d, 64),
    (0, .half, 32)] 16

/-- `asif_m64_exp_dd(x)`. -/
abbrev asif_m64_exp_dd : Call :=
  X64.call Image64.asif_m64_exp_dd.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 32

/-- `asif_m64_expm1_ratio(x)`. -/
abbrev asif_m64_expm1_ratio : Call :=
  X64.call Image64.asif_m64_expm1_ratio.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 0

/-- `asif_m64_expm1_core(x)`. -/
abbrev asif_m64_expm1_core : Call :=
  X64.call Image64.asif_m64_expm1_core.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 48

/-- `asif_m64_round_even(m#low, m#high, e)`. -/
abbrev asif_m64_round_even : Call :=
  X64.call Image64.asif_m64_round_even.offset [(7, .word), (6, .word), (2, .word)] [(0, .word, 64)]
    8

/-- `asif_m64_hyper_near(kind, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_hyper_near : Call :=
  X64.call Image64.asif_m64_hyper_near.offset [(7, .half), (6, .word), (2, .word)] [(0, .word, 64)]
    65856

/-- `asif_m64_exp_far(x, d)`. -/
abbrev asif_m64_exp_far : Call :=
  X64.call Image64.asif_m64_exp_far.offset [(16, .d), (7, .half)] [(0, .word, 64), (2, .half, 32)]
    80

/-- `asif_m64_ln_two_sum(p, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_two_sum : Call :=
  X64.call Image64.asif_m64_ln_two_sum.offset [(7, .word), (6, .word)] [] 65600

/-- `asif_m64_ln_two(p, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_two : Call :=
  X64.call Image64.asif_m64_ln_two.offset [(7, .word), (6, .word)] [] 65616

/-- `asif_m64_ln_split(r, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_split : Call :=
  X64.call Image64.asif_m64_ln_split.offset [(7, .word), (6, .word)] [(0, .half, 32)] 65664

/-- `asif_m64_exp_limbs(w, r, minus, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_exp_limbs : Call :=
  X64.call Image64.asif_m64_exp_limbs.offset [(7, .word), (6, .word), (2, .half), (1, .word)] []
    65632

/-- `asif_m64_hyper_side(kind, m, s, zm, ze, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_hyper_side : Call :=
  X64.call Image64.asif_m64_hyper_side.offset [(7, .half), (6, .word), (2, .half), (1, .word),
    (8, .half), (9, .word)] [(0, .half, 32)] 65776

/-- `asif_m64_hyper_above(kind, m, s, zm, ze)`. Reaches abort, calloc, free. -/
abbrev asif_m64_hyper_above : Call :=
  X64.call Image64.asif_m64_hyper_above.offset [(7, .half), (6, .word), (2, .half), (1, .word),
    (8, .half)] [(0, .half, 32)] 65840

/-- `asif_m64_hypot_guess(m, n, d, g)`. -/
abbrev asif_m64_hypot_guess : Call :=
  X64.call Image64.asif_m64_hypot_guess.offset [(7, .word), (6, .word), (2, .word), (1, .word)]
    [(0, .word, 64)] 0

/-- `asif_m64_hypot_search(t.p#low, t.p#high, t.rest, t.g)`. -/
abbrev asif_m64_hypot_search : Call :=
  X64.call Image64.asif_m64_hypot_search.offset [(7, .word), (6, .word), (2, .word), (1, .word)]
    [(0, .word, 64)] 16

/-- `asif_m64_copy(r, a, n)`. -/
abbrev asif_m64_copy : Call :=
  X64.call Image64.asif_m64_copy.offset [(7, .word), (6, .word), (2, .word)] [] 0

/-- `asif_m64_mul_limb(r, n, c)`. -/
abbrev asif_m64_mul_limb : Call :=
  X64.call Image64.asif_m64_mul_limb.offset [(7, .word), (6, .word), (2, .word)] [(0, .word, 64)] 0

/-- `asif_m64_div_limb(r, n, d)`. -/
abbrev asif_m64_div_limb : Call :=
  X64.call Image64.asif_m64_div_limb.offset [(7, .word), (6, .word), (2, .word)] [(0, .word, 64)]
    48

/-- `asif_m64_add(r, a, n)`. -/
abbrev asif_m64_add : Call :=
  X64.call Image64.asif_m64_add.offset [(7, .word), (6, .word), (2, .word)] [(0, .word, 64)] 0

/-- `asif_m64_sub(r, a, n)`. -/
abbrev asif_m64_sub : Call :=
  X64.call Image64.asif_m64_sub.offset [(7, .word), (6, .word), (2, .word)] [(0, .word, 64)] 0

/-- `asif_m64_shr(r, n, s)`. -/
abbrev asif_m64_shr : Call :=
  X64.call Image64.asif_m64_shr.offset [(7, .word), (6, .word), (2, .half)] [] 0

/-- `asif_m64_mul(r, a, b, n)`. -/
abbrev asif_m64_mul : Call :=
  X64.call Image64.asif_m64_mul.offset [(7, .word), (6, .word), (2, .word), (1, .word)] [] 16

/-- `asif_m64_two_atanh(r, a, b, terms, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_two_atanh : Call :=
  X64.call Image64.asif_m64_two_atanh.offset [(7, .word), (6, .word), (2, .word), (1, .word),
    (8, .word)] [] 65648

/-- `asif_m64_ln_ratio(r, c, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_ratio : Call :=
  X64.call Image64.asif_m64_ln_ratio.offset [(7, .word), (6, .word), (2, .word)] [] 65664

/-- `asif_m64_ln_mantissa(r, m, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_mantissa : Call :=
  X64.call Image64.asif_m64_ln_mantissa.offset [(7, .word), (6, .word), (2, .word)] [] 65712

/-- `asif_m64_ln_term(pos, neg, v, c, d, s, minus, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_term : Call :=
  { X64.call Image64.asif_m64_ln_term.offset [(12, .word), (13, .word), (14, .word), (15, .word),
    (7, .word), (6, .half), (2, .half), (1, .word)] [] 65584 with keep := [5] }

/-- `asif_m64_ln_try(minus, y, s, mb, eb, mz, ez, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_try : Call :=
  { X64.call Image64.asif_m64_ln_try.offset [(12, .half), (13, .word), (14, .half), (15, .word),
    (7, .half), (6, .word), (2, .half), (1, .word)] [(0, .word, 64)] 65808 with keep := [5] }

/-- `asif_m64_ln_side(minus, y, s, mb, eb, mz, ez)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ln_side : Call :=
  { X64.call Image64.asif_m64_ln_side.offset [(12, .half), (13, .word), (14, .half), (15, .word),
    (7, .half), (6, .word), (2, .half)] [(0, .half, 32)] 65872 with keep := [5] }

/-- `asif_m64_log1p_dd(x)`. -/
abbrev asif_m64_log1p_dd : Call :=
  X64.call Image64.asif_m64_log1p_dd.offset [(16, .word)] [(16, .d, 64), (20, .d, 64)] 48

/-- `asif_m64_log1p_guess(x)`. -/
abbrev asif_m64_log1p_guess : Call :=
  X64.call Image64.asif_m64_log1p_guess.offset [(16, .word)] [(0, .word, 64), (2, .half, 32)] 96

/-- `asif_m64_log1p_near(minus, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_log1p_near : Call :=
  X64.call Image64.asif_m64_log1p_near.offset [(7, .half), (6, .word), (2, .word)] [(0, .word, 64)]
    65856

/-- `asif_m64_ln(n.m, n.e)`. -/
abbrev asif_m64_ln : Call :=
  X64.call Image64.asif_m64_ln.offset [(7, .word), (6, .word)] [(16, .d, 64), (20, .d, 64)] 0

/-- `asif_m64_log_dd(s.hi, s.lo)`. -/
abbrev asif_m64_log_dd : Call :=
  X64.call Image64.asif_m64_log_dd.offset [(16, .word), (20, .d)] [(16, .d, 64), (20, .d, 64)] 32

/-- `asif_m64_log_special(u)`. -/
abbrev asif_m64_log_special : Call :=
  X64.call Image64.asif_m64_log_special.offset [(7, .word)] [(16, .d, 64)] 0

/-- `asif_m64_log_exact(hi, lo, n.m, n.e, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_log_exact : Call :=
  X64.call Image64.asif_m64_log_exact.offset [(16, .word), (20, .word), (7, .word), (6, .word),
    (2, .word), (1, .half)] [(16, .d, 64)] 65968

/-- `asif_m64_parity64(u)`. -/
abbrev asif_m64_parity64 : Call :=
  X64.call Image64.asif_m64_parity64.offset [(7, .word)] [(0, .half, 32)] 0

/-- `asif_m64_pow_ln(n.m, n.e)`. -/
abbrev asif_m64_pow_ln : Call :=
  X64.call Image64.asif_m64_pow_ln.offset [(7, .word), (6, .word)] [(16, .d, 64), (20, .d, 64)] 0

/-- `asif_m64_pow_exp(t.hi, t.lo)`. -/
abbrev asif_m64_pow_exp : Call :=
  X64.call Image64.asif_m64_pow_exp.offset [(16, .d), (20, .d)] [(0, .word, 64), (2, .half, 32)] 96

/-- `asif_m64_pow_tie(x.m, x.e, minus, y.m, y.e, z.m, z.e)`. Reaches abort, calloc, free. -/
abbrev asif_m64_pow_tie : Call :=
  { X64.call Image64.asif_m64_pow_tie.offset [(0, .word), (1, .half), (2, .half), (7, .word),
    (6, .half), (8, .word), (9, .half)] [(0, .half, 32)] 65744 with keep := [3, 5, 12, 13, 14, 15,
    48, 49, 52, 53, 56, 57, 60, 61, 64, 65, 68, 69, 72, 73, 76, 77] }

/-- `asif_m64_pow_near(c, ux, uy)`. Reaches abort, calloc, free. -/
abbrev asif_m64_pow_near : Call :=
  X64.call Image64.asif_m64_pow_near.offset [(7, .word), (6, .word), (2, .word)] [(0, .word, 64)]
    65952

/-- `asif_m64_power_near(c, y, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_power_near : Call :=
  X64.call Image64.asif_m64_power_near.offset [(7, .word), (16, .word), (6, .word), (2, .half)]
    [(16, .d, 64)] 65936

/-- `asif_m64_power_hard(p.hi, p.lo, k, y, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_power_hard : Call :=
  X64.call Image64.asif_m64_power_hard.offset [(16, .d), (20, .d), (7, .half), (24, .word),
    (6, .word), (2, .half)] [(16, .d, 64)] 66000

/-- `asif_m64_power_round(p.hi, p.lo, k, y, mb, eb)`. Reaches abort, calloc, free. -/
abbrev asif_m64_power_round : Call :=
  X64.call Image64.asif_m64_power_round.offset [(16, .d), (20, .d), (7, .half), (24, .word),
    (6, .word), (2, .half)] [(16, .d, 64)] 66016

/-- `asif_m64_parity32(u)`. -/
abbrev asif_m64_parity32 : Call :=
  X64.call Image64.asif_m64_parity32.offset [(7, .half)] [(0, .half, 32)] 0

/-- `asif_m64_powf_tie(x.m, x.e, minus, y.m, y.e, z.m, z.e)`. Reaches abort, calloc, free. -/
abbrev asif_m64_powf_tie : Call :=
  { X64.call Image64.asif_m64_powf_tie.offset [(0, .word), (1, .half), (2, .half), (7, .word),
    (6, .half), (8, .word), (9, .half)] [(0, .half, 32)] 65744 with keep := [3, 5, 12, 13, 14, 15,
    48, 49, 52, 53, 56, 57, 60, 61, 64, 65, 68, 69, 72, 73, 76, 77] }

/-- `asif_m64_powf_near(c, ux, uy)`. Reaches abort, calloc, free. -/
abbrev asif_m64_powf_near : Call :=
  X64.call Image64.asif_m64_powf_near.offset [(7, .half), (6, .half), (2, .half)] [(0, .half, 32)]
    65952

/-- `asif_m64_nearest(v#low, v#high, e)`. -/
abbrev asif_m64_nearest : Call :=
  X64.call Image64.asif_m64_nearest.offset [(7, .word), (6, .word), (2, .half)] [(0, .word, 64)] 0

/-- `asif_m64_rsqrt_guess(m, r)`. -/
abbrev asif_m64_rsqrt_guess : Call :=
  X64.call Image64.asif_m64_rsqrt_guess.offset [(7, .word), (6, .word)] [(0, .word, 64)] 0

/-- `asif_m64_rsqrt_search(m)`. -/
abbrev asif_m64_rsqrt_search : Call :=
  X64.call Image64.asif_m64_rsqrt_search.offset [(7, .word)] [(0, .word, 64)] 0

/-- `asif_m64_sinh_dd(a)`. -/
abbrev asif_m64_sinh_dd : Call :=
  X64.call Image64.asif_m64_sinh_dd.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 64

/-- `asif_m64_tan_near(u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tan_near : Call :=
  X64.call Image64.asif_m64_tan_near.offset [(7, .word), (6, .word)] [(0, .word, 64)] 65920

/-- `asif_m64_tan_guess(x, y, j)`. -/
abbrev asif_m64_tan_guess : Call :=
  X64.call Image64.asif_m64_tan_guess.offset [(16, .d), (20, .d), (7, .half)] [(0, .word, 64),
    (2, .half, 32)] 144

/-- `asif_m64_ratio_side(flip, t, ym, k, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_ratio_side : Call :=
  X64.call Image64.asif_m64_ratio_side.offset [(7, .half), (6, .word), (2, .word), (1, .half),
    (8, .word)] [(0, .half, 32)] 65776

/-- `asif_m64_tan_side(m, up, down, ym, k, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tan_side : Call :=
  X64.call Image64.asif_m64_tan_side.offset [(7, .word), (6, .half), (2, .half), (1, .word),
    (8, .half), (9, .word)] [(0, .half, 32)] 65840

/-- `asif_m64_tanpi_side(m, s, ym, k, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tanpi_side : Call :=
  X64.call Image64.asif_m64_tanpi_side.offset [(7, .word), (6, .half), (2, .word), (1, .half),
    (8, .word)] [(0, .half, 32)] 65840

/-- `asif_m64_tan_above(m, up, down, ym, k)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tan_above : Call :=
  X64.call Image64.asif_m64_tan_above.offset [(7, .word), (6, .half), (2, .half), (1, .word),
    (8, .half)] [(0, .half, 32)] 65904

/-- `asif_m64_tanpi_above(m, s, ym, k)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tanpi_above : Call :=
  X64.call Image64.asif_m64_tanpi_above.offset [(7, .word), (6, .half), (2, .word), (1, .half)]
    [(0, .half, 32)] 65888

/-- `asif_m64_tanh_dd(a)`. -/
abbrev asif_m64_tanh_dd : Call :=
  X64.call Image64.asif_m64_tanh_dd.offset [(16, .d)] [(16, .d, 64), (20, .d, 64)] 64

/-- `asif_m64_tanpi_near(g, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tanpi_near : Call :=
  X64.call Image64.asif_m64_tanpi_near.offset [(16, .word), (7, .word)] [(0, .word, 64)] 65904

/-- `asif_m64_tanpi_guess(g)`. -/
abbrev asif_m64_tanpi_guess : Call :=
  X64.call Image64.asif_m64_tanpi_guess.offset [(16, .d)] [(0, .word, 64), (2, .half, 32)] 160

/-- `asif_m64_sine_core(x, y, j)`. -/
abbrev asif_m64_sine_core : Call :=
  X64.call Image64.asif_m64_sine_core.offset [(16, .d), (20, .d), (7, .half)] [(16, .d, 64),
    (20, .d, 64)] 0

/-- `asif_m64_sine_hard(p.hi, p.lo, k)`. -/
abbrev asif_m64_sine_hard : Call :=
  X64.call Image64.asif_m64_sine_hard.offset [(16, .d), (20, .d), (7, .half)] [(0, .word, 64),
    (2, .half, 32)] 48

/-- `asif_m64_sine_round(p.hi, p.lo)`. OPEN: `c` comes from a double, so `word` needs a proof that
this is no NaN. -/
abbrev asif_m64_sine_round : Call :=
  X64.call Image64.asif_m64_sine_round.offset [(16, .d), (20, .d)] [(0, .word, 64), (2, .half, 32)]
    64

/-- `asif_m64_quarter_turns(cosine, u)`. One result is `j + q * 2^32`. -/
abbrev asif_m64_quarter_turns : Call :=
  X64.call Image64.asif_m64_quarter_turns.offset [(7, .half), (6, .word)] [(16, .d, 64),
    (20, .d, 64), (0, .word, 64)] 8

/-- `asif_m64_trig_near(cosine, u, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_trig_near : Call :=
  X64.call Image64.asif_m64_trig_near.offset [(7, .half), (6, .word), (2, .word)] [(0, .word, 64)]
    65904

/-- `asif_m64_part(r, a, low, n)`. -/
abbrev asif_m64_part : Call :=
  X64.call Image64.asif_m64_part.offset [(7, .word), (6, .word), (2, .word), (1, .word)] [] 0

/-- `asif_m64_whole(r, c, n)`. -/
abbrev asif_m64_whole : Call :=
  X64.call Image64.asif_m64_whole.offset [(7, .word), (6, .word), (2, .word)] [] 0

/-- `asif_m64_order(a, b, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_order : Call :=
  X64.call Image64.asif_m64_order.offset [(7, .word), (6, .word), (2, .word)] [(0, .half, 32)]
    65600

/-- `asif_m64_arctan(s, q2, terms, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_arctan : Call :=
  X64.call Image64.asif_m64_arctan.offset [(7, .word), (6, .word), (2, .word), (1, .word)] [] 65616

/-- `asif_m64_pi(p, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_pi : Call :=
  X64.call Image64.asif_m64_pi.offset [(7, .word), (6, .word)] [] 65648

/-- `asif_m64_tail(w, q, e, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_tail : Call :=
  X64.call Image64.asif_m64_tail.offset [(7, .word), (6, .word), (2, .word), (1, .word)] [] 65616

/-- `asif_m64_cos_rest(r, t, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_cos_rest : Call :=
  X64.call Image64.asif_m64_cos_rest.offset [(7, .word), (6, .word), (2, .word)] [] 65680

/-- `asif_m64_sin_rest(r, t, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sin_rest : Call :=
  X64.call Image64.asif_m64_sin_rest.offset [(7, .word), (6, .word), (2, .word)] [] 65680

/-- `asif_m64_angle_side(cosine, t, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_angle_side : Call :=
  X64.call Image64.asif_m64_angle_side.offset [(7, .half), (6, .word), (2, .word), (1, .half),
    (8, .word)] [(0, .half, 32)] 65760

/-- `asif_m64_sinpi_side(cosine, m, k, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sinpi_side : Call :=
  X64.call Image64.asif_m64_sinpi_side.offset [(7, .half), (6, .word), (2, .half), (1, .word),
    (8, .half), (9, .word)] [(0, .half, 32)] 65824

/-- `asif_m64_quarter(t, m, up, down, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_quarter : Call :=
  X64.call Image64.asif_m64_quarter.offset [(7, .word), (6, .word), (2, .half), (1, .half),
    (8, .word)] [(0, .half, 32)] 65744

/-- `asif_m64_trig_side(cosine, m, up, down, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_trig_side : Call :=
  { X64.call Image64.asif_m64_trig_side.offset [(12, .half), (13, .word), (14, .half), (15, .half),
    (7, .word), (6, .half), (2, .word)] [(0, .half, 32)] 65792 with keep := [5] }

/-- `asif_m64_atan2_side(b, kb, a, ka, left, ym, yk, n)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_side : Call :=
  { X64.call Image64.asif_m64_atan2_side.offset [(12, .word), (13, .half), (14, .word),
    (15, .half), (7, .half), (6, .word), (2, .half), (1, .word)] [(0, .half, 32)] 65744 with keep
    := [5] }

/-- `asif_m64_sinpi_above(cosine, m, k, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sinpi_above : Call :=
  X64.call Image64.asif_m64_sinpi_above.offset [(7, .half), (6, .word), (2, .half), (1, .word),
    (8, .half)] [(0, .half, 32)] 65888

/-- `asif_m64_trig_above(cosine, m, up, down, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_trig_above : Call :=
  X64.call Image64.asif_m64_trig_above.offset [(7, .half), (6, .word), (2, .half), (1, .half),
    (8, .word), (9, .half)] [(0, .half, 32)] 65888

/-- `asif_m64_atan2_above(b, kb, a, ka, left, ym, yk)`. Reaches abort, calloc, free. -/
abbrev asif_m64_atan2_above : Call :=
  { X64.call Image64.asif_m64_atan2_above.offset [(12, .word), (13, .half), (14, .word),
    (15, .half), (7, .half), (6, .word), (2, .half)] [(0, .half, 32)] 65808 with keep := [5] }

/-- `asif_m64_sinpi_near(cosine, g, c)`. Reaches abort, calloc, free. -/
abbrev asif_m64_sinpi_near : Call :=
  X64.call Image64.asif_m64_sinpi_near.offset [(7, .half), (16, .word), (6, .word)]
    [(0, .word, 64)] 65904

/-- `asif_m64_sinpi_tiny(g)`. -/
abbrev asif_m64_sinpi_tiny : Call :=
  X64.call Image64.asif_m64_sinpi_tiny.offset [(16, .d)] [(0, .word, 64), (2, .half, 32)] 64

/-- `asif_m64_sinpi_guess(cosine, g)`. -/
abbrev asif_m64_sinpi_guess : Call :=
  X64.call Image64.asif_m64_sinpi_guess.offset [(7, .half), (16, .d)] [(0, .word, 64),
    (2, .half, 32)] 80

/-- `asif_m64_normalize(u)`. -/
abbrev asif_m64_normalize : Call :=
  X64.call Image64.asif_m64_normalize.offset [(7, .word)] [(0, .word, 64), (2, .word, 64)] 0

/-- `as_if_acos_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_acos_cr : Call :=
  X64.call Image64.as_if_acos_cr.offset [(16, .word)] [(16, .d, 64)] 65968

/-- `as_if_acosh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_acosh_cr : Call :=
  X64.call Image64.as_if_acosh_cr.offset [(16, .word)] [(16, .d, 64)] 65888

/-- `as_if_acospi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_acospi_cr : Call :=
  X64.call Image64.as_if_acospi_cr.offset [(16, .word)] [(16, .d, 64)] 65968

/-- `as_if_asin_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_asin_cr : Call :=
  X64.call Image64.as_if_asin_cr.offset [(16, .word)] [(16, .d, 64)] 65952

/-- `as_if_asinh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_asinh_cr : Call :=
  X64.call Image64.as_if_asinh_cr.offset [(16, .word)] [(16, .d, 64)] 65920

/-- `as_if_asinpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_asinpi_cr : Call :=
  X64.call Image64.as_if_asinpi_cr.offset [(16, .word)] [(16, .d, 64)] 65952

/-- `as_if_atan_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_atan_cr : Call :=
  X64.call Image64.as_if_atan_cr.offset [(16, .word)] [(16, .d, 64)] 65904

/-- `as_if_atan2_cr(y, x)`. Reaches abort, calloc, free. -/
abbrev as_if_atan2_cr : Call :=
  X64.call Image64.as_if_atan2_cr.offset [(16, .word), (20, .word)] [(16, .d, 64)] 65968

/-- `as_if_atan2f_cr(y, x)`. Reaches abort, calloc, free. -/
abbrev as_if_atan2f_cr : Call :=
  X64.call Image64.as_if_atan2f_cr.offset [(16, .half), (20, .half)] [(16, .s, 32)] 65920

/-- `as_if_atanh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_atanh_cr : Call :=
  X64.call Image64.as_if_atanh_cr.offset [(16, .word)] [(16, .d, 64)] 65920

/-- `as_if_atanpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_atanpi_cr : Call :=
  X64.call Image64.as_if_atanpi_cr.offset [(16, .word)] [(16, .d, 64)] 65888

/-- `as_if_cbrt_cr(x)`. -/
abbrev as_if_cbrt_cr : Call :=
  X64.call Image64.as_if_cbrt_cr.offset [(16, .word)] [(16, .d, 64)] 40

/-- `as_if_cos_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_cos_cr : Call :=
  X64.call Image64.as_if_cos_cr.offset [(16, .word)] [(16, .d, 64)] 65936

/-- `as_if_cosh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_cosh_cr : Call :=
  X64.call Image64.as_if_cosh_cr.offset [(16, .word)] [(16, .d, 64)] 65872

/-- `as_if_cospi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_cospi_cr : Call :=
  X64.call Image64.as_if_cospi_cr.offset [(16, .word)] [(16, .d, 64)] 65936

/-- `as_if_exp_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_exp_cr : Call :=
  X64.call Image64.as_if_exp_cr.offset [(16, .word)] [(16, .d, 64)] 66048

/-- `as_if_exp10_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_exp10_cr : Call :=
  X64.call Image64.as_if_exp10_cr.offset [(16, .word)] [(16, .d, 64)] 66048

/-- `as_if_exp2_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_exp2_cr : Call :=
  X64.call Image64.as_if_exp2_cr.offset [(16, .word)] [(16, .d, 64)] 66048

/-- `as_if_expm1_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_expm1_cr : Call :=
  X64.call Image64.as_if_expm1_cr.offset [(16, .word)] [(16, .d, 64)] 65888

/-- `as_if_fma_cr(x, y, z)`. -/
abbrev as_if_fma_cr : Call :=
  X64.call Image64.as_if_fma_cr.offset [(16, .word), (20, .word), (24, .word)] [(16, .d, 64)] 88

/-- `as_if_fmaf_cr(x, y, z)`. -/
abbrev as_if_fmaf_cr : Call :=
  X64.call Image64.as_if_fmaf_cr.offset [(16, .s), (20, .s), (24, .s)] [(16, .s, 32)] 0

/-- `as_if_fmod_cr(x, y)`. -/
abbrev as_if_fmod_cr : Call :=
  X64.call Image64.as_if_fmod_cr.offset [(16, .word), (20, .word)] [(16, .d, 64)] 48

/-- `as_if_fmodf_cr(x, y)`. -/
abbrev as_if_fmodf_cr : Call :=
  X64.call Image64.as_if_fmodf_cr.offset [(16, .half), (20, .half)] [(16, .s, 32)] 0

/-- `as_if_hypot_cr(x, y)`. -/
abbrev as_if_hypot_cr : Call :=
  X64.call Image64.as_if_hypot_cr.offset [(16, .word), (20, .word)] [(16, .d, 64)] 80

/-- `as_if_hypotf_cr(x, y)`. -/
abbrev as_if_hypotf_cr : Call :=
  X64.call Image64.as_if_hypotf_cr.offset [(16, .half), (20, .half)] [(16, .s, 32)] 0

/-- `as_if_log_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log_cr : Call :=
  X64.call Image64.as_if_log_cr.offset [(16, .word)] [(16, .d, 64)] 66000

/-- `as_if_log10_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log10_cr : Call :=
  X64.call Image64.as_if_log10_cr.offset [(16, .word)] [(16, .d, 64)] 66000

/-- `as_if_log1p_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log1p_cr : Call :=
  X64.call Image64.as_if_log1p_cr.offset [(16, .word)] [(16, .d, 64)] 65888

/-- `as_if_log2_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_log2_cr : Call :=
  X64.call Image64.as_if_log2_cr.offset [(16, .word)] [(16, .d, 64)] 66000

/-- `as_if_pow_cr(x, y)`. Reaches abort, calloc, free. -/
abbrev as_if_pow_cr : Call :=
  X64.call Image64.as_if_pow_cr.offset [(16, .word), (20, .word)] [(16, .d, 64)] 66032

/-- `as_if_powf_cr(x, y)`. Reaches abort, calloc, free. -/
abbrev as_if_powf_cr : Call :=
  X64.call Image64.as_if_powf_cr.offset [(16, .half), (20, .half)] [(16, .s, 32)] 66016

/-- `as_if_rsqrt_cr(x)`. -/
abbrev as_if_rsqrt_cr : Call :=
  X64.call Image64.as_if_rsqrt_cr.offset [(16, .word)] [(16, .d, 64)] 32

/-- `as_if_sin_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_sin_cr : Call :=
  X64.call Image64.as_if_sin_cr.offset [(16, .word)] [(16, .d, 64)] 65936

/-- `as_if_sinh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_sinh_cr : Call :=
  X64.call Image64.as_if_sinh_cr.offset [(16, .word)] [(16, .d, 64)] 65888

/-- `as_if_sinpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_sinpi_cr : Call :=
  X64.call Image64.as_if_sinpi_cr.offset [(16, .word)] [(16, .d, 64)] 65952

/-- `as_if_tan_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_tan_cr : Call :=
  X64.call Image64.as_if_tan_cr.offset [(16, .word)] [(16, .d, 64)] 65952

/-- `as_if_tanh_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_tanh_cr : Call :=
  X64.call Image64.as_if_tanh_cr.offset [(16, .word)] [(16, .d, 64)] 65888

/-- `as_if_tanpi_cr(x)`. Reaches abort, calloc, free. -/
abbrev as_if_tanpi_cr : Call :=
  X64.call Image64.as_if_tanpi_cr.offset [(16, .word)] [(16, .d, 64)] 65936

/-- `__udivti3(a#low, a#high, d#low, d#high)`. -/
abbrev __udivti3 : Call :=
  X64.call Image64.__udivti3.offset [(7, .word), (6, .word), (2, .word), (1, .word)]
    [(0, .word, 64), (2, .word, 64)] 0

/-- `__umodti3(a#low, a#high, d#low, d#high)`. -/
abbrev __umodti3 : Call :=
  X64.call Image64.__umodti3.offset [(7, .word), (6, .word), (2, .word), (1, .word)]
    [(0, .word, 64), (2, .word, 64)] 0

end AsIf.X86.Calls64
