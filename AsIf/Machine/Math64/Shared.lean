import AsIf.Machine.Fuel
import AsIf.Machine.Glue
import AsIf.Machine.Lift
import AsIf.Math64.LnSide
import AsIf.Math64.Source.AtanSide
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.HyperSide
import AsIf.Math64.Source.LnSide
import AsIf.Math64.Source.TanSide
import AsIf.Math64.Source.TrigSide

/-!
Contracts, for any registers, of the functions that several families of the binary64 library call:
the rounding of a pair of doubles, and the eight searches that compare a value with a midpoint in
limbs. A search has no bound on its steps: its contract is about the result for enough steps.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_nearest(v, e)`, with the halves of `v`. The C code is undefined for a zero upper half,
where it counts the leading zeros of 0, and for an exponent near the largest `int`. The machines and
the Lean definition differ there. -/
def nearest (c : Call) : Callee where
  call := c
  pre
    | [_, h, e] => h ≠ 0#64 ∧ (lo e).toInt + 1149 < 2^31
    | _ => False
  f
    | 0, [l, h, e] => asif_m64_nearest (h ++ l) (lo e)
    | _, _ => 0#64

/-- `asif_m64_dd_code(p, k, bits)` for a finite pair, an error of at least one bit, and an exponent
far from the ends of `int`. -/
def dd_code (c : Call) : Callee where
  call := c
  pre
    | [h, l, k, b] => Float64.finite h ∧ Float64.finite l ∧ 0 < (lo b).toNat ∧ (lo b).toNat < 128 ∧
        -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30
    | _ => False
  f
    | 0, [h, l, k, b] => (asif_m64_dd_code ⟨h, l⟩ (lo k) (lo b)).c
    | 1, [h, l, k, b] => up (asif_m64_dd_code ⟨h, l⟩ (lo k) (lo b)).sure
    | _, _ => 0#64

/-- `asif_m64_dd_near(p, bits)` for a finite pair and an error of at least one bit. -/
def dd_near (c : Call) : Callee where
  call := c
  pre
    | [h, l, b] => Float64.finite h ∧ Float64.finite l ∧ 0 < (lo b).toNat ∧ (lo b).toNat < 128
    | _ => False
  f
    | 0, [h, l, b] => (asif_m64_dd_near ⟨h, l⟩ (lo b)).c
    | 1, [h, l, b] => up (asif_m64_dd_near ⟨h, l⟩ (lo b)).sure
    | _, _ => 0#64

/-- `asif_m64_ln_side(minus, y, s, mb, eb, mz, ez)`. A mantissa has 58 bits, or is the zero that stands
for the base e. For others the C code reads beside its table. -/
noncomputable def ln_side (c : Call) : Callee where
  call := c
  pre
    | [i, y, s, mb, eb, mz, ez] => (mb = 0#64 ∨ Mantissa mb) ∧ Mantissa mz ∧
      Ends fun n => asif_m64_ln_side n (lo i) y (lo s) mb (lo eb) mz (lo ez)
    | _ => False
  f
    | 0, [i, y, s, mb, eb, mz, ez] =>
      up (limit fun n => asif_m64_ln_side n (lo i) y (lo s) mb (lo eb) mz (lo ez))
    | _, _ => 0#64

noncomputable def sinpi_above (c : Call) : Callee where
  call := c
  pre
    | [i, m, k, ym, yk] => Ends fun n => asif_m64_sinpi_above n (lo i) m (lo k) ym (lo yk)
    | _ => False
  f
    | 0, [i, m, k, ym, yk] => up (limit fun n => asif_m64_sinpi_above n (lo i) m (lo k) ym (lo yk))
    | _, _ => 0#64

noncomputable def trig_above (c : Call) : Callee where
  call := c
  pre
    | [i, m, u, d, ym, yk] =>
      Ends fun n => asif_m64_trig_above n (lo i) m (lo u) (lo d) ym (lo yk)
    | _ => False
  f
    | 0, [i, m, u, d, ym, yk] =>
      up (limit fun n => asif_m64_trig_above n (lo i) m (lo u) (lo d) ym (lo yk))
    | _, _ => 0#64

noncomputable def atan2_above (c : Call) : Callee where
  call := c
  pre
    | [b, kb, a, ka, i, ym, yk] =>
      Ends fun n => asif_m64_atan2_above n b (lo kb) a (lo ka) (lo i) ym (lo yk)
    | _ => False
  f
    | 0, [b, kb, a, ka, i, ym, yk] =>
      up (limit fun n => asif_m64_atan2_above n b (lo kb) a (lo ka) (lo i) ym (lo yk))
    | _, _ => 0#64

noncomputable def atanpi_above (c : Call) : Callee where
  call := c
  pre
    | [b, kb, a, ka, ym, yk] =>
      Ends fun n => asif_m64_atanpi_above n b (lo kb) a (lo ka) ym (lo yk)
    | _ => False
  f
    | 0, [b, kb, a, ka, ym, yk] =>
      up (limit fun n => asif_m64_atanpi_above n b (lo kb) a (lo ka) ym (lo yk))
    | _, _ => 0#64

noncomputable def hyper_above (c : Call) : Callee where
  call := c
  pre
    | [i, m, s, zm, ze] => Ends fun n => asif_m64_hyper_above n (lo i) m (lo s) zm (lo ze)
    | _ => False
  f
    | 0, [i, m, s, zm, ze] => up (limit fun n => asif_m64_hyper_above n (lo i) m (lo s) zm (lo ze))
    | _, _ => 0#64

noncomputable def tan_above (c : Call) : Callee where
  call := c
  pre
    | [m, u, d, ym, k] => Ends fun n => asif_m64_tan_above n m (lo u) (lo d) ym (lo k)
    | _ => False
  f
    | 0, [m, u, d, ym, k] => up (limit fun n => asif_m64_tan_above n m (lo u) (lo d) ym (lo k))
    | _, _ => 0#64

noncomputable def tanpi_above (c : Call) : Callee where
  call := c
  pre
    | [m, s, ym, k] => Ends fun n => asif_m64_tanpi_above n m (lo s) ym (lo k)
    | _ => False
  f
    | 0, [m, s, ym, k] => up (limit fun n => asif_m64_tanpi_above n m (lo s) ym (lo k))
    | _, _ => 0#64

/-! More steps do not change a result. -/

theorem ln_side_mono (i : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) :
    Mono fun n => asif_m64_ln_side n i y s mb eb mz ez := Mono.search ..

theorem sinpi_above_mono (i : W) (m : W64) (k : W) (ym : W64) (yk : W) :
    Mono fun n => asif_m64_sinpi_above n i m k ym yk := Mono.search ..

theorem trig_above_mono (i : W) (m : W64) (u d : W) (ym : W64) (yk : W) :
    Mono fun n => asif_m64_trig_above n i m u d ym yk := Mono.search ..

theorem atan2_above_mono (b : W64) (kb : W) (a : W64) (ka i : W) (ym : W64) (yk : W) :
    Mono fun n => asif_m64_atan2_above n b kb a ka i ym yk := Mono.search ..

theorem atanpi_above_mono (b : W64) (kb : W) (a : W64) (ka : W) (ym : W64) (yk : W) :
    Mono fun n => asif_m64_atanpi_above n b kb a ka ym yk := Mono.search ..

theorem hyper_above_mono (i : W) (m : W64) (s : W) (zm : W64) (ze : W) :
    Mono fun n => asif_m64_hyper_above n i m s zm ze := Mono.search ..

theorem tan_above_mono (m : W64) (u d : W) (ym : W64) (k : W) :
    Mono fun n => asif_m64_tan_above n m u d ym k := Mono.search ..

theorem tanpi_above_mono (m : W64) (s : W) (ym : W64) (k : W) :
    Mono fun n => asif_m64_tanpi_above n m s ym k := Mono.search ..

end AsIf.Machine.Math64
