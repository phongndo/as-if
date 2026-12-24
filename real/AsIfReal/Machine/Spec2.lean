import AsIfReal.Math64.TotalPairs

/-!
What each function of two or three words has to return, once for all machines, like `Spec` for one
word. These are the statements of `AsIfReal.Math64.TotalPairs`, which proves them for the Lean
definitions, for all words, and explains the names in them.
-/

namespace AsIfReal.Machine.Spec

open AsIf AsIf.Math64 AsIfReal AsIfReal.Math64 AsIfReal.Math64.TotalPairs
open Classical

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- What `r` is for `fmod`: x - y·trunc(x/y). -/
def Fmod (x y r : W64) : Prop :=
  if NaN x ∨ NaN y ∨ Inf x ∨ Zero y then r = nan
  else if Inf y then Fin x ∧ r = x
  else Fin x ∧ Fin y ∧ Fin r ∧ real64 r = real64 x - real64 y * truncate (real64 x / real64 y) ∧
    |real64 r| < |real64 y| ∧ r.msb = x.msb
theorem fmod_holds (x y : W64) : Fmod x y (as_if_fmod_cr x y) :=
  fmod_total x y

/-- What `r` is for `fma`: xy + z. -/
def Fma (x y z r : W64) : Prop :=
  if NaN x ∨ NaN y ∨ NaN z then r = nan
  else if Inf x ∧ Zero y ∨ Zero x ∧ Inf y then r = nan
  else if Inf x ∨ Inf y then
    if Inf z ∧ z.msb ≠ (x.msb ^^ y.msb) then r = nan
    else r = bif x.msb ^^ y.msb then 0xfff0000000000000#64 else inf
  else if Inf z then r = z
  else Fin x ∧ Fin y ∧ Fin z ∧
    if real64 x * real64 y + real64 z = 0 then
      r = bif (x.msb ^^ y.msb) && z.msb then 0x8000000000000000#64 else 0#64
    else Rounds64 (real64 x * real64 y + real64 z) r
theorem fma_holds (x y z : W64) : Fma x y z (as_if_fma_cr x y z) :=
  fma_total x y z

/-- What `r` is for `hypot`: √(x² + y²). -/
def Hypot (x y r : W64) : Prop :=
  if Inf x ∨ Inf y then r = inf else if NaN x ∨ NaN y then r = nan
  else Fin x ∧ Fin y ∧ Nearest64 (√(real64 x ^ 2 + real64 y ^ 2)) r
theorem hypot_holds (x y : W64) : Hypot x y (as_if_hypot_cr x y) :=
  hypot_total x y

/-- What `r` is for `pow`: x^y. -/
def Pow (x y r : W64) : Prop :=
  if Fin x ∧ Fin y ∧ 0 < real64 x then Nearest64 (real64 x ^ real64 y) r
  else if Fin x ∧ Fin y ∧ real64 x < 0 ∧ ∃ n : ℤ, real64 y = n then
    ∃ n : ℤ, real64 y = n ∧ Rounds64 (real64 x ^ n) r
  else r = if Zero y ∨ x = 0x3ff0000000000000#64 then 0x3ff0000000000000#64
    else if NaN x ∨ NaN y then nan
    else if Fin x ∧ real64 x < 0 ∧ Fin y then nan
    else if x.toNat % 2^63 = 0x3ff0000000000000 then 0x3ff0000000000000#64
    else (if 2^63 ≤ x.toNat ∧ IsOdd64 y then 0x8000000000000000#64 else 0#64) |||
      (if 0x3ff0000000000000 < x.toNat % 2^63 ↔ y.toNat < 2^63 then inf else 0#64)
theorem pow_holds (x y : W64) :
    ∃ r, Ends (as_if_pow_cr · x y) r ∧ Pow x y r := pow_total x y

open SineSign Atan2Word in
/-- What `r` is for `atan2`: the angle of the point (x, y), called with y first. -/
def Atan2 (y x r : W64) : Prop :=
  if NaN y ∨ NaN x then r = nan
  else if Inf y ∧ Inf x then
    ∃ c, Nearest64 (cond (isNeg x) (3*Real.pi/4) (Real.pi/4)) c ∧ r = withSign y c
  else if Zero y ∨ Inf x then
    ∃ c, Nearest64 (cond (isNeg x) Real.pi 0) c ∧ r = withSign y c
  else if Inf y ∨ Zero x then ∃ c, Nearest64 (Real.pi/2) c ∧ r = withSign y c
  else Fin y ∧ Fin x ∧ Rounds64 (Complex.arg ⟨real64 x, real64 y⟩) r
theorem atan2_holds (y x : W64) :
    ∃ r, Ends (as_if_atan2_cr · y x) r ∧ Atan2 y x r := atan2_total y x

/-- What `r` is for `fmodf`: `fmod` for binary32. -/
def Fmodf (x y r : W) : Prop :=
  if NaN32 x ∨ NaN32 y ∨ Inf32 x ∨ Zero32 y then r = nan32
  else if Inf32 y then Fin32 x ∧ r = x
  else Fin32 x ∧ Fin32 y ∧ Fin32 r ∧ real r = real x - real y * truncate (real x / real y) ∧
    |real r| < |real y| ∧ r.msb = x.msb
theorem fmodf_holds (x y : W) : Fmodf x y (as_if_fmodf_cr x y) :=
  fmodf_total x y

/-- What `r` is for `fmaf`: `fma` for binary32. -/
def Fmaf (x y z r : W) : Prop :=
  if NaN32 x ∨ NaN32 y ∨ NaN32 z then r = nan32
  else if Inf32 x ∧ Zero32 y ∨ Zero32 x ∧ Inf32 y then r = nan32
  else if Inf32 x ∨ Inf32 y then
    if Inf32 z ∧ z.msb ≠ (x.msb ^^ y.msb) then r = nan32
    else r = bif x.msb ^^ y.msb then 0xff800000#32 else inf32
  else if Inf32 z then r = z
  else Fin32 x ∧ Fin32 y ∧ Fin32 z ∧
    if real x * real y + real z = 0 then
      r = bif (x.msb ^^ y.msb) && z.msb then 0x80000000#32 else 0#32
    else Rounds32 (real x * real y + real z) r
theorem fmaf_holds (x y z : W) : Fmaf x y z (as_if_fmaf_cr x y z) :=
  fmaf_total x y z

/-- What `r` is for `hypotf`: `hypot` for binary32. -/
def Hypotf (x y r : W) : Prop :=
  if Inf32 x ∨ Inf32 y then r = inf32 else if NaN32 x ∨ NaN32 y then r = nan32
  else Fin32 x ∧ Fin32 y ∧ Nearest32 (√(real x ^ 2 + real y ^ 2)) r
theorem hypotf_holds (x y : W) : Hypotf x y (as_if_hypotf_cr x y) :=
  hypotf_total x y

/-- What `r` is for `powf`: `pow` for binary32. -/
def Powf (x y r : W) : Prop :=
  if Fin32 x ∧ Fin32 y ∧ 0 < real x then Nearest32 (real x ^ real y) r
  else if Fin32 x ∧ Fin32 y ∧ real x < 0 ∧ ∃ n : ℤ, real y = n then
    ∃ n : ℤ, real y = n ∧ Rounds32 (real x ^ n) r
  else r = if Zero32 y ∨ x = 0x3f800000#32 then 0x3f800000#32
    else if NaN32 x ∨ NaN32 y then nan32
    else if EFT.Lane.finite x ∧ real x < 0 ∧ EFT.Lane.finite y then nan32
    else if x.toNat % 2^31 = 0x3f800000 then 0x3f800000#32
    else (if 2^31 ≤ x.toNat ∧ IsOdd y then 0x80000000#32 else 0#32) |||
      (if 0x3f800000 < x.toNat % 2^31 ↔ y.toNat < 2^31 then inf32 else 0#32)
theorem powf_holds (x y : W) :
    ∃ r, Ends (as_if_powf_cr · x y) r ∧ Powf x y r := powf_total x y

open Atan2 in
/-- What `r` is for `atan2f`: `atan2` for binary32. -/
def Atan2f (y x r : W) : Prop :=
  if NaN32 y ∨ NaN32 x then r = nan32
  else if Inf32 y ∧ Inf32 x then
    ∃ c, Nearest32 (cond (neg x) (3*Real.pi/4) (Real.pi/4)) c ∧ r = withSign y c
  else if Zero32 y ∨ Inf32 x then ∃ c, Nearest32 (cond (neg x) Real.pi 0) c ∧ r = withSign y c
  else if Inf32 y ∨ Zero32 x then ∃ c, Nearest32 (Real.pi/2) c ∧ r = withSign y c
  else Fin32 y ∧ Fin32 x ∧ Rounds32 (Complex.arg ⟨real x, real y⟩) r
theorem atan2f_holds (y x : W) :
    ∃ r, Ends (as_if_atan2f_cr · y x) r ∧ Atan2f y x r := atan2f_total y x

end AsIfReal.Machine.Spec
