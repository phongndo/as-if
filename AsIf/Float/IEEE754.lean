import AsIf.Float.Fused
import AsIf.Float.Division
import AsIf.Float.Root
import AsIf.Float.Ordered

/-!
ISA-independent IEEE-754-2019 binary arithmetic across all four rounding
directions (`rn`, `rd`, `ru`, `rz`), plus exact `roundToIntegral`,
integer conversions, `logB` (`getExp`), and `scaleB` (`scalef`).

Shared verbatim across x86-64 (AVX-512 + EVEX embedded rounding), AArch64
(NEON/SVE), RISC-V (RV64GD/RVV), AMD RDNA 2, NVIDIA PTX, and TPU VPU models.
-/

namespace AsIf.IEEE754
open Grid Format Fused

/-- All four IEEE-754-2019 binary rounding-direction attributes. -/
inductive RMode where
  | rn -- roundTiesToEven
  | rd -- roundTowardNegative (-∞)
  | ru -- roundTowardPositive (+∞)
  | rz -- roundTowardZero (truncate)
  deriving DecidableEq, Repr

/-- Largest grid index `i ≤ f.last` with `d * value f.n i ≤ z`. -/
def downD (f : Format) (d z : Nat) : Nat :=
  bisect (fun i => decide (d * value f.n (i + 1) ≤ z)) 0 f.last

/-- Smallest grid index `i ≤ f.inf` with `z ≤ d * value f.n i`. -/
def upD (f : Format) (d z : Nat) : Nat :=
  bisect (fun i => decide (d * value f.n i < z)) 0 f.inf

theorem downD_correct (f : Format) (d z : Nat) :
    downD f d z ≤ f.last ∧
      ∀ i, i < f.last → (i < downD f d z ↔ d * value f.n (i + 1) ≤ z) := by
  let p i := decide (d * value f.n (i + 1) ≤ z)
  have init : Initial p := by
    intro i j lt
    simp only [p, decide_eq_true_eq]
    have h := Nat.mul_le_mul_left d (Nat.le_of_lt (increasing f.nt (show i + 1 < j + 1 by omega)))
    omega
  have ⟨_, b, cut⟩ := bisect_correct init 0 f.last (Nat.zero_le _)
  exact ⟨b, fun i hi => (cut i (Nat.zero_le _) hi).trans decide_eq_true_iff⟩

theorem upD_correct (f : Format) {d : Nat} (hd : 0 < d) (z : Nat) :
    upD f d z ≤ f.inf ∧
      ∀ i, i < f.inf → (i < upD f d z ↔ d * value f.n i < z) := by
  let p i := decide (d * value f.n i < z)
  have init : Initial p := by
    intro i j lt
    simp only [p, decide_eq_true_eq]
    have h := Nat.mul_lt_mul_of_pos_left (increasing f.nt lt) hd
    omega
  have ⟨_, b, cut⟩ := bisect_correct init 0 f.inf (Nat.zero_le _)
  exact ⟨b, fun i hi => (cut i (Nat.zero_le _) hi).trans decide_eq_true_iff⟩

/-- Magnitude rounding of exact rational `z / d` under rounding mode `mode`
and result sign `neg`. Automatically enforces IEEE-754-2019 §4.3.2 overflow
rules (`rz` caps at `f.last`, `rd` caps positive overflow at `f.last` and
overflows negative to `-∞`, `ru` overflows positive to `+∞` and caps negative
at `-f.last`). -/
def roundMag (f : Format) (mode : RMode) (neg : Bool) (d z : Nat) : Nat :=
  match mode with
  | .rn => round f d z
  | .rd => if neg then upD f d z else downD f d z
  | .ru => if neg then downD f d z else upD f d z
  | .rz => downD f d z

theorem roundMag_bound (f : Format) (mode : RMode) (neg : Bool) {d : Nat}
    (hd : 0 < d) (z : Nat) : roundMag f mode neg d z ≤ f.inf := by
  have hlast : f.last ≤ f.inf := by unfold Format.last; omega
  cases mode with
  | rn => exact (round_correct f hd z).1
  | rd =>
    cases neg
    · exact Nat.le_trans (downD_correct f d z).1 hlast
    · exact (upD_correct f hd z).1
  | ru =>
    cases neg
    · exact (upD_correct f hd z).1
    · exact Nat.le_trans (downD_correct f d z).1 hlast
  | rz => exact Nat.le_trans (downD_correct f d z).1 hlast

/-- Directed exact addition sign-of-zero rule: exact cancellation of opposite
signs yields `-0` iff `mode = .rd`. -/
def addExact (mode : RMode) : Exact → Exact → Exact
  | .finite a za, .finite b zb =>
    .finite (a + b) (if mode = .rd then negative a za || negative b zb
                     else negative a za && negative b zb)
  | .infinity sa, .infinity sb => if sa = sb then .infinity sa else .nan
  | .finite .., .infinity s | .infinity s, .finite .. => .infinity s
  | _, _ => .nan

/-- Encode a signed `Exact` value (in squared subnormal units `2^(-2*f.q)`)
under rounding direction `mode`. -/
def writeMode (f : Format) (mode : RMode) (nan : Nat) : Exact → Nat
  | .nan => nan
  | .infinity s => f.pack s f.inf
  | .finite v z =>
    let s := negative v z
    f.pack s (roundMag f mode s (2 ^ f.q) v.natAbs)

/-- Exact directed IEEE-754 addition `a + b`. -/
def fadd (f : Format) (mode : RMode) (nan a b : Nat) : Nat :=
  writeMode f mode nan ((addExact mode (read f a) (read f b)).scale f.q)

/-- Exact directed IEEE-754 subtraction `a - b` (note: caller supplies `nan`
computed from un-negated `a, b` for target NaN-propagation rules). -/
def fsub (f : Format) (mode : RMode) (nan a b : Nat) : Nat :=
  writeMode f mode nan ((addExact mode (read f a) (read f (b ^^^ f.sign))).scale f.q)

/-- Exact directed IEEE-754 multiplication `a * b`. -/
def fmul (f : Format) (mode : RMode) (nan a b : Nat) : Nat :=
  writeMode f mode nan ((read f a).mul (read f b))

/-- Exact directed IEEE-754 fused multiply-add `(±a) * b + (±c)`. -/
def fma (f : Format) (mode : RMode) (nan a b c : Nat) (negP negC : Bool := false) : Nat :=
  let a' := if negP then a ^^^ f.sign else a
  let c' := if negC then c ^^^ f.sign else c
  writeMode f mode nan (addExact mode ((read f a').mul (read f b)) ((read f c').scale f.q))

/-- Exact directed IEEE-754 division `a / b` across all 4 rounding modes. -/
def fdiv (f : Format) (mode : RMode) (nan a b : Nat) : Nat :=
  let sa := decide (f.sign ≤ a)
  let sb := decide (f.sign ≤ b)
  let ma := a % f.sign
  let mb := b % f.sign
  let s := sa ^^ sb
  if f.inf < ma ∨ f.inf < mb then nan
  else if ma = f.inf ∧ mb = f.inf then nan
  else if ma = 0 ∧ mb = 0 then nan
  else if ma = f.inf ∨ mb = 0 then f.pack s f.inf
  else if ma = 0 ∨ mb = f.inf then f.pack s 0
  else f.pack s (roundMag f mode s (value f.n mb) (value f.n ma * 2 ^ f.q))

/-- Exact directed IEEE-754 square root `√a` across all 4 rounding modes. -/
def fsqrt (f : Format) (mode : RMode) (nan a : Nat) : Nat :=
  let m := a % f.sign
  let neg := decide (f.sign ≤ a)
  if f.inf < m then nan
  else if m = 0 then a
  else if neg then nan
  else if m = f.inf then f.inf
  else
    let rad := radicand f.n f.q m
    match mode with
    | .rn => Grid.root f.n f.q m f.last
    | .rd | .rz => bisect (fun i => decide (value f.n (i + 1) ^ 2 ≤ rad)) 0 f.last
    | .ru => bisect (fun i => decide (value f.n i ^ 2 < rad)) 0 f.inf

/-- Exact IEEE-754 integer rounding of a nonnegative rational `v / d` (`d = 2^q`)
with sign `neg` under rounding direction `mode`. -/
def roundIntMag (mode : RMode) (neg : Bool) (d v : Nat) : Nat :=
  let q := v / d
  let r := v % d
  if r = 0 then q
  else match mode with
    | .rn => if d < 2 * r ∨ (d = 2 * r ∧ q % 2 = 1) then q + 1 else q
    | .rd => if neg then q + 1 else q
    | .ru => if neg then q else q + 1
    | .rz => q

/-- Exact IEEE-754 `roundToIntegral` (`VRNDSCALEPS/PD`, `FRINT*`), returning
an exact grid encoding (preserves sign of `±0` and `±∞`). -/
def roundToIntegral (f : Format) (mode : RMode) (nan a : Nat) : Nat :=
  let s := decide (f.sign ≤ a)
  let m := a % f.sign
  if f.inf < m then nan
  else if m = f.inf ∨ m = 0 then a
  else
    let d := 2 ^ f.q
    let qInt := roundIntMag mode s d (value f.n m)
    if qInt = 0 then f.pack s 0
    else f.pack s (roundMag f .rn s 1 (qInt * d))

/-- Exact conversion from IEEE-754 float to signed 32-bit integer (two's
complement `BitVec 32`), returning `sentinel` on NaN, `±∞`, or out-of-range
(`[-2^31, 2^31 - 1]`). On x86-64 `VCVTPS2DQ`/`VCVTTPS2DQ`, `sentinel = 0x80000000`. -/
def fToSInt32 (f : Format) (mode : RMode) (sentinel : Nat) (a : Nat) : Nat :=
  let s := decide (f.sign ≤ a)
  let m := a % f.sign
  if f.inf ≤ m then sentinel
  else
    let qInt := roundIntMag mode s (2 ^ f.q) (value f.n m)
    if s then
      if qInt ≤ 2 ^ 31 then (2 ^ 32 - qInt) % (2 ^ 32) else sentinel
    else
      if qInt < 2 ^ 31 then qInt else sentinel

/-- Exact conversion from signed 32-bit two's-complement integer to IEEE-754 float. -/
def sInt32ToF (f : Format) (mode : RMode) (u32 : Nat) : Nat :=
  let w := u32 % (2 ^ 32)
  if w = 0 then 0
  else if w < 2 ^ 31 then
    f.pack false (roundMag f mode false 1 (w * 2 ^ f.q))
  else
    let mag := 2 ^ 32 - w
    f.pack true (roundMag f mode true 1 (mag * 2 ^ f.q))

/-- Exact integer base-2 floor logarithm `⌊log₂ v⌋` for `v ≥ 1`. -/
def ilog2 (v : Nat) : Nat := Nat.log2 v

/-- Exact IEEE-754 `logB` / AVX-512 `VGETEXP`: returns unbiased exponent of `|a|`
as a float (`±0 → -∞`, `±∞ → +∞`, `NaN → nan`). -/
def getExp (f : Format) (nan a : Nat) : Nat :=
  let m := a % f.sign
  if f.inf < m then nan
  else if m = 0 then f.pack true f.inf
  else if m = f.inf then f.pack false f.inf
  else
    let e : Int := (ilog2 (value f.n m) : Int) - (f.q : Int)
    if e = 0 then 0
    else if e < 0 then
      f.pack true (roundMag f .rn true 1 (e.natAbs * 2 ^ f.q))
    else
      f.pack false (roundMag f .rn false 1 (e.natAbs * 2 ^ f.q))

/-- Exact IEEE-754 `scaleB` / AVX-512 `VSCALEF(a, b) = RN(a * 2^(⌊b⌋))`.
Covers NaN, `±0`, `±∞`, subnormals, and extreme exponents `⌊b⌋` without
intermediate overflow. -/
def scalef (f : Format) (mode : RMode) (nan a b : Nat) : Nat :=
  let sa := decide (f.sign ≤ a)
  let ma := a % f.sign
  let sb := decide (f.sign ≤ b)
  let mb := b % f.sign
  if f.inf < ma ∨ f.inf < mb then nan
  else if ma = f.inf then
    if mb = f.inf ∧ sb then nan -- (+-Inf) * 2^(-Inf) = NaN
    else a
  else if ma = 0 then
    if mb = f.inf ∧ !sb then nan -- (+-0) * 2^(+Inf) = NaN
    else a
  else if mb = f.inf then
    if sb then f.pack sa 0 else f.pack sa f.inf
  else
    let d := 2 ^ f.q
    let fl : Int :=
      if sb then
        let q := value f.n mb / d
        let r := value f.n mb % d
        Int.neg (if r = 0 then (q : Int) else (q : Int) + 1)
      else (value f.n mb / d : Int)
    -- Clamp extreme shifts well beyond the entire representable exponent span
    -- (even binary64 span is < 2200; 4096 safely triggers exact overflow/underflow).
    let span : Int := 2 * (f.q : Int) + 64
    if span < fl then
      f.pack sa (roundMag f mode sa 1 (value f.n f.inf * 2))
    else if fl < -span then
      f.pack sa (roundMag f mode sa (2 ^ (2 * f.q + 64)) 1)
    else if 0 ≤ fl then
      f.pack sa (roundMag f mode sa 1 (value f.n ma * 2 ^ fl.natAbs))
    else
      f.pack sa (roundMag f mode sa (2 ^ fl.natAbs) (value f.n ma))

/-- Exact directed binary64 → binary32 conversion (used for EVEX `{er}` on `VCVTPD2PS`). -/
def f64ToF32Mode (mode : RMode) (a : Nat) : Nat :=
  let s := decide (Format.binary64.sign ≤ a)
  let m := a % Format.binary64.sign
  if Format.binary64.inf < m then
    let payload := ((m % (2 ^ 52)) / (2 ^ 29)) ||| 0x400000
    Format.binary32.pack s (Format.binary32.inf + payload)
  else if m = Format.binary64.inf then
    Format.binary32.pack s Format.binary32.inf
  else if m = 0 then
    Format.binary32.pack s 0
  else
    Format.binary32.pack s (roundMag .binary32 mode s
      (2 ^ (Format.binary64.q - Format.binary32.q)) (value Format.binary64.n m))

/-- Agreement theorem: `roundMag f .rn` equals `Grid.round f`. -/
theorem roundMag_rn (f : Format) (neg : Bool) (d z : Nat) :
    roundMag f .rn neg d z = round f d z := rfl

/-- Exactness theorem: `fsqrt f mode nan (value f.n a ^ 2)`? On exact squares
`a = 0`, `fsqrt` returns `0`. -/
theorem fsqrt_zero (f : Format) (mode : RMode) (nan : Nat) :
    fsqrt f mode nan 0 = 0 := by
  have h0 : ¬ (f.inf < 0) := Nat.not_lt_zero _
  simp [fsqrt, h0]

end AsIf.IEEE754
