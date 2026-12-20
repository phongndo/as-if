import AsIf.Float.IEEE754
import AsIf.X86.Core

/-!
Exact IEEE-754 scalar lane semantics for x86-64 SSE/AVX/AVX-512 binary32
and binary64 instructions, grounded directly in `AsIf.Float`.

Intel SDM Vol. 1 §4.8.3 & Vol. 2 (325383-093US):
- Default x86 QNaN indefinite: `0xffc00000` (binary32), `0xfff8000000000000` (binary64).
- Binary NaN propagation (x86): if operand 1 is NaN, quiet operand 1 (set MSB of
  significand); else if operand 2 is NaN, quiet operand 2; else canonical QNaN
  indefinite on invalid operation (`∞ - ∞`, `0 * ∞`, `0 / 0`, `∞ / ∞`, `√(neg)`).
- Ternary FMA NaN propagation: first NaN among `(a, b, c)` quieted, else indefinite.
- `VMINPS/PD` and `VMAXPS/PD`: if either operand is NaN or both are ±0, return the
  **second source** operand unchanged (exact x86 SDM behavior!).
- `VCMPPS/PD imm8`: all 32 IEEE-754 comparison predicates (bits 4:0 of `imm8`).
-/

namespace AsIf.X86.ISA.FloatOps

open AsIf Grid Format Fused

abbrev qnan32 : Nat := 0xffc00000
abbrev qnan64 : Nat := 0xfff8000000000000
abbrev qbit32 : Nat := 0x00400000
abbrev qbit64 : Nat := 0x0008000000000000

def isNaN (f : Format) (x : Nat) : Bool := f.inf < x % f.sign

def quietNaN (qbit x : Nat) : Nat := x ||| qbit

def nan2 (f : Format) (qbit indef a b : Nat) : Nat :=
  if isNaN f a then quietNaN qbit a
  else if isNaN f b then quietNaN qbit b
  else indef

def nan3 (f : Format) (qbit indef a b c : Nat) : Nat :=
  if isNaN f a then quietNaN qbit a
  else if isNaN f b then quietNaN qbit b
  else if isNaN f c then quietNaN qbit c
  else indef

def fneg (f : Format) (x : Nat) : Nat := x ^^^ f.sign

/-- Binary32 / binary64 exact nearest-even arithmetic via `Fused` & `Division` & `Grid.root`. -/
def fadd (f : Format) (qbit indef a b : Nat) : Nat :=
  let nan := nan2 f qbit indef a b
  Fused.write f .nearest nan (((read f a).add .nearest (read f b)).scale f.q)

def fsub (f : Format) (qbit indef a b : Nat) : Nat :=
  let nan := nan2 f qbit indef a b
  Fused.write f .nearest nan (((read f a).add .nearest (read f (fneg f b))).scale f.q)

def fmul (f : Format) (qbit indef a b : Nat) : Nat :=
  let nan := nan2 f qbit indef a b
  Fused.write f .nearest nan ((read f a).mul (read f b))

def fdiv (f : Format) (qbit indef a b : Nat) : Nat :=
  Division.divide f (nan2 f qbit indef a b) a b

def fma (f : Format) (qbit indef a b c : Nat) (negP negC : Bool := false) : Nat :=
  let nan := nan3 f qbit indef a b c
  let a' := if negP then fneg f a else a
  let c' := if negC then fneg f c else c
  Fused.fma f .nearest nan (read f a') (read f b) (read f c')

def fsqrt (f : Format) (qbit indef a : Nat) : Nat :=
  let m := a % f.sign
  let neg := f.sign ≤ a
  if isNaN f a then quietNaN qbit a
  else if m = 0 then a
  else if neg then indef
  else if m = f.inf then f.inf
  else Grid.root f.n f.q m f.last

/-- x86 `VMINPS/PD(a, b)`: if `a < b` (both ordered, nonzero-distinct) return `a`, else `b`.
Matches Intel SDM exactly on NaNs and `-0.0` vs `+0.0`! -/
def fmin (f : Format) (a b : Nat) : Nat :=
  let wa := Ordered.word f a
  let wb := Ordered.word f b
  if wa = 0 ∨ wb = 0 then b
  else if wa < wb then a
  else b

/-- x86 `VMAXPS/PD(a, b)`: if `b < a` (both ordered) return `a`, else `b`.
Matches Intel SDM exactly on NaNs and `-0.0` vs `+0.0`! -/
def fmax (f : Format) (a b : Nat) : Nat :=
  let wa := Ordered.word f a
  let wb := Ordered.word f b
  if wa = 0 ∨ wb = 0 then b
  else if wb < wa then a
  else b

/-- AVX/AVX-512 `VCMPPS/PD` predicate evaluation on `imm8[4:0]`.
Intel SDM Vol. 2A Table 3-1:
- Low 3 bits select the base comparison (EQ, LT, LE, UNORD, NEQ, NLT, NLE, ORD).
- Bit 3 (0x08) toggles ordered vs unordered for NEQ/NLT/NLE or quiet/signaling,
  matching Intel's exact 32-entry table. -/
def fcmp (f : Format) (imm : Nat) (a b : Nat) : Bool :=
  let wa := Ordered.word f a
  let wb := Ordered.word f b
  let uno := wa = 0 ∨ wb = 0
  let eq := !uno ∧ wa = wb
  let lt := !uno ∧ wa < wb
  let gt := !uno ∧ wb < wa
  match imm % 32 with
  | 0  | 16 => eq                    -- EQ_OQ / EQ_OS
  | 1  | 17 => lt                    -- LT_OS / LT_OQ
  | 2  | 18 => lt ∨ eq               -- LE_OS / LE_OQ
  | 3  | 19 => uno                   -- UNORD_Q / UNORD_S
  | 4  | 20 => !eq                   -- NEQ_UQ / NEQ_US  (true on NaN!)
  | 5  | 21 => !lt                   -- NLT_US / NLT_UQ  (true on NaN!)
  | 6  | 22 => !(lt ∨ eq)            -- NLE_US / NLE_UQ  (true on NaN!)
  | 7  | 23 => !uno                  -- ORD_Q / ORD_S
  | 8  | 24 => eq ∨ uno              -- EQ_UQ / EQ_US
  | 9  | 25 => !(gt ∨ eq)            -- NGE_US / NGE_UQ  (= lt ∨ uno)
  | 10 | 26 => !gt                   -- NGT_US / NGT_UQ  (= lt ∨ eq ∨ uno)
  | 11 | 27 => false                 -- FALSE_OQ / FALSE_OS
  | 12 | 28 => !uno ∧ !eq            -- NEQ_OQ / NEQ_OS
  | 13 | 29 => gt ∨ eq               -- GE_OS / GE_OQ
  | 14 | 30 => gt                    -- GT_OS / GT_OQ
  | 15 | 31 => true                  -- TRUE_UQ / TRUE_US
  | _ => false

/-! ### BitVec 32 / BitVec 64 Specializations -/

/-- VRANGEPS for the two absolute comparisons with selected sign
(imm 6 and 7), DAZ clear. Intel SDM, VRANGEPD shared tables
5-21 to 5-23. Ties favor the positive sign for MAX_ABS, including
opposite-signed zero. Signaling NaNs take precedence. -/
def rangeAbs32 (high : Bool) (a b : DWord) : DWord :=
  let x := a.toNat % binary32.sign
  let y := b.toNat % binary32.sign
  if binary32.inf < x ∧ x < 0x7fc00000 then a ||| 0x00400000#32
  else if binary32.inf < y ∧ y < 0x7fc00000 then b ||| 0x00400000#32
  else if binary32.inf < y then a
  else if binary32.inf < x then b
  else if y < x ∨ (x = y ∧ a.toNat ≤ b.toNat) then
    if high then a else b
  else if high then b else a

def add32 (a b : DWord) : DWord := BitVec.ofNat 32 (fadd .binary32 qbit32 qnan32 a.toNat b.toNat)
def sub32 (a b : DWord) : DWord := BitVec.ofNat 32 (fsub .binary32 qbit32 qnan32 a.toNat b.toNat)
def mul32 (a b : DWord) : DWord := BitVec.ofNat 32 (fmul .binary32 qbit32 qnan32 a.toNat b.toNat)
def div32 (a b : DWord) : DWord := BitVec.ofNat 32 (fdiv .binary32 qbit32 qnan32 a.toNat b.toNat)
def sqrt32 (a : DWord) : DWord := BitVec.ofNat 32 (fsqrt .binary32 qbit32 qnan32 a.toNat)
def fmadd32 (a b c : DWord) : DWord := BitVec.ofNat 32 (fma .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat false false)
def fmsub32 (a b c : DWord) : DWord := BitVec.ofNat 32 (fma .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat false true)
def fnmadd32 (a b c : DWord) : DWord := BitVec.ofNat 32 (fma .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat true false)
def fnmsub32 (a b c : DWord) : DWord := BitVec.ofNat 32 (fma .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat true true)
def min32 (a b : DWord) : DWord := BitVec.ofNat 32 (fmin .binary32 a.toNat b.toNat)
def max32 (a b : DWord) : DWord := BitVec.ofNat 32 (fmax .binary32 a.toNat b.toNat)
def cmp32 (imm : Nat) (a b : DWord) : Bool := fcmp .binary32 imm a.toNat b.toNat

def add64 (a b : QWord) : QWord := BitVec.ofNat 64 (fadd .binary64 qbit64 qnan64 a.toNat b.toNat)
def sub64 (a b : QWord) : QWord := BitVec.ofNat 64 (fsub .binary64 qbit64 qnan64 a.toNat b.toNat)
def mul64 (a b : QWord) : QWord := BitVec.ofNat 64 (fmul .binary64 qbit64 qnan64 a.toNat b.toNat)
def div64 (a b : QWord) : QWord := BitVec.ofNat 64 (fdiv .binary64 qbit64 qnan64 a.toNat b.toNat)
def sqrt64 (a : QWord) : QWord := BitVec.ofNat 64 (fsqrt .binary64 qbit64 qnan64 a.toNat)
def fmadd64 (a b c : QWord) : QWord := BitVec.ofNat 64 (fma .binary64 qbit64 qnan64 a.toNat b.toNat c.toNat false false)
def fmsub64 (a b c : QWord) : QWord := BitVec.ofNat 64 (fma .binary64 qbit64 qnan64 a.toNat b.toNat c.toNat false true)
def fnmadd64 (a b c : QWord) : QWord := BitVec.ofNat 64 (fma .binary64 qbit64 qnan64 a.toNat b.toNat c.toNat true false)
def fnmsub64 (a b c : QWord) : QWord := BitVec.ofNat 64 (fma .binary64 qbit64 qnan64 a.toNat b.toNat c.toNat true true)
def min64 (a b : QWord) : QWord := BitVec.ofNat 64 (fmin .binary64 a.toNat b.toNat)
def max64 (a b : QWord) : QWord := BitVec.ofNat 64 (fmax .binary64 a.toNat b.toNat)
def cmp64 (imm : Nat) (a b : QWord) : Bool := fcmp .binary64 imm a.toNat b.toNat

/-- Exact binary32 → binary64 conversion (`VCVTPS2PD`, Intel SDM Vol. 2C).
Widens finite values exactly (`2^925` grid-unit shift) and quiets NaN payloads
shifted left by 29 bits while preserving the sign bit. -/
def f32ToF64Nat (a : Nat) : Nat :=
  let s := decide (Format.binary32.sign ≤ a)
  let m := a % Format.binary32.sign
  if Format.binary32.inf < m then
    let payload := (m % 0x800000) ||| 0x400000
    Format.binary64.pack s (Format.binary64.inf + payload * 2 ^ 29)
  else if m = Format.binary32.inf then
    Format.binary64.pack s Format.binary64.inf
  else if m = 0 then
    Format.binary64.pack s 0
  else
    Format.binary64.pack s (Grid.round .binary64 1
      (Grid.value Format.binary32.n m * 2 ^ (Format.binary64.q - Format.binary32.q)))

/-- Exact binary64 → binary32 nearest-even conversion (`VCVTPD2PS`, Intel SDM Vol. 2C).
Rounds finite magnitudes via `Grid.round .binary32 (2^(q64 - q32))` and quiets NaN payloads
shifted right by 29 bits while preserving the sign bit. -/
def f64ToF32Nat (a : Nat) : Nat :=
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
    Format.binary32.pack s (Grid.round .binary32
      (2 ^ (Format.binary64.q - Format.binary32.q)) (Grid.value Format.binary64.n m))

def f32ToF64 (a : DWord) : QWord := BitVec.ofNat 64 (f32ToF64Nat a.toNat)
def f64ToF32 (a : QWord) : DWord := BitVec.ofNat 32 (f64ToF32Nat a.toNat)

/-! ### Directed Rounding Modes (`rn`, `rd`, `ru`, `rz`) & IEEE-754 Extensions -/

open AsIf.IEEE754 in
def add32M (rm : RMode) (a b : DWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.fadd .binary32 rm (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def sub32M (rm : RMode) (a b : DWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.fsub .binary32 rm (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def mul32M (rm : RMode) (a b : DWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.fmul .binary32 rm (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def div32M (rm : RMode) (a b : DWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.fdiv .binary32 rm (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def sqrt32M (rm : RMode) (a : DWord) : DWord :=
  let nan := if isNaN .binary32 a.toNat then quietNaN qbit32 a.toNat else qnan32
  BitVec.ofNat 32 (IEEE754.fsqrt .binary32 rm nan a.toNat)

open AsIf.IEEE754 in
def fma32M (rm : RMode) (a b c : DWord) (negP negC : Bool) : DWord :=
  BitVec.ofNat 32 (IEEE754.fma .binary32 rm (nan3 .binary32 qbit32 qnan32 a.toNat b.toNat c.toNat)
    a.toNat b.toNat c.toNat negP negC)

open AsIf.IEEE754 in
def add64M (rm : RMode) (a b : QWord) : QWord :=
  BitVec.ofNat 64 (IEEE754.fadd .binary64 rm (nan2 .binary64 qbit64 qnan64 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def sub64M (rm : RMode) (a b : QWord) : QWord :=
  BitVec.ofNat 64 (IEEE754.fsub .binary64 rm (nan2 .binary64 qbit64 qnan64 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def mul64M (rm : RMode) (a b : QWord) : QWord :=
  BitVec.ofNat 64 (IEEE754.fmul .binary64 rm (nan2 .binary64 qbit64 qnan64 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def div64M (rm : RMode) (a b : QWord) : QWord :=
  BitVec.ofNat 64 (IEEE754.fdiv .binary64 rm (nan2 .binary64 qbit64 qnan64 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def sqrt64M (rm : RMode) (a : QWord) : QWord :=
  let nan := if isNaN .binary64 a.toNat then quietNaN qbit64 a.toNat else qnan64
  BitVec.ofNat 64 (IEEE754.fsqrt .binary64 rm nan a.toNat)

open AsIf.IEEE754 in
def fma64M (rm : RMode) (a b c : QWord) (negP negC : Bool) : QWord :=
  BitVec.ofNat 64 (IEEE754.fma .binary64 rm (nan3 .binary64 qbit64 qnan64 a.toNat b.toNat c.toNat)
    a.toNat b.toNat c.toNat negP negC)

open AsIf.IEEE754 in
def f64ToF32M (rm : RMode) (a : QWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.f64ToF32Mode rm a.toNat)

open AsIf.IEEE754 in
def rmodeOfBits (b : Nat) : RMode :=
  match b % 4 with
  | 0 => .rn | 1 => .rd | 2 => .ru | _ => .rz

open AsIf.IEEE754 in
def rndscale32 (imm : Nat) (a : DWord) : DWord :=
  let rm := if (imm / 4) % 2 = 1 then .rn else rmodeOfBits imm
  let nan := if isNaN .binary32 a.toNat then quietNaN qbit32 a.toNat else qnan32
  BitVec.ofNat 32 (IEEE754.roundToIntegral .binary32 rm nan a.toNat)

open AsIf.IEEE754 in
def rndscale64 (imm : Nat) (a : QWord) : QWord :=
  let rm := if (imm / 4) % 2 = 1 then .rn else rmodeOfBits imm
  let nan := if isNaN .binary64 a.toNat then quietNaN qbit64 a.toNat else qnan64
  BitVec.ofNat 64 (IEEE754.roundToIntegral .binary64 rm nan a.toNat)

open AsIf.IEEE754 in
def cvtps2dq (rm : RMode) (a : DWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.fToSInt32 .binary32 rm 0x80000000 a.toNat)

open AsIf.IEEE754 in
def cvtpd2dq (rm : RMode) (a : QWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.fToSInt32 .binary64 rm 0x80000000 a.toNat)

open AsIf.IEEE754 in
def cvtdq2ps (rm : RMode) (a : DWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.sInt32ToF .binary32 rm a.toNat)

open AsIf.IEEE754 in
def cvtdq2pd (a : DWord) : QWord :=
  BitVec.ofNat 64 (IEEE754.sInt32ToF .binary64 .rn a.toNat)

open AsIf.IEEE754 in
def getexp32 (a : DWord) : DWord :=
  let nan := if isNaN .binary32 a.toNat then quietNaN qbit32 a.toNat else qnan32
  BitVec.ofNat 32 (IEEE754.getExp .binary32 nan a.toNat)

open AsIf.IEEE754 in
def getexp64 (a : QWord) : QWord :=
  let nan := if isNaN .binary64 a.toNat then quietNaN qbit64 a.toNat else qnan64
  BitVec.ofNat 64 (IEEE754.getExp .binary64 nan a.toNat)

open AsIf.IEEE754 in
def scalef32 (rm : RMode) (a b : DWord) : DWord :=
  BitVec.ofNat 32 (IEEE754.scalef .binary32 rm (nan2 .binary32 qbit32 qnan32 a.toNat b.toNat) a.toNat b.toNat)

open AsIf.IEEE754 in
def scalef64 (rm : RMode) (a b : QWord) : QWord :=
  BitVec.ofNat 64 (IEEE754.scalef .binary64 rm (nan2 .binary64 qbit64 qnan64 a.toNat b.toNat) a.toNat b.toNat)

/-- Bridge lemma: `cmp32 17` (`_CMP_LT_OQ`) on non-NaN words matches `Ordered.word` `<`. -/
theorem cmp32_lt_oq (a b : DWord) :
    cmp32 17 a b = decide (0 < Ordered.word .binary32 a.toNat ∧
      Ordered.word .binary32 a.toNat < Ordered.word .binary32 b.toNat) := by
  unfold cmp32 fcmp
  simp only [show 17 % 32 = 17 from rfl]
  by_cases ha : Ordered.word .binary32 a.toNat = 0
  · simp [ha]
  · by_cases hb : Ordered.word .binary32 b.toNat = 0
    · simp [hb]
    · simp [ha, hb, show 0 < Ordered.word .binary32 a.toNat by omega]

theorem cmp64_lt_oq (a b : QWord) :
    cmp64 17 a b = decide (0 < Ordered.word .binary64 a.toNat ∧
      Ordered.word .binary64 a.toNat < Ordered.word .binary64 b.toNat) := by
  unfold cmp64 fcmp
  simp only [show 17 % 32 = 17 from rfl]
  by_cases ha : Ordered.word .binary64 a.toNat = 0
  · simp [ha]
  · by_cases hb : Ordered.word .binary64 b.toNat = 0
    · simp [hb]
    · simp [ha, hb, show 0 < Ordered.word .binary64 a.toNat by omega]

theorem cmp32_le_oq (a b : DWord) :
    cmp32 18 a b = decide (0 < Ordered.word .binary32 a.toNat ∧
      0 < Ordered.word .binary32 b.toNat ∧
      Ordered.word .binary32 a.toNat ≤ Ordered.word .binary32 b.toNat) := by
  unfold cmp32 fcmp
  simp only [show 18 % 32 = 18 from rfl]
  by_cases ha : Ordered.word .binary32 a.toNat = 0
  · simp [ha]
  · by_cases hb : Ordered.word .binary32 b.toNat = 0
    · simp [hb]
    · simp [ha, hb, show 0 < Ordered.word .binary32 a.toNat by omega,
        show 0 < Ordered.word .binary32 b.toNat by omega]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

theorem cmp64_le_oq (a b : QWord) :
    cmp64 18 a b = decide (0 < Ordered.word .binary64 a.toNat ∧
      0 < Ordered.word .binary64 b.toNat ∧
      Ordered.word .binary64 a.toNat ≤ Ordered.word .binary64 b.toNat) := by
  unfold cmp64 fcmp
  simp only [show 18 % 32 = 18 from rfl]
  by_cases ha : Ordered.word .binary64 a.toNat = 0
  · simp [ha]
  · by_cases hb : Ordered.word .binary64 b.toNat = 0
    · simp [hb]
    · simp [ha, hb, show 0 < Ordered.word .binary64 a.toNat by omega,
        show 0 < Ordered.word .binary64 b.toNat by omega]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

end AsIf.X86.ISA.FloatOps
