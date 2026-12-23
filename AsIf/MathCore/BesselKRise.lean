import AsIf.MathCore.BesselKTrail
import AsIf.MathCore.Log2Decode

/-!
`K_1` below 2. The value grows like `1/x`, so the errors are those of `x` times each term. Below `2^-27` the code divides by the
significand of the input, and a scaling by a power of two follows.
-/

namespace AsIf.BesselK
open MathCore EFT.Lane Alg Sweep Erf
open Cell (forceInts forceInts_eq)
open Arc (evalI evalI_eq)
open BesselI (U04)
set_option exponentiation.threshold 20000

/-! ### The code below `2^-27` -/

/-- The number `s` with `a = s*2^k` and `1 ≤ s < 2`, and `k`. -/
def unit (a : W) : W := cond (BitVec.ult a 0x800000#32) ((127#32 <<< 23) ||| ((a <<< ((clz a) - 8#32).toNat) &&& 0x7fffff#32))
  ((127#32 <<< 23) ||| (a &&& 0x7fffff#32))
def unitE (a : W) : W := cond (BitVec.ult a 0x800000#32) ((-126#32) - ((clz a) - 8#32)) ((a >>> 23) - 127#32)

def inverse (s : W) : DF := asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk s 0x00000000#32)

/-- `1/a`. -/
def recipOut (a : W) : W := asif_mc_scale_df_pow2 (inverse (unit a)) (-unitE a)

/-- `1/a + 1`. -/
def recipOne (a : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_add_f (inverse (unit a)) ((unitE a + 127#32) <<< 23)) (-unitE a)

noncomputable def recipOneF (a : W) (k : W → Bool) : Bool :=
  dfDivF (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (unit a) 0x00000000#32) fun q => forceWord ((unitE a + 127#32) <<< 23) fun c =>
  dfAddWordF q c fun r => forceWord (-unitE a) fun w => forceInt w.toInt fun e => Hyp.scaleF r.hi r.lo e k

theorem recipOneF_sound {a : W} {k : W → Bool} (h : recipOneF a k = true) : k (recipOne a) = true := by
  simp only [recipOneF, dfDivF_eq, forceWord_eq, dfAddWordF_eq, forceInt_eq] at h
  exact Expm1.scale_pair h

/-- `v + v*a`. -/
def nearOne (v : DF) (a : W) : W := fadd (asif_df_add v (asif_df_mul_f v a)).hi (asif_df_add v (asif_df_mul_f v a)).lo

/-! ### The code from `2^-27` on, for the kernel -/

noncomputable def riseF (a : W) (k : W → Bool) : Bool := near1F a fun v => forceWord (fadd v.hi v.lo) k
theorem riseF_sound {a : W} {k : W → Bool} (h : riseF a k = true) : k (fadd (near1 a).hi (near1 a).lo) = true := by
  rwa [riseF, near1F_eq, forceWord_eq] at h

noncomputable def riseOneF (a : W) (k : W → Bool) : Bool := near1F a fun v => dfMulWordF v a fun p => dfAddF v p fun r =>
  forceWord (fadd r.hi r.lo) k
theorem riseOneF_sound {a : W} {k : W → Bool} (h : riseOneF a k = true) : k (nearOne (near1 a) a) = true := by
  rwa [riseOneF, near1F_eq, dfMulWordF_eq, dfAddF_eq, forceWord_eq] at h

noncomputable def riseOutF (a : W) (k : W → Bool) : Bool := near1F a fun v => nearOutF v a k
theorem riseOutF_sound {a : W} {k : W → Bool} (h : riseOutF a k = true) : k (nearOut (near1 a) a) = true := by
  rw [riseOutF, near1F_eq] at h
  exact nearOutF_sound h

/-! ### `1/x` -/

/-- `2^78*K_1 x` for `x` from `2^-50` to `2^-49`, divided by `2^t`, is close to `1/y` for `y = 2^(t-78)*x`. -/
def recipU (i : Nat) : Nat := lineU false 1 i - 78

noncomputable def recipClear (i : Nat) (l : List Piece) : Bool := chain (cellHi false i) l (cellLo false i) &&
  cellLineI false 1 i fun L => sliceL L (recipU i) (cellO false i) (cellLo false i) (cellHi false i) 8 l

/-- The code on the listed inputs `m*2^(t-151)`, for all scales. One quotient serves them all. Below `2^-126` some `m` give no word,
and `2^-128` never gets here. -/
noncomputable def recipRuns (i : Nat) (l : List Piece) : Bool :=
  cellLineI false 1 i fun L => forceNat (recipU i) fun T => l.all fun u => u.band.skip.all fun m =>
  Nat.ble (u.band.lo+u.band.n) m ||
  dfDivF (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (BitVec.ofNat 32 (0x3f000000+m)) 0x00000000#32) fun q =>
  evalI L ((m:Int)-(cellO false i:Int)) fun S => forceInt (S*13/2^53+1) fun R => (List.range 101).all fun t =>
  Nat.blt 0 (m%2^(2-t)) || (Nat.beq t 0 && Nat.beq m (2^23)) ||
  Hyp.scaleF q.hi q.lo ((128:Int)-t) fun y => inside (T+t) S R y.toNat

/-! ### The errors -/

/-- Inputs between `x0` and `x1`, where `2 ≤ 2^a*x0` and `x*K_1 x ≥ k/2^20`. The errors of the code are at most `ks/2^48` for
`e^x*K_1 x` and `kp/2^48` for `K_1 x`. The number `r` is that of `Zone`. -/
structure Rise where
  r : Nat
  x0 : Rat
  x1 : Rat
  a : Nat
  k : Nat
  ks : Nat
  kp : Nat

def riseI (z : Rise) : Trail := trail (z.x0^2/8-1-1/2^20) (z.x1^2/8-1+1/2^20) U04
def riseR (z : Rise) : Trail := trail (z.x0^2/2-1-1/2^20) (z.x1^2/2-1+1/2^20) R1

/-- Bounds of `-log (x/2)`, of the size of its pair and of the error. -/
def riseL (z : Rise) : Rat := z.a*(6931472/10000000)
def riseA (z : Rise) : Rat := (lnA z.r).1*riseL z + (lnA z.r).2
def riseE (z : Rise) : Rat := cond (Nat.beq z.r 0) ((lnE z.r).1*riseL z) 0 + (lnE z.r).2

def errI1 (t : Trail) : Rat := t.err*2^48 + t.dev*(506/100) + 12/100

/-- The errors of `log (x/2)*I_1 x` and of the last term, times `x`. -/
def riseP (z : Rise) (i : Trail) : Rat :=
  z.x1^2*((97/16*riseA z + riseE z)*(i.fit*(1+1/2^17)) + riseL z*(errI1 i + 202/100*i.fit))
def riseQ (z : Rise) (q : Trail) : Rat := z.x1^2*(errR q + 202/100*q.fit)

/-- The sizes in the two sums, times `x`. -/
def riseS (z : Rise) (i : Trail) : Rat := 1+1/2^17 + z.x1^2*(riseA z*i.fit*(1+1/2^17))
def riseT (z : Rise) (i q : Trail) : Rat := riseS z i*(1+1/2^17) + z.x1^2*(q.fit*(1+1/2^17))

/-- The error of the result, times `x`. -/
def riseD (z : Rise) (i q : Trail) : Rat := 704/100 + riseP z i + riseQ z q + 193/64*(riseS z i + riseT z i q)

def riseOk (z : Rise) : Bool :=
  let i := riseI z
  let q := riseR z
  let d := riseD z i q
  let t := riseT z i q
  decide (1/2^27 ≤ z.x0) && decide (z.x1 ≤ 2) && decide (2 ≤ 2^z.a*z.x0) && i.ok && q.ok && decide (1/2^10 ≤ riseA z) && decide (riseA z ≤ 2^10) &&
  decide (0 ≤ riseE z) && decide (1/16 ≤ i.fit) && decide (i.fit ≤ 3) && decide (1/2^10 ≤ q.fit) && decide (q.fit ≤ 3) && decide (t ≤ 300*(z.k/2^20)) &&
  decide (z.kp ≤ 1000) && decide (d ≤ (z.kp-1/2)*(z.k/2^20)) &&
  decide (1001/1000*d + 61/10*(t/2^10) ≤ (z.ks-1/2-611/100-cond (Nat.beq z.r 0) 22 27)*(z.k/2^20))

/-- `x*K_1 x ≥ k/2^20` at the left end of the cell `i`. -/
noncomputable def riseEnd (i k : Nat) : Bool := cellLineI false 1 i fun L => forceNat (lineU false 1 i) fun U =>
  evalI L ((cellLo false i:Int)-(cellO false i:Int)) fun S =>
  decide ((k:Int)*2^(U+73)*(2^30+1) ≤ 2^50*S*((2^cellS false i*cellLo false i : Nat) : Int))

/-- `x*K_1 x ≥ 1-c/2^56` at the left end `2^-b` of the cell `i`. -/
noncomputable def riseFirst (i b c : Nat) : Bool := cellLineI false 1 i fun L => forceNat (lineU false 1 i) fun U =>
  evalI L ((cellLo false i:Int)-(cellO false i:Int)) fun S =>
  Nat.beq (2^cellS false i*cellLo false i*2^b) (2^73) && decide ((2^56-(c:Int))*2^(U+b) ≤ (2^56-1)*S)

end AsIf.BesselK
