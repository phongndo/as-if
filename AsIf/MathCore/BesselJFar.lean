import AsIf.MathCore.BesselIMain
import AsIf.MathCore.BesselITable
import AsIf.MathCore.BesselJReduce

/-!
The branch of `j0f`, `j1f`, `y0f` and `y1f` for `x ≥ 8`: `√(2/(πx))*(P*cos χ - Q*sin χ)`, or `P*sin χ + Q*cos χ`.
All four functions share it; only the tables, the constant for huge `x` and the shift of the quadrant differ.
-/

namespace AsIf.BesselJ
open AsIf.Sweep AsIf.MathCore AsIf.EFT.Lane AsIf.Erf AsIf.BesselI

/-! ### The steps -/

/-- `1/x`. -/
def invOf (x : W) : DF := cond (BitVec.ult x 0x7e000000#32)
  (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk x 0x00000000#32))
  (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (fmul x 0x1f800000#32) 0x00000000#32)) 0x1f800000#32)

def dneg (r : DF) : DF := DF.mk (fneg r.hi) (fneg r.lo)

/-- `64/x^2`. -/
def argOf (i : DF) : DF := asif_df_mul_f (asif_df_mul i i) 0x42800000#32

/-- `P` and `Q`. -/
def ampOf (P Q : DF → DF) (c x : W) : DF × DF := cond (BitVec.ult x 0x5c000000#32)
  (P (argOf (invOf x)), asif_df_mul (Q (argOf (invOf x))) (invOf x))
  (DF.mk 0x3f800000#32 0x00000000#32, asif_df_mul_f (invOf x) c)

/-- The cosine and the sine of `q*π/2 + r` from the sine and the cosine of `r`. -/
def quad (q : W) (t : DF × DF) : DF × DF := cond (q == 0#32) (t.2, t.1)
  (cond (q == 1#32) (dneg t.1, t.2) (cond (q == 2#32) (dneg t.2, dneg t.1) (t.1, dneg t.2)))

/-- The cosine and the sine of `χ = x - π/4`, or of `x - 3π/4` with `shift`. -/
def waveOf (shift : Bool) (x : W) : DF × DF :=
  quad (cond shift (((asif_bessel_payne_hanek x).1 - 1#32) &&& 3#32) (asif_bessel_payne_hanek x).1)
    (asif_mc_sincos_reduced (asif_bessel_payne_hanek x).2)

/-- `P*cos χ - Q*sin χ`, or `P*sin χ + Q*cos χ` for the functions of the second kind. -/
def oscOf (second : Bool) (a t : DF × DF) : DF := cond second
  (asif_df_add (asif_df_mul a.1 t.2) (asif_df_mul a.2 t.1))
  (asif_df_add (asif_df_mul a.1 t.1) (asif_df_mul (dneg a.2) t.2))

/-- The factor `√(2/(πx))`, and the only rounding to one word. -/
def outOf (o : DF) (x : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_mul o (asif_df_mul (asif_bessel_inv_sqrt_norm (mant x)) rootTwoPi)) (-(halfExpo x))

def farOf (second shift : Bool) (P Q : DF → DF) (c x : W) : W := outOf (oscOf second (ampOf P Q c x) (waveOf shift x)) x

/-! ### The tables -/

/-- Horner's scheme, with the additions in the order of the C code. -/
def evalJ : List DF → DF → DF
  | [], _ => DF.mk 0#32 0#32
  | [c], _ => c
  | c::d::l, u => asif_df_add (asif_df_mul (evalJ (d::l) u) u) c

def TP0 : List DF := pairs ASIF_J0_P_HI ASIF_J0_P_LO
def TQ0 : List DF := pairs ASIF_J0_Q_HI ASIF_J0_Q_LO
def TP1 : List DF := pairs ASIF_J1_P_HI ASIF_J1_P_LO
def TQ1 : List DF := pairs ASIF_J1_Q_HI ASIF_J1_Q_LO

theorem evalP0 : asif_bessel_eval_df_poly ASIF_J0_P_HI ASIF_J0_P_LO 12#32 = evalJ TP0 := funext fun _ => rfl
theorem evalQ0 : asif_bessel_eval_df_poly ASIF_J0_Q_HI ASIF_J0_Q_LO 12#32 = evalJ TQ0 := funext fun _ => rfl
theorem evalP1 : asif_bessel_eval_df_poly ASIF_J1_P_HI ASIF_J1_P_LO 12#32 = evalJ TP1 := funext fun _ => rfl
theorem evalQ1 : asif_bessel_eval_df_poly ASIF_J1_Q_HI ASIF_J1_Q_LO 12#32 = evalJ TQ1 := funext fun _ => rfl

/-- The branch of a function of order `n`. -/
def farN (second : Bool) (n : Nat) (x : W) : W := cond (Nat.beq n 0)
  (farOf second false (evalJ TP0) (evalJ TQ0) (fneg 0x3e000000#32) x)
  (farOf second true (evalJ TP1) (evalJ TQ1) 0x3ec00000#32 x)

/-- What the error analysis needs from the tables of order `n`. -/
structure Tables (P Q : List DF) (c : W) : Prop where
  ne : P.isEmpty = false ∧ Q.isEmpty = false
  reachP : reachOk P (1003/1000) (32/10) = true
  reachQ : reachOk Q (378/1000) (12/10) = true
  slopeP : (slope P).2 ≤ 195/100000
  slopeQ : (slope Q).2 ≤ 19/10000
  tail : finite c ∧ (val c).natAbs ≤ 3*2^146
  same : (val (P.head!).hi + val (P.head!).lo - 2^149).natAbs ≤ 2^99 ∧ (val (Q.head!).hi + val (Q.head!).lo - val c).natAbs ≤ 2^99

theorem tables0 : Tables TP0 TQ0 (fneg 0x3e000000#32) := by
  constructor <;> (try unfold finite) <;> decide +kernel

theorem tables1 : Tables TP1 TQ1 0x3ec00000#32 := by
  constructor <;> (try unfold finite) <;> decide +kernel

/-! ### The amplitude of the sweeps -/

/-- The table `ds` holds the coefficients of `P` and `Q/8`, in units of `2^-80`. -/
def dsOk : List DF → List DF → List Int → Bool
  | p::P, q::Q, d::e::ds => decide ((d*2^69 - (val p.hi + val p.lo)).natAbs ≤ 2^69) &&
      decide ((e*2^72 - (val q.hi + val q.lo)).natAbs ≤ 2^72) && dsOk P Q ds
  | [], [], [] => true
  | _, _, _ => false

/-! ### The envelope of the error -/

def sinHigh (x : Rat) : Rat := x - x^3/6 + x^5/120
def sinLow (x : Rat) : Rat := x - x^3/6
def cosHigh (x : Rat) : Rat := 1 - x^2/2 + x^4/24
def cosLow (x : Rat) : Rat := 1 - x^2/2 + x^4/24 - x^6/720

/-- Bounds of the errors of the cosine and the sine for angles between `a` and `b`, in units of `2^-48`. -/
def cosErr (b su : Rat) : Rat := 29 + 1041/100*b*su + 1/100
def sinErr (b cu : Rat) : Rat := (if b ≤ 1/41 then 80*b else 27*(b+1/8)) + 1041/100*b*cu + 1/100

/-- `cu`, `cl` bound the factor of `P`, and `su` the factor of `Q`. -/
def envelope (cu cl su ec es : Rat) : Bool :=
  let S := 1004/1000*cu + 48/1000*su
  let E := 1002/1000*ec + 33/10*cu + 472/10000*es + 2*su + 911/100*S
  decide (E + 1672/100*(1002/1000*cu + 472/10000*su) + 607/100*S ≤ 525/8) &&
    decide (E + 607/100*S - 5528/100*(998/1000*cl - 472/10000*su) ≤ 72/5)

def cellOk (i : Nat) : Bool :=
  let a : Rat := i/160
  let b : Rat := (i+1)/160
  let cu := cosHigh a
  let cl := cosLow b
  let su := sinHigh b
  let sl := sinLow a
  let ec := cosErr b su
  let es := sinErr b cu
  envelope cu cl su ec es && envelope su sl cu es ec

theorem cells_ok : ∀ i < 126, cellOk i = true := by decide +kernel

end AsIf.BesselJ
