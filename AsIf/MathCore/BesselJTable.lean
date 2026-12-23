import AsIf.MathCore.BesselJFar
import AsIf.MathCore.BesselJWave

/-!
The tables of the sweeps from 8 on: the coefficients of `P` and `Q/8` in powers of `8/x`, in units of `2^-80`, with the
even powers for `P`. The checks compare them with the tables of the C code and with the exact amplitudes.
-/

namespace AsIf.BesselJ
open Poly Erf BesselI Sweep
open EFT.Lane (val)
open MathCore (fneg)

def ds0 : List Int := [
  1208925819614629079255312, -18889465931478550212630, -1328165573298893012992, 172938225682467848704,
  33101456862797496320, -8378805952485949440, -2640189082437384192, 995959000021683712, 437601983518479872,
  -219517145789592576, -123378686022099968, 77073702013032832, 51435310674481536, -37988884511937152,
  -26839352091406176, 22244318438347912, 14190860372265088, -12615902297031840, -6160163049150728,
  5702335871420368, 1783213211675806, -1690197149036011, -246518164157091, 237083736905823]

def ds1 : List Int := [
  1208925819614629137654780, 56668397794435708102888, 2213609288836455586816, -242113515958380725248,
  -42559016056205017088, 10240762899219152896, 3120224399059804160, -1149184238166872064,
  -495954699067566080, 245347680413327360, 136388279670255360, -84433809309962368, -55964247317272704,
  41078523067102112, 28921153352958592, -23863448569439968, -15208652549738336, 13474076246886560,
  6582520075712172, -6075359596514056, -1902330212282412, 1798258971997692, 262727158457807, -252029280885909]

/-- The table of order `n`. -/
def dsN (n : Nat) : List Int := cond (Nat.beq n 0) ds0 ds1

/-- The number of terms of `P` and of `Q` for `x` from `2^(e+3)` on. -/
def cutLen (e : Nat) : Nat := if e < 13 then [12, 12, 10, 7, 6, 5, 4, 4, 3, 3, 3, 3, 3].getD e 0 else if e < 28 then 2 else 1

/-- The table for the binade `e`. From `2^57` on the C code uses `P = 1` and one term for `Q`. -/
def cut (e : Nat) (l : List Int) : List Int := if 54 ≤ e then [2^80, l.getD 1 0] else l.take (2*cutLen e)

/-- The even and the odd places. -/
def evl : List Int → List Int
  | [] => []
  | [d] => [d]
  | d::_::l => d :: evl l

def odl : List Int → List Int
  | [] => []
  | [_] => []
  | _::d::l => d :: odl l

/-! ### Against the C code -/

theorem ds_ok0 : (dsOk TP0 TQ0 ds0 && decide ((ds0.getD 1 0*2^72 - val (fneg 0x3e000000#32)).natAbs ≤ 2^99 ∧ (ds0.getD 0 0 - 2^80).natAbs ≤ 2^27)) = true := by decide +kernel
theorem ds_ok1 : (dsOk TP1 TQ1 ds1 && decide ((ds1.getD 1 0*2^72 - val 0x3ec00000#32).natAbs ≤ 2^99 ∧ (ds1.getD 0 0 - 2^80).natAbs ≤ 2^27)) = true := by decide +kernel

/-- The terms that a shorter table leaves out are below `2^-64`. -/
def cutOk (l : List Int) (e : Nat) : Bool :=
  decide ((((evl l).drop (cutLen e)).map Int.natAbs).sum ≤ 2^(2*cutLen e*e+16)) &&
    decide ((((odl l).drop (cutLen e)).map Int.natAbs).sum ≤ 2^(2*cutLen e*e+16))

theorem cuts_ok : ∀ e < 54, cutOk ds0 e = true ∧ cutOk ds1 e = true ∧ 1 ≤ cutLen e ∧ cutLen e ≤ 12 := by decide +kernel

/-! ### Against the exact amplitudes -/

/-- The table `l` in powers of `((v+s)/4)^2`, times `16^(l.length-1)`. -/
def comp (s : Int) : List Int → List Int
  | [] => []
  | c::l => add [16^l.length*c] (times s (times s (comp s l)))

/-- Both amplitudes agree with the table to `2^-53` on `[-1, 1]`. -/
noncomputable def ampOk (s : Int) (p q ds : List Int) : Bool :=
  below 8 [2^91] (add (scale (2^44) p) (scale (-2^20) (comp s (evl ds)))) &&
    below 8 [2^93] (add (scale (2^46) q) (scale (-2^20) (times s (comp s (odl ds)))))

theorem ampA0 : ampOk 3 p0A q0A ds0 = true := by decide +kernel
theorem ampB0 : ampOk 1 p0B q0B ds0 = true := by decide +kernel
theorem ampA1 : ampOk 3 p1A q1A ds1 = true := by decide +kernel
theorem ampB1 : ampOk 1 p1B q1B ds1 = true := by decide +kernel

end AsIf.BesselJ
