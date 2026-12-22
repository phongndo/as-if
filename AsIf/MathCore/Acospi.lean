import AsIf.MathCore.AsinCore
import AsIf.MathCore.AtanpiMain
import AsIf.MathCore.Expm1Eval

/-!
The branches of `as_if_acospif_cr`, and its value on one input in a form that the kernel evaluates.
The results are multiplied by the pair `1/pi` of `atanpif`. The walk over the midpoints `t` of the
results compares `cos (pi*t)` with the inputs, and that of `asinpif` compares `sin (pi*t)`.
-/

namespace AsIf.Acospi
open Arc Alg Grid EFT EFT.Lane MathCore

/-! The Taylor polynomials of `sin (pi*t)` and `cos (pi*t)`, in units of `2^-160`. -/

def sinPi : List Int := [
  0, 4591442807048218921384805199743063303736002609152, 0,
  -7552620689298863378901055602501859483960846336566, 0,
  3727068919743130368103806836459886758480027238243, 0,
  -875826090796670500036268726002518416360962599078, 0,
  120056347782162602404411534206712916468272345550, 0,
  -10771896894995878903712005606599685764353914470, 0,
  681502314121359763677586151515515610438126153, 0, -32029324946689308939138182696883522065988781,
  0, 1162193994330022022517662179465319411889925, 0, -33539166553681890204731902862284184886443, 0,
  788138823397828095044566068255681192503, 0, -15372763636515005805142225881312094313, 0,
  252871826073091590872000548570037003, 0, -3555192147467931039980676832434427, 0,
  43212241459812586525303888407998, 0, -458588955368497155719273050266, 0,
  4286071564579442216389583864, 0, -35547756955594299200202047]

def cosPi : List Int := [
  1461501637330902918203684832716283019655932542976, 0,
  -7212221496000191551271533747755882027141553896050, 0,
  5931814418212897381906962516262180317420002850518, 0,
  -1951488722947977509967478643593140127891673494481, 0,
  343936101583635908274602937848642022103344989732, 0,
  -37716814020926329832149848548897193702380907303, 0,
  2820076012545479798605386956725134498176606802, 0, -152928761674864817200338810762557702588282365,
  0, 6288943246997464307682747441811696668389741, 0, -202841117479631944605968153143332196140469, 0,
  5268319962628576501168621409971771266796, 0, -112545960799796372207224403349973414139, 0,
  2012290054410327367124504755722956900, 0, -30554625811194633695968068384655561, 0,
  398891626163763321368786223974532, 0, -4525175343843183480554468809429, 0,
  45021865412596507411532865992, 0, -396032086471849609711867966, 0]

def taylorPi (cos : Bool) : List Int := if cos then cosPi else sinPi

/-! The arithmetic. -/

/-- `1/2 + p`, rounded once. -/
def flop (p : DF) : W :=
  asif_mc_rto_add3 (asif_df_2sum 0x3f000000#32 p.hi).hi (asif_df_2sum 0x3f000000#32 p.hi).lo p.lo

/-- `asin a / pi` for `a ≤ 1/2`. -/
def low (a : W) : DF := asif_df_mul (small a) Atanpi.invPair

/-- `acos a / pi` for `a > 1/2`. -/
def high (a : W) : DF := asif_df_mul (twice a) Atanpi.invPair

/-- `1 - p`. -/
def fromOne (p : DF) : DF := asif_df_add_f (opp p) 0x3f800000#32

/-- The result for a sign and a magnitude. -/
def core (neg : Bool) (a : W) : W :=
  cond (BitVec.ule a 0x3f000000#32) (cond neg (flop (low a)) (Atanpi.flip (low a)))
    (cond neg (fadd (fromOne (high a)).hi (fromOne (high a)).lo) (fadd (high a).hi (high a).lo))

variable {x : W}

theorem ordinary (lo : 0x32800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000)
    (soft : x ≠ 0x3f019994#32) : as_if_acospif_cr x =
      core (x &&& 0x80000000#32 != 0) (x &&& 0x7fffffff#32) := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x32800000#32 = false := mag_ult_f (by simp; omega)
  have c5 : (x == 0x3f019994#32) = false := beq_eq_false_iff_ne.mpr soft
  unfold as_if_acospif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f]
  change (cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3f000000#32)
    (cond (x &&& 0x80000000#32 != 0) (flop (low (x &&& 0x7fffffff#32)))
      (Atanpi.flip (low (x &&& 0x7fffffff#32))))
    (cond (!(x &&& 0x80000000#32 != 0)) (fadd (high (x &&& 0x7fffffff#32)).hi
        (high (x &&& 0x7fffffff#32)).lo)
      (fadd (fromOne (high (x &&& 0x7fffffff#32))).hi (fromOne (high (x &&& 0x7fffffff#32))).lo))) = _
  unfold core
  generalize (x &&& 0x80000000#32 != 0) = b
  generalize BitVec.ule (x &&& 0x7fffffff#32) 0x3f000000#32 = c
  cases c <;> cases b <;> simp only [Bool.not_true, Bool.not_false, cond_t, cond_f]

/-- A test of the result, for the kernel. -/
noncomputable def fast (x : W) (f : W → Bool) : Bool :=
  cond (x == 0x3f019994#32) (f 0x3ea97cf3#32) (
    forceWord (x &&& 0x7fffffff#32) fun a =>
    cond (BitVec.ule a 0x3f000000#32)
      (smallF a fun s => dfMulF s Atanpi.invPair fun p => cond (x &&& 0x80000000#32 != 0)
        (twoSumF 0x3f000000#32 p.hi fun s => Hyp.rtoF s.hi s.lo p.lo f)
        (negF p.hi fun h => twoSumF 0x3f000000#32 h fun s => negF p.lo fun l => Hyp.rtoF s.hi s.lo l f))
      (twiceF a fun q => dfMulF q Atanpi.invPair fun p => cond (x &&& 0x80000000#32 != 0)
        (dfNegF p fun p => dfAddWordF p 0x3f800000#32 fun r => addF r.hi r.lo f)
        (addF p.hi p.lo f)))

theorem hard_value : as_if_acospif_cr 0x3f019994#32 = 0x3ea97cf3#32 := by decide +kernel

theorem fast_eq (lo : 0x32800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x3f800000) (f : W → Bool) :
    fast x f = f (as_if_acospif_cr x) := by
  by_cases h : x = 0x3f019994#32
  · subst h; rw [hard_value]; rfl
  · rw [ordinary lo hi h]
    unfold fast
    rw [beq_eq_false_iff_ne.mpr h, cond_f]
    simp only [forceWord_eq, smallF_eq, dfMulF_eq, twoSumF_eq, Hyp.rtoF_eq, negF_eq, twiceF_eq, dfNegF_eq,
      dfAddWordF_eq, addF_eq]
    unfold core
    generalize (x &&& 0x80000000#32 != 0) = b
    generalize BitVec.ule (x &&& 0x7fffffff#32) 0x3f000000#32 = c
    cases c <;> cases b <;> rfl

/-- The result lies between the right midpoints. -/
noncomputable def good (x : W) : Bool := fast x fun y => between taylorPi true 77 0x3f7fffff x y

theorem entry_ok : good 0x3f019994#32 = true := by decide +kernel

/-! The other branches. -/

theorem of_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_acospif_cr x = fadd x x := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_acospif_cr
  dsimp only
  rw [c1, cond_t]

theorem of_outside (h : 0x3f800000 < x.toNat % 2^31) (f : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_acospif_cr x = 0x7fc00000#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simpa using f)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = true := ult_mag_t (by simpa using h)
  unfold as_if_acospif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_tiny (h : x.toNat % 2^31 < 0x32800000) : as_if_acospif_cr x = 0x3f000000#32 := by
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c2 : BitVec.ult 0x3f800000#32 (x &&& 0x7fffffff#32) = false := ult_mag_f (by simp; omega)
  have c3 : (x &&& 0x7fffffff#32 == 0x3f800000#32) = false := mag_beq_f (by simp; omega)
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x32800000#32 = true := mag_ult_t (by simpa using h)
  unfold as_if_acospif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

theorem of_one : as_if_acospif_cr 0x3f800000#32 = 0#32 ∧
    as_if_acospif_cr 0xbf800000#32 = 0x3f800000#32 := by decide +kernel

end AsIf.Acospi
