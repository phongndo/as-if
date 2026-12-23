import AsIf.MathCore.TrigTest

/-!
The check of a piece as the kernel runs it: every big number is computed once (`forceN`), the lane
arithmetic uses only natural numbers, and the parameters of the classes come from one comparison per
threshold. `pieceRun_eq` shows it is `pieceOk`.
-/

namespace AsIf.Trig
open AsIf.Packed

/-- Name a number that is used more than once. The kernel caches its value. -/
def forceN {α : Type} (n : Nat) (f : Nat → α) : α := f n

theorem forceN_eq {α : Type} (n : Nat) (f : Nat → α) : forceN n f = f n := rfl

noncomputable def forceZ {α : Type} (n : Int) (f : Int → α) : α :=
  match n with
  | .ofNat n => forceN n fun n => f (.ofNat n)
  | .negSucc n => forceN n fun n => f (.negSucc n)

theorem forceZ_eq {α : Type} (n : Int) (f : Int → α) : forceZ n f = f n := by
  cases n <;> simp only [forceZ, forceN_eq]

/-! A turn in natural numbers. -/

/-- The constant of `part a b`. -/
def kOf (a b : Int) : Int := B - (a + b) * O

/-- `part a b` with the coefficients split into positive and negative parts. -/
structure Part where
  ap : Nat
  an : Nat
  bp : Nat
  bn : Nat
  kp : Nat
  kn : Nat

def Part.of (a b : Int) (one : Nat) : Part :=
  ⟨a.toNat, (-a).toNat, b.toNat, (-b).toNat, (kOf a b).toNat * one, (-kOf a b).toNat * one⟩

def Part.run (p : Part) (mask c s : Nat) : Nat :=
  (((p.ap * c + p.bp * s + p.kp) - (p.an * c + p.bn * s + p.kn)) >>> 80) &&& mask

theorem mul_split (x : Int) (y : Nat) :
    x * (y : Int) = ((x.toNat * y : Nat) : Int) - (((-x).toNat * y : Nat) : Int) := by
  have h1 : ((x.toNat * y : Nat) : Int) = (x.toNat : Int) * (y : Int) := by norm_cast
  have h2 : (((-x).toNat * y : Nat) : Int) = ((-x).toNat : Int) * (y : Int) := by norm_cast
  rw [h1, h2, ← Int.sub_mul]
  congr 1
  omega

theorem part_eq (a b : Int) (one c s : Nat) :
    part a b one c s = (Part.of a b one).run ((2^82 - 1) * one) c s := by
  unfold part Part.run Part.of
  dsimp only
  rw [show B - (a + b) * O = kOf a b from rfl, mul_split a c, mul_split b s, mul_split (kOf a b) one]
  generalize a.toNat * c = x1
  generalize (-a).toNat * c = x2
  generalize b.toNat * s = y1
  generalize (-b).toNat * s = y2
  generalize (kOf a b).toNat * one = k1
  generalize (-kOf a b).toNat * one = k2
  congr 2
  omega

/-! Row 0. -/

/-- `build`, each number computed once. -/
noncomputable def buildK (z : Int × Int) : List (Int × Int) → (Nat → Nat → Nat → Bool) → Bool
  | [], k => k 1 (z.1 + O).toNat (z.2 + O).toNat
  | w :: ws, k => buildK z ws fun one c s =>
      forceN (2^(162 * 2^ws.length)) fun b =>
      forceN ((2^82 - 1) * one) fun mask =>
      forceN (one + b * one) fun one' =>
      forceN (c + b * (Part.of w.1 (-w.2) one).run mask c s) fun c' =>
      forceN (s + b * (Part.of w.2 w.1 one).run mask c s) fun s' => k one' c' s'

theorem buildK_eq (z : Int × Int) :
    ∀ (ws : List (Int × Int)) (k : Nat → Nat → Nat → Bool),
    buildK z ws k = k (build z ws).1 (build z ws).2.1 (build z ws).2.2
  | [], _ => rfl
  | w :: ws, k => by
    simp only [buildK, buildK_eq z ws, forceN_eq, build, turnV, part_eq]

/-! The classes: one comparison per threshold for the three parameters. -/

/-! Natural numbers only: the positive and the negative steps are summed apart. -/

/-- `above` with its mask computed once. -/
def aboveN (one ax mask t : Nat) : Nat := ((ax + (2^81 - t) * one) >>> 82) &&& mask

theorem aboveN_eq (one ax t : Nat) : aboveN one ax ((2^80 - 1) * one) t = above one ax t := by
  unfold aboveN above atLeast
  rw [show 2^82 - (2^81 + t) = 2^81 - t by omega]

/-- `acc + c*ab`, without the work when `c = 0`. -/
def addMul (c ab acc : Nat) : Nat := if c = 0 then acc else acc + c * ab

theorem addMul_eq (c ab acc : Nat) : addMul c ab acc = acc + c * ab := by
  unfold addMul; split <;> simp_all

def sumPos (sel : Param → Int) (one ax : Nat) : Param → List (Nat × Param) → Nat
  | _, [] => 0
  | prev, (t, p) :: rest => (sel p - sel prev).toNat * above one ax t + sumPos sel one ax p rest

def sumNeg (sel : Param → Int) (one ax : Nat) : Param → List (Nat × Param) → Nat
  | _, [] => 0
  | prev, (t, p) :: rest => (-(sel p - sel prev)).toNat * above one ax t + sumNeg sel one ax p rest

theorem sum_split (sel : Param → Int) (one ax : Nat) :
    ∀ (prev : Param) (cls : List (Nat × Param)),
    sumSel sel one ax prev cls = (sumPos sel one ax prev cls : Int) - sumNeg sel one ax prev cls
  | _, [] => rfl
  | prev, (t, p) :: rest => by
    simp only [sumSel, sumPos, sumNeg, sum_split sel one ax p rest]
    rw [mul_split]
    omega

noncomputable def selGoN (one ax mask : Nat) :
    Param → List (Nat × Param) → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Bool) → Bool
  | _, [], ap, an, mp, mn, tp, tn, k => k ap an mp mn tp tn
  | prev, (th, p) :: rest, ap, an, mp, mn, tp, tn, k =>
    forceN (aboveN one ax mask th) fun ab =>
    selGoN one ax mask p rest
      (addMul (selA p - selA prev).toNat ab ap) (addMul (-(selA p - selA prev)).toNat ab an)
      (addMul (selM p - selM prev).toNat ab mp) (addMul (-(selM p - selM prev)).toNat ab mn)
      (addMul (selT p - selT prev).toNat ab tp) (addMul (-(selT p - selT prev)).toNat ab tn) k

theorem selGoN_eq (one ax : Nat) :
    ∀ (prev : Param) (cls : List (Nat × Param)) (ap an mp mn tp tn : Nat)
      (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool),
    selGoN one ax ((2^80 - 1) * one) prev cls ap an mp mn tp tn k =
      k (ap + sumPos selA one ax prev cls) (an + sumNeg selA one ax prev cls)
        (mp + sumPos selM one ax prev cls) (mn + sumNeg selM one ax prev cls)
        (tp + sumPos selT one ax prev cls) (tn + sumNeg selT one ax prev cls)
  | _, [], _, _, _, _, _, _, k => by simp [selGoN, sumPos, sumNeg]
  | prev, (th, p) :: rest, ap, an, mp, mn, tp, tn, k => by
    simp only [selGoN, forceN_eq, aboveN_eq, addMul_eq, selGoN_eq one ax p rest, sumPos, sumNeg]
    congr 1 <;> omega

theorem selVec_split (sel : Param → Int) (one ax : Nat) (cls : List (Nat × Param)) (h : 0 ≤ sel off) :
    (selVec sel one ax cls).toNat = ((sel off).toNat * one + sumPos sel one ax off cls) -
      sumNeg sel one ax off cls := by
  unfold selVec
  rw [sum_split]
  have e : sel off * (one : Int) = (((sel off).toNat * one : Nat) : Int) := by
    push_cast
    rw [Int.toNat_of_nonneg h]
  rw [e]
  omega

noncomputable def selK (one ax : Nat) (cls : List (Nat × Param)) (k : Nat → Nat → Nat → Bool) : Bool :=
  forceN ((2^80 - 1) * one) fun mask =>
  selGoN one ax mask off cls 0 0 0 0 (2^81 * one) 0 fun ap an mp mn tp tn =>
    forceN (ap - an) fun a => forceN (mp - mn) fun m => forceN (tp - tn) fun t => k a m t

theorem selK_eq (one ax : Nat) (cls : List (Nat × Param)) (k : Nat → Nat → Nat → Bool) :
    selK one ax cls k = k (selVec selA one ax cls).toNat (selVec selM one ax cls).toNat
      (selVec selT one ax cls).toNat := by
  simp only [selK, forceN_eq, selGoN_eq]
  rw [selVec_split selA one ax cls (Int.natCast_nonneg _), selVec_split selM one ax cls (Int.natCast_nonneg _),
    selVec_split selT one ax cls (Int.natCast_nonneg _)]
  simp [selA, selM, selT, off]

/-! The rows. -/

/-- The numbers of a piece that every row uses. -/
structure Run where
  one : Nat
  mask : Nat
  m81 : Nat
  p1 : Part
  p2 : Part
  ca : Nat
  cm : Nat
  ct : Nat
  sa : Nat
  sm : Nat
  st : Nat

def testN (one m81 x a m th exc : Nat) : Bool :=
  let f := one - (((((x + a) &&& m) + th) >>> 81) &&& m81)
  Nat.beq (f &&& exc) f

def rowN (R : Run) (cos sin : Side) (j c s : Nat) : Bool :=
  testN R.one R.m81 c R.ca R.cm R.ct (marks 162 1 (cos.excAt j)) &&
    testN R.one R.m81 s R.sa R.sm R.st (marks 162 1 (sin.excAt j))

noncomputable def rowsRun (R : Run) (cos sin : Side) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | 1, j, c, s => rowN R cos sin j c s
  | n+2, j, c, s => rowN R cos sin j c s &&
    forceN (R.p1.run R.mask c s) fun c' => forceN (R.p2.run R.mask c s) fun s' =>
      rowsRun R cos sin (n+1) (j+1) c' s'

theorem rowsRun_eq (R : Run) (cos sin : Side) (w : Int × Int) (hm : R.mask = (2^82 - 1) * R.one)
    (h81 : R.m81 = (2^81 - 1) * R.one) (h1 : R.p1 = Part.of w.1 (-w.2) R.one)
    (h2 : R.p2 = Part.of w.2 w.1 R.one) :
    ∀ n j c s, rowsRun R cos sin n j c s =
      rowsCheck R.one w (rowOk R.one R.ca R.cm R.ct R.sa R.sm R.st cos sin) n j c s
  | 0, _, _, _ => rfl
  | 1, j, c, s => by simp only [rowsRun, rowsCheck, rowN, rowOk, testN, testV, h81]
  | n+2, j, c, s => by
    simp only [rowsRun, rowsCheck, rowN, rowOk, testN, testV, h81, forceN_eq,
      rowsRun_eq R cos sin w hm h81 h1 h2 (n+1), turnV, part_eq, hm, h1, h2]

/-! The piece. -/

noncomputable def partK (p : Part) (k : Part → Bool) : Bool :=
  forceN p.ap fun ap => forceN p.an fun an => forceN p.bp fun bp => forceN p.bn fun bn =>
  forceN p.kp fun kp => forceN p.kn fun kn => k ⟨ap, an, bp, bn, kp, kn⟩

theorem partK_eq (p : Part) (k : Part → Bool) : partK p k = k p := by
  simp only [partK, forceN_eq]

noncomputable def pieceRun (good : Nat → Nat → Param → Bool) (p : Piece) : Bool :=
  p.cos.wellFormed (2^p.ws.length) good && p.sin.wellFormed (2^p.ws.length) good &&
  buildK p.z p.ws fun one c s =>
    forceN (absV one c) fun axc => forceN (absV one s) fun axs =>
    unstOk one axc p.cos && unstOk one axs p.sin &&
    selK one axc p.cos.cls fun ca cm ct =>
    selK one axs p.sin.cls fun sa sm st =>
    forceN ((2^82 - 1) * one) fun mask => forceN ((2^81 - 1) * one) fun m81 =>
    partK (Part.of p.w.1 (-p.w.2) one) fun p1 => partK (Part.of p.w.2 p.w.1 one) fun p2 =>
    rowsRun ⟨one, mask, m81, p1, p2, ca, cm, ct, sa, sm, st⟩ p.cos p.sin p.n 0 c s

theorem pieceRun_eq (good : Nat → Nat → Param → Bool) (p : Piece) : pieceRun good p = pieceOk good p := by
  unfold pieceRun pieceOk
  simp only [buildK_eq, forceN_eq, selK_eq, partK_eq]
  rw [rowsRun_eq _ p.cos p.sin p.w rfl rfl rfl rfl]
  simp only [Bool.and_assoc]
  try rfl

end AsIf.Trig
