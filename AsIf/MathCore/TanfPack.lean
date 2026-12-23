import AsIf.MathCore.BesselJPack
import AsIf.MathCore.TanfTan

/-!
The packed sweep for the tangent. A box of the lattice holds the angles `φ + h`, where `φ` is its centre and the `h` are the same for all
boxes. With `T = tan φ` and `τ = tan h` the tangents are `T + (1+T^2)*(τ + T*τ^2 + T^2*τ^3 + ...)`. The kernel keeps the powers of `τ`
for all lanes of a box in one number each, 118 bits per lane, and a box needs only the few factors in front of them.
-/

namespace AsIf.Tanf
open AsIf.BesselJ (Level levelF bad scan) 
open AsIf.EFT.Lane AsIf.Trig AsIf.Sweep

/-! ### The vectors

A lane holds a number of size at most `2^54`, plus `2^55`. -/

/-- The lanes `Σ a*v / 2^56`, rounded, from the sum `acc` and `bias = Σ a`. -/
noncomputable def roundF (one mask acc bias : Nat) (f : Nat → Bool) : Bool :=
  forceNat (Nat.land (Nat.shiftRight (Nat.add acc (Nat.mul (Nat.sub (2^116 + 2^111 + 2^55) (Nat.mul (2^55) bias)) one)) 56) mask) f

/-- `Σ b*p*v`. -/
noncomputable def termsF (bs : List Nat) : List Nat → List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → Nat → Nat → (Nat → Nat → Bool) → Bool) (fun _ _ acc bias f => f acc bias)
    (fun b _ ih ps vs acc bias f => List.rec (motive := fun _ => Bool) (f acc bias) (fun p ps _ =>
      List.rec (motive := fun _ => Bool) (f acc bias) (fun v vs _ =>
        forceNat (Nat.mul b p) fun a => forceNat (Nat.add acc (Nat.mul a v)) fun acc => forceNat (Nat.add bias a) fun bias => ih ps vs acc bias f) vs) ps) bs

/-- One doubling: from the powers of `X` in `n` lanes to those of `X` and `X + σ` in `2*n` lanes. `ps` holds the powers of `σ`, `rows` the
binomials, `rev` the vectors that are done, the last one first, and `top` is `2^(118*n)`. -/
noncomputable def doubleF (one mask top : Nat) (ps : List Nat) (rows : List (List Nat)) : List Nat → List Nat → (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → (List Nat → Bool) → Bool) (fun _ _ f => f [])
    (fun bs _ ih vs rev f => List.rec (motive := fun _ => Bool) (f []) (fun v vs _ =>
      termsF bs ps (v::rev) 0 0 fun acc bias => roundF one mask acc bias fun w => forceNat (Nat.add v (Nat.mul w top)) fun w =>
      ih vs (v::rev) fun l => f (w::l)) vs) rows

/-- The powers `p`, `p*S/2^56`, ..., `n+1` numbers. -/
noncomputable def powsF (S : Nat) (n : Nat) : Nat → (List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun p f => f [p])
    (fun _ ih p f => forceNat (Nat.shiftRight (Nat.mul p S) 56) fun q => ih q fun l => f (p::l)) n

/-- All doublings, by the angles `E`, `2*E`, ... -/
noncomputable def growF (N sh : Nat) (rows : List (List Nat)) (cnt : Nat) : Nat → Nat → Nat → List Nat → (Nat → Nat → List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → (Nat → Nat → List Nat → Bool) → Bool) (fun _ n one vs f => f n one vs)
    (fun _ ih E n one vs f => forceNat (Nat.shiftRight E sh) fun S => powsF S N (2^56) fun ps => forceNat (Nat.pow 2 (Nat.mul 118 n)) fun top =>
      forceNat (Nat.mul (2^57-1) one) fun mask => doubleF one mask top ps rows vs [] fun vs => forceNat (Nat.add one (Nat.mul one top)) fun one =>
      ih (Nat.add E E) (Nat.add n n) one vs f) cnt

/-- The powers `p`, `-p*c/2^54`, ... in one lane, `N+1` numbers. -/
noncomputable def seedF (c : Nat) (N : Nat) : Nat → Bool → (List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool → (List Nat → Bool) → Bool) (fun p b f => forceNat (cond b (Nat.sub (2^55) p) (Nat.add (2^55) p)) fun v => f [v])
    (fun _ ih p b f => forceNat (cond b (Nat.sub (2^55) p) (Nat.add (2^55) p)) fun v => forceNat (Nat.shiftRight (Nat.mul p c) 54) fun q =>
      ih q (!b) fun l => f (v::l)) N

/-- The power series of `(tan h / h)^k` in `h^2`, `k = 1, 2, ...`, in units of `2^-56`, rounded down. -/
def tanRows : List (List Nat) := [
  [72057594037927936, 24019198012642645, 9607679205057058, 3888822535380237, 1575862726755390, 638663427676231, 258840103791598, 104903923248599],
  [72057594037927936, 48038396025285290, 27221757747661664, 14182764540798514, 7025297704438547, 3364921349290786, 1573558848728993],
  [72057594037927936, 72057594037927936, 52842235627813819, 33550625795437345, 19550864668068489, 10756071837311352, 5677266339033057],
  [72057594037927936, 96076792050570581, 86469112845513523, 64661206078479248, 43244723279058409, 26812772846436292],
  [72057594037927936, 120095990063213226, 128102389400760775, 110183305169106738, 83088633125215669, 57255575522392699],
  [72057594037927936, 144115188075855872, 177742065293555575, 172785722846502331, 144953953720741805],
  [72057594037927936, 168134386088498517, 235388140523897924, 255137258889848543, 235601644506232525],
  [72057594037927936, 192153584101141162, 301040615091787821, 359906713078327891],
  [72057594037927936, 216172782113783808, 374699488997225267, 489762885191122891],
  [72057594037927936, 240191980126426453, 456364762240210261],
  [72057594037927936, 264211178139069098, 546036434820742803],
  [72057594037927936, 288230376151711744],
  [72057594037927936, 312249574164354389],
  [72057594037927936],
  [72057594037927936]]

def binom : List (List Nat) := [
  [1],
  [1, 1],
  [1, 2, 1],
  [1, 3, 3, 1],
  [1, 4, 6, 4, 1],
  [1, 5, 10, 10, 5, 1],
  [1, 6, 15, 20, 15, 6, 1],
  [1, 7, 21, 35, 35, 21, 7, 1],
  [1, 8, 28, 56, 70, 56, 28, 8, 1],
  [1, 9, 36, 84, 126, 126, 84, 36, 9, 1],
  [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1],
  [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1],
  [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1],
  [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1],
  [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1],
  [1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1]]

/-- `Σ t*v` for one power of the tangent. `s` is the shift for the next coefficient, `e` a bound for the error of the next vector. The result
is the sum, the sum of the factors, the bound for the error and the shift at the end. -/
noncomputable def seriesF (step : Nat) (cs : List Nat) : List Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool) (fun _ s _ acc bias err f => f acc bias err s)
    (fun c _ ih vs s e acc bias err f => List.rec (motive := fun _ => Bool) (f acc bias err s) (fun v vs _ =>
      forceNat (Nat.shiftRight c s) fun a => forceNat (Nat.add acc (Nat.mul a v)) fun acc => forceNat (Nat.add bias a) fun bias =>
      forceNat (Nat.add err (Nat.mul a e)) fun err => forceNat (Nat.add s step) fun s => forceNat (Nat.add (Nat.div (Nat.mul e 49) 16) 1) fun e =>
        ih (vs.drop 1) s e acc bias err f) vs) cs

/-- The powers of the tangent, each with a bound for its error. `z = 2^54*(17/64)^k` bounds the power itself. -/
noncomputable def tansF (one mask step : Nat) (rows : List (List Nat)) : List Nat → Nat → Nat → (List (Nat × Nat) → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Nat → (List (Nat × Nat) → Nat → Bool) → Bool) (fun _ z _ f => f [] z)
    (fun cs _ ih vs z e f => seriesF step cs vs 0 e 0 0 0 fun acc bias err s => roundF one mask acc bias fun w =>
      forceNat (Nat.add (Nat.add (Nat.shiftRight err 56) (Nat.shiftRight z s)) 4) fun d =>
      forceNat (Nat.add (Nat.div (Nat.mul z 17) 64) 1) fun z => forceNat (Nat.add (Nat.div (Nat.mul e 7) 4) 1) fun e =>
      ih (vs.drop 1) z e fun l z => f ((w, d)::l) z) rows

/-- The vectors of an arc and the constants of its test: `2^a` times `2^b` lanes, angles in units of `2^-eta`. -/
structure Vecs where
  a : Nat
  b : Nat
  eta : Nat
  one : Nat
  ws : List (Nat × Nat)
  /-- Bounds for the first power in all lanes, for the next power that is missing, and for the error of a box. -/
  w1 : Nat
  z : Nat
  bud : Nat
  l1 : Level
  l2 : Level
  tp : Nat

noncomputable def vecsF (E1 E2 a b N K eta c β : Nat) (f : Vecs → Bool) : Bool :=
  forceNat (Nat.add (Nat.mul (Nat.div (Nat.pow 2 a) 2) E1) (Nat.mul (Nat.div (Nat.pow 2 b) 2) E2)) fun C =>
  forceNat (Nat.shiftRight C (Nat.sub 277 eta)) fun C => forceNat (Nat.sub 275 eta) fun sh =>
  and (and (and (and (Nat.blt C (2^52)) (Nat.ble (Nat.add a b) 14)) (and (Nat.ble 4 eta) (Nat.ble eta 200))) (and (and (Nat.ble 1 K) (Nat.ble K N)) (and (Nat.ble N 15) (Nat.ble β 80))))
  (seedF C N (2^54) false fun vs => growF N sh (binom.take (N+1)) a E1 1 1 vs fun n one vs => growF N sh (binom.take (N+1)) b E2 n one vs fun _ one vs =>
  forceNat (Nat.mul (2^57-1) one) fun mask => tansF one mask (2*eta) (tanRows.take K) (vs.drop 1) (2^54*17/64) 55 fun ws z =>
  forceNat (Nat.add (Nat.add C (Nat.div C 32)) 1) fun w1 => forceNat (Nat.pow 2 β) fun bud => forceNat (Nat.add (Nat.mul c (2^63)) (Nat.mul 2 bud)) fun t =>
  levelF one t 87 fun l1 => levelF one (2*t) 85 fun l2 => forceNat (Nat.mul (2^113) one) fun tp => f ⟨a, b, eta, one, ws, w1, z, bud, l1, l2, tp⟩)

/-! ### A box -/

/-- The sum over the powers. `c` is `(1+T^2)*T^(k-1)`, scaled; the results are the sum, the sum of the factors, the bound for the error and the
next `c`. -/
noncomputable def sumF (T s sh : Nat) (ws : List (Nat × Nat)) : Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool) (fun c acc bias err f => f acc bias err c)
    (fun w _ ih c acc bias err f => forceNat (Nat.shiftRight c s) fun a => forceNat (Nat.shiftRight (Nat.mul c T) sh) fun c =>
      forceNat (Nat.add acc (Nat.mul a w.1)) fun acc => forceNat (Nat.add bias a) fun bias => forceNat (Nat.add err (Nat.mul a w.2)) fun err =>
      ih c acc bias err f) ws

/-- Visit the lanes that are near a multiple of the grid of `l`. -/
noncomputable def lanesF (body : Int → Int → Bool) (v : Vecs) (l : Level) (acc k : Nat) (i j : Int) : Bool :=
  forceNat (Nat.land (bad l (Nat.add acc (Nat.mul k v.one))) v.tp) fun f =>
  scan (fun l _ => body (i + ((Nat.mod l (Nat.pow 2 v.a) : Nat):Int)) (j + ((Nat.div l (Nat.pow 2 v.a) : Nat):Int))) (Nat.add v.a v.b) 0 f 0

/-- All tangents of the box from `(i, j)` on are far from the midpoints, or `body` accepts them. If the box reaches over a power of two, the
test uses the finer grid with twice the distance. -/
noncomputable def tile (body : Int → Int → Bool) (r : Arc) (g : Lat) (v : Vecs) (i j : Int) : Bool :=
  forceInt (g.φ (i + ((Nat.div (Nat.pow 2 v.a) 2 : Nat):Int)) (j + ((Nat.div (Nat.pow 2 v.b) 2 : Nat):Int))) fun φ =>
  tanG r φ.toNat fun T => forceNat (topE T r.top) fun m => forceNat (Nat.shiftRight (Nat.add (Nat.pow 2 220) (Nat.mul T T)) 54) fun c1 =>
  sumF T (Nat.add m v.eta) (Nat.add 110 v.eta) v.ws c1 0 0 0 fun acc bias err c =>
  forceNat (Nat.div (Nat.shiftLeft T 110) (Nat.pow 2 m)) fun t => forceNat (Nat.add (Nat.mul bias v.w1) (Nat.mul 2 v.bud)) fun R =>
  and (and (and (Nat.ble T (Nat.pow 2 (Nat.add 110 v.eta))) (Nat.ble 80 m)) (and (and (Nat.ble R (Nat.pow 2 109)) (Nat.ble bias (Nat.pow 2 58)))
    (Nat.ble (Nat.add (Nat.add err (Nat.mul (Nat.add (Nat.shiftRight c (Nat.add m v.eta)) 1) (Nat.mul 2 v.z)))
      (Nat.add (Nat.shiftRight (Nat.mul r.ext c1) (Nat.add m 53)) (Nat.pow 2 64))) v.bud)))
  (cond (and (Nat.ble (Nat.add (Nat.pow 2 110) R) t) (Nat.ble (Nat.add t R) (Nat.pow 2 111)))
    (forceNat (Nat.sub (Nat.add t (Nat.add (Nat.pow 2 113) (Nat.pow 2 86))) (Nat.mul (Nat.pow 2 55) bias)) fun k => lanesF body v v.l1 acc k i j)
    (forceNat (Nat.sub (Nat.add t (Nat.pow 2 113)) (Nat.mul (Nat.pow 2 55) bias)) fun k => lanesF body v v.l2 acc k i j))

/-! ### An arc -/

/-- Both signs of the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`: the angle of `z = ±X` is `z*U` modulo `π`, so only the range of `z` differs. -/
noncomputable def signs (body : Lat → Int → Int → Bool) (r : Arc) (d1 d2 : Int) (E1 E2 a b : Nat) : Bool :=
  and (boxes (body ⟨d1, d2, E1, E2, 2^23, 2^24-1⟩) r.A r.B ⟨d1, d2, E1, E2, 2^23, 2^24-1⟩ a b)
    (boxes (body ⟨d1, d2, E1, E2, -(2^24-1), -2^23⟩) r.A r.B ⟨d1, d2, E1, E2, -(2^24-1), -2^23⟩ a b)

/-- The angles between `P/2^(s+2)` and `P/2^(s+1)`, from 0 or from `π/2`. -/
noncomputable def arcF (t s : Nat) (flip : Bool) (c ext top d1 d2 a b N K eta β : Nat) (skip : List Nat) : Bool :=
  forceNat (Nat.pow 2 (Nat.add 296 t)) fun U => forceNat (Nat.shiftRight P (Nat.add s 2)) fun A => forceNat (Nat.shiftRight P (Nat.add s 1)) fun B =>
  forceNat (cond flip (Nat.sub P B) A) fun A' => forceNat (cond flip (Nat.sub P A) B) fun B' =>
  stepF U d1 fun d1 E1 => stepF U d2 fun d2 E2 => vecsF E1 E2 a b N K eta c β fun v =>
  signs (fun g => tile (leaf skip ⟨flip, A', B', c, ext, top⟩ g) ⟨flip, A', B', c, ext, top⟩ g v) ⟨flip, A', B', c, ext, top⟩ d1 d2 E1 E2 a b

/-- The angles between `2^-31` and `P/2^s`, input by input. -/
noncomputable def tailF (t s : Nat) (flip : Bool) (c ext top d1 d2 : Nat) (skip : List Nat) : Bool :=
  forceNat (Nat.pow 2 (Nat.add 296 t)) fun U => forceNat (Nat.shiftRight P s) fun B =>
  forceNat (cond flip (Nat.sub P B) (2^300)) fun A' => forceNat (cond flip (Nat.sub P (2^300)) B) fun B' =>
  stepF U d1 fun d1 E1 => stepF U d2 fun d2 E2 =>
  signs (fun g => leaf skip ⟨flip, A', B', c, ext, top⟩ g) ⟨flip, A', B', c, ext, top⟩ d1 d2 E1 E2 0 0

end AsIf.Tanf
