import AsIf.MathCore.BesselJPack

/-!
The packed sweep of `sincf` for `2^-5 ≤ x < 2^23`. The inputs of a block are `x = (m+c)/2^t`, `|c| ≤ 2^14`, and
`2^24*sin(πx)/(πM)` (`M = m+c`, which is `2^(k+1)*sinc x` in the binade `2^k`) is
`Im(e^(iπm/2^t)*Σ_k (2^24/(πm))*(-2^14/m)^k*C_k)` up to a relative `2^-45`, where `C_k = (c/2^14)^k*e^(iπc/2^t)`
are the vectors of the Bessel sweep with the angle `π/2^t`.
-/

namespace AsIf.TrigSinc
open AsIf.Sweep AsIf.Trig AsIf.MathCore AsIf.BesselJ
open AsIf.EFT.Lane (forceInt forceInt_eq)

/-- `e^(iπ/2^j)` for `j ≤ 28`, in units of `2^-80`. -/
def rotors : List (Int × Int) := [
  (-1208925819614629174706176, 0),
  (0, 1208925819614629174706176),
  (854839645001009215068542, 854839645001009215068542),
  (1116901821066387782991457, 462635882124905661503633),
  (1185696648977439268413811, 235849727442229801031474),
  (1203104511360146332467513, 118495451709196174743783),
  (1207469615520205493846559, 59319178402857521215137),
  (1208561713760085258884695, 29668524806411653107242),
  (1208834789723801514652793, 14835379479996263089095),
  (1208903061927718747322595, 7417829378539895499670),
  (1208920130179513785331761, 3708932144210887464776),
  (1208924397255013589970078, 1854468253976911810989),
  (1208925464024672982419738, 927234399722509747121),
  (1208925730717136858127925, 463617233953015364133),
  (1208925797390255891279945, 231808621237977860900),
  (1208925814058535841082014, 115904311151672706476),
  (1208925818225605840502160, 57952155642421825356),
  (1208925819267373341105299, 28976077829534096696),
  (1208925819527815216302840, 14488038915807446351),
  (1208925819592925685105147, 7244019458033772926),
  (1208925819609203302305907, 3622009729033142682),
  (1208925819613272706606108, 1811004864518603368),
  (1208925819614290057681159, 905502432259555687),
  (1208925819614544395449922, 452751216129809594),
  (1208925819614607979892112, 226375608064908766),
  (1208925819614623876002660, 113187804032454879),
  (1208925819614627850030297, 56593902016227502),
  (1208925819614628843537206, 28296951008113759),
  (1208925819614629091913934, 14148475504056880)]

/-- `e^(iπ*2^j/2^t)` in units of `2^-80`. -/
def rot (t j : Nat) : Int × Int :=
  cond (Nat.blt j t) (rotors.getD (t-j) (0, 0)) (cond (Nat.beq j t) (-2^80, 0) (2^80, 0))

/-- The rotor of `πm/2^t`, from the bits of `m`. -/
noncomputable def turnsF (k : Int × Int → Bool) : List (Int × Int) → Nat → Int × Int → Bool
  | [], _, z => k z
  | r::l, m, z => cond (Nat.beq (Nat.mod m 2) 1) (mulF 80 z r fun z => forceNat (Nat.div m 2) fun m => turnsF k l m z)
      (forceNat (Nat.div m 2) fun m => turnsF k l m z)

/-- The rotors of the bits `0..t` of `m`. -/
def bits (t : Nat) : List (Int × Int) := (List.range (t+1)).map (rot t)

/-- `(s*sin, s*cos)` of the rotor, in units of `2^-57`. -/
noncomputable def pairF {α : Type} (s : Int) (z : Int × Int) (f : Int → Int → α) : α :=
  forceInt ((s*z.2) >>> 80) fun a => forceInt ((s*z.1) >>> 80) fun b => f a b

/-- The ten coefficients of a block: `s_k = s*(2^14/m)^k` with the sign `(-1)^k`, turned. -/
noncomputable def coefF {α : Type} (m s : Nat) (z : Int × Int) (vs : List (Vec × Vec)) (f : List (Int × Vec) → α) : α :=
  match vs with
  | [v0, v1, v2, v3, v4] =>
    forceNat (Nat.div (Nat.shiftLeft s 14) m) fun s1 => forceNat (Nat.div (Nat.shiftLeft s1 14) m) fun s2 =>
    forceNat (Nat.div (Nat.shiftLeft s2 14) m) fun s3 => forceNat (Nat.div (Nat.shiftLeft s3 14) m) fun s4 =>
    pairF s z fun a0 b0 => pairF (-(s1:Int)) z fun a1 b1 => pairF s2 z fun a2 b2 =>
    pairF (-(s3:Int)) z fun a3 b3 => pairF s4 z fun a4 b4 =>
      f [(a0, v0.1), (b0, v0.2), (a1, v1.1), (b1, v1.2), (a2, v2.1), (b2, v2.2), (a3, v3.1), (b3, v3.2), (a4, v4.1), (b4, v4.2)]
  | _ => f []

/-- The levels of the test: the room `208*v/2^48 + 2^63` of a lane `v < 2^113`, in three ranges of `v`. -/
noncomputable def testsF {α : Type} (one : Nat) (f : Tests → α) : α :=
  levelF one (209*2^65) 84 fun l1 => levelF one (216*2^60) 79 fun l2 => levelF one (2^64) 74 fun l3 =>
  smallF one 108 fun s1 => smallF one 103 fun s2 => smallF one 98 fun s3 =>
  forceNat (Nat.mul (2^113) one) fun top => f ⟨l1, l2, l3, s1, s2, s3, top⟩

/-- `n` blocks with the centers `m, m+2^15, ...`; `w` turns by one block. `mask` has bit 113 in the lanes to test. -/
noncomputable def blocks (deep : Nat → Bool) (one mask : Nat) (w : Int × Int) (vs : List (Vec × Vec)) (ts : Tests) (n : Nat) :
    Nat → Int × Int → Bool :=
  Nat.rec (motive := fun _ => Nat → Int × Int → Bool) (fun _ _ => true)
    (fun _ ih m z =>
      forceNat (Nat.div (2^161) (Nat.mul pi80 m)) fun s =>
      coefF m s z vs fun l => comb l 0 0 fun acc bias =>
      forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) one)) fun y =>
      and (scan (leaf 208 (2^63) (2^120) deep (m - 2^14)) 15 y
          (Nat.land (flags ts.l1 ts.l2 ts.l3 ts.s1 ts.s2 ts.s3 ts.top y) mask) 0)
        (forceNat (Nat.add m (2^15)) fun m => mulF 80 z w fun z => ih m z)) n

/-- One in lane 0 of every group of `g` lanes, `g*2^k` lanes. -/
noncomputable def strideF {α : Type} : Nat → Nat → Nat → (Nat → α) → α
  | 0, _, p, f => f p
  | k+1, g, p, f => forceNat (Nat.add p (Nat.mul p (Nat.pow 2 (Nat.mul 118 g)))) fun p => strideF k (g+g) p f

/-- Bit 113 in every lane that is not an integer: for `t ≤ 14` the lanes `i` with `2^t ∤ i`. -/
noncomputable def maskF {α : Type} (t one : Nat) (f : Nat → α) : α :=
  cond (Nat.ble t 14) (strideF (15-t) (2^t) 1 fun p => forceNat (Nat.mul (2^113) (Nat.sub one p)) f)
    (forceNat (Nat.mul (2^113) one) f)

/-- The doublings for the angle `π/2^t`, in units of `2^-56`. -/
def low (t : Nat) : List (Int × Int) := (List.range 15).map fun j => ((rot t j).1 >>> 24, (rot t j).2 >>> 24)

/-- `n` blocks of the binade `2^(23-t)`, from the block `j` on: the inputs `M/2^t`, `M` from `2^23+2^15*j` on. -/
noncomputable def run (deep : Nat → Bool) (t j n : Nat) : Bool :=
  seedF (rot t 14) fun vs => buildF (low t) 1 1 vs fun one vs => TrigSinc.testsF one fun ts => maskF t one fun mask =>
  forceNat (2^23 + 2^14 + 2^15*j) fun m =>
  turnsF (fun z => blocks deep one mask (rot t 15) vs ts n m z) (bits t) m (2^80, 0)

end AsIf.TrigSinc
