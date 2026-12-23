import AsIf.MathCore.TrigPack
import AsIf.MathCore.AlgTools

/-!
The packed sweep for the Bessel functions from 8 on. The inputs of a block are `x = (m+c)*2^E`, with
`|c| ≤ 2^14`. Then `f x` is `Σ_k (a_k*C_k + b_k*S_k)`, where `C_k = (c/2^14)^k*cos (c*2^E)` and
`S_k = (c/2^14)^k*sin (c*2^E)` are the same for every block, and only the 10 numbers `a_k`, `b_k` depend
on the block: they are the Taylor coefficients of the amplitude at `m*2^E`, turned by the angle `m*2^E`.
The kernel keeps the 2^15 values of a block in one number, 118 bits each.
-/

namespace AsIf.BesselJ
open AsIf.Sweep AsIf.Trig AsIf.MathCore
open AsIf.EFT.Lane (forceInt forceInt_eq)

/-! ### Rotations -/

/-- `z*w/2^g`, rounded down. -/
noncomputable def mulF {α : Type} (g : Nat) (z w : Int × Int) (f : Int × Int → α) : α :=
  forceInt ((z.1*w.1 - z.2*w.2) >>> g) fun c => forceInt ((z.1*w.2 + z.2*w.1) >>> g) fun s => f (c, s)

/-- The first `n` squares, and the rest of the computation. -/
noncomputable def squaresF {α : Type} (n : Nat) : Int × Int → (Int × Int → α) → α :=
  Nat.rec (motive := fun _ => Int × Int → (Int × Int → α) → α) (fun z f => f z)
    (fun _ ih z f => mulF 400 z z fun z => ih z f) n

/-- `e^(i*2^-20)` in units of `2^-400`. -/
def base : Int × Int :=
  (2582249878085734318364532344388526964066533072868904404287433555834657945195354513943966048095375890664289336466022469802,
    2462625387274281659977077055865849425224405421994030832471403259331552270176694524643279249389791738400590642632347)

/-- `z, z^2, z^4, ...`, `n` numbers in units of `2^-g`. -/
noncomputable def listF {α : Type} (g n : Nat) : Int × Int → (List (Int × Int) → Int × Int → α) → α :=
  Nat.rec (motive := fun _ => Int × Int → (List (Int × Int) → Int × Int → α) → α) (fun z f => f [] z)
    (fun _ ih z f => forceInt (z.1 >>> (400-g)) fun c => forceInt (z.2 >>> (400-g)) fun s =>
      mulF 400 z z fun z => ih z fun l => f ((c, s)::l)) n

/-! ### The vectors -/

/-- Lanes with values in units of `2^-54`: the values plus `2^55`, and `2^55` minus the values. -/
abbrev Vec := Nat × Nat

/-- `acc + Σ |a|*v`, and `bias + Σ |a|`. -/
noncomputable def comb : List (Int × Vec) → Nat → Nat → (Nat → Nat → α) → α
  | [], acc, bias, f => f acc bias
  | (a, v)::l, acc, bias, f =>
    match a with
    | .ofNat a => comb l (Nat.add acc (Nat.mul a v.1)) (Nat.add bias a) f
    | .negSucc a => comb l (Nat.add acc (Nat.mul (Nat.succ a) v.2)) (Nat.add bias (Nat.succ a)) f

/-- `Σ a*v / 2^56` in every lane, rounded to nearest, plus `2^55`. -/
noncomputable def lineF {α : Type} (one mask : Nat) (l : List (Int × Vec)) (f : Nat → α) : α :=
  comb l 0 0 fun acc bias =>
    forceNat (Nat.land (Nat.shiftRight (Nat.add acc (Nat.mul (Nat.sub (2^116 + 2^111 + 2^55) (Nat.mul (2^55) bias)) one)) 56) mask) f

/-- `binom(k,l)` for `k < 5`. -/
def binoms : List (List Nat) := [[1], [1, 1], [1, 2, 1], [1, 3, 3, 1], [1, 4, 6, 4, 1]]

/-- The terms of row `k` of a doubling: `Σ_l binom(k,l)*2^(-d*(k-l))*(c, s)*(C_l, S_l)`. -/
noncomputable def termsF {α : Type} (d : Nat) (z : Int × Int) : List Nat → Nat → List (Vec × Vec) →
    (List (Int × Vec) → List (Int × Vec) → α) → α
  | b::bs, k, v::vs, f =>
    forceInt ((b*z.1) >>> (d*k)) fun c => forceInt ((b*z.2) >>> (d*k)) fun s =>
      forceInt (-s) fun s' =>
      termsF d z bs (k-1) vs fun x y => f ((c, v.1)::(s', v.2)::x) ((c, v.2)::(s, v.1)::y)
  | _, _, _, f => f [] []

/-- One doubling of all rows: `n` lanes become `2*n`. -/
noncomputable def doubleF {α : Type} (one one2 mask top d : Nat) (z : Int × Int) (vs : List (Vec × Vec)) :
    List (List Nat) → Nat → List (Vec × Vec) → (List (Vec × Vec) → α) → α
  | b::bs, k, v::rest, f =>
    termsF d z b k vs fun x y =>
      lineF one mask x fun c => lineF one mask y fun s =>
        forceNat (Nat.add v.1.1 (Nat.mul c top)) fun c => forceNat (Nat.add v.2.1 (Nat.mul s top)) fun s =>
        forceNat (Nat.sub (Nat.mul (2^56) one2) c) fun c' => forceNat (Nat.sub (Nat.mul (2^56) one2) s) fun s' =>
        doubleF one one2 mask top d z vs bs (k+1) rest fun l => f (((c, c'), (s, s'))::l)
  | _, _, _, f => f []

/-- All doublings: the rotations by `2^m*2^E` for `m = 0, 1, ...`, and `d = 14-m`. -/
noncomputable def buildF {α : Type} : List (Int × Int) → Nat → Nat → List (Vec × Vec) → (Nat → List (Vec × Vec) → α) → α
  | [], _, one, vs, f => f one vs
  | z::zs, n, one, vs, f =>
    forceNat (Nat.pow 2 (Nat.mul 118 n)) fun top => forceNat (Nat.add one (Nat.mul one top)) fun one2 =>
    forceNat (Nat.mul (2^57-1) one) fun mask =>
      doubleF one one2 mask top (zs.length) z vs binoms 0 vs fun vs => buildF zs (n+n) one2 vs f

/-- The vectors with one lane, `c = -2^14`, from `e^(i*2^14*2^E)` in units of `2^-80`. -/
noncomputable def seedF {α : Type} (z : Int × Int) (f : List (Vec × Vec) → α) : α :=
  forceNat (z.1 >>> 26 + 2^55).toNat fun c => forceNat (2^55 - z.1 >>> 26).toNat fun c' =>
  forceNat (z.2 >>> 26 + 2^55).toNat fun s => forceNat (2^55 - z.2 >>> 26).toNat fun s' =>
    f [((c, c'), (s', s)), ((c', c), (s, s')), ((c, c'), (s', s)), ((c', c), (s, s')), ((c, c'), (s', s))]

/-! ### The coefficients of a block -/

/-- Five numbers. -/
structure Five where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

noncomputable def Five.force {α : Type} (x : Five) (f : Five → α) : α :=
  forceInt x.a fun a => forceInt x.b fun b => forceInt x.c fun c => forceInt x.d fun d => forceInt x.e fun e => f ⟨a, b, c, d, e⟩

/-- Sums over the terms `t_j = d_j*v^j` of the amplitude: `Σ t_j*B_j`, for `j` of one parity and of the other. -/
noncomputable def gatherF {α : Type} (v : Nat) : List (Int × Five) → Nat → Five → Five → (Five → Five → α) → α
  | [], _, x, y, f => f x y
  | (d, B)::l, p, x, y, f =>
    forceInt ((d*p) >>> 80) fun t =>
    Five.force ⟨x.a + t*B.a, x.b + t*B.b, x.c + t*B.c, x.d + t*B.d, x.e + t*B.e⟩ fun x =>
    forceNat (Nat.shiftRight (Nat.mul p v) 80) fun p => gatherF v l p y x f

/-- `B_jk = (-4)^k*binom(-1/2-j, k)` for `k < 5`. -/
def five (j : Nat) : Five :=
  ⟨1, 2*(2*j+1), 2*(2*j+1)*(2*j+3), 4*(2*j+1)*(2*j+3)*(2*j+5)/3, 2*(2*j+1)*(2*j+3)*(2*j+5)*(2*j+7)/3⟩

/-- The terms `d_j` with their numbers `B_j`, from `j` on. -/
def rows : Nat → List Int → List (Int × Five)
  | _, [] => []
  | j, d::ds => (d, five j) :: rows (j+1) ds

noncomputable def rowsF {α : Type} : Nat → List Int → (List (Int × Five) → α) → α
  | _, [], f => f []
  | j, d::ds, f => forceInt d fun d => Five.force (five j) fun B => rowsF (j+1) ds fun l => f ((d, B)::l)

/-- `n` Newton steps for `s ≈ 2^80/√(a/2^80)`. -/
noncomputable def rootF {α : Type} (a : Nat) : Nat → Nat → (Nat → α) → α
  | 0, s, f => f s
  | n+1, s, f =>
    forceNat (Nat.shiftRight (Nat.mul s (Nat.sub (3*2^80) (Nat.shiftRight (Nat.mul (Nat.mul s s) a) 160))) 81) fun s =>
      rootF a n s f

/-- One pair `a_k`, `b_k` from the turned amplitude, in units of `2^-57`. -/
noncomputable def pairF {α : Type} (r : Nat) (z : Int × Int) (x y : Int) (f : Int → Int → α) : α :=
  forceInt ((r*(x*z.1 + y*z.2)) >>> 183) fun a => forceInt ((r*(y*z.1 - x*z.2)) >>> 183) fun b => f a b

/-- The ten coefficients. `s` is the factor `1/√(π*x)`, scaled; `one` selects `(P+Q, P-Q)` or `(Q-P, P+Q)`. -/
noncomputable def coefF {α : Type} (first : Bool) (m s : Nat) (z : Int × Int) (p q : Five) (vs : List (Vec × Vec))
    (f : List (Int × Vec) → α) : α :=
  match vs with
  | [v0, v1, v2, v3, v4] =>
    let u := fun (p q : Int) (g : Int → Int → α) => cond first (forceInt (p+q) fun x => forceInt (p-q) fun y => g x y)
      (forceInt (q-p) fun x => forceInt (p+q) fun y => g x y)
    forceNat (Nat.div (Nat.shiftLeft s 12) m) fun s1 => forceNat (Nat.div (Nat.shiftLeft s1 12) m) fun s2 =>
    forceNat (Nat.div (Nat.shiftLeft s2 12) m) fun s3 => forceNat (Nat.div (Nat.shiftLeft s3 12) m) fun s4 =>
    u p.a q.a fun x y => pairF s z x y fun a0 b0 =>
    u p.b q.b fun x y => pairF s1 z (-x) (-y) fun a1 b1 =>
    u p.c q.c fun x y => pairF s2 z x y fun a2 b2 =>
    u p.d q.d fun x y => pairF s3 z (-x) (-y) fun a3 b3 =>
    u p.e q.e fun x y => pairF s4 z x y fun a4 b4 =>
      f [(a0, v0.1), (b0, v0.2), (a1, v1.1), (b1, v1.2), (a2, v2.1), (b2, v2.2), (a3, v3.1), (b3, v3.2), (a4, v4.1), (b4, v4.2)]
  | _ => f []

/-! ### The test -/

/-- Constant vectors of one level: the lanes below `2^s` in size are tested at grid `2^g` with distance `t`. -/
structure Level where
  t1 : Nat
  g1 : Nat
  c1 : Nat

structure Small where
  s1 : Nat
  m1 : Nat

noncomputable def levelF {α : Type} (one t g : Nat) (f : Level → α) : α :=
  forceNat (Nat.mul t one) fun a => forceNat (Nat.mul (2^g-1) one) fun b =>
  forceNat (Nat.mul (2^113 + 2*t - 1) one) fun c => f ⟨a, b, c⟩

noncomputable def smallF {α : Type} (one s : Nat) (f : Small → α) : α :=
  forceNat (Nat.mul (2^s) one) fun a => forceNat (Nat.mul (2^113 - 2^(s+1)) one) fun b => f ⟨a, b⟩

/-- Bit 113 of a lane is set if the lane is within `t` of a multiple of `2^g`. -/
def bad (l : Level) (y : Nat) : Nat := Nat.sub l.c1 (Nat.land (Nat.add y l.t1) l.g1)

/-- Bit 113 of a lane is set if the value is below `2^s` in size. -/
def small (s : Small) (top y : Nat) : Nat := Nat.sub top (Nat.land (Nat.add y s.s1) s.m1)

/-- Bit 113 marks the lanes that need a closer look. -/
def flags (l1 l2 l3 : Level) (s1 s2 s3 : Small) (top y : Nat) : Nat :=
  Nat.land (Nat.lor (bad l1 y) (Nat.lor (small s3 top y)
    (Nat.lor (Nat.land (small s1 top y) (bad l2 y)) (Nat.land (small s2 top y) (bad l3 y))))) top

/-- Visit the marked lanes among `2^n`. -/
noncomputable def scan (chk : Nat → Nat → Bool) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun y f i => cond (Nat.beq f 0) true (chk i y))
    (fun n ih y f i => cond (Nat.beq f 0) true
      (forceNat (Nat.pow 2 n) fun k => forceNat (Nat.mul 118 k) fun b =>
        forceNat (Nat.shiftRight f b) fun hi => forceNat (Nat.sub f (Nat.shiftLeft hi b)) fun lo =>
        and (cond (Nat.beq lo 0) true (forceNat (Nat.sub y (Nat.shiftLeft (Nat.shiftRight y b) b)) fun y => ih y lo i))
          (cond (Nat.beq hi 0) true (forceNat (Nat.shiftRight y b) fun y => ih y hi (Nat.add i k))))) n

/-- The first `e ≤ n` with `2^e ≤ v`, from above. -/
noncomputable def topBit (v : Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n ih => cond (Nat.ble (Nat.pow 2 n) v) n ih) n

/-- The value `v` in units of `2^-111` is farther than `v*r/2^48 + a` or `b` from the midpoints of its binade. -/
noncomputable def apart (r a b v : Nat) : Bool :=
  forceNat (Nat.sub (topBit v 113) 24) fun h =>
  forceNat (Nat.add (Nat.shiftRight (Nat.mul v r) 48) a) fun t => forceNat (cond (Nat.ble t b) t b) fun t =>
  forceNat (Nat.pow 2 h) fun g =>
  forceNat (Nat.mod v (Nat.mul 2 g)) fun d => and (Nat.ble 68 h) (or (Nat.blt (Nat.add d t) g) (Nat.blt (Nat.add g t) d))

noncomputable def leaf (r a b : Nat) (deep : Nat → Bool) (m i y : Nat) : Bool :=
  or (apart r a b (cond (Nat.ble (2^113) y) (Nat.sub y (2^113)) (Nat.sub (2^113) y))) (deep (Nat.add m i))

/-! ### A chunk -/

/-- `π` in units `2^-80`, rounded down. -/
def pi80 : Nat := 3797952473636338580787993

structure Tests where
  l1 : Level
  l2 : Level
  l3 : Level
  s1 : Small
  s2 : Small
  s3 : Small
  top : Nat

noncomputable def testsF {α : Type} (one : Nat) (f : Tests → α) : α :=
  levelF one (57*2^63) 84 fun l1 => levelF one (24*2^63) 79 fun l2 => levelF one (31*2^62) 73 fun l3 =>
  smallF one 108 fun s1 => smallF one 103 fun s2 => smallF one 97 fun s3 =>
  forceNat (Nat.mul (2^113) one) fun top => f ⟨l1, l2, l3, s1, s2, s3, top⟩

/-- `n` blocks with the centers `m, m+2^15, ...`. `w` is the turn by one block, `o` is 1 or 2, `v0 = 2^80*8*2^-E`. -/
noncomputable def blocks (first : Bool) (D : List (Int × Five)) (deep : Nat → Bool) (one o v0 : Nat) (w : Int × Int)
    (vs : List (Vec × Vec)) (ts : Tests) (n : Nat) : Nat → Int × Int → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Int × Int → Nat → Bool) (fun _ _ _ => true)
    (fun _ ih m z s =>
      forceNat (Nat.shiftRight (Nat.mul (Nat.mul pi80 m) o) 23) fun a => rootF a 4 s fun s =>
      forceNat (Nat.mul (Nat.mul s s) a) fun one' =>
      and (and (Nat.ble (2^240 - 2^168) one') (Nat.ble one' (2^240 + 2^168)))
      (forceNat (Nat.div v0 m) fun v => gatherF v D (2^80) ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ fun p q =>
      coefF first m s z p q vs fun l => comb l 0 0 fun acc bias =>
      forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) one)) fun y =>
      and (scan (leaf 72 (15*2^63) (57*2^63) deep (m - 2^14)) 15 y (flags ts.l1 ts.l2 ts.l3 ts.s1 ts.s2 ts.s3 ts.top y) 0)
      (forceNat (Nat.add m (2^15)) fun m => mulF 80 z w fun z => ih m z s))) n

/-- For each `j` of the list `js`, `n` blocks: the inputs `m*2^(e-20)` with `m` from `2^23+j*2^20` on, 2^15 in each block. The amplitude is
`Σ ds_j*2^-80*(8/x)^j`, the even `j` for `P` and the odd `j` for `Q`. -/
noncomputable def chunk (first : Bool) (ds : List Int) (deep : Nat → Nat → Bool) (e : Nat) (js : List Nat) (n : Nat) : Bool :=
  squaresF e base fun z => listF 56 14 z fun low z => listF 80 10 z fun high _ =>
  match high with
  | [z14, z15, _, _, _, _, z20, z21, z22, z23] =>
    let turn := fun (b : Bool) (z x : Int × Int) (f : Int × Int → Bool) => cond b (mulF 80 z x f) (f z)
    forceInt (z14.1 >>> 24) fun c => forceInt (z14.2 >>> 24) fun s =>
    seedF z14 fun vs => buildF (low ++ [(c, s)]) 1 1 vs fun one vs => rowsF 0 ds fun D => testsF one fun ts =>
    js.all fun j => mulF 80 z23 z14 fun z => turn (Nat.testBit j 0) z z20 fun z => turn (Nat.testBit j 1) z z21 fun z =>
    turn (Nat.testBit j 2) z z22 fun z =>
    forceNat (2^23 + 2^14 + 2^20*j) fun m => forceNat (Nat.add 1 (Nat.mod (Nat.add e 1) 2)) fun o =>
    forceNat (Nat.shiftRight (2^103) e) fun v0 =>
    rootF (Nat.shiftRight (Nat.mul (Nat.mul pi80 m) o) 23) 9 (2^80*3/10) fun s =>
    blocks first D (deep e) one o v0 z15 vs ts n m z s
  | _ => false

end AsIf.BesselJ
