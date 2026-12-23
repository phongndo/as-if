import AsIf.MathCore.DigammaPlane

/-!
Sweeps for functions `C r + D r + S (m+r)` of an integer `m` and a fraction `r`, and for functions of one number, on the tiles of
`AsIf/MathCore/DigammaPlane.lean`. The Taylor models of `C`, `D` and `S` are parameters.
-/

namespace AsIf.Lgamma
open Packed Poly Sweep Stirling EFT.Lane
open Digamma
open Cell (forceInts)

/-- A generator of models: `G N H A` passes on a model of a function at `(A+H*v)/N` for `|v| ≤ 1`, or it fails. -/
abbrev Gen := Nat → Nat → Nat → (Model → Bool) → Bool

variable (z : Plane)

/-- A function with one model for all fractions. -/
noncomputable def smooth (D : Gen) (f : Row → Bool) : Bool := forceNat (2^z.g) fun N => forceNat (2^(z.g-1)) fun H => D N H H fun m =>
  lineF z.J (z.g-1) m.c fun p => forceNat (m.e*2^z.J) fun e => z.rowF p.length N 1 e p f

/-- `m` blocks of `2^b` fractions from `c/2^g` on, with `K` coefficients for the sum of `C` and the smooth function `T`. -/
noncomputable def cols1 (C : Gen) (K : Nat) (T : Row) (b : Nat) : Nat → Nat → List Col → (Nat → List Col → Bool) → Bool
  | 0, c, r, f => f c r
  | m+1, c, r, f => forceNat (2^b/2) fun H => forceNat (c+H) fun R => forceNat (2^z.g) fun N => forceNat (c+2^b) fun c' =>
    Nat.ble c' N && Nat.blt 0 R && C N H R fun a => lineF z.J (b-1) a.c fun q => forceNat (a.e*2^z.J + T.e) fun e =>
    z.shifted T c fun s => addI q s fun q => forceNat (2^b-1) fun B => forceNat (e + B^K*size B (q.drop K)) fun e =>
    forceInts (q.take K) fun q => modF (2^z.W) q fun u => forceNat (B*size B q.tail + e) fun v =>
    Nat.ble q.length z.d && cols1 C K T b m c' (⟨b, c, q, u, v, e⟩::r) f

/-- `(b, m)` stands for `m` blocks of `2^b` fractions. The blocks end at 1. -/
noncomputable def cols (C : Gen) (K : Nat) (T : Row) : List (Nat × Nat) → Nat → List Col → (List Col → Bool) → Bool
  | [], c, r, f => Nat.beq c (2^z.g) && f r
  | (b, m)::l, c, r, f => cols1 z C K T b m c r fun c r => cols C K T l c r f

/-- The blocks of `2^a` integers from `m + i*2^a` on, up to number `stop`. `Kt` coefficients for a tile with places up to `Y`. -/
noncomputable def rows (tabs : List Tab) (hard : List Nat) (cs : List Col) (S : Gen) (Kt Y a m stop : Nat) : Marks → Nat → Bool
  | [], i => Nat.beq i stop
  | ex::l, i => forceNat (2^z.g) (fun N => forceNat (2^(a+z.g-1)) fun H => forceNat ((m+i*2^a)*N + H) fun A =>
      Nat.blt 0 A && S N H A fun u => lineF z.J (a+z.g-1) u.c fun p => forceNat (u.e*2^z.J) fun e =>
      z.rowF Kt (2^a*N) Y e p fun r => Nat.ble r.K z.d && forceNat (i*2^a*N) fun s =>
      forceList (hard ++ ex.2.map fun h => h.1) (fun skip => z.row tabs skip a s p r cs 0 ex.1) && z.hits p e a s cs ex.2) &&
    forceNat (i+1) fun i => rows tabs hard cs S Kt Y a m stop l i

/-- The numbers `m + y/2^g` for `start*2^a ≤ y/2^g < stop*2^a` with fractions from `c/2^g` on: tables for the listed sizes with
`b ≤ k`, and blocks of fractions `cs`. `D` is smooth, `C` may have poles at 0 and 1. `hard` and the hits of `cuts` list the
numbers `y` that the tiles leave out. `K` coefficients for the fractions, `Kt` for a tile with places up to `Y`. -/
noncomputable def lanes (C D S : Gen) (k K Kt Y a m c : Nat) (sizes cs : List (Nat × Nat)) (hard : List Nat) (cuts : Marks)
    (start stop : Nat) : Bool :=
  Nat.blt 0 z.g && smooth z D fun T => specsF z.w z.d k fun X => z.tabs k X sizes fun ts =>
  cols z C K T cs c [] fun cs =>
  forceNat (2^z.g) (fun N => cs.all fun u => Nat.ble (last N a u.b) Y) && rows z ts hard cs S Kt Y a m stop cuts start

/-- The part `[i*2^u, (i+1)*2^u)` of the numbers `(M+x)*s/N`, in tiles of `2^b` numbers. -/
noncomputable def part (ts : List Tab) (cs : List Col) (hard : List Nat) (S : Gen) (Kt N s M u b : Nat)
    (ex : List (Nat × Tree) × List (Nat × Nat × Nat)) (i : Nat) : Bool :=
  forceNat (2^(u-1)*s) fun H => forceNat ((M + i*2^u + 2^(u-1))*s) fun A =>
  S N H A fun m => lineF z.J (u-1) m.c fun p => forceNat (m.e*2^z.J) fun e =>
  z.rowF Kt (2^u) (2^b) e p fun r => Nat.ble r.K z.d && forceNat (i*2^u) fun s =>
  forceList (hard ++ ex.2.map fun h => h.1) (fun skip => z.row ts skip 0 s p r cs 0 ex.1) && z.hits p e 0 s cs ex.2

noncomputable def parts (ts : List Tab) (cs : List Col) (hard : List Nat) (S : Gen) (Kt N s M u b stop : Nat) :
    Marks → Nat → Bool
  | [], i => Nat.beq i stop
  | ex::l, i => part z ts cs hard S Kt N s M u b ex i && forceNat (i+1) fun i => parts ts cs hard S Kt N s M u b stop l i

/-- The parts `start ≤ i < stop` of the numbers `(M+x)*s/N`. -/
noncomputable def strip (S : Gen) (Kt N s M u b top : Nat) (sizes : List (Nat × Nat)) (hard : List Nat) (cuts : Marks)
    (start stop : Nat) : Bool :=
  Nat.ble b u && Nat.blt 0 u && Nat.blt 0 N && Nat.blt 0 s && specsF z.w z.d top fun T => z.tabs top T sizes fun ts =>
  blocksF b (2^(u-b)) 0 [] fun cs => parts z ts cs hard S Kt N s M u b stop cuts start

end AsIf.Lgamma
