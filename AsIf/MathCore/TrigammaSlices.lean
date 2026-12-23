import AsIf.MathCore.TrigammaTiles
import AsIf.MathCore.LgammaLanes

/-!
`Lgamma.lanes` for a part of the fractions. The smooth function has a model for this part only, with few coefficients, and the tiles
have the lower powers of `TrigammaTiles.lean`.
-/

namespace AsIf.Trigamma
open Packed Poly Sweep Stirling EFT.Lane
open Digamma
open Cell (forceInts)
open Lgamma (Gen)

variable (z : Plane)

/-- The function with one model for the `2^L` fractions from `c` on. -/
noncomputable def smoothS (D : Gen) (c L : Nat) (f : Row → Bool) : Bool := forceNat (2^z.g) fun N => forceNat (2^L/2) fun H => forceNat (c+H) fun A =>
  Nat.blt 0 A && D N H A fun m => lineF z.J (L-1) m.c fun p => forceNat (m.e*2^z.J) fun e => z.rowF p.length (2^L) 1 e p f

/-- `m` blocks of `2^b` fractions from `c+o` on, with `K` coefficients for the sum of `C` and the smooth function `T`. -/
noncomputable def cols1S (C : Gen) (K c L : Nat) (T : Row) (b : Nat) : Nat → Nat → List Col → (Nat → List Col → Bool) → Bool
  | 0, o, r, f => f o r
  | m+1, o, r, f => forceNat (2^b/2) fun H => forceNat (c+o) fun x => forceNat (x+H) fun R => forceNat (2^z.g) fun N => forceNat (o+2^b) fun o' =>
    Nat.ble o' (2^L) && Nat.blt 0 R && C N H R fun a => lineF z.J (b-1) a.c fun q => forceNat (a.e*2^z.J + T.e) fun e =>
    z.shifted T o fun s => addI q s fun q => forceNat (2^b-1) fun B => forceNat (e + B^K*size B (q.drop K)) fun e =>
    forceInts (q.take K) fun q => modF (2^z.W) q fun u => forceNat (B*size B q.tail + e) fun v =>
    Nat.ble q.length z.d && cols1S C K c L T b m o' (⟨b, x, q, u, v, e⟩::r) f

/-- `(b, m)` stands for `m` blocks of `2^b` fractions. The blocks end at `c1`. -/
noncomputable def colsS (C : Gen) (K c L c1 : Nat) (T : Row) : List (Nat × Nat) → Nat → List Col → (List Col → Bool) → Bool
  | [], o, r, f => Nat.beq (c+o) c1 && Nat.ble c1 (2^z.g) && f r
  | (b, m)::l, o, r, f => cols1S z C K c L T b m o r fun o r => colsS C K c L c1 T l o r f

/-- `Lgamma.rows` with at most `dX` coefficients for the integers. -/
noncomputable def rowsS (dX : Nat) (tabs : List Tab) (hard : List Nat) (cs : List Col) (S : Gen) (Kt Y a m stop : Nat) : Marks → Nat → Bool
  | [], i => Nat.beq i stop
  | ex::l, i => forceNat (2^z.g) (fun N => forceNat (2^(a+z.g-1)) fun H => forceNat ((m+i*2^a)*N + H) fun A =>
      Nat.blt 0 A && S N H A fun u => lineF z.J (a+z.g-1) u.c fun p => forceNat (u.e*2^z.J) fun e =>
      z.rowF Kt (2^a*N) Y e p fun r => Nat.ble r.K dX && forceNat (i*2^a*N) fun s =>
      forceList (hard ++ ex.2.map fun h => h.1) (fun skip => rowT z dX tabs skip a s p r cs 0 ex.1) && z.hits p e a s cs ex.2) &&
    forceNat (i+1) fun i => rowsS dX tabs hard cs S Kt Y a m stop l i

/-- The numbers `m + y/2^g` for `start*2^a ≤ y/2^g < stop*2^a` with fractions from `c/2^g` to `c1/2^g`, `c1 ≤ c+2^L`: tables for the
listed sizes with `b ≤ k`, and blocks of fractions `cs`. `D` is smooth, `C` may have poles at 0 and 1. `hard` and the hits of `cuts`
list the numbers `y` that the tiles leave out. `K` coefficients for the fractions, `Kt` for a tile with places up to `Y`. -/
noncomputable def slices (C D S : Gen) (dX k K Kt Y a m c L c1 : Nat) (sizes cs : List (Nat × Nat)) (hard : List Nat) (cuts : Marks)
    (start stop : Nat) : Bool :=
  Nat.blt 0 z.g && Nat.ble dX z.d && smoothS z D c L fun T => specsF z.w z.d k fun X => tabsT z dX k X sizes fun ts =>
  colsS z C K c L c1 T cs 0 [] fun cs =>
  forceNat (2^z.g) (fun N => cs.all fun u => Nat.ble (last N a u.b) Y) && rowsS z dX ts hard cs S Kt Y a m stop cuts start

end AsIf.Trigamma
