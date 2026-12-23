import AsIf.MathCore.TrigRun
import AsIf.MathCore.TrigCis

/-!
Where a piece of the sweep lies: lane `i` of row `k` is the input `(m0 + i*step + k*d)*2^(e-330)`.
The check verifies the constants of the piece and the bounds that `piece_far` needs.
-/

namespace AsIf.Trig

/-- `nz`, `nw` and `nws` are the turns taken off the angles of `z`, `w` and the doubling steps. -/
structure Layout where
  e : Nat
  m0 : Nat
  step : Nat
  d : Nat
  nz : Nat
  nw : Nat
  nws : List Nat

/-- The doubling steps: the head turns by `2^(length of the tail)*step`. -/
def stepsOk (e step : Nat) : List (Int × Int) → List Nat → Bool
  | [], [] => true
  | w :: ws, n :: ns => cisOk (step * 2^ws.length * 2^e) n w.1 w.2 && stepsOk e step ws ns
  | _, _ => false

/-- The size of the angle `A/2^330` after `N` turns, in units of `2^-330`. -/
def turnSize (A N : Nat) : Nat := cond (Nat.blt A (2*N*pi330)) (2*N*pi330 - A) (A - 2*N*pi330)

/-- The constants are right; the drift of `n` rows and the lane error fit in `Δ` and `E`. -/
def layoutOk (L : Layout) (p : Piece) (Δ E : Nat) : Bool :=
  cisOk (L.m0 * 2^L.e) L.nz p.z.1 p.z.2 && stepsOk L.e L.step p.ws L.nws &&
    cisOk (L.d * 2^L.e) L.nw p.w.1 p.w.2 &&
    Nat.ble (E + p.n * (turnSize (L.d * 2^L.e) L.nw / 2^250 + 2)) Δ &&
    Nat.ble (3 + 6 * (p.ws.length + p.n)) (2 * E) && Nat.ble E (2^20)

end AsIf.Trig
