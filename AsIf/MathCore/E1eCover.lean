import AsIf.MathCore.E1Walk
import AsIf.MathCore.E1Zones
import AsIf.MathCore.E1Cover
import AsIf.MathCore.E1eMain
import AsIf.MathCore.E1eStart

/-! The checks that turn the runs into a statement about every input of `as_if_e1ef_cr` below `2^37`. -/

namespace AsIf.E1e
open MathCore EFT EFT.Lane Grid E1

/-- The values from which on the tolerance in units of `2^-52` holds up to 5/4, in units of 1/64. It covers the error
of `asif_e1_le_df`, the exponential and their product. -/
def lowZones : List (Nat × Nat) := [(32, 12224), (39, 7654), (60, 1984), (86, 1129), (118, 889), (157, 801), (193, 762),
  (277, 730), (408, 712), (673, 699), (1028, 692), (2093, 685)]

def isLin : Kind → Bool
  | .up => false
  | .lin _ => true

/-- The light checks of a run above 5/4: the kind, the size, the tolerance and the numbers in the list. From `2^25` on
the tolerance is that of `1/(x+1)`. -/
def lightRun (u : Run) : Bool :=
  isLin u.kind && (u.ok && (Nat.ble (u.P.g + u.P.r + 1) (149 + u.P.w) && (Nat.ble u.P.w (u.P.g + u.P.r + 100) &&
  (((gtZones.any fun z => Nat.ble (z.A*2^u.P.g) (u.b.X*2^u.P.w*64) && (Nat.ble (u.a.X*2^u.P.w*64) (z.B*2^u.P.g) &&
      Nat.ble z.T u.P.T)) || Nat.ble (2^25*2^u.P.g) (u.b.X*2^u.P.w) && Nat.ble 5 u.P.T) &&
  u.list.all fun p => Nat.ble (u.b.X*2^u.P.r) p.1 && Nat.blt p.1 (u.a.X*2^u.P.r)))))

def lightBack (u : Back) : Bool :=
  !u.own && (u.ok &&
  ((lowZones.any fun z => Nat.ble (z.1*2^u.P.g) (u.a.M*64) && Nat.ble z.2 u.P.T) &&
  u.list.all fun p => Nat.ble (u.a.M*2^u.P.r) p.s && Nat.blt p.s (u.b.M*2^u.P.r)))

/-- Every input of the table is listed. -/
def tableOk (ups : List Run) (backs : List Back) : Bool :=
  hardWords.all fun x => cond (Nat.ble x.toNat 0x3fa00000) (backs.any fun u => u.list.any fun p => Nat.beq p.x x.toNat)
    (ups.any fun u => u.list.any fun p => Nat.beq (u.base + p.1) x.toNat)

/-- All that the kernel checks about the runs. The words `0x52000000`, `0x3f000000` and `0x42ce0000` are `2^37`, 1/2 and
103. -/
structure Facts (ups : List Run) (backs : List Back) : Prop where
  up : (ups.all lightRun && (linked ups && spans 0x3fa00000 0x52000000 (ups.map fun u => (u.lo, u.hi)))) = true
  back : (backs.all lightBack && (linkedB backs && spans 0x3f000000 0x42ce0000 (backs.reverse.map fun u => (u.lo, u.hi)))) = true
  upSweep : ∀ u ∈ ups, u.sweep = true
  backSweep : ∀ u ∈ backs, u.sweep = true
  upPoints : ∀ u ∈ ups, u.points as_if_e1ef_cr = true
  backPoints : ∀ u ∈ backs, u.points as_if_e1ef_cr = true
  table : tableOk ups backs = true
  upFirst : (ups.head?.any fun u => Nat.beq u.P.U 160 && (Nat.beq (u.a.X*2^u.P.w) (2^37*2^u.P.g) &&
    (Nat.beq u.a.y yTop && Nat.beq u.a.κ 2))) = true
  backFirst : (backs.head?.any fun u => Nat.beq u.P.U 240 && (Nat.beq u.P.g 9 && (Nat.beq u.a.M 256 &&
    (Nat.beq u.a.x (xHalf*2^180) && (Nat.beq u.a.κ 0 && Nat.beq u.a.η (2^181)))))) = true

end AsIf.E1e
