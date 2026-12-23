import AsIf.MathCore.E1Walk
import AsIf.MathCore.E1Zones
import AsIf.MathCore.E1Main
import AsIf.MathCore.E1Start

/-! The checks that turn the runs into a statement about every input of `as_if_e1f_cr`. -/

namespace AsIf.E1
open MathCore EFT EFT.Lane Grid

/-- The word of the input number `n` is `base + n`. -/
def Run.base (u : Run) : Nat := (149 + u.P.w - (u.P.g + u.P.r))*2^23
def Run.lo (u : Run) : Nat := u.base + u.b.X*2^u.P.r
def Run.hi (u : Run) : Nat := u.base + u.a.X*2^u.P.r

/-- The midpoint number `s` lies above the word `base + s`. -/
def Back.base (u : Back) : Nat := (149 - (u.P.g + u.P.r))*2^23
def Back.lo (u : Back) : Nat := u.base + u.a.M*2^u.P.r
def Back.hi (u : Back) : Nat := u.base + u.b.M*2^u.P.r

/-- Consecutive ranges, from the last one upwards, that cover `lo` to `hi`. -/
def spans (lo : Nat) : Nat → List (Nat × Nat) → Bool
  | hi, [] => Nat.ble hi lo
  | hi, r::l => Nat.beq r.2 hi && spans lo r.1 l

theorem spans_sound {lo hi : Nat} {l : List (Nat × Nat)} (h : spans lo hi l = true) {c : Nat} (h1 : lo ≤ c) (h2 : c < hi) :
    ∃ r ∈ l, r.1 ≤ c ∧ c < r.2 := by
  induction l generalizing hi with
  | nil => simp only [spans, Nat.ble_eq] at h; omega
  | cons r l ih =>
    simp only [spans, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨e, h⟩ := h
    by_cases t : r.1 ≤ c
    · exact ⟨r, List.mem_cons_self, t, by omega⟩
    · obtain ⟨q, hq, a⟩ := ih h (by omega)
      exact ⟨q, List.mem_cons_of_mem _ hq, a⟩

/-- The values from which on the tolerance in units of `2^-52` holds for `asif_e1_le_df`, in units of 1/64. -/
def lowZones : List (Nat × Nat) := [(9, 11680), (16, 6360), (36, 1512), (68, 660), (128, 386), (256, 273), (512, 242),
  (1024, 229), (2048, 222), (4096, 219)]

/-- The light checks of a run for `e1f`: the kind, the size, the tolerance and the numbers in the list. -/
def Run.light (u : Run) : Bool :=
  (u.kind == .up) && (u.ok && (Nat.beq u.P.w 0 && (Nat.ble (u.P.g + u.P.r + 1) 149 &&
  ((highZones.any fun z => Nat.ble (z.A*2^u.P.g) (u.b.X*64) && (Nat.ble (u.a.X*64) (z.B*2^u.P.g) && Nat.ble z.T u.P.T)) &&
  u.list.all fun p => Nat.ble (u.b.X*2^u.P.r) p.1 && Nat.blt p.1 (u.a.X*2^u.P.r)))))

def Back.light (u : Back) : Bool :=
  u.own && (u.ok &&
  ((lowZones.any fun z => Nat.ble (z.1*2^u.P.g) (u.a.M*64) && Nat.ble z.2 u.P.T) &&
  u.list.all fun p => Nat.ble (u.a.M*2^u.P.r) p.s && Nat.blt p.s (u.b.M*2^u.P.r)))

/-- The function has the listed results. -/
def Run.points (f : W → W) (u : Run) : Bool := u.list.all fun p => Nat.beq (f (BitVec.ofNat 32 (u.base + p.1))).toNat p.2
def Back.points (f : W → W) (u : Back) : Bool :=
  u.list.all fun p => cond (Nat.beq p.x 0) true (Nat.beq (f (BitVec.ofNat 32 p.x)).toNat p.w)

/-- Every input of the table is listed. -/
def tableOk (ups : List Run) (backs : List Back) : Bool :=
  hardWords.all fun x => cond (Nat.ble x.toNat 0x3fa00000) (backs.any fun u => u.list.any fun p => Nat.beq p.x x.toNat)
    (ups.any fun u => u.list.any fun p => Nat.beq (u.base + p.1) x.toNat)

/-- All that the kernel checks about the runs. The words `0x3e100000` and `0x42ce0000` are 9/64 and 103. -/
structure Facts (ups : List Run) (backs : List Back) : Prop where
  up : (ups.all Run.light && (linked ups && spans 0x3fa00000 0x42c80000 (ups.map fun u => (u.lo, u.hi)))) = true
  back : (backs.all Back.light && (linkedB backs && spans 0x3e100000 0x42ce0000 (backs.reverse.map fun u => (u.lo, u.hi)))) = true
  upSweep : ∀ u ∈ ups, u.sweep = true
  backSweep : ∀ u ∈ backs, u.sweep = true
  upPoints : ∀ u ∈ ups, u.points as_if_e1f_cr = true
  backPoints : ∀ u ∈ backs, u.points as_if_e1f_cr = true
  table : tableOk ups backs = true
  upFirst : (ups.head?.any fun u => Nat.beq u.P.U 330 && (Nat.beq u.P.g 3 && (Nat.beq u.a.X 800 && (Nat.beq u.a.f f100 &&
    (Nat.beq u.a.y y100 && Nat.beq u.a.κ 128))))) = true
  backFirst : (backs.head?.any fun u => Nat.beq u.P.U 240 && (Nat.beq u.P.g 11 && (Nat.beq u.a.M 288 &&
    (Nat.beq u.a.x (xe*2^180) && (Nat.beq u.a.e ee && (Nat.beq u.a.κ (2^178) && Nat.beq u.a.η (2^181))))))) = true

end AsIf.E1
