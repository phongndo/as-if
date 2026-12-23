import AsIf.MathCore.E1GtTable

/-! Ranges of inputs above 5/4 with the tolerance that the continued fraction needs there. -/

namespace AsIf.E1

/-- Every row that meets `[A, B)` has a tolerance of at most `T`, and the rows reach `B`. -/
def spanOk (A B T : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | p::l => match l with
    | [] => Nat.ble B p.1
    | q::_ => (Nat.ble p.2.2 T || (Nat.ble B p.1 || Nat.ble q.1 A)) && spanOk A B T l

def startOk (A : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | p::_ => Nat.ble p.1 A

/-- A range from `A/64` to `B/64`, with the number `n` of levels of the fraction and the tolerance `T*2^-52`. -/
structure Zone where
  A : Nat
  B : Nat
  n : Nat
  T : Nat

def rowsOf (n : Nat) : List (Nat × Nat × Nat) :=
  cond (Nat.beq n 52) rows52 (cond (Nat.beq n 32) rows32 (cond (Nat.beq n 18) rows18 rows10))

def gtZones : List Zone := [⟨80, 84, 52, 3479⟩, ⟨84, 92, 52, 2083⟩, ⟨92, 104, 52, 861⟩, ⟨104, 128, 52, 327⟩,
  ⟨128, 160, 52, 138⟩, ⟨160, 176, 32, 337⟩, ⟨176, 208, 32, 162⟩, ⟨208, 384, 32, 111⟩, ⟨384, 1024, 18, 130⟩,
  ⟨1024, 2^31, 10, 118⟩]

/-- The range lies in the branch with `n` levels. -/
def Zone.branch (z : Zone) : Bool :=
  (Nat.beq z.n 52 && (Nat.ble 80 z.A && Nat.ble z.B 160)) || ((Nat.beq z.n 32 && (Nat.ble 160 z.A && Nat.ble z.B 384)) ||
  ((Nat.beq z.n 18 && (Nat.ble 384 z.A && Nat.ble z.B 1024)) || (Nat.beq z.n 10 && Nat.ble 1024 z.A)))

theorem gtZones_ok : (gtZones.all fun z => z.branch && (startOk z.A (rowsOf z.n) && spanOk z.A z.B z.T (rowsOf z.n))) = true := by
  decide +kernel

/-- Ranges for `e1f`, from `A/64` to `B/64`, with an exponent `n` such that the inputs are at most `2^n`. The tolerance
covers the fraction, the exponential, their product and the rounding to a subnormal place. -/
def highZones : List Zone := [⟨80, 84, 1, 4023⟩, ⟨84, 92, 1, 2627⟩, ⟨92, 104, 1, 1405⟩, ⟨104, 128, 1, 871⟩,
  ⟨128, 160, 2, 842⟩, ⟨160, 176, 2, 1041⟩, ⟨176, 208, 2, 866⟩, ⟨208, 256, 2, 815⟩, ⟨256, 512, 3, 1154⟩,
  ⟨512, 1024, 4, 1794⟩, ⟨1024, 2048, 5, 3062⟩, ⟨2048, 4096, 6, 5622⟩, ⟨4096, 6400, 7, 10742⟩]

theorem highZones_ok : (highZones.all fun h => Nat.ble 80 h.A && (Nat.ble h.B (64*2^h.n) && (Nat.ble h.n 7 &&
    gtZones.all fun z => Nat.ble z.B h.A || (Nat.ble h.B z.A ||
      Nat.ble (z.T + 384 + 80*2^h.n) h.T)))) = true := by decide +kernel

end AsIf.E1
