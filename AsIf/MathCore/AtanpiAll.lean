import AsIf.MathCore.AtanpiSweep1
import AsIf.MathCore.AtanpiSweep2
import AsIf.MathCore.AtanpiSweep3
import AsIf.MathCore.AtanpiSweep4
import AsIf.MathCore.AtanpiPoints1
import AsIf.MathCore.AtanpiPoints2
import AsIf.MathCore.AtanpiPoints3
import AsIf.MathCore.AtanAll

/-! What the sweeps and the listed inputs of `atanpif` prove together. -/

namespace AsIf.Atanpi
open MathCore EFT EFT.Lane Alg Grid Packed Sweep
open Atan (Run exact exactAt inside chain chain_spec codeOf)

set_option exponentiation.threshold 1100

variable {b m : Nat}

/-- A bound for the error of the double word that `atanpif` rounds, on significands from `lo` up to
`hi`, in units of `2^-200`. -/
def errAt (b lo hi : Nat) : Nat :=
  cond (Nat.blt b 123) (18*hi*2^(b+1)) (cond (Nat.blt b 127) (4*2^151 + 11*hi*2^(b+1))
    (cond (Nat.blt b 132) (4*2^151 + 27*2^301/(2^b*lo) + 1) (33*2^301/(2^b*lo) + 1)))

theorem runs_ok : (runs.all fun u => u.ok invPi && Nat.ble (errAt u.b u.lo u.hi + 2^121) u.margin) = true := by
  decide +kernel

theorem binades_clear : ∀ b ∈ List.range' 102 50, binadeClear b = true := by
  have c {b : Nat} {l : List Nat} (h : binadeClear b = true) (t : ∀ a ∈ l, binadeClear a = true) :
      ∀ a ∈ b::l, binadeClear a = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c clear102 <|
    c clear103 <|
    c clear104 <|
    c clear105 <|
    c clear106 <|
    c clear107 <|
    c clear108 <|
    c clear109 <|
    c clear110 <|
    c clear111 <|
    c clear112 <|
    c clear113 <|
    c clear114 <|
    c clear115 <|
    c clear116 <|
    c clear117 <|
    c clear118 <|
    c clear119 <|
    c clear120 <|
    c clear121 <|
    c clear122 <|
    c clear123 <|
    c clear124 <|
    c clear125 <|
    c clear126 <|
    c clear127 <|
    c clear128 <|
    c clear129 <|
    c clear130 <|
    c clear131 <|
    c clear132 <|
    c clear133 <|
    c clear134 <|
    c clear135 <|
    c clear136 <|
    c clear137 <|
    c clear138 <|
    c clear139 <|
    c clear140 <|
    c clear141 <|
    c clear142 <|
    c clear143 <|
    c clear144 <|
    c clear145 <|
    c clear146 <|
    c clear147 <|
    c clear148 <|
    c clear149 <|
    c clear150 <|
    c clear151 <|
    fun _ h => absurd h List.not_mem_nil

theorem runs_cover : ((List.range' 102 50).all fun b =>
    chain (runs.filter fun u => Nat.beq u.b b) (2^23)) = true := by decide +kernel

theorem run_of (hb : 102 ≤ b) (hb' : b < 152) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    ∃ u ∈ runs, u.b = b ∧ u.lo ≤ m ∧ m < u.hi := by
  have c := List.all_eq_true.mp runs_cover b (List.mem_range'_1.mpr (by omega))
  obtain ⟨u, mem, r⟩ := chain_spec c lo hi
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨u, mem, Nat.beq_eq.mp e, r⟩

/-! ### The listed inputs -/

/-- The inputs for which the kernel runs the arithmetic. -/
def hard : List (List Nat) := [
  hard0, hard1, hard2, hard3, hard4, hard5, hard6, hard7, hard8, hard9, hard10, hard11, hard12,
  hard13, hard14, hard15, hard16, hard17, hard18, hard19, hard20, hard21, hard22, hard23,
  hard24, hard25, hard26, hard27, hard28, hard29, hard30, hard31]

theorem hard_ok : ∀ l ∈ hard, l.all runOk = true := by
  have c {a : List Nat} {l : List (List Nat)} (h : a.all runOk = true) (t : ∀ x ∈ l, x.all runOk = true) :
      ∀ x ∈ a::l, x.all runOk = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c run0 <|
    c run1 <|
    c run2 <|
    c run3 <|
    c run4 <|
    c run5 <|
    c run6 <|
    c run7 <|
    c run8 <|
    c run9 <|
    c run10 <|
    c run11 <|
    c run12 <|
    c run13 <|
    c run14 <|
    c run15 <|
    c run16 <|
    c run17 <|
    c run18 <|
    c run19 <|
    c run20 <|
    c run21 <|
    c run22 <|
    c run23 <|
    c run24 <|
    c run25 <|
    c run26 <|
    c run27 <|
    c run28 <|
    c run29 <|
    c run30 <|
    c run31 <|
    fun _ h => absurd h List.not_mem_nil

/-- The exact result of a listed input is far enough from the midpoints. -/
def pointFar (u : Run) (m : Nat) : Bool :=
  Nat.ble (errAt u.b m (m+1) + 2^121) (Cauchy.gap (exact invPi u.b m) (2^(200-u.h)))

/-- The table of the C function: its inputs and results. -/
def table : List (Nat × Nat) := ASIF_HARD_ATANPI.map fun l => ((at1 l 0#32).toNat, (at1 l 1#32).toNat)

theorem points_ok : (runs.all fun u => u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) || pointFar u m ||
    (table.map Prod.fst).contains (codeOf u.b m) || hard.any fun l => l.contains (codeOf u.b m)) = true := by
  decide +kernel

theorem table_ok : (table.all fun p => inside p.2 (exactAt invPi p.1) && Nat.ble 0x33000000 p.1 &&
    Nat.blt p.1 0x4c000000) = true := by
  decide +kernel

end AsIf.Atanpi
