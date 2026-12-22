import AsIf.MathCore.AtanSweep1
import AsIf.MathCore.AtanSweep2
import AsIf.MathCore.AtanSweep3
import AsIf.MathCore.AtanPoints1
import AsIf.MathCore.AtanPoints2
import AsIf.MathCore.AtanPoints3

/-! What the sweeps and the listed inputs of `atanf` prove together. -/

namespace AsIf.Atan
open MathCore EFT EFT.Lane Alg Grid Packed Sweep

set_option exponentiation.threshold 1100

variable {b m : Nat}

theorem runs_ok : (runs.all fun u => u.ok scale && Nat.ble (errAt u.b u.lo u.hi + 2^121) u.margin) = true := by
  decide +kernel

theorem binades_clear : ∀ b ∈ List.range' 115 39, binadeClear b = true := by
  have c {b : Nat} {l : List Nat} (h : binadeClear b = true) (t : ∀ a ∈ l, binadeClear a = true) :
      ∀ a ∈ b::l, binadeClear a = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c clear115 <|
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
    c clear152 <|
    c clear153 <|
    fun _ h => absurd h List.not_mem_nil

/-- Runs that follow each other from `a` to `2^24`. -/
def chain : List Run → Nat → Bool
  | [], a => Nat.beq a (2^24)
  | u::l, a => Nat.beq u.lo a && chain l u.hi

theorem chain_spec {l : List Run} {a : Nat} (h : chain l a = true) (lo : a ≤ m) (hi : m < 2^24) :
    ∃ u ∈ l, u.lo ≤ m ∧ m < u.hi := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons u l ih =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < u.hi
    · exact ⟨u, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

theorem runs_cover : ((List.range' 115 39).all fun b =>
    chain (runs.filter fun u => Nat.beq u.b b) (2^23)) = true := by decide +kernel

theorem run_of (hb : 115 ≤ b) (hb' : b < 154) (lo : 2^23 ≤ m) (hi : m < 2^24) :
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
  hard24, hard25, hard26, hard27, hard28, hard29, hard30, hard31, hard32, hard33, hard34]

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
    c run32 <|
    c run33 <|
    c run34 <|
    fun _ h => absurd h List.not_mem_nil

/-- The exact result of a listed input is far enough from the midpoints. -/
def pointFar (u : Run) (m : Nat) : Bool :=
  Nat.ble (errAt u.b m (m+1) + 2^121) (Cauchy.gap (exact scale u.b m) (2^(200-u.h)))

/-- The table of the C function: its inputs and results. -/
def table : List (Nat × Nat) := ASIF_HARD_ATAN.map fun l => ((at1 l 0#32).toNat, (at1 l 1#32).toNat)

def codeOf (b m : Nat) : Nat := b*2^23 + (m-2^23)

theorem points_ok : (runs.all fun u => u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) || pointFar u m ||
    (table.map Prod.fst).contains (codeOf u.b m) || hard.any fun l => l.contains (codeOf u.b m)) = true := by
  decide +kernel

theorem table_ok : (table.all fun p => inside p.2 (exactAt scale p.1) && Nat.ble 0x39800000 p.1 &&
    Nat.blt p.1 0x4d000000) = true := by
  decide +kernel

end AsIf.Atan
