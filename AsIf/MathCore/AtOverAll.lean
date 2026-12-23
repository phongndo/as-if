import AsIf.MathCore.AtOverSweep1
import AsIf.MathCore.AtOverSweep2
import AsIf.MathCore.AtOverSweep3
import AsIf.MathCore.AtOverSweep4
import AsIf.MathCore.AtOverSweep5
import AsIf.MathCore.AtOverPoints1
import AsIf.MathCore.AtOverPoints2
import AsIf.MathCore.AtOverPoints3

/-! What the sweeps and the listed inputs of `atan_over_xf` prove together. -/

namespace AsIf.AtOver
open MathCore EFT EFT.Lane Alg Grid Packed Sweep

set_option exponentiation.threshold 1100

variable {b m : Nat}

/-- The error of the pair for the exponent field `b` and significands from `m`, times `2^(b-127)` above 1,
in units of `2^-200`. -/
def errAt (b m : Nat) : Nat :=
  cond (Nat.ble b 123) (19*2^151) <| cond (Nat.ble b 126) (35*2^151 + 11*2^(301-b)/m + 1) <|
  cond (Nat.ble b 151) (67*2^174/m + 60*2^(324-b)/(m*m) + 2) (27*2^174/m + 1)
/-- The same with the distance from the arctangent to `π/2`, for `x ≥ 2^41`. -/
def errTop (m : Nat) : Nat := 27*2^174/m + 2^182/m + 2

/-- The results of a run lie in the binade of its midpoints. -/
def Run.above (u : Run) (s : Nat) : Bool := Nat.ble (2^24*2^(200-u.h) + s) (u.exact (u.hi-1))
def Run.below (u : Run) (s : Nat) : Bool := Nat.ble (u.exact u.lo + s) (2^25*2^(200-u.h))

theorem runs_ok : (runs.all fun u => u.ok && !u.inf && Nat.ble (errAt u.b u.lo + 2^121) u.margin &&
    u.above (2^101) && u.below (2^101)) = true := by
  decide +kernel
theorem tops_ok : (tops.all fun u => u.ok && u.inf && Nat.ble (errTop u.lo + 2^121) u.margin &&
    u.above (2^160) && u.below (2^160)) = true := by
  decide +kernel
theorem lows_ok : ((low253 ++ low254).all fun u => u.ok && u.inf && Nat.ble (errTop u.lo + 2^121) u.margin &&
    u.below (2^160)) = true := by
  decide +kernel

/-- The runs for the exponent fields from 168. -/
def topsOf (b : Nat) : List Run :=
  cond (Nat.ble b 252) tops (cond (Nat.ble b 253) (tops.filter (fun u => Nat.beq u.h 24) ++ low253) low254)

theorem tops_h : (tops.all fun u => Nat.ble u.h 25) = true ∧ (low253.all fun u => Nat.beq u.h 24) = true ∧
    (low254.all fun u => Nat.beq u.h 23) = true := by decide +kernel

theorem binades_clear : ∀ b ∈ List.range' 114 54, binadeClear b = true := by
  have c {b : Nat} {l : List Nat} (h : binadeClear b = true) (t : ∀ a ∈ l, binadeClear a = true) :
      ∀ a ∈ b::l, binadeClear a = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c clear114 <|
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
    c clear152 <|
    c clear153 <|
    c clear154 <|
    c clear155 <|
    c clear156 <|
    c clear157 <|
    c clear158 <|
    c clear159 <|
    c clear160 <|
    c clear161 <|
    c clear162 <|
    c clear163 <|
    c clear164 <|
    c clear165 <|
    c clear166 <|
    c clear167 <|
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

theorem runs_cover : ((List.range' 114 54).all fun b =>
    chain (runs.filter fun u => Nat.beq u.b b) (2^23)) = true := by decide +kernel
theorem tops_cover : (chain tops (2^23) && chain (tops.filter (fun u => Nat.beq u.h 24) ++ low253) (2^23) &&
    chain low254 (2^23)) = true := by decide +kernel

theorem run_of (hb : 114 ≤ b) (hb' : b < 168) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    ∃ u ∈ runs, u.b = b ∧ u.lo ≤ m ∧ m < u.hi := by
  have c := List.all_eq_true.mp runs_cover b (List.mem_range'_1.mpr (by omega))
  obtain ⟨u, mem, r⟩ := chain_spec c lo hi
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨u, mem, Nat.beq_eq.mp e, r⟩

/-- What the real numbers need to know about a run for `x ≥ 2^41`. -/
structure Top (u : Run) (b : Nat) : Prop where
  clear : u.clear (moments (28+6*u.k) u.k) = true
  ok : u.ok = true
  inf : u.inf = true
  room : errTop u.lo + 2^121 ≤ u.margin
  below : u.below (2^160) = true
  fine : u.h + (b-127) ≤ 150
  kind : (u ∈ tops ∧ u.above (2^160) = true) ∨ (u ∈ low253 ++ low254 ∧ u.h + (b-127) = 150)

theorem top_of (hb : b < 255) (lo : 2^23 ≤ m) (hi : m < 2^24) : ∃ u, Top u b ∧ u.lo ≤ m ∧ m < u.hi := by
  have c := tops_cover
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  have T {u : Run} (hu : u ∈ tops) (f : u.h + (b-127) ≤ 150) : Top u b := by
    have ok := List.all_eq_true.mp tops_ok u hu
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact ⟨tops_clear u hu, ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.2, f, .inl ⟨hu, ok.1.2⟩⟩
  have L {u : Run} (hu : u ∈ low253 ++ low254) (f : u.h + (b-127) = 150) : Top u b := by
    have ok := List.all_eq_true.mp lows_ok u hu
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at ok
    exact ⟨lows_clear u hu, ok.1.1.1, ok.1.1.2, ok.1.2, ok.2, Nat.le_of_eq f, .inr ⟨hu, f⟩⟩
  rcases Nat.lt_or_ge b 253 with h | h
  · obtain ⟨u, mem, r⟩ := chain_spec c.1.1 lo hi
    have := Nat.ble_eq.mp (List.all_eq_true.mp tops_h.1 u mem)
    exact ⟨u, T mem (by omega), r⟩
  rcases Nat.lt_or_ge b 254 with h' | h'
  · obtain ⟨u, mem, r⟩ := chain_spec c.1.2 lo hi
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨mem, e⟩ := List.mem_filter.mp mem
      have := Nat.beq_eq.mp e
      exact ⟨u, T mem (by omega), r⟩
    · have := Nat.beq_eq.mp (List.all_eq_true.mp tops_h.2.1 u mem)
      exact ⟨u, L (List.mem_append_left _ mem) (by omega), r⟩
  · obtain ⟨u, mem, r⟩ := chain_spec c.2 lo hi
    have := Nat.beq_eq.mp (List.all_eq_true.mp tops_h.2.2 u mem)
    exact ⟨u, L (List.mem_append_right _ mem) (by omega), r⟩

/-! ### The listed inputs -/

/-- The inputs for which the kernel runs the arithmetic. -/
def hard : List (List Nat) := [
  hard0, hard1, hard2, hard3, hard4, hard5, hard6, hard7, hard8, hard9, hard10, hard11, hard12,
  hard13, hard14, hard15, hard16, hard17, hard18, hard19, hard20, hard21, hard22, hard23,
  hard24, hard25, hard26, hard27, hard28, hard29, hard30, hard31, hard32, hard33, hard34,
  hard35, hard36, hard37, hard38, hard39, hard40, hard41, hard42]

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
    c run35 <|
    c run36 <|
    c run37 <|
    c run38 <|
    c run39 <|
    c run40 <|
    c run41 <|
    c run42 <|
    fun _ h => absurd h List.not_mem_nil

/-- The exact result of a listed input is far enough from the midpoints. -/
def pointFar (b h m : Nat) : Bool := Nat.ble (errAt b m + 2^121) (Cauchy.gap (exact b m) (2^(200-h)))
/-- The same for all inputs from `2^57`. -/
def topFar (h m : Nat) : Bool := Nat.ble (errAt 184 m + 2^144 + 2^121) (Cauchy.gap (exactTop m) (2^(200-h)))

/-- The table of the C function: its inputs and results. -/
def table : List (Nat × Nat) := ASIF_HARD_ATAN_OVER_X.map fun l => ((at1 l 0#32).toNat, (at1 l 1#32).toNat)

def known (c : Nat) : Bool := (table.map Prod.fst).contains c || hard.any fun l => l.contains c

theorem points_ok : (runs.all fun u => u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) ||
    pointFar u.b u.h m || known (codeOf u.b m)) = true := by
  decide +kernel
/-- `2^41 ≤ x < 2^57`. -/
theorem wide_ok : ((List.range' 168 16).all fun b => tops.all fun u => u.skip.all fun m =>
    !(Nat.ble u.lo m && Nat.blt m u.hi) || pointFar b u.h m || known (codeOf b m)) = true := by
  decide +kernel
theorem far_ok : (tops.all fun u => u.skip.all fun m =>
    !(Nat.ble u.lo m && Nat.blt m u.hi) || topFar u.h m || farOk true u.h m) = true := by
  decide +kernel
theorem lowest_ok : ((low253 ++ low254).all fun u => u.skip.all fun m =>
    !(Nat.ble u.lo m && Nat.blt m u.hi) || topFar u.h m || farOk false u.h m) = true := by
  decide +kernel

theorem table_ok : (table.all fun p => inside p.2 (exactAt (p.1%2^31)) (p.1%2^31/2^23-127) &&
    Nat.ble 0x39000000 (p.1%2^31) && Nat.blt (p.1%2^31) 0x52000000) = true := by
  decide +kernel

/-- The table has both signs of each input. -/
theorem table_both : (ASIF_HARD_ATAN_OVER_X.all fun l =>
    (ASIF_HARD_ATAN_OVER_X.any fun k => at1 k 0#32 == (at1 l 0#32 ||| 0x80000000#32)) &&
    Nat.blt (at1 l 0#32 &&& 0x7fffffff#32).toNat 0x7f800000) = true := by decide +kernel

theorem table_even : ∀ l ∈ ASIF_HARD_ATAN_OVER_X, ∀ x : W, at1 l 0#32 = Atan.mag x →
    x ∈ ASIF_HARD_ATAN_OVER_X.map fun l => at1 l 0#32 := by
  intro l hl x e
  have t := List.all_eq_true.mp table_both l hl
  rw [Bool.and_eq_true] at t
  obtain ⟨k, hk, c⟩ := List.any_eq_true.mp t.1
  have c := eq_of_beq c
  have m := Atan.mag_toNat x
  by_cases s : x.toNat < 2^31
  · exact List.mem_map.mpr ⟨l, hl, by rw [e]; apply BitVec.eq_of_toNat_eq; omega⟩
  · refine List.mem_map.mpr ⟨k, hk, ?_⟩
    rw [c, e, BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [or_eq_add (k := 31) (by omega) (by decide), m, show (0x80000000#32 : W).toNat = 2^31 by decide]
    omega

end AsIf.AtOver
