import AsIf.MathCore.CauchyCdfSweep1
import AsIf.MathCore.CauchyCdfSweep2
import AsIf.MathCore.CauchyCdfSweep3
import AsIf.MathCore.CauchyCdfSweep4
import AsIf.MathCore.CauchyCdfSweep5
import AsIf.MathCore.CauchyCdfSweep6
import AsIf.MathCore.CauchyCdfSweep7
import AsIf.MathCore.CauchyCdfSweep8
import AsIf.MathCore.CauchyCdfSweep9
import AsIf.MathCore.CauchyCdfSweep10
import AsIf.MathCore.CauchyCdfPoints1
import AsIf.MathCore.CauchyCdfPoints2
import AsIf.MathCore.CauchyCdfPoints3
import AsIf.MathCore.CauchyCdfPoints4
import AsIf.MathCore.CauchyCdfPoints5

/-! What the sweeps and the listed inputs of `cauchy_cdff` prove together. -/

namespace AsIf.CauchyCdf
open MathCore EFT EFT.Lane Alg Grid Packed Sweep
open Atan (Run)
open Atanpi (invPi)
open AtOver (inside codeOf)

set_option exponentiation.threshold 1100

variable {b m : Nat}

theorem ups_ok : (ups.all fun u => sizes u && Nat.beq u.h 25 && Nat.ble u.hi (2^24) &&
    Nat.ble (errAt false u.b u.lo u.hi + 2^121) u.margin) = true := by decide +kernel
theorem downs_ok : (downs.all fun u => sizes u && lowerFits u && Nat.ble u.hi (2^24) &&
    Nat.ble (errAt true u.b u.lo u.hi + 2^121) u.margin) = true := by decide +kernel
theorem flats_ok : (flats.all fun u => u.ok && u.above && u.below && Nat.ble (errPair + 2^144) u.margin) = true := by
  decide +kernel

/-- The runs for the exponent fields from 250. -/
def lastOf (b : Nat) : List Flat :=
  cond (Nat.beq b 250) last250 <| cond (Nat.beq b 251) last251 <| cond (Nat.beq b 252) last252 <|
    cond (Nat.beq b 253) last253 last254

theorem lasts_ok : ((List.range' 250 5).all fun b => (lastOf b).all fun u => u.ok && u.below &&
    Nat.ble (errLast + 2^144) u.margin && Nat.ble (u.h+(b-125)) 150 && (Nat.beq (u.h+(b-125)) 150 || u.above)) = true := by
  decide +kernel

theorem ups_clear : ∀ b ∈ List.range' 100 52, upClear b = true := by
  have c {b : Nat} {l : List Nat} (h : upClear b = true) (t : ∀ a ∈ l, upClear a = true) :
      ∀ a ∈ b::l, upClear a = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c up100 <|
    c up101 <|
    c up102 <|
    c up103 <|
    c up104 <|
    c up105 <|
    c up106 <|
    c up107 <|
    c up108 <|
    c up109 <|
    c up110 <|
    c up111 <|
    c up112 <|
    c up113 <|
    c up114 <|
    c up115 <|
    c up116 <|
    c up117 <|
    c up118 <|
    c up119 <|
    c up120 <|
    c up121 <|
    c up122 <|
    c up123 <|
    c up124 <|
    c up125 <|
    c up126 <|
    c up127 <|
    c up128 <|
    c up129 <|
    c up130 <|
    c up131 <|
    c up132 <|
    c up133 <|
    c up134 <|
    c up135 <|
    c up136 <|
    c up137 <|
    c up138 <|
    c up139 <|
    c up140 <|
    c up141 <|
    c up142 <|
    c up143 <|
    c up144 <|
    c up145 <|
    c up146 <|
    c up147 <|
    c up148 <|
    c up149 <|
    c up150 <|
    c up151 <|
    fun _ h => absurd h List.not_mem_nil

theorem downs_clear : ∀ b ∈ List.range' 100 55, downClear b = true := by
  have c {b : Nat} {l : List Nat} (h : downClear b = true) (t : ∀ a ∈ l, downClear a = true) :
      ∀ a ∈ b::l, downClear a = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c down100 <|
    c down101 <|
    c down102 <|
    c down103 <|
    c down104 <|
    c down105 <|
    c down106 <|
    c down107 <|
    c down108 <|
    c down109 <|
    c down110 <|
    c down111 <|
    c down112 <|
    c down113 <|
    c down114 <|
    c down115 <|
    c down116 <|
    c down117 <|
    c down118 <|
    c down119 <|
    c down120 <|
    c down121 <|
    c down122 <|
    c down123 <|
    c down124 <|
    c down125 <|
    c down126 <|
    c down127 <|
    c down128 <|
    c down129 <|
    c down130 <|
    c down131 <|
    c down132 <|
    c down133 <|
    c down134 <|
    c down135 <|
    c down136 <|
    c down137 <|
    c down138 <|
    c down139 <|
    c down140 <|
    c down141 <|
    c down142 <|
    c down143 <|
    c down144 <|
    c down145 <|
    c down146 <|
    c down147 <|
    c down148 <|
    c down149 <|
    c down150 <|
    c down151 <|
    c down152 <|
    c down153 <|
    c down154 <|
    fun _ h => absurd h List.not_mem_nil

/-- Intervals that follow each other from `a` to `2^24`. -/
def chain : List (Nat × Nat) → Nat → Bool
  | [], a => Nat.beq a (2^24)
  | u::l, a => Nat.beq u.1 a && chain l u.2

theorem chain_spec {l : List (Nat × Nat)} {a : Nat} (h : chain l a = true) (lo : a ≤ m) (hi : m < 2^24) :
    ∃ u ∈ l, u.1 ≤ m ∧ m < u.2 := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons u l ih =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < u.2
    · exact ⟨u, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

theorem ups_cover : ((List.range' 100 52).all fun b =>
    chain ((ups.filter fun u => Nat.beq u.b b).map fun u => (u.lo, u.hi)) (2^23)) = true := by decide +kernel
/-- The result for `-1` is the power of two `1/4`. That input is checked on its own. -/
def start (b : Nat) : Nat := cond (Nat.beq b 127) (2^23+1) (2^23)
theorem downs_cover : ((List.range' 100 55).all fun b =>
    chain ((downs.filter fun u => Nat.beq u.b b).map fun u => (u.lo, u.hi)) (start b)) = true := by decide +kernel
theorem flats_cover : (chain (flats.map fun u => (u.lo, u.hi)) (2^23) && (List.range' 250 5).all fun b =>
    chain ((lastOf b).map fun u => (u.lo, u.hi)) (2^23)) = true := by decide +kernel

theorem of_filter {l : List Run} {a : Nat} (c : chain ((l.filter fun u => Nat.beq u.b b).map fun u => (u.lo, u.hi)) a = true)
    (lo : a ≤ m) (hi : m < 2^24) : ∃ u ∈ l, u.b = b ∧ u.lo ≤ m ∧ m < u.hi := by
  obtain ⟨p, q, r⟩ := chain_spec c lo hi
  obtain ⟨u, mem, rfl⟩ := List.mem_map.mp q
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨u, mem, Nat.beq_eq.mp e, r⟩

theorem up_of (hb : 100 ≤ b) (hb' : b < 152) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    ∃ u ∈ ups, u.b = b ∧ u.lo ≤ m ∧ m < u.hi :=
  of_filter (List.all_eq_true.mp ups_cover b (List.mem_range'_1.mpr (by omega))) lo hi
theorem down_of (hb : 100 ≤ b) (hb' : b < 155) (lo : start b ≤ m) (hi : m < 2^24) :
    ∃ u ∈ downs, u.b = b ∧ u.lo ≤ m ∧ m < u.hi :=
  of_filter (List.all_eq_true.mp downs_cover b (List.mem_range'_1.mpr (by omega))) lo hi

theorem of_map {l : List Flat} (c : chain (l.map fun u => (u.lo, u.hi)) (2^23) = true)
    (lo : 2^23 ≤ m) (hi : m < 2^24) : ∃ u ∈ l, u.lo ≤ m ∧ m < u.hi := by
  obtain ⟨p, q, r⟩ := chain_spec c lo hi
  obtain ⟨u, mem, rfl⟩ := List.mem_map.mp q
  exact ⟨u, mem, r⟩

theorem flat_of (lo : 2^23 ≤ m) (hi : m < 2^24) : ∃ u ∈ flats, u.lo ≤ m ∧ m < u.hi :=
  of_map (by have := flats_cover; rw [Bool.and_eq_true] at this; exact this.1) lo hi
theorem last_of (hb : 250 ≤ b) (hb' : b < 255) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    ∃ u ∈ lastOf b, u.lo ≤ m ∧ m < u.hi :=
  of_map (by
    have := flats_cover; rw [Bool.and_eq_true] at this
    exact List.all_eq_true.mp this.2 b (List.mem_range'_1.mpr (by omega))) lo hi

set_option linter.unusedSimpArgs false in
theorem lasts_clear : ∀ u ∈ lastOf b, u.clear (moments (28+6*u.k) u.k) = true := by
  intro u hu
  unfold lastOf at hu
  cases h0 : Nat.beq b 250 <;> cases h1 : Nat.beq b 251 <;> cases h2 : Nat.beq b 252 <;> cases h3 : Nat.beq b 253 <;>
    simp only [h0, h1, h2, h3, Bool.cond_true, Bool.cond_false] at hu <;>
    first
    | exact flats_mem clear250 hu
    | exact flats_mem clear251 hu
    | exact flats_mem clear252 hu
    | exact flats_mem clear253 hu
    | exact flats_mem clear254 hu

/-! ### The listed inputs -/

/-- The inputs for which the kernel runs the arithmetic. -/
def hard : List (List Nat) := [
  hard0, hard1, hard2, hard3, hard4, hard5, hard6, hard7, hard8, hard9, hard10, hard11, hard12,
  hard13, hard14, hard15, hard16, hard17, hard18, hard19, hard20, hard21, hard22, hard23,
  hard24, hard25, hard26, hard27, hard28, hard29, hard30, hard31, hard32, hard33, hard34,
  hard35, hard36, hard37, hard38, hard39, hard40, hard41, hard42, hard43, hard44, hard45,
  hard46, hard47, hard48, hard49, hard50, hard51, hard52, hard53, hard54, hard55, hard56,
  hard57, hard58, hard59, hard60, hard61]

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
    c run43 <|
    c run44 <|
    c run45 <|
    c run46 <|
    c run47 <|
    c run48 <|
    c run49 <|
    c run50 <|
    c run51 <|
    c run52 <|
    c run53 <|
    c run54 <|
    c run55 <|
    c run56 <|
    c run57 <|
    c run58 <|
    c run59 <|
    c run60 <|
    c run61 <|
    fun _ h => absurd h List.not_mem_nil

/-- The exact result of a listed input is far enough from the midpoints. -/
def pointFar (tail : Bool) (b h m : Nat) : Bool :=
  Nat.ble (errAt tail b m (m+1) + 2^121) (Cauchy.gap (exact b m) (2^(200-h)))
def flatFar (e h m : Nat) : Bool := Nat.ble (e + 2^121) (Cauchy.gap (flat m) (2^(200-h)))

/-- The table of the C function: its inputs and results. -/
def table : List (Nat × Nat) := ASIF_HARD_CAUCHY_CDF.map fun l => ((at1 l 0#32).toNat, (at1 l 1#32).toNat)

def inTable (c : Nat) : Bool := (table.map Prod.fst).contains c
def known (c : Nat) : Bool := inTable c || hard.any fun l => l.contains c

/-- The same for the kernel. The lists are in ascending order, so that one of them is enough. -/
def inSorted (c : Nat) : List (List Nat) → List Nat → Bool
  | [], l => l.contains c
  | r::t, l => cond (Nat.ble (r.headD 0) c) (inSorted c t r) (l.contains c)
theorem inSorted_sound {c : Nat} {t : List (List Nat)} {l : List Nat} (h : inSorted c t l = true) :
    ((l::t).any fun l => l.contains c) = true := by
  induction t generalizing l with
  | nil => rw [inSorted] at h; rw [List.any_cons, h, Bool.true_or]
  | cons r t ih =>
    rw [inSorted] at h
    rw [List.any_cons]
    cases e : Nat.ble (r.headD 0) c with
    | true => rw [e, Bool.cond_true] at h; rw [ih h, Bool.or_true]
    | false => rw [e, Bool.cond_false] at h; rw [h, Bool.true_or]
def knownF (c : Nat) : Bool := inTable c || inSorted c hard []
theorem knownF_sound {c : Nat} (h : knownF c = true) : known c = true := by
  unfold knownF at h
  unfold known
  rw [Bool.or_eq_true] at h ⊢
  exact h.imp id fun h => by have := inSorted_sound h; rwa [List.any_cons, show ([] : List Nat).contains c = false from rfl, Bool.false_or] at this
theorem known_all {l : List Run} {p : Run → Nat → Bool} {f : Run → Nat → Nat}
    (h : (l.all fun u => u.skip.all fun m => p u m || knownF (f u m)) = true) :
    (l.all fun u => u.skip.all fun m => p u m || known (f u m)) = true := by
  refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun m hm => ?_
  have := List.all_eq_true.mp (List.all_eq_true.mp h u hu) m hm
  rw [Bool.or_eq_true] at this ⊢
  exact this.imp id knownF_sound

theorem up_points : (ups.all fun u => u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) ||
    pointFar false u.b u.h m || known (codeOf u.b m)) = true := known_all (by decide +kernel)
theorem down_points : (downs.all fun u => u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) ||
    pointFar true u.b u.h m || known (2^31 + codeOf u.b m)) = true := known_all (by decide +kernel)
theorem flat_points : (flats.all fun u => u.skip.all fun m => !(Nat.ble u.lo m && Nat.blt m u.hi) ||
    flatFar errFlat u.h m) = true := by decide +kernel
theorem normal_points : ((List.range' 250 5).all fun b => flats.all fun u => u.skip.all fun m =>
    !(Nat.ble u.lo m && Nat.blt m u.hi) || normalOk b m) = true := by decide +kernel
theorem last_points : ((List.range' 250 5).all fun b => (lastOf b).all fun u => u.skip.all fun m =>
    !(Nat.ble u.lo m && Nat.blt m u.hi) || flatFar errLast u.h m || inTable (2^31 + codeOf b m) ||
      lastOk b u.h m) = true := by decide +kernel

/-- The entries of the table, below `2^28` and from `2^123`. -/
def entryOk (c y : Nat) : Bool :=
  cond (Nat.blt (c%2^31) (155*2^23))
    (inside y (exactAt c) 0 && Nat.ble 0x32000000 (c%2^31) && (Nat.blt c 0x4c000000 || Nat.ble (2^31) c))
    (inside y (flat (2^23 + c%2^23)) (c%2^31/2^23-125) && Nat.ble (2^31) c && Nat.ble (250*2^23) (c%2^31) &&
      Nat.blt (c%2^31) (255*2^23))

theorem one_known : (hard.any fun l => l.contains 0xbf800000) = true := by decide +kernel

theorem table_ok : (table.all fun p => entryOk p.1 p.2) = true := by decide +kernel

end AsIf.CauchyCdf
