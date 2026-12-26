import Mathlib.Data.Nat.ModEq

/-!
# Reordering writes within a buffered strip

All output values have already been computed. A layout assigns one physical
word to each cell. Equal words must have congruent image offsets modulo P.
A common base address and strip origin cancel from this condition.

The criterion is sharp for this class of layouts. A single whole-page
redirect also realizes a counterexample in the page-aligned model below.
Both models assume individual word stores. Actual mapping granularity,
C semantics and compiler behavior are outside the argument.
-/

namespace AsIfReal.Scatter

abbrev Cell (H b : Nat) := Fin H × Fin b

variable {H b W P : Nat} {A V : Type}

def offset (W : Nat) (p : Cell H b) := p.1.val * W + p.2.val

def Compatible (P W : Nat) (L : Cell H b → A) : Prop :=
  ∀ p q, L p = L q → offset W p ≡ offset W q [MOD P]

def rows (H b : Nat) : List (Cell H b) :=
  (List.finRange H).flatMap fun r => (List.finRange b).map fun c => (r, c)

def columns (H b : Nat) : List (Cell H b) := (rows b H).map Prod.swap

/-- At each physical word fold the stores from first to last, starting
from its old contents. Values may depend on the cell, never on the fold. -/
def scatter [DecidableEq A] (order : List (Cell H b)) (L : Cell H b → A)
    (v : Cell H b → V) (old : A → V) (a : A) : V :=
  order.foldl (fun z p => if L p = a then v p else z) (old a)

def Safe (P W H b : Nat) : Prop :=
  ∀ {A V : Type} [DecidableEq A] (L : Cell H b → A) (v : Cell H b → V) (old : A → V),
    Compatible P W L → scatter (columns H b) L v old = scatter (rows H b) L v old

def Inversion (P W H b : Nat) : Prop :=
  ∃ d e : Nat, 0 < d ∧ d < H ∧ 0 < e ∧ e < b ∧ d * W ≡ e [MOD P]

private def Before (x y : Cell H b) :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

private theorem row_mem (x : Cell H b) : x ∈ rows H b :=
  List.mem_flatMap.mpr ⟨x.1, List.mem_finRange _, List.mem_map.mpr ⟨x.2, List.mem_finRange _, rfl⟩⟩

private theorem col_mem (x : Cell H b) : x ∈ columns H b :=
  List.mem_map.mpr ⟨x.swap, row_mem _, rfl⟩

private theorem fin_order (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  rw [List.getElem_finRange, List.getElem_finRange]
  exact lt

private theorem row_order : (rows H b).Pairwise Before := by
  refine List.pairwise_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
  · exact List.pairwise_map.mpr ((fin_order b).imp fun h => .inr ⟨rfl, h⟩)
  · refine (fin_order H).imp fun lt x hx y hy => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact .inl lt

private theorem col_order : (columns H b).Pairwise fun x y => Before x.swap y.swap :=
  List.pairwise_map.mpr row_order

section Writes

variable [DecidableEq A] {L : Cell H b → A} {a : A} {xs : List (Cell H b)}
  (v : Cell H b → V)

private theorem untouched (z : V) (miss : ∀ x ∈ xs, L x ≠ a) :
    xs.foldl (fun t x => if L x = a then v x else t) z = z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ite_eq_right (miss x (by simp))]
    exact ih fun y h => miss y (List.mem_cons_of_mem _ h)

/-- A nonempty set of writers has a last member. Every other writer
precedes it in the given order and the fold retains its value. -/
private theorem last {R : Cell H b → Cell H b → Prop} (sorted : xs.Pairwise R)
    (hit : ∃ x ∈ xs, L x = a) (z : V) :
    ∃ p ∈ xs, L p = a ∧ xs.foldl (fun t x => if L x = a then v x else t) z = v p ∧
      ∀ q ∈ xs, L q = a → q = p ∨ R q p := by
  induction xs generalizing z with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    rw [List.foldl_cons]
    by_cases more : ∃ y ∈ xs, L y = a
    · obtain ⟨p, hp, atp, value, latest⟩ := ih tail more (if L x = a then v x else z)
      refine ⟨p, List.mem_cons_of_mem _ hp, atp, value, fun q hq eq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inr (first _ hp)
      · exact latest _ hq eq
    · have miss : ∀ y ∈ xs, L y ≠ a := fun y h e => more ⟨y, h, e⟩
      obtain ⟨y, hy, eq⟩ := hit
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        rw [untouched v _ miss, ite_eq_left eq]
        refine ⟨x, by simp, eq, rfl, fun q hq h => ?_⟩
        exact .inl ((List.mem_cons.mp hq).resolve_right fun hq => miss _ hq h)
      · exact (miss _ hy eq).elim

private theorem winner {R : Cell H b → Cell H b → Prop} (sorted : xs.Pairwise R)
    (covers : ∀ x, x ∈ xs) (hit : ∃ x, L x = a) (old : A → V) :
    ∃ p, L p = a ∧ scatter xs L v old a = v p ∧ ∀ q, L q = a → q = p ∨ R q p := by
  obtain ⟨x, eq⟩ := hit
  obtain ⟨p, _, hp, value, latest⟩ := last (L := L) v sorted ⟨x, covers x, eq⟩ (old a)
  exact ⟨p, hp, value, fun q => latest q (covers q)⟩

end Writes

/-- Different last writers would have opposite strict gaps. Subtracting
the offset of their top left corner leaves the row stride and column gap. -/
private theorem inverted {x y : Cell H b} (r : Before x y) (c : Before y.swap x.swap)
    (eq : offset W x ≡ offset W y [MOD P]) : Inversion P W H b := by
  simp only [Before, Prod.fst_swap, Prod.snd_swap] at r c
  refine ⟨y.1.val - x.1.val, x.2.val - y.2.val, by omega, by omega, by omega, by omega, ?_⟩
  apply Nat.ModEq.add_left_cancel' (x.1.val * W + y.2.val)
  rw [Nat.sub_mul, show x.1.val * W + y.2.val + (y.1.val * W - x.1.val * W) =
      offset W y by
        have := Nat.mul_le_mul_right W (show x.1.val ≤ y.1.val by omega)
        unfold offset
        omega,
    show x.1.val * W + y.2.val + (x.2.val - y.2.val) = offset W x by unfold offset; omega]
  exact eq.symm

theorem safe_of_no_inversion (avoid : ¬ Inversion P W H b) : Safe P W H b := by
  intro A V inst L v old ok
  funext a
  by_cases hit : ∃ x, L x = a
  · obtain ⟨x, hx, ex, col⟩ := winner v col_order col_mem hit old
    obtain ⟨y, hy, ey, row⟩ := winner v row_order row_mem hit old
    rw [ex, ey]
    by_cases e : x = y
    · rw [e]
    exact (avoid (inverted ((row x hx).resolve_left e) ((col y hy).resolve_left (Ne.symm e))
      (ok _ _ (hx.trans hy.symm)))).elim
  · have miss (xs : List (Cell H b)) : scatter xs L v old a = old a :=
      untouched v _ fun x _ e => hit ⟨x, e⟩
    exact (miss _).trans (miss _).symm

/-- Only two cells write the selected word. If they are inverted, a
single bit suffices to distinguish the two final stores at this word. -/
theorem pair_changes [DecidableEq A] {L : Cell H b → A} {a : A} {x y : Cell H b}
    (r : x.1 < y.1) (c : y.2 < x.2) (pair : ∀ p, L p = a ↔ p = x ∨ p = y) :
    ∃ v : Cell H b → Bool, scatter (columns H b) L v (fun _ => false) a ≠
      scatter (rows H b) L v (fun _ => false) a := by
  have hx := (pair x).mpr (.inl rfl)
  have hy := (pair y).mpr (.inr rfl)
  let v := fun p => decide (p = x)
  let old := fun _ : A => false
  obtain ⟨s, hs, es, col⟩ := winner (L := L) v col_order col_mem ⟨x, hx⟩ old
  obtain ⟨t, ht, et, row⟩ := winner (L := L) v row_order row_mem ⟨y, hy⟩ old
  have sx : s = x := by
    by_contra ne
    have later := (col x hx).resolve_left (Ne.symm ne)
    rw [((pair s).mp hs).resolve_left ne] at later
    simp only [Before, Prod.fst_swap, Prod.snd_swap] at later
    omega
  have ty : t = y := by
    by_contra ne
    have later := (row y hy).resolve_left (Ne.symm ne)
    rw [((pair t).mp ht).resolve_right ne, Before] at later
    omega
  have ne : y ≠ x := by intro eq; rw [eq] at r; omega
  refine ⟨v, ?_⟩
  rw [es, et, sx, ty]
  simp [v, ne]

/-- It suffices to identify just (0,e) and (d,0) in the abstract model. -/
theorem not_safe_of_inversion (bad : Inversion P W H b) : ¬ Safe P W H b := by
  obtain ⟨d, e, hd, dh, he, eb, gap⟩ := bad
  let x : Cell H b := (⟨0, by omega⟩, ⟨e, eb⟩)
  let y : Cell H b := (⟨d, dh⟩, ⟨0, by omega⟩)
  let L := fun p : Cell H b => if p = x then y else p
  have same (p : Cell H b) : offset W p ≡ offset W (L p) [MOD P] := by
    unfold L
    split
    · next eq => subst p; simpa [offset, x, y] using gap.symm
    · exact Nat.ModEq.rfl
  have ok : Compatible P W L := by
    intro p q eq
    have hp := same p
    rw [eq] at hp
    exact hp.trans (same q).symm
  have pair (p) : L p = y ↔ p = x ∨ p = y := by
    by_cases hit : p = x <;> simp [L, hit]
  obtain ⟨v, diff⟩ := pair_changes (L := L) (a := y) (x := x) (y := y) hd he pair
  exact fun safe => diff (congrFun (safe L v _ ok) y)

theorem safe_iff : Safe P W H b ↔ ¬ Inversion P W H b :=
  ⟨fun s i => not_safe_of_inversion i s, safe_of_no_inversion⟩

/-- Maximum strip width up to image width W. Each positive row gap d
contributes the least positive residue of d*W. A multiple contributes P. -/
def cap (P W : Nat) : Nat → Nat
  | 0 => W
  | 1 => W
  | d+2 => min (cap P W (d+1)) (((d+1)*W - 1) % P + 1)

private theorem le_cap (bw : b ≤ W) :
    b ≤ cap P W H ↔ ∀ d, 0 < d → d < H → b ≤ (d*W - 1) % P + 1 := by
  induction H with
  | zero => simp [cap, bw]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ d hd lt => ?_, fun _ => bw⟩
      omega
    | succ d =>
      rw [cap, le_min_iff, ih]
      constructor
      · rintro ⟨all, top⟩ i hi lt
        by_cases h : i = d+1
        · rwa [h]
        · exact all _ hi (by omega)
      · exact fun h => ⟨fun i hi lt => h i hi (by omega), h _ (by omega) (by omega)⟩

private theorem residue {a : Nat} (ha : 0 < a) : (a - 1) % P + 1 ≡ a [MOD P] := by
  have h := (Nat.mod_modEq (a - 1) P).add_right 1
  rwa [Nat.sub_add_cancel ha] at h

/-- For one row every width through W works. For P=1 with at least two
rows the first gap already restricts the width to one. -/
theorem safe_iff_width (hp : 0 < P) (hb : 0 < b) (bw : b ≤ W) :
    Safe P W H b ↔ b ≤ cap P W H := by
  rw [safe_iff, le_cap bw]
  have pos (d : Nat) (hd : 0 < d) := Nat.mul_pos hd (hb.trans_le bw)
  constructor
  · intro avoid d hd lt
    exact le_of_not_gt fun small =>
      avoid ⟨d, _, hd, lt, Nat.succ_pos _, small, (residue (pos d hd)).symm⟩
  · rintro bound ⟨d, e, hd, lt, he, eb, gap⟩
    have upper := Nat.mod_lt (d*W - 1) hp
    have least := ((residue (pos d hd)).trans gap).le_of_lt_add (by omega)
    exact (not_lt_of_ge ((bound d hd lt).trans least)) eb

theorem safe_of_common_divisor {g : Nat} (gp : g ∣ P) (gw : g ∣ W) (bg : b ≤ g) :
    Safe P W H b := by
  apply safe_of_no_inversion
  rintro ⟨d, e, _, _, he, eb, gap⟩
  have ge : g ∣ e := (gap.dvd_iff gp).mp (dvd_mul_of_dvd_right gw _)
  exact (not_lt_of_ge (Nat.le_of_dvd he ge)) (eb.trans_le bg)

/-! ## A whole-page witness -/

/-- Page-aligned image. Redirect the second page to the first, keeping
every offset within its page and every other page number unchanged. -/
def mergePage (P W first second : Nat) (p : Cell H b) : Nat × Nat :=
  let i := offset W p
  (if i / P = second then first else i / P, i % P)

private theorem word_eq {i j : Nat} (hp : 0 < P) (page : i / P = j / P)
    (slot : i % P = j % P) : i = j :=
  ((Nat.div_mod_unique hp).mp ⟨page, slot⟩).1.symm.trans (Nat.mod_add_div j P)

private theorem offset_inj (bw : b ≤ W) :
    Function.Injective (offset W (H := H) (b := b)) := by
  have row (p : Cell H b) : offset W p / W = p.1.val := by
    have h := p.2.isLt.trans_le bw
    rw [offset, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt h, Nat.zero_add]
  intro x y eq
  have r : x.1 = y.1 := Fin.ext (by rw [← row x, eq, row y])
  rw [offset, offset, r] at eq
  exact Prod.ext r (Fin.ext (Nat.add_left_cancel eq))

/-- A whole-page redirect may identify many other words. At the chosen
word the only writers are the inverted pair, so their orders still differ. -/
theorem page_witness {d e : Nat} (hp : 0 < P) (bw : b ≤ W) (hd : 0 < d) (dh : d < H)
    (he : 0 < e) (eb : e < b) (gap : d * W ≡ e [MOD P]) :
    let x : Cell H b := (⟨0, by omega⟩, ⟨e, eb⟩)
    let y : Cell H b := (⟨d, dh⟩, ⟨0, by omega⟩)
    let L : Cell H b → Nat × Nat := mergePage P W (e / P) (d * W / P)
    let a := (e / P, e % P)
    e / P < d * W / P ∧ Compatible P W L ∧
      (∀ p, L p = a ↔ p = x ∨ p = y) ∧
      ∃ v : Cell H b → Bool, scatter (columns H b) L v (fun _ => false) a ≠
        scatter (rows H b) L v (fun _ => false) a := by
  intro x y L a
  have xe : offset W x = e := by simp [offset, x]
  have yd : offset W y = d * W := by simp [offset, y]
  have lt := eb.trans_le (bw.trans (Nat.le_mul_of_pos_left W hd))
  have pages : e / P < d * W / P :=
    lt_of_le_of_ne (Nat.div_le_div_right lt.le) fun eq => lt.ne (word_eq hp eq gap.symm)
  have pair (p) : L p = a ↔ p = x ∨ p = y := by
    constructor
    · intro hit
      have slot : offset W p % P = e % P := congrArg Prod.snd hit
      by_cases second : offset W p / P = d * W / P
      · right
        apply offset_inj bw
        rw [yd]
        exact word_eq hp second (slot.trans gap.symm)
      · left
        apply offset_inj bw
        rw [xe]
        apply word_eq hp _ slot
        simpa [L, a, mergePage, second] using congrArg Prod.fst hit
    · rintro (rfl | rfl)
      · simp [L, a, mergePage, xe, pages.ne]
      · simp [L, a, mergePage, yd, show d * W % P = e % P from gap]
  exact ⟨pages, fun _ _ eq => congrArg Prod.snd eq, pair,
    pair_changes (L := L) (a := a) (x := x) (y := y) hd he pair⟩

end AsIfReal.Scatter
