import AsIf.Semantics.Size

/-!
Count a compressed parameterization of the errors. Each nonzero
multiplicand has a unique odd part `2*i+1` or `2*j+1`. Their product
must have exactly nine significant bits. The exponent sum `w` fixes
the number of addend magnitudes. Only the two multiplicand signs are free.
`Census.lean` proves the bijection to actual finite input words.
-/

namespace AsIf.BFOne.Census
open HasSize

def odd (i : Nat) := 2*i + 1
def cap (i : Nat) := 260 - (odd i).log2
def beginAt (i : Nat) := min 128 ((256 / odd i + 1) / 2)
def endAt (i : Nat) := min 128 ((511 / odd i + 1) / 2)
def choices (w : Nat) := if w < 156 then 2^(w-149) else 128*(w-155)

abbrev Key := Nat × Nat × Nat × Nat × Nat × Bool × Bool

def addOK (w : Nat) (r : Nat × Bool × Bool) :=
  1 ≤ r.1 ∧ r.1 < 1 + choices w ∧ True
def splitOK (i j w : Nat) (r : Nat × Nat × Bool × Bool) :=
  w - cap j ≤ r.1 ∧ r.1 < min w (cap i) + 1 ∧ addOK w r.2
def sumOK (i j : Nat) (r : Nat × Nat × Nat × Bool × Bool) :=
  149 ≤ r.1 ∧ r.1 < 386 ∧ splitOK i j r.1 r.2
def factorOK (i : Nat) (r : Nat × Nat × Nat × Nat × Bool × Bool) :=
  beginAt i ≤ r.1 ∧ r.1 < endAt i ∧ sumOK i r.1 r.2
def valid (r : Key) := 0 ≤ r.1 ∧ r.1 < 128 ∧ factorOK r.1 r.2

theorem range (i j : Nat) :
    beginAt i ≤ j ∧ j < endAt i ↔ j < 128 ∧ 256 < odd i * odd j ∧ odd i * odd j ≤ 511 := by
  have z : 0 < odd i := by unfold odd; omega
  have lo := Nat.div_lt_iff_lt_mul (x := 256) (y := odd j) z
  have hi := Nat.le_div_iff_mul_le (x := odd j) (y := 511) z
  rw [Nat.mul_comm (odd j)] at lo hi
  unfold beginAt endAt
  unfold odd at *
  omega

theorem cap_range {i : Nat} (hi : i < 128) : (odd i).log2 ≤ 7 :=
  Nat.le_of_lt_succ ((Nat.log2_lt (k := 8) (by unfold odd; omega : odd i ≠ 0)).mpr
    (by unfold odd; omega))

private def weight (i j : Nat) :=
  total 149 (fun w => (min w (cap i) + 1 - (w-cap j)) * (choices w * 4)) 237

private theorem signs : HasSize (fun _ : Bool × Bool => True) 4 := by
  refine ⟨[(false,false),(false,true),(true,false),(true,true)], by decide, rfl, ?_⟩
  rintro ⟨a,b⟩; cases a <;> cases b <;> decide

private theorem exponents (i j : Nat) : HasSize (sumOK i j) (weight i j) := by
  refine fibers 149 237 (splitOK i j)
    (fun w => (min w (cap i) + 1 - (w-cap j)) * (choices w * 4)) ?_
  intro w _ _
  rw [← total_const (w-cap j) _ (choices w * 4)]
  refine interval (w-cap j) (min w (cap i)+1) (fun _ => addOK w) (fun _ => choices w * 4) ?_
  intro e _ _
  rw [← total_const 1]
  exact fibers 1 (choices w) (fun _ (_ : Bool × Bool) => True) (fun _ => 4) (fun _ _ _ => signs)

-- If the two exponent caps are A and B (both at least 253) there
-- are w+1 possible splits before constraints, w-A excluded at one
-- end and w-B at the other (subtractions on naturals). They do not
-- overlap. Sum each correction separately, only eight distinct sums.
private def loss (k : Nat) :=
  total 149 (fun w => (w-(260-k))*choices w) 237

private def table : Nat → Nat
  | 0 => 190176000
  | 1 => 192877440
  | 2 => 195592192
  | 3 => 198320128
  | 4 => 201061120
  | 5 => 203815040
  | 6 => 206581760
  | _ => 209361152

set_option maxRecDepth 4096 in
private theorem table_eq {k : Nat} (h : k ≤ 7) : table k = loss k := by
  rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem base : total 149 (fun w => (w+1) * choices w) 237 = 1052985452 :=
  by decide +kernel

private def count (i j : Nat) :=
  4 * (1052985452 - table (odd i).log2 - table (odd j).log2)

private theorem weight_eq {i j : Nat} (hi : i < 128) (hj : j < 128) :
    count i j = weight i j := by
  have eq (n : Nat) (hn : n ≤ 237) :
      total 149 (fun w => (min w (cap i) + 1 - (w-cap j)) * (choices w * 4)) n +
      4 * total 149 (fun w => (w-cap i)*choices w) n +
      4 * total 149 (fun w => (w-cap j)*choices w) n =
      4 * total 149 (fun w => (w+1)*choices w) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have prev := ih (by omega)
      have le := cap_range hi
      have ge := cap_range hj
      have step : (min (149+n) (cap i) + 1 - (149+n-cap j)) +
          (149+n-cap i) + (149+n-cap j) = 149+n+1 := by unfold cap; omega
      have h := congrArg (fun x => x * choices (149+n)) step
      rw [Nat.add_mul, Nat.add_mul] at h
      simp only [total, ← Nat.mul_assoc _ (choices (149+n)) 4]
      omega
  rw [count, table_eq (cap_range hi), table_eq (cap_range hj)]
  have h := eq 237 (by decide)
  change weight i j + 4 * loss (odd i).log2 + 4 * loss (odd j).log2 = _ at h
  rw [base] at h
  omega

private def row (i : Nat) :=
  total (beginAt i) (count i) (endAt i - beginAt i)

set_option maxRecDepth 4096 in
private theorem evaluated : total 0 row 128 = 732836715056 := by decide +kernel

theorem size : HasSize valid 732836715056 := by
  rw [← evaluated]
  refine fibers 0 128 factorOK row ?_
  intro i _ hi
  refine interval (beginAt i) (endAt i) (sumOK i) (count i) ?_
  intro j lo lt
  rw [weight_eq (by omega : i < 128) (((range i j).mp ⟨lo,lt⟩).1)]
  exact exponents i j

end AsIf.BFOne.Census
