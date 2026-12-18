import AsIf.Semantics.Size

/-!
Count a compressed parameterization of the errors. Each nonzero
multiplicand has a unique odd part `2*i+1` or `2*j+1`. Their product
must have exactly nine significant bits. The exponent sum `w` fixes
the number of addend magnitudes. Only the two multiplicand signs are free.
At 24+d intermediate bits, the lower exponent bound increases by d,
and the allowed addend shrinks by a factor of 2^d. `Census.lean`
proves the bijection to actual finite input words.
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
def splitOK (d w i j : Nat) (r : Nat × Nat × Bool × Bool) :=
  w - cap j ≤ r.1 ∧ r.1 < min w (cap i) + 1 ∧ addOK (w-d) r.2
def factorOK (d w i : Nat) (r : Nat × Nat × Nat × Bool × Bool) :=
  beginAt i ≤ r.1 ∧ r.1 < endAt i ∧ splitOK d w i r.1 r.2
def factors (d w : Nat) (r : Nat × Nat × Nat × Nat × Bool × Bool) :=
  0 ≤ r.1 ∧ r.1 < 128 ∧ factorOK d w r.1 r.2
def validAt (d : Nat) : Key → Prop
  | (i,j,w,e,m,s,t) => 149+d ≤ w ∧ w < 386 ∧ factors d w (i,j,e,m,s,t)
abbrev valid := validAt 0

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

private def overPairs (f : Nat → Nat → Nat) :=
  total 0 (fun i => total (beginAt i) (f i) (endAt i - beginAt i)) 128

private def splits (w i j : Nat) := min w (cap i) + 1 - (w-cap j)

private theorem over_congr {f g : Nat → Nat → Nat}
    (eq : ∀ i j, i < 128 → j < 128 → f i j = g i j) : overPairs f = overPairs g := by
  apply total_congr
  intro i _ hi
  apply total_congr
  intro j lo lt
  exact eq i j hi (((range i j).mp ⟨lo, by omega⟩).1)

private theorem over_mul (f : Nat → Nat → Nat) (k : Nat) :
    overPairs (fun i j => f i j * k) = overPairs f * k := by
  unfold overPairs
  simp only [total_mul]

set_option maxRecDepth 4096 in
private theorem over_unit : overPairs (fun _ _ => 1) = 281 := by decide +kernel

private theorem over_const (k : Nat) : overPairs (fun _ _ => k) = 281*k := by
  simpa only [Nat.one_mul, over_unit] using over_mul (fun _ _ => 1) k

private theorem over_add (f : Nat → Nat → Nat) (k : Nat) :
    overPairs (fun i j => f i j + k) = overPairs f + 281*k := by
  rw [← over_const]
  unfold overPairs
  simp only [total_add]

/-- Number of ordered magnitude pairs with a nine-bit odd part and
exponent sum `w`, for `w < 386`. Through 253, all w+1 splits work.
From 260 onward each increment loses one split per pair of odd parts. -/
def multiplicity (w : Nat) :=
  if w ≤ 253 then 281*(w+1)
  else if w = 254 then 71613
  else if w = 255 then 71762
  else if w = 256 then 71823
  else if w = 257 then 71800
  else if w = 258 then 71691
  else if w = 259 then 71494
  else 71213 - 281*(w-260)

set_option maxRecDepth 4096 in
private theorem transition {w : Nat} (lo : 254 ≤ w) (hi : w ≤ 260) :
    overPairs (splits w) = multiplicity w := by
  rcases show w=254 ∨ w=255 ∨ w=256 ∨ w=257 ∨ w=258 ∨ w=259 ∨ w=260 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem over_splits {w : Nat} (b : w < 386) :
    overPairs (splits w) = multiplicity w := by
  by_cases low : w ≤ 253
  · rw [multiplicity, ite_eq_left low, ← over_const]
    apply over_congr
    intro i j hi hj
    have := cap_range hi
    have := cap_range hj
    unfold splits cap
    omega
  by_cases high : w ≤ 260
  · exact transition (by omega) high
  have step : overPairs (fun i j => splits w i j + (w-260)) = overPairs (splits 260) := by
    apply over_congr
    intro i j hi hj
    have := cap_range hi
    have := cap_range hj
    unfold splits cap
    omega
  rw [over_add, transition (w := 260) (by decide) (by decide)] at step
  change _ = 71213 at step
  unfold multiplicity
  repeat' first | omega | split

def count (d : Nat) :=
  total (149+d) (fun w => multiplicity w * (choices (w-d) * 4)) (386-(149+d))

private theorem signs : HasSize (fun _ : Bool × Bool => True) 4 := by
  refine ⟨[(false,false),(false,true),(true,false),(true,true)], by decide, rfl, ?_⟩
  rintro ⟨a,b⟩; cases a <;> cases b <;> decide

private theorem atSum (d w : Nat) (hi : w < 386) :
    HasSize (factors d w) (multiplicity w * (choices (w-d) * 4)) := by
  rw [← over_splits hi, ← over_mul]
  refine fibers 0 128 (factorOK d w)
    (fun i => total (beginAt i) (fun j => splits w i j * (choices (w-d) * 4))
      (endAt i - beginAt i)) ?_
  intro i _ _
  refine interval (beginAt i) (endAt i) (splitOK d w i)
    (fun j => splits w i j * (choices (w-d) * 4)) ?_
  intro j _ _
  rw [splits, ← total_const (w-cap j) _ (choices (w-d) * 4)]
  refine interval (w-cap j) (min w (cap i)+1) (fun _ => addOK (w-d))
    (fun _ => choices (w-d) * 4) ?_
  intro e _ _
  rw [← total_const 1]
  exact fibers 1 (choices (w-d)) (fun _ (_ : Bool × Bool) => True)
    (fun _ => 4) (fun _ _ _ => signs)

theorem sizeAt (d : Nat) : HasSize (validAt d) (count d) := by
  have bySum := interval (149+d) 386 (factors d)
    (fun w => multiplicity w * (choices (w-d) * 4)) (fun w _ b => atSum d w b)
  refine bySum.image (fun (w,i,j,r) => (i,j,w,r)) ?_ ?_
  · rintro ⟨w,i,j,r⟩ _ ⟨z,a,b,q⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    exact ⟨eq.2.2.1, eq.1, eq.2.1, eq.2.2.2⟩
  · rintro ⟨i,j,w,r⟩
    constructor
    · rintro ⟨⟨z,a,b,q⟩,ok,eq⟩
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      exact ok
    · exact fun ok => ⟨(w,i,j,r),ok,rfl⟩

set_option maxRecDepth 4096 in
theorem size : HasSize valid 732836715056 := by
  rw [← show count 0 = 732836715056 by decide +kernel]
  exact sizeAt 0

end AsIf.BFOne.Census
