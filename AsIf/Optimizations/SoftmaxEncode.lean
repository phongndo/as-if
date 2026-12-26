import AsIf.Optimizations.SoftmaxPrefix

/-!
An explicit code for every prefix length. The receiver can distinguish
the two merged pairs by the subtotal. For a one-word prefix it already
knows the only weight.
-/

namespace AsIf.SoftmaxArgmax.Prefix

open MathCore EFT.Lane Grid

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {m : Nat} {a b p : W} {xs ys : List W}

private def Valid (xs : List W) (p : W) :=
  ∀ x ∈ xs, Nonpositive (fsub x p)

private theorem left_valid (s : Stream m) : Valid s.left s.pivot := by
  intro x hx
  have h := s.valid.2 x (List.mem_append_left _ hx)
  exact nonpositive_sub h.1 s.valid.finite_peak h.2

private theorem cut_test (law : AntitoneExp) (h : Nonpositive (fsub a p))
    {i : Nat} (hi : i < 8) :
    decide (gap a p ≤ cutoff i) = decide (one.toNat - i ≤ (weight p a).toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact ((exp_cuts law h).2 i hi).symm

private theorem sum_pair (law : AntitoneExp) (ha : Nonpositive (fsub a p))
    (hb : Nonpositive (fsub b p)) :
    (candidates [a,b] p = (0,1) → serial [a,b] p = 0x40000000) ∧
    (candidates [a,b] p = (2,2) → serial [a,b] p ≠ 0x40000000) := by
  have la : (weight p a).toNat ≤ one.toNat := (exp_cuts law ha).1
  have lb : (weight p b).toNat ≤ one.toNat := (exp_cuts law hb).1
  rw [double la]
  simp only [candidates, search, List.findIdx_cons, List.findIdx_nil, Prod.mk.injEq,
    cut_test law ha (by decide : 1 < 8), cut_test law ha (by decide : 0 < 8),
    cut_test law hb (by decide : 1 < 8), cut_test law hb (by decide : 0 < 8),
    decide_eq_true_eq, Nat.sub_zero]
  have one_code : one.toNat = 0x3f800000 := rfl
  constructor
  · rintro ⟨wide, narrow⟩
    have ap : weight p a = prevOne := by
      apply BitVec.eq_of_toNat_eq
      change _ = 0x3f7fffff
      split at wide <;> split at narrow <;> omega
    have bp : weight p b = one := by
      apply BitVec.eq_of_toNat_eq
      split at narrow <;> first | contradiction | split at narrow <;> omega
    rw [ap, bp]
    decide +kernel
  · rintro ⟨wide, _⟩ eq
    have pair : (weight p a).toNat ≤ 0x3f7ffffe ∧ (weight p b).toNat ≤ 0x3f7ffffe := by
      split at wide <;> first | contradiction | split at wide <;> omega
    have limit : one.toNat ≤ cap := by decide
    have bound := round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left 1 (Nat.add_le_add (value_le.mpr pair.1) (value_le.mpr pair.2)))
    rw [← add_positive (Nat.le_trans la limit) (Nat.le_trans lb limit), eq] at bound
    exact (by decide +kernel : ¬ (0x40000000 : W).toNat ≤
      round F 1 (value F.n 0x3f7ffffe + value F.n 0x3f7ffffe)) bound

private theorem special (law : AntitoneExp) (hx : Valid xs p) (len : xs.length = 2) :
    (slot (candidates xs p) = 1 → serial xs p = 0x40000000) ∧
    (slot (candidates xs p) = 5 → serial xs p ≠ 0x40000000) := by
  have pair : ∃ x y, xs = [x,y] := ⟨_, _, List.eq_getElem_of_length_eq_two xs len⟩
  obtain ⟨x, y, rfl⟩ := pair
  have h := (candidates_bound [x,y] p).1
  have bounds := sum_pair law (hx x (by simp)) (hx y (by simp))
  exact ⟨fun eq => bounds.1 (slot_injective h (by decide) eq),
    fun eq => bounds.2 (slot_injective h (by decide) eq)⟩

/-- Decode the numeric label using the free subtotal. With one element
that word is the weight. With two, the subtotal disambiguates the two
pairs that share label one. -/
def recover (m : Nat) (subtotal : W) (code : Fin (cost m)) : Nat × Nat :=
  if m = 0 then (0, 0)
  else if m = 1 then
    (if one.toNat - 1 ≤ subtotal.toNat then 0 else 1,
     if one.toNat ≤ subtotal.toNat then 0 else 1)
  else
    let k := if m = 2 ∧ code.val = 1 ∧ subtotal ≠ 0x40000000 then 5 else code.val
    unrank m k

private theorem restore (law : AntitoneExp) (hx : Valid xs p) (len : xs.length = m)
    (many : 1 < m) :
    let code := label m (candidates xs p)
    (if m = 2 ∧ code = 1 ∧ serial xs p ≠ 0x40000000 then 5 else code) =
      slot (candidates xs p) := by
  simp only [label, ite_eq_right (Nat.not_le_of_lt many)]
  by_cases two : m = 2
  · obtain ⟨a,b⟩ := special law hx (len.trans two)
    split <;> split <;> grind
  · simp [two]

theorem recover_correct (law : AntitoneExp) (s : Stream m) :
    recover m (serial s.left s.pivot) (encode m (side s)) =
      candidates s.left s.pivot := by
  have h := left_valid s
  by_cases z : m = 0
  · have empty := List.eq_nil_of_length_eq_zero (s.size.trans z)
    simp [recover, z, empty, candidates, search]
  by_cases singleLen : m = 1
  · obtain ⟨a, row⟩ := List.length_eq_one_iff.mp (s.size.trans singleLen)
    have ha := h a (by simp [row])
    simp only [recover, ite_eq_right z, ite_eq_left singleLen, row, single (exp_cuts law ha).1,
      candidates, search, List.findIdx_singleton, cut_test law ha (by decide : 1 < 8),
      cut_test law ha (by decide : 0 < 8), decide_eq_true_eq, Nat.sub_zero]
  · simp only [recover, ite_eq_right z, ite_eq_right singleLen, encode_value,
      restore law h s.size (by omega)]
    exact unrank_slot ⟨(candidates_bound _ _).1,
      Nat.le_trans (candidates_bound _ _).2 (Nat.le_of_eq s.size)⟩

/-- The receiver needs no prefix other than the numeric label and the
rounded subtotal. It can return immediately when the candidates agree. -/
def decode (m : Nat) (view : W × Nat × W × List W) (code : Fin (cost m)) :=
  let (p, _, subtotal, suffix) := view
  let v := merge m (recover m subtotal code) (candidates suffix p)
  if v.1 = v.2 then v.1 else select v ((suffix.map (weight p)).foldl fadd subtotal)

theorem decode_correct (law : AntitoneExp) (s : Stream m) :
    decode m (main s) (encode m (side s)) = answer s := by
  simp only [decode, main, recover_correct law, answer, continue_correct law s.valid, s.size]
  split
  · rename_i eq
    rw [select, eq, ite_self]
  · rfl

/-- Neither party needs the occurrence index. -/
theorem encode_enough (law : AntitoneExp) (m : Nat) : Enough (encode m) m :=
  Observation.sufficient_of_decoder (fun v => decode m v.1 v.2) (decode_correct law)

end AsIf.SoftmaxArgmax.Prefix
