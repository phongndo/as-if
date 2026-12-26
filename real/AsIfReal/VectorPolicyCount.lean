import AsIfReal.VectorPolicy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Number of deterministic vector-length functions

Count functions on all natural requests. At fixed capacity m, index the
ambiguous band backwards from 2m − 2 and record the shortfall m − VL.
The successive alphabet sizes are 2, 2, 3, 3, … . Each tuple of answers
extends uniquely to a legal function. The count concerns the oracle
model, independent of which choices implementations provide.
-/

namespace AsIfReal.VectorPolicy

open AsIf.RISCV.VectorLength

variable {m n : Nat} {P : Family}

abbrev Choices (m : Nat) := ∀ i : Fin (m-2), Fin (i.val/2 + 2)

private def request (m : Nat) (i : Fin (m-2)) := 2*m - 2 - i.val

private def index (h : n ∈ band m) : Fin (m-2) :=
  ⟨2*m - 2 - n, by rw [mem_band] at h; omega⟩

private def encode (f : {f : VL // Legal m f}) : Choices m := fun i =>
  ⟨m - f.val (request m i), by
    have h := f.property (request m i)
    unfold Allowed at h
    unfold request at h ⊢
    omega⟩

private def expand (a : Choices m) (n : Nat) : Nat :=
  if h : n ∈ band m then m - (a (index h)).val else min n m

private theorem expand_legal (pos : 0 < m) (a : Choices m) : Legal m (expand a) := by
  intro q
  unfold expand
  split
  · rename_i h
    have bound := (a (index h)).isLt
    have eq : (index h).val = 2*m - 2 - q := rfl
    have range := mem_band.mp h
    unfold Allowed
    omega
  · exact max_allowed _ pos

/-- At position i, the legal shortfalls are exactly 0 through ⌊i/2⌋+1.
The equivalence holds for any positive capacity. -/
def legalEquiv (pos : 0 < m) : {f : VL // Legal m f} ≃ Choices m where
  toFun := encode
  invFun a := ⟨expand a, expand_legal pos a⟩
  left_inv f := by
    apply Subtype.ext
    funext q
    change expand (encode f) q = f.val q
    have h := f.property q
    unfold expand
    split
    · rename_i hit
      have eq : request m (index hit) = q := by
        have := mem_band.mp hit
        exact Nat.sub_sub_self (show q ≤ 2*m-2 by omega)
      change m - (m - f.val (request m (index hit))) = _
      rw [eq, Nat.sub_sub_self h.2.1]
    · rename_i miss
      rw [mem_band] at miss
      unfold Allowed at h
      omega
  right_inv a := by
    funext i
    apply Fin.ext
    have hit : request m i ∈ band m := by rw [mem_band]; unfold request; omega
    have eq : index hit = i :=
      Fin.ext (Nat.sub_sub_self (show i.val ≤ 2*m-2 by omega))
    change m - expand a (request m i) = (a i).val
    rw [expand, dite_eq_left hit, eq]
    have := (a i).isLt
    omega

theorem legalEquiv_apply (pos : 0 < m) (f : {f : VL // Legal m f}) (i : Fin (m-2)) :
    (legalEquiv pos f i).val = m - f.val (2*m - 2 - i.val) := rfl

theorem legal_product (pos : 0 < m) :
    Nat.card {f : VL // Legal m f} = ∏ i ∈ Finset.range (m-2), (i/2+2) := by
  rw [Nat.card_congr (legalEquiv pos), Choices, Nat.card_pi]
  simp only [Nat.card_fin]
  exact Fin.prod_univ_eq_prod_range (fun i => i/2+2) _

private theorem pairs (r : Nat) :
    (∏ i ∈ Finset.range (2*r), (i/2+2)) = (r+1).factorial ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      show (2*r+1)/2 = r by omega, show 2*r/2 = r by omega,
      Nat.factorial_succ (r+1), Nat.mul_pow, Nat.mul_comm ((r+2)^2),
      pow_two (r+2), Nat.mul_assoc]

theorem legal_even (r : Nat) (pos : 0 < r) :
    Nat.card {f : VL // Legal (2*r) f} = r.factorial ^ 2 := by
  cases r with
  | zero => contradiction
  | succ r =>
    rw [legal_product (by omega), show 2*(r+1)-2 = 2*r by omega, pairs]

theorem legal_counts :
    Nat.card {f : VL // Legal 4 f} = 4 ∧
    Nat.card {f : VL // Legal 8 f} = 576 ∧
    Nat.card {f : VL // Legal 16 f} = 1625702400 :=
  ⟨legal_even 2 (by decide), legal_even 4 (by decide), legal_even 8 (by decide)⟩

theorem configured_count_at (hm : Capacity m) :
    Nat.card {f : VL // Configured m f} = 2 := by
  classical
  have ne : maximal m ≠ balanced m := by
    intro eq
    have h := congrFun eq (m+1)
    unfold Capacity at hm
    unfold maximal balanced at h
    rw [ite_eq_left (by omega)] at h
    omega
  rw [Nat.subtype_card {maximal m, balanced m} (fun f => by simp [Configured])]
  simp [ne]

/-- At request 32 the capacity must be returned, so summing counts
across the three capacities cannot count any function twice. -/
theorem vl_injective (legal : ∀ x : Policy P, Legal x.m x.vl) :
    Function.Injective (Policy.vl (P := P)) := by
  have read (x : Policy P) : x.vl 32 = x.m := by
    have hm := x.cap
    unfold Capacity at hm
    exact (legal x 32).2.2.2.2.2 (by omega)
  intro x y eq
  have cap := (read x).symm.trans ((congrFun eq 32).trans (read y))
  cases x
  cases y
  simp only at eq cap
  subst_vars
  rfl

/-- A legal subfamily can omit any of the capacities. Each fiber is
finite by its embedding in the corresponding product of replies. -/
theorem count_eq_sum (legal : ∀ x : Policy P, Legal x.m x.vl) :
    Nat.card (Set.range (Policy.vl (P := P))) =
      Nat.card {f : VL // P 4 f} + Nat.card {f : VL // P 8 f} + Nat.card {f : VL // P 16 f} := by
  let caps : Finset Nat := {4,8,16}
  have mem (m) : m ∈ caps ↔ Capacity m := by simp [caps, Capacity]
  let split : Policy P ≃ Σ m : caps, {f : VL // P m.val f} :=
    { toFun x := ⟨⟨x.m,(mem _).mpr x.cap⟩,x.vl,x.valid⟩
      invFun x := ⟨x.1.val,x.2.val,(mem _).mp x.1.property,x.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let _ (m : caps) : Finite {f : VL // P m.val f} := by
    have hm := (mem _).mp m.property
    have pos : 0 < m.val := by unfold Capacity at hm; omega
    let includeRule (f : {f : VL // P m.val f}) : {f : VL // Legal m.val f} :=
      ⟨f.val, legal ⟨m.val,f.val,hm,f.property⟩⟩
    refine Finite.of_injective (legalEquiv pos ∘ includeRule) ?_
    intro x y eq
    have same := congrArg Subtype.val ((legalEquiv pos).injective eq)
    exact Subtype.ext same
  rw [Nat.card_range_of_injective (vl_injective legal), Nat.card_congr split, Nat.card_sigma,
    Finset.sum_coe_sort caps (fun m => Nat.card {f : VL // P m f})]
  simp [caps, Nat.add_assoc]

theorem legal_count : Nat.card (Set.range (Policy.vl (P := Legal))) = 1625702980 := by
  obtain ⟨a,b,c⟩ := legal_counts
  rw [count_eq_sum (fun x => x.valid), a, b, c]

theorem configured_count : Nat.card (Set.range (Policy.vl (P := Configured))) = 6 := by
  rw [count_eq_sum (fun x => configured_legal x.cap x.valid),
    configured_count_at (.inl rfl), configured_count_at (.inr (.inl rfl)),
    configured_count_at (.inr (.inr rfl))]

end AsIfReal.VectorPolicy
