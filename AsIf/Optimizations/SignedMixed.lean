import AsIf.Optimizations.SignedStripes

/-!
One binary32 absolute sum can certify any speculative binary64
summation of the same binary32 terms after exact widening. The
factor (1 + d * 2⁻²⁴) covers downward rounding in the guard itself.
We never form the inflated norm on the machine.
-/

namespace AsIf.Optimizations.SignedMixed
open Format Grid IEEE754 EFT SignedDistance
open SignedGuard (fused)
open X86.ISA.FloatOps (f32ToF64Nat)

set_option exponentiation.threshold 4096

private abbrev D := binary64
private abbrev S := binary32

variable {xs ys zs : List Nat} {a b u x d : Nat}

private theorem widen (h : valid S x) :
    valid D (f32ToF64Nat x) ∧
    value D.n (magnitude D (f32ToF64Nat x)) = value S.n (magnitude S x) * 2^925 := by
  have hm := h.2
  have hs := Nat.lt_trans hm S.room
  obtain ⟨fin, eq⟩ := SquareMean.exact_widen hm
  have he : f32ToF64Nat x = D.pack (decide (S.sign ≤ x))
      (f32ToF64Nat (magnitude S x)) := by
    unfold magnitude at *
    simp only [f32ToF64Nat, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs,
      Nat.not_lt.mpr (Nat.le_of_lt hm), Nat.ne_of_lt hm, decide_false, ↓reduceIte]
    split <;> simp [Format.pack]
  have mag : magnitude D (f32ToF64Nat x) = f32ToF64Nat (magnitude S x) := by
    rw [he]
    exact (Format.packed _ (Nat.lt_trans fin D.room)).1
  rw [valid, mag]
  refine ⟨⟨?_, fin⟩, eq⟩
  have : f32ToF64Nat (magnitude S x) < D.sign := Nat.lt_trans fin D.room
  rw [he]
  unfold Format.pack
  split <;> omega

theorem widened (input : ∀ x ∈ xs, valid S x) :
    ∀ z ∈ xs.map f32ToF64Nat, valid D z := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact (widen (input x hx)).1

private theorem widen_mass (input : ∀ x ∈ xs, valid S x) :
    mass D (xs.map f32ToF64Nat) = mass S xs * 2^925 := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have tail := ih (fun z hz => input z (by simp [hz]))
    simp only [mass, List.map_cons, List.sum_cons, Nat.add_mul,
      (widen (input x (by simp))).2] at tail ⊢
    rw [tail]

/-- Unit roundoff of binary32 is 2⁻²⁴. This bound needs no small
dimension condition. The norm must be normal and finite. -/
theorem inflate (order : (xs.map (magnitude S)).Perm zs)
    (magnitudes : OrderDistance.Sum S zs u) (normal : S.n ≤ u) (finite : u < S.inf) :
    2^24 * mass S xs ≤ (2^24 + (xs.length-1)) * value S.n u := by
  have step : S.n * spacing S.n u ≤ value S.n u := by
    unfold value
    rw [ite_eq_right (Nat.ne_of_gt (Nat.div_pos normal S.nt))]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h := magnitudes.submass finite (List.Sublist.refl _)
  rw [← (order.map _).sum_nat, ← order.length_eq, List.length_map] at h
  have e := Nat.mul_le_mul_left S.n h
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_left_comm] at e
  rw [Nat.add_mul]
  exact Nat.le_trans e (Nat.add_le_add_left (Nat.mul_le_mul_left _ step) _)
/-- A binary64 witness for the inflated norm. In binary64 grid units
it is the binary32 grid value times (2²⁴+d) times 2⁹⁰¹. Only this proof
needs the witness. -/
private theorem virtual_norm (normal : S.n ≤ u) (finite : u < S.inf)
    (limit : d < 2^26) :
    ∃ w, D.n ≤ w ∧ w + d < D.inf ∧
      value D.n w = (2^24+d) * value S.n u * 2^901 := by
  obtain ⟨m, e, hm, he, hv⟩ := HypotExact.f32_value_decomp finite
  have small : (2^24+d) * m < 2^51 :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left hm (by omega))
      (Nat.mul_le_mul_right (2^24) (show 2^24+d ≤ 2^27 by omega))
  obtain ⟨w, _, eq⟩ := HypotExact.exact_binary64 (Nat.lt_trans small (by decide))
    (show e + 901 ≤ 2045 by omega)
  have hi : w < 0x5000000000000000 := by
    apply Nat.lt_of_not_ge
    intro ge
    have le : 2^1205 ≤ value D.n w :=
      Nat.le_trans (by decide +kernel) (Grid.monotone D.nt ge)
    rw [eq] at le
    exact Nat.not_le_of_lt
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (show 0 < 2^(e+901) from Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left (2^51) (Nat.pow_le_pow_right (by decide)
          (show e+901 ≤ 1154 by omega)))) le
  have val : value D.n w = (2^24+d) * value S.n u * 2^901 := by
    rw [eq, hv, Nat.pow_add]
    ac_rfl
  refine ⟨w, ?_, by change w+d < 0x7ff0000000000000; omega, val⟩
  apply Nat.le_of_not_gt
  intro lt
  have pos : 1 ≤ value S.n u :=
    Nat.le_trans (by decide +kernel) (monotone S.nt normal)
  have lower : value D.n D.n ≤ value D.n w := by
    rw [val]
    exact Nat.le_trans (by decide +kernel)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 1 ≤ 2^24+d by omega) pos))
  exact Nat.not_le_of_lt (increasing D.nt lt) lower

def factor (d : Nat) := d * (2^24 + d)

/-- The runtime forms d(2²⁴+d) as an integer, then converts exactly
and scales by 2⁻⁷⁶. -/
def coefficient (d : Nat) :=
  fmul D .rn 0 (OrderedMean.count (factor d)) 0x3b30000000000000

theorem factor_limit (limit : d < 2^26) : factor d < 2^53 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right limit (show 0 < 2^24+d by omega))
    (Nat.mul_le_mul_left (2^26) (show 2^24+d ≤ 2^27 by omega))

theorem coeff (pos : 0 < d) (limit : d < 2^26) :
    coefficient d < D.inf ∧ value D.n (coefficient d) = factor d * 2^998 :=
  SignedGuard.times_power (s := 998) (Nat.mul_pos pos (by omega))
    (factor_limit limit) (by decide) (by decide +kernel)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (factor_limit limit))) (by decide))
private theorem bound {w : Nat} (input : ∀ x ∈ xs, valid S x)
    (perm : (xs.map f32ToF64Nat).Perm ys) (speculation : Tree D ys a w)
    (order : (xs.map (magnitude S)).Perm zs) (magnitudes : OrderDistance.Sum S zs u)
    (normal : S.n ≤ u) (finite : u < S.inf) (hd : d = xs.length-1) (limit : d < 2^26) :
    let b := (xs.map f32ToF64Nat).foldl (fadd D .rn 0) 0
    valid D a ∧ valid D b ∧ D.n * (signedVal D a - signedVal D b).natAbs ≤
      d * ((2^24+d) * value S.n u * 2^901) := by
  obtain ⟨v, hv, safe, eq⟩ := virtual_norm normal finite limit
  have m : mass D (xs.map f32ToF64Nat) ≤ value D.n v := by
    have e := inflate order magnitudes normal finite
    rw [← hd] at e
    rw [eq, widen_mass input, show 2^925 = 2^24 * 2^901 by decide +kernel,
      ← Nat.mul_assoc, Nat.mul_comm _ (2^24)]
    exact Nat.mul_le_mul_right _ e
  have e := SignedDistance.upper (serial (widened input)) speculation perm m hv
    (by rw [List.length_map, ← hd]; change d ≤ 2^52; omega)
    (by rwa [List.length_map, ← hd])
  rw [List.length_map, ← hd, eq, show ∀ x y : Int, (x-y).natAbs = (y-x).natAbs by intros; omega] at e
  exact ⟨e.2.1, e.1, e.2.2⟩

private theorem radius {z : Nat} (positive : 0 < d) (limit : d < 2^26) (finite : u < S.inf)
    (diff : D.n * z ≤ d * ((2^24+d) * value S.n u * 2^901)) :
    2^D.q * z ≤ value D.n (coefficient d) * value D.n (f32ToF64Nat u) := by
  have e := Nat.mul_le_mul_left (2^1022) diff
  rw [← Nat.mul_assoc] at e
  rw [(coeff positive limit).2, (SquareMean.exact_widen finite).2]
  refine Nat.le_trans e (Nat.le_of_eq ?_)
  rw [factor, show 2^1022 = 2^998 * 2^24 by decide +kernel,
    show 2^HypotExact.f32ToF64Shift = 2^24 * 2^901 by decide +kernel]
  ac_rfl

def serial32 (xs : List Nat) :=
  f64ToF32Mode .rn ((xs.map f32ToF64Nat).foldl (fadd D .rn 0) 0)

def check (xs : List Nat) (a u : Nat) : Nat :=
  let c := coefficient (xs.length-1)
  let lo := fused true c (f32ToF64Nat u) a
  let hi := fused false c (f32ToF64Nat u) a
  if 32 ≤ xs.length ∧ xs.length ≤ 2^26 ∧ S.n ≤ u ∧ u < S.inf ∧
      lo = hi ∧ lo % S.sign ≠ 0 then hi
  else serial32 xs

theorem independent {w : Nat} (input : ∀ x ∈ xs, valid S x)
    (perm : (xs.map f32ToF64Nat).Perm ys) (speculation : Tree D ys a w)
    (order : (xs.map (magnitude S)).Perm zs) (magnitudes : OrderDistance.Sum S zs u) :
    check xs a u = serial32 xs := by
  unfold check
  dsimp only
  split
  · rename_i guard
    obtain ⟨length, cap, normal, finite, eq, nz⟩ := guard
    have pos : 0 < xs.length-1 := by omega
    have limit : xs.length-1 < 2^26 := by omega
    obtain ⟨ha, hb, diff⟩ := bound input perm speculation order magnitudes normal finite rfl limit
    exact SignedGuard.guarded ha hb (SquareMean.exact_widen finite).1 (coeff pos limit).1
      (radius pos limit finite diff) eq nz
  · rfl

def run (ks km : Nat) (xs : List Nat) :=
  let a := Striped.tree SignedStripes.signed ks (xs.map f32ToF64Nat)
  let u := OrderedStripes.tree S km (xs.map (magnitude S))
  check xs a u

/-- The observable result is the returned binary32 word. The reference
widens the finite terms, sums serially from +0 in binary64, then narrows.
Both trees may have any power-of-two stripe width and a scalar tail. -/
theorem correct (ks km : Nat) (input : ∀ x ∈ xs, valid S x) :
    run ks km xs = serial32 xs := by
  have finite : ∀ x ∈ xs.map (magnitude S), x ≤ S.inf := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_of_lt (input z hz).2
  obtain ⟨_, perm, _, sum⟩ := Striped.tree_correct (f := SignedStripes.signed) ks (widened input)
  obtain ⟨_, order, norm⟩ := OrderedStripes.tree_correct km finite
  exact independent input perm sum order norm

end AsIf.Optimizations.SignedMixed
