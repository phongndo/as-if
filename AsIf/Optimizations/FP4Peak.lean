import AsIf.Optimizations.NVGrid
import AsIf.Optimizations.GridScale

/-!
Largest odd part of an integer dot with independent E2M1 nibbles.

Strip a common power of two from the fixed integer coefficients until
one is odd. This does not change any nonzero odd part. A candidate with
one multiplier of magnitude 3 and the rest 12 suffices. Only two classes
of coefficients can win, odd and twice odd. This extends the NVGrid test beyond its
bound on the smallest odd coefficient.
-/

namespace AsIf.FP4Peak
open NVBlock FP8MXFP4 NVGrid Grid

def Normalized (cs : List Int) : Prop := ∃ c ∈ cs, c.natAbs % 2 = 1

/-- Start with all signs aligned at magnitude 12. Lower just this
coefficient's multiplier to 3. Divide by two in the second case. -/
def candidate (s x : Nat) :=
  if x % 2 = 1 then 12 * s - 9 * x
  else if x % 4 = 2 then (12 * s - 9 * x) / 2 else 0

def scores (cs : List Int) := cs.map (fun c => candidate (l1 cs) c.natAbs)
def peak (cs : List Int) := (scores cs).max?.getD 0

private theorem small {c : Int} {cs : List Int} (mem : c ∈ cs) : c.natAbs ≤ l1 cs := by
  obtain ⟨left, right, eq⟩ := List.append_of_mem mem
  simp only [eq, l1, List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
  omega

theorem le_peak {cs : List Int} {c : Int} (mem : c ∈ cs) :
    candidate (l1 cs) c.natAbs ≤ peak cs := by
  have hit : candidate (l1 cs) c.natAbs ∈ scores cs := List.mem_map_of_mem mem
  unfold peak
  cases eq : (scores cs).max? with
  | none => rw [List.max?_eq_none_iff.mp eq] at hit; contradiction
  | some m => exact (List.max?_eq_some_iff.mp eq).2 _ hit

theorem floor {cs : List Int} (h : Normalized cs) : 3 * l1 cs ≤ peak cs := by
  obtain ⟨c, mem, odd⟩ := h
  have := small mem
  have top := le_peak mem
  rw [candidate, ite_eq_left odd] at top
  omega

private theorem nibble : ∀ n : Nibble,
    (mxfp4Int2 n.val % 4 ≠ 0 → (mxfp4Int2 n.val).natAbs ≤ 6) ∧
    (mxfp4Int2 n.val % 2 = 1 → (mxfp4Int2 n.val).natAbs ≤ 3) := by
  decide +kernel

/-- A sum off the four-unit lattice contains at least one off-lattice
term. Charge its loss against the all-12 bound. -/
private theorem loss {cs : List Int} {z : Int} (dot : Attain cs z) (off : z % 4 ≠ 0) :
    ∃ c ∈ cs, (c.natAbs % 2 = 1 ∧ z.natAbs + 6 * c.natAbs ≤ 12 * l1 cs) ∨
      (c.natAbs % 4 = 2 ∧ z.natAbs + 9 * c.natAbs ≤ 12 * l1 cs) := by
  induction dot with
  | nil => contradiction
  | @cons c cs z n tail ih =>
    have tri := Int.natAbs_add_le (c * mxfp4Int2 n.val) z
    rw [Int.natAbs_mul] at tri
    rw [show l1 (c :: cs) = c.natAbs + l1 cs by rfl]
    by_cases prev : z % 4 ≠ 0
    · obtain ⟨a, mem, hit⟩ := ih prev
      have := mxfp4_int2_bound n.val
      have cap := Nat.mul_le_mul_left c.natAbs
        (show (mxfp4Int2 n.val).natAbs ≤ 12 by omega)
      exact ⟨a, List.mem_cons_of_mem _ mem, by omega⟩
    have term : c * mxfp4Int2 n.val % 4 ≠ 0 := by omega
    rw [Int.mul_emod] at term
    have c4 : c % 4 ≠ 0 := fun h => by simp [h] at term
    have n4 : mxfp4Int2 n.val % 4 ≠ 0 := fun h => by simp [h] at term
    have bound := tail.bound.1
    refine ⟨c, List.mem_cons_self, ?_⟩
    by_cases even : c % 4 = 2
    · rw [even] at term
      have odd : mxfp4Int2 n.val % 2 = 1 := by omega
      have cap := Nat.mul_le_mul_left c.natAbs ((nibble n).2 odd)
      exact .inr ⟨by omega, by omega⟩
    · have cap := Nat.mul_le_mul_left c.natAbs ((nibble n).1 n4)
      exact .inl ⟨by omega, by omega⟩

/-- A possibly even significand already suffices for the upper bound.
No more than two low bits need to be removed. -/
theorem factor {cs : List Int} {z : Int} (h : Normalized cs) (dot : Attain cs z) :
    ∃ m k : Nat, z.natAbs = m * 2^k ∧ m ≤ peak cs ∧ k ≤ 2 := by
  by_cases odd : z % 2 = 1
  · obtain ⟨c, mem, parity, cap⟩ := dot.bound.2 odd
    have p := le_peak mem
    rw [candidate, ite_eq_left parity] at p
    exact ⟨z.natAbs, 0, by omega, by omega, by decide⟩
  by_cases top : z % 4 = 0
  · have := floor h
    have := dot.bound.1
    exact ⟨z.natAbs / 4, 2, by omega, by omega, by decide⟩
  obtain ⟨c, mem, hit⟩ := loss dot top
  have le := small mem
  have p := le_peak mem
  unfold candidate at p
  exact ⟨z.natAbs / 2, 1, by omega, by split at p <;> (try split at p) <;> omega, by decide⟩

/-- The bound is sharp. The attaining significand is odd and the
required weight choices use only ±3 and ±12 in half units. -/
theorem attained {cs : List Int} (h : Normalized cs) :
    peak cs % 2 = 1 ∧ ∃ k : Nat, k ≤ 1 ∧ Attain cs (↑(peak cs * 2^k : Nat)) := by
  have pos := floor h
  obtain ⟨a, ha, parity⟩ := h
  have := small ha
  have hit : peak cs ∈ scores cs := by
    unfold peak
    cases eq : (scores cs).max? with
    | none =>
      have mem : candidate (l1 cs) a.natAbs ∈ scores cs := List.mem_map_of_mem ha
      rw [List.max?_eq_none_iff.mp eq] at mem
      contradiction
    | some m => exact List.max?_mem eq
  obtain ⟨c, mem, eq⟩ := List.mem_map.mp hit
  have le := small mem
  have witness := Attain.probe mem
  change candidate (l1 cs) c.natAbs = peak cs at eq
  unfold candidate at eq
  split at eq
  · refine ⟨by omega, 0, by decide, ?_⟩
    rwa [show (↑(peak cs * 2^0 : Nat) : Int) =
      12 * (l1 cs : Int) - 9 * (c.natAbs : Int) by omega]
  · split at eq
    · refine ⟨by omega, 1, by decide, ?_⟩
      rwa [show (↑(peak cs * 2^1 : Nat) : Int) =
        12 * (l1 cs : Int) - 9 * (c.natAbs : Int) by omega]
    · omega

def AllFit (f : Format) (cs : List Int) (scale : Nat) : Prop :=
  ∀ z, Attain cs z → ∃ i < f.inf, value f.n i = z.natAbs * scale

private theorem product (a b i j : Nat) :
    a * 2^i * (b * 2^j) = a * b * 2^(i+j) := by rw [Nat.pow_add]; ac_rfl

/-- Integer scale counts are measured in minimum subnormals. The two
tests separately characterize exponent range and significand precision.
The maximizing nibble choices for the tests may differ. -/
theorem all_fit_iff (f : Format) {cs : List Int} (hc : Normalized cs)
    {m : Nat} (odd : m % 2 = 1) (e : Nat) :
    AllFit f cs (m * 2^e) ↔
      12 * l1 cs * (m * 2^e) ≤ value f.n f.last ∧ peak cs * m < 2 * f.n := by
  constructor
  · intro h
    obtain ⟨i, fi, eq⟩ := h _ (Attain.top cs)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at eq
    obtain ⟨parity, k, _, witness⟩ := attained hc
    obtain ⟨j, _, hi⟩ := h _ witness
    rw [Int.natAbs_natCast, product] at hi
    refine ⟨?_, odd_mant_lt f hi ?_⟩
    · change (12 : Int).natAbs * _ * _ ≤ _
      rw [← eq]
      exact monotone f.nt (show i ≤ f.inf - 1 by omega)
    · rw [Nat.mul_mod, parity, odd]
  · rintro ⟨hi, lo⟩ z dot
    have bound := Nat.le_trans (Nat.mul_le_mul_right _ dot.bound.1) hi
    obtain ⟨a, k, eq, cap, _⟩ := factor hc dot
    rw [eq, product] at bound ⊢
    exact EFT.exists_code_of_mant f
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ cap) lo) bound

/-- The odd-sum cutoff alone would admit this Q8 group. With scale
15 × 2047, an even integer sum still needs a 25-bit significand. -/
theorem both_needed :
    maxOdd [127, 2] = 405 ∧ 405 * (15 * 2047) < 2^24 ∧
    peak [127, 2] = 765 ∧ ¬ AllFit Format.binary32 [127, 2] (15 * 2047 * 2^115) := by
  have hc : Normalized [127, 2] := ⟨127, by simp, by decide⟩
  rw [all_fit_iff Format.binary32 hc (by decide : (15 * 2047) % 2 = 1) 115]
  decide +kernel

end AsIf.FP4Peak
