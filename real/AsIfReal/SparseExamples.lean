import AsIfReal.SparseIntervals

/-!
Small certificates for large alphabets. Only the listed endpoints and
one candidate allocation are evaluated. No proof depends on finding the
intervals, or on trusting the optimizer that suggested them.
-/

namespace AsIfReal.SparseCode

/-- Compute the successive terms of the binomial sum without branching
over positions. Descending products keep kernel reductions small. -/
private def eval (b n : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => eval b n r +
      n.descFactorial (r+1) / (r+1).factorial * b^(r+1)

private theorem eval_eq (b n r : Nat) : sparse b n r = eval b n r := by
  induction r with
  | zero => rw [sparse_zero, eval]
  | succ r ih =>
    rw [extra, ih, Nat.choose_eq_descFactorial_div_factorial]
    rfl

private theorem certified {q p n r m : Nat} (d b cost : Nat) (parts : List (Nat × Nat))
    (room : q ≤ d + p*b)
    (upper : ∀ a : Fin (min n r + 1), b^a.val * sparse d (n-a.val) (r-a.val) ≤ cost)
    (lower : Covers q p n r cost 0 parts) :
    Fits q p n r m ↔ cost ≤ m := by
  refine ⟨lower.lower, fun h => ⟨d,b,room,?_⟩⟩
  exact fun a hn hr => (upper ⟨a,Nat.lt_succ_of_le (le_min hn hr)⟩).trans h

/-- At the optimum the largest class has one forced exception.
Checking zero and two alone would understate the required cost. -/
theorem ten_two (m : Nat) :
    Fits (2^23) 7 10 2 m ↔ 1391570583552 ≤ m := by
  refine certified 131072 1179648 _ [(1165084,0),(1179648,1),(1198372,2)] (by decide) ?_ ?_
  · simp only [eval_eq]
    decide +kernel
  · simp only [Covers, volume, eval_eq]
    decide +kernel

theorem ten_two_middle :
    volume (2^23) 7 10 2 0 1179648 = 773095424001 ∧
    volume (2^23) 7 10 2 1 1179648 = 1391570583552 ∧
    volume (2^23) 7 10 2 2 1179648 = 1391569403904 := by
  simp only [volume, eval_eq]
  decide +kernel

theorem five_three (m : Nat) :
    Fits (2^23) 7 5 3 m ↔ 1496809248572555104 ≤ m := by
  refine certified 381301 1143901 _
    [(1103764,0),(1118481,1),(1143901,2),(1198372,3)] (by decide) ?_ ?_
  · simp only [eval_eq]
    decide +kernel
  · simp only [Covers, volume, eval_eq]
    decide +kernel

theorem byte_one (m : Nat) :
    Fits (2^23) 255 32 1 m ↔ 32893 ≤ m := by
  rw [fits_one]
  omega

theorem byte_two (m : Nat) :
    Fits (2^23) 255 32 2 m ↔ 32893^2 ≤ m := by
  refine certified 893 32893 _ [(32888,0),(32892,1),(32896,2)] (by decide) ?_ ?_
  · simp only [eval_eq]
    decide +kernel
  · simp only [Covers, volume, eval_eq]
    decide +kernel

/-- The base for the two-exception case does not extrapolate to eight. -/
theorem byte_eight (m : Nat) :
    Fits (2^23) 255 32 8 m ↔ 32892^8 ≤ m := by
  refine certified 1148 32892 _
    [(32864,0),(32867,1),(32870,2),(32874,3),(32878,4),
     (32882,5),(32886,6),(32891,7),(32896,8)] (by decide) ?_ ?_
  · simp only [eval_eq]
    decide +kernel
  · simp only [Covers, volume, eval_eq]
    decide +kernel

/-- With at least twelve public bits, reserving the ordinary label
always attains the unrestricted lower bound for this tag space. -/
theorem wide {k : Nat} (lo : 12 ≤ k) (hi : k ≤ 23) (n r m : Nat) :
    Fits (2^23) (2^k-1) n r m ↔ (2^(23-k)+1)^min n r ≤ m := by
  have pos := Nat.two_pow_pos k
  have eq : (2^k-1+1)*2^(23-k) = 2^23 := by
    rw [Nat.sub_add_cancel pos, ← pow_add, Nat.add_sub_of_le hi]
  apply fits_reserved (Nat.le_of_eq eq)
  have lt : 2^(23-k) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.succ_mul] at eq
  rw [Nat.mul_succ]
  omega

theorem complete {k : Nat} (hi : 24 ≤ k) (n r m : Nat) :
    Fits (2^23) (2^k-1) n r m ↔ 1 ≤ m := by
  have enough : 2^23 < 2^k := Nat.pow_lt_pow_right (by decide) hi
  simpa only [Nat.zero_add, one_pow] using (fits_reserved (n := n) (r := r) (m := m) (b := 0) (p := 2^k-1)
    (q := 2^23) (by simp) (by rw [Nat.mul_one]; omega))

end AsIfReal.SparseCode
