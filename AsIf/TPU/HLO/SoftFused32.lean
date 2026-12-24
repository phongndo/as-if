import AsIf.TPU.HLO.Soft32
import AsIf.Math64.Fma
import AsIf.Math64.Fmaf
import AsIf.Math64.Parts
import AsIf.MathCore.Word

/-!
The binary32 sum, difference, product and fused multiply-add of `Soft32`, which use integers only,
are those of `AsIf.MathCore` for all words. Every result has one rounding, in `soft32_store`. An
integer that lost bits before it is the odd one of its two neighbors, and no midpoint is odd.
-/

namespace AsIf.Math64.Soft32
open Grid Format Fused EFT Widen Parts

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! Numbers and their odd neighbors -/

/-- `v` is `N` in units of `K`, or it is odd and its neighbors enclose `N`. -/
def Near (N K v : Nat) : Prop := N = v*K ∨ (v % 2 = 1 ∧ v*K < N + K ∧ N < v*K + K)

/-- Another unit. -/
theorem Near.unit {N K N' K' v x y : Nat} (h : Near N K v) (hx : 0 < x) (hy : 0 < y)
    (eN : N'*x = N*y) (eK : K'*x = K*y) : Near N' K' v := by
  have e : v*K'*x = v*K*y := by rw [Nat.mul_assoc, eK, Nat.mul_assoc]
  rcases h with h | ⟨o, a, b⟩
  · left
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [eN, e, h]
  · right
    refine ⟨o, Nat.lt_of_mul_lt_mul_right (a := x) ?_, Nat.lt_of_mul_lt_mul_right (a := x) ?_⟩
    · rw [Nat.add_mul, e, eN, eK, ← Nat.add_mul]
      exact Nat.mul_lt_mul_of_pos_right a hy
    · rw [Nat.add_mul, e, eN, eK, ← Nat.add_mul]
      exact Nat.mul_lt_mul_of_pos_right b hy

/-- Two numbers on the same side of every midpoint have one rounding. -/
theorem round_cut (f : Format) {d e a b : Nat} (hd : 0 < d) (he : 0 < e)
    (h : ∀ i < f.inf, Above (d * value f.n i) (d * value f.n (i+1)) i a ↔
      Above (e * value f.n i) (e * value f.n (i+1)) i b) : round f d a = round f e b := by
  obtain ⟨la, ca⟩ := round_correct f hd a
  obtain ⟨lb, cb⟩ := round_correct f he b
  have same : ∀ i < f.inf, (i < round f d a ↔ i < round f e b) := fun i hi =>
    (ca i hi).trans ((h i hi).trans (cb i hi).symm)
  rcases Nat.lt_trichotomy (round f d a) (round f e b) with l | e | l
  · exact absurd ((same _ (Nat.lt_of_lt_of_le l lb)).mpr l) (Nat.lt_irrefl _)
  · exact e
  · exact absurd ((same _ (Nat.lt_of_lt_of_le l la)).mp l) (Nat.lt_irrefl _)

/-- The sum of two adjacent numbers, which is twice their midpoint. -/
theorem midpoint_form (i : Nat) :
    ∃ a t, a < 2^24 ∧ value S.n i + value S.n (i+1) = (2*a+1)*2^t := by
  refine ⟨Dyadic.mant S.n i, Dyadic.shift S.n i, ?_, ?_⟩
  · have := Nat.mod_lt i S.nt
    have n : S.n = 2^23 := rfl
    unfold Dyadic.mant
    split <;> omega
  · rw [step S.nt, Dyadic.fields, show spacing S.n i = 2^Dyadic.shift S.n i from rfl, Nat.add_mul,
      Nat.mul_assoc, Nat.one_mul]
    omega

/-- In units of `2^k/2^j`, a midpoint of binary32 is an even integer or at most `2^25 - 1`. -/
theorem midpoint_even {j k v : Nat} (h : k + 2 ≤ j ∨ 2^25 ≤ v) (i : Nat) :
    (∃ M, 2^j * (value S.n i + value S.n (i+1)) = 2*(2*M*2^k)) ∨
      (2^j * (value S.n i + value S.n (i+1)) ≤ 2*((2^25-1)*2^k) ∧ 2^25 ≤ v) := by
  obtain ⟨a, t, ha, e⟩ := midpoint_form i
  rw [e]
  have two : 2^j*((2*a+1)*2^t) = (2*a+1)*2^(t+j) := by rw [Nat.pow_add]; ac_rfl
  rw [two]
  by_cases c : k + 2 ≤ t + j
  · refine .inl ⟨(2*a+1)*2^(t+j-k-2), ?_⟩
    have : 2^(t+j) = 2*(2*(2^(t+j-k-2)*2^k)) := by
      rw [← Nat.pow_add, ← Nat.pow_succ', ← Nat.pow_succ']; congr 1; omega
    rw [this]; ac_rfl
  · refine .inr ⟨?_, h.resolve_left (by omega)⟩
    calc (2*a+1)*2^(t+j) ≤ (2^25-1)*2^(k+1) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 2*((2^25-1)*2^k) := by rw [show 2^(k+1) = 2*2^k from Nat.pow_succ']; ac_rfl

/-- **Rounding after a sticky bit.** `N/d` and `v*2^k/2^j` have one rounding if `v` is `N/d` in
units of `2^k/2^j` or its odd neighbor, and in the second case the unit is less than half a number,
or `v` has 26 bits. -/
theorem round_near {N d v j k : Nat} (hd : 0 < d) (h : Near (N*2^j) (d*2^k) v)
    (big : N*2^j ≠ v*(d*2^k) → k + 2 ≤ j ∨ 2^25 ≤ v) :
    round S d N = round S (2^j) (v*2^k) := by
  have hj := Nat.two_pow_pos j
  have hk := Nat.two_pow_pos k
  apply round_cut S hd hj
  intro i _
  unfold Above
  rw [← Nat.mul_add, ← Nat.mul_add]
  generalize he : value S.n i + value S.n (i+1) = s
  -- Both comparisons in units of `d/2^j`.
  have lt : d*s < 2*N ↔ d*(2^j*s) < 2*(N*2^j) := by
    rw [show d*(2^j*s) = d*s*2^j by ac_rfl, ← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_right hj).symm
  have eq : d*s = 2*N ↔ d*(2^j*s) = 2*(N*2^j) := by
    rw [show d*(2^j*s) = d*s*2^j by ac_rfl, ← Nat.mul_assoc]
    exact (Nat.mul_right_cancel_iff hj).symm
  have lt' : 2^j*s < 2*(v*2^k) ↔ d*(2^j*s) < 2*(v*(d*2^k)) := by
    rw [show 2*(v*(d*2^k)) = d*(2*(v*2^k)) by ac_rfl]
    exact (Nat.mul_lt_mul_left hd).symm
  have eq' : 2^j*s = 2*(v*2^k) ↔ d*(2^j*s) = 2*(v*(d*2^k)) := by
    rw [show 2*(v*(d*2^k)) = d*(2*(v*2^k)) by ac_rfl]
    exact (Nat.mul_right_inj (Nat.ne_of_gt hd)).symm
  rw [lt, eq, lt', eq']
  by_cases exact : N*2^j = v*(d*2^k)
  · rw [exact]
  obtain ⟨o, a, b⟩ := h.resolve_left exact
  rcases midpoint_even (big exact) i with ⟨M, m⟩ | ⟨m, v25⟩
  · rw [he] at m
    rw [m, show d*(2*(2*M*2^k)) = 2*(2*M*(d*2^k)) by ac_rfl]
    generalize d*2^k = K at a b exact
    generalize N*2^j = T at a b exact
    rcases Nat.lt_or_ge (2*M) v with l | g
    · have := Nat.mul_le_mul_right K (show 2*M + 1 ≤ v by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have := Nat.mul_le_mul_right K (show v + 1 ≤ 2*M by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  · rw [he] at m
    have m := Nat.mul_le_mul_left d m
    rw [show d*(2*((2^25-1)*2^k)) = 2*((2^25-1)*(d*2^k)) by ac_rfl] at m
    generalize d*(2^j*s) = X at m
    have pos : 0 < d*2^k := Nat.mul_pos hd hk
    generalize d*2^k = K at a b exact m pos
    generalize N*2^j = T at a b exact
    have := Nat.mul_le_mul_right K (show (2^25-1) + 1 ≤ v by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-! The rounding step -/

theorem clz_eq (m : W) : (clz m).toNat = 31 - m.toNat.log2 := by
  unfold clz
  rw [BitVec.toNat_ofNat]
  omega

theorem clzll_eq (m : W64) : (clzll m).toNat = 63 - m.toNat.log2 := by
  unfold clzll
  rw [BitVec.toNat_ofNat]
  omega

theorem and_one (x : W) : (x &&& 1#32).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]
  exact Nat.and_one_is_mod _

/-- **`soft32_store`** is one rounding of the integer `m` in units of `2^(k-8)`, that is of
`2^(k-157)`. -/
theorem store_round {m k : W} (hm : 0 < m.toNat) (hk : k.toNat ≤ 500) :
    (soft32_store m k).toNat = round S (2^8) (m.toNat * 2^k.toNat) := by
  have lm := m.isLt
  have l1 := Nat.log2_self_le (Nat.ne_of_gt hm)
  have l2 := Nat.lt_log2_self (n := m.toNat)
  have l3 : m.toNat.log2 < 32 := (Nat.log2_lt (Nat.ne_of_gt hm)).mpr lm
  have cz := clz_eq m
  obtain ⟨n, en, nk, hn⟩ : ∃ n : W, cond (BitVec.ult (clz m) k) (clz m) k = n ∧
      n.toNat ≤ 31 - m.toNat.log2 ∧
      (n.toNat = k.toNat ∨ (n.toNat = 31 - m.toNat.log2 ∧ n.toNat < k.toNat)) := by
    rw [show BitVec.ult (clz m) k = decide ((clz m).toNat < k.toNat) from BitVec.ult_eq_decide ..]
    by_cases c : (clz m).toNat < k.toNat
    · rw [decide_eq_true c]; exact ⟨clz m, rfl, by omega, .inr ⟨cz, c⟩⟩
    · rw [decide_eq_false c]; exact ⟨k, rfl, by omega, .inl rfl⟩
  generalize m.toNat.log2 = l at *
  have v1 : m.toNat*2^n.toNat < 2^32 := by
    calc m.toNat*2^n.toNat < 2^(l+1)*2^n.toNat := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ ≤ 2^32 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have v2 : k.toNat - n.toNat = 0 ∨ 2^31 ≤ m.toNat*2^n.toNat := by
    rcases hn with h | h
    · left; omega
    · right
      calc 2^31 = 2^l*2^n.toNat := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ l1
  have hv : (m <<< n.toNat).toNat = m.toNat*2^n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt v1
  have he : (k - n).toNat = k.toNat - n.toNat := by rw [BitVec.toNat_sub]; omega
  have exp : m.toNat*2^k.toNat = m.toNat*2^n.toNat*2^(k.toNat - n.toNat) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  rw [exp, ← hv, ← he]
  rw [← hv, ← he] at v2
  have le : (k - n).toNat ≤ 500 := by omega
  unfold soft32_store
  dsimp only
  rw [en]
  clear hv v1 exp he hn nk en
  generalize m <<< n.toNat = v at *
  generalize k - n = b at *
  have lv := v.isLt
  have enc := (Dyadic.encoding (n := 2^31) (e := b.toNat) (m := v.toNat) (by decide) lv v2).1
  have near := narrow_correct (n := 2^23) (d := 2^8) (by decide) (by decide)
    (2^31*b.toNat + v.toNat)
  rw [show 2^8*2^23 = 2^31 from rfl, enc] at near
  rw [round_of_nearest S (by decide) near]
  have cq : (v >>> 8).toNat = v.toNat / 2^8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have cr : ((v &&& 255#32) + ((v >>> 8) &&& 1#32)).toNat = v.toNat % 2^8 + v.toNat / 2^8 % 2 := by
    rw [BitVec.toNat_add, and_one, cq, BitVec.toNat_and, show (255#32).toNat = 2^8-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have cc : ((b <<< 23) + (v >>> 8)).toNat = 2^23*b.toNat + v.toNat / 2^8 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, cq]
    omega
  generalize (v &&& 255#32) + ((v >>> 8) &&& 1#32) = r at cr ⊢
  generalize (b <<< 23) + (v >>> 8) = c at cc ⊢
  have inf : S.inf = 0x7f800000 := rfl
  have clamp (c : W) : (cond (BitVec.ult c 0x7f800000#32) c 0x7f800000#32).toNat =
      min c.toNat S.inf := by
    rw [show BitVec.ult c 0x7f800000#32 = decide (c.toNat < 0x7f800000) from
      BitVec.ult_eq_decide .., inf]
    by_cases l : c.toNat < 0x7f800000
    · rw [decide_eq_true l, Bool.cond_true]; omega
    · rw [decide_eq_false l, Bool.cond_false]
      change 0x7f800000 = _
      omega
  rw [clamp, show BitVec.ult 128#32 r = decide (128 < r.toNat) from BitVec.ult_eq_decide ..]
  congr 1
  unfold narrow
  dsimp only
  by_cases up : 128 < r.toNat
  · rw [decide_eq_true up, Bool.cond_true, ite_eq_left (by omega), BitVec.toNat_add, cc,
      show (1#32).toNat = 1 from rfl]
    omega
  · rw [decide_eq_false up, Bool.cond_false, ite_eq_right (by omega), cc]
    omega

/-- **`soft32_store`** of a number `N/d` in units of `2^(k-8)`, or of its odd neighbor. -/
theorem store_eq {m k : W} {N d : Nat} (hd : 0 < d) (hm : 0 < m.toNat) (hk : k.toNat ≤ 500)
    (h : Near (N*2^8) (d*2^k.toNat) m.toNat)
    (big : N*2^8 ≠ m.toNat*(d*2^k.toNat) → k.toNat ≤ 6 ∨ 2^25 ≤ m.toNat) :
    (soft32_store m k).toNat = round S d N := by
  rw [store_round hm hk, round_near hd h fun ne => (big ne).imp (by omega) id]

/-- A quotient with an inexact rest is the odd one of its two neighbors. -/
theorem or_near {N K q r : Nat} (h : N = q*K + r) (hr : r < K) (ne : r ≠ 0) :
    Near N K (q ||| 1) ∧ q ≤ (q ||| 1) ∧ (q ||| 1) ≤ q + 1 := by
  have o : (q ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (.inr rfl)
  have h2 : (q ||| 1) / 2 = q / 2 := by rw [Nat.or_div_two]; simp
  have cases_ : (q ||| 1) = q ∨ (q ||| 1) = q + 1 := by omega
  unfold Near
  rcases cases_ with e | e
  · rw [e] at o ⊢
    omega
  · rw [e] at o ⊢
    rw [Nat.add_mul]
    omega

/-- `soft32_odd` is the quotient by `2^s`, or the odd one of its two neighbors. -/
theorem odd_near {m : W} (s : W) (h0 : 0 < m.toNat) :
    0 < (soft32_odd m s).toNat ∧ (soft32_odd m s).toNat ≤ m.toNat / 2^s.toNat + 1 ∧
      Near m.toNat (2^s.toNat) (soft32_odd m s).toNat ∧
      (m.toNat ≠ (soft32_odd m s).toNat*2^s.toNat → m.toNat % 2^s.toNat ≠ 0) := by
  have lm := m.isLt
  have pos := Nat.two_pow_pos s.toNat
  unfold soft32_odd Near
  dsimp only
  rw [show BitVec.ult 31#32 s = decide (31 < s.toNat) from BitVec.ult_eq_decide ..]
  by_cases far : 31 < s.toNat
  · have : 2^32 ≤ 2^s.toNat := Nat.pow_le_pow_right (by decide) far
    have ne : (m == 0#32) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact Nat.lt_irrefl _ h0
    rw [decide_eq_true far, Bool.cond_true, ne, Bool.cond_false, show (1#32).toNat = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (a := m.toNat) (by omega)]
    exact ⟨Nat.one_pos, Nat.le_add_left _ _, by omega⟩
  rw [decide_eq_false far, Bool.cond_false]
  have dm := Nat.div_add_mod m.toNat (2^s.toNat)
  have rl := Nat.mod_lt m.toNat pos
  have cq : (m >>> s.toNat).toNat = m.toNat / 2^s.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_comm] at dm
  generalize m >>> s.toNat = w at cq
  generalize m.toNat / 2^s.toNat = q at *
  generalize m.toNat % 2^s.toNat = r at *
  have eq : ((w <<< s.toNat) == m) = decide (r = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, cq,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := q*2^s.toNat) (by omega)]
    omega
  rw [eq]
  by_cases z : r = 0
  · rw [decide_eq_true z, Bool.cond_true, cq]
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, by omega⟩
    rw [h, Nat.zero_mul] at dm
    omega
  · rw [decide_eq_false z, Bool.cond_false, BitVec.toNat_or, cq, show (1#32).toNat = 1 from rfl]
    obtain ⟨a, b, c⟩ := or_near dm.symm rl z
    have : 0 < q ||| 1 := Nat.pos_of_ne_zero fun h => by
      have := Nat.or_mod_two_eq_one (a := q) (b := 1) |>.mpr (.inr rfl)
      omega
    exact ⟨this, c, a, fun _ => z⟩

/-- **`soft32_place`** is one rounding of the integer `m` in units of `2^(k-8)`, where `k` is a
signed number. -/
theorem place_round {m k : W} (hm : 0 < m.toNat) (hk : k.toInt ≤ 500) :
    (soft32_place m k).toNat =
      round S (2^(8 + (-k.toInt).toNat)) (m.toNat * 2^k.toInt.toNat) := by
  have lk := k.isLt
  unfold soft32_place
  dsimp only
  by_cases neg : k.toInt < 0
  · have c : BitVec.slt k 0#32 = true := by rw [BitVec.slt_iff_toInt_lt]; exact neg
    have sn : (0#32 - k).toNat = (-k.toInt).toNat := by
      rw [BitVec.toNat_sub]
      change (2^32 - k.toNat + 0) % 2^32 = _
      rw [BitVec.toInt_eq_toNat_cond] at neg ⊢
      split at neg <;> split <;> omega
    obtain ⟨p, _, near, _⟩ := odd_near (0#32 - k) hm
    rw [c, Bool.cond_true, Bool.cond_true]
    generalize soft32_odd m (0#32 - k) = v at p near
    rw [sn] at near
    rw [show k.toInt.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    generalize (-k.toInt).toNat = s at near ⊢
    refine store_eq (Nat.two_pow_pos _) p (by decide) ?_ fun _ => .inl (by decide)
    refine near.unit (Nat.one_pos) (Nat.two_pow_pos 8) (Nat.mul_one _) ?_
    rw [show (0#32).toNat = 0 from rfl, Nat.pow_add]
    ac_rfl
  · have c : BitVec.slt k 0#32 = false := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact neg
    have e : k.toInt.toNat = k.toNat := by
      rw [BitVec.toInt_eq_toNat_cond] at neg ⊢
      split at neg <;> split <;> omega
    rw [c, Bool.cond_false, Bool.cond_false, store_round hm (by omega), e,
      show (-k.toInt).toNat = 0 by omega]

/-- **`soft32_place`** of a number `N/d` in units of `2^(k-8)`, or of its odd neighbor. -/
theorem place_eq {m k : W} {N d : Nat} (hd : 0 < d) (hm : 0 < m.toNat) (hk : k.toInt ≤ 500)
    (h : Near (N*2^(8 + (-k.toInt).toNat)) (d*2^k.toInt.toNat) m.toNat)
    (big : N*2^(8 + (-k.toInt).toNat) ≠ m.toNat*(d*2^k.toInt.toNat) →
      k.toInt ≤ 6 ∨ 2^25 ≤ m.toNat) :
    (soft32_place m k).toNat = round S d N := by
  rw [place_round hm hk, round_near hd h fun ne => (big ne).imp (by omega) id]

/-- The results of `soft32_store` and `soft32_place` are codes, up to that of infinity. -/
theorem round_le {d N : Nat} (hd : 0 < d) : round S d N ≤ 0x7f800000 := (round_correct S hd N).1

/-! ## Words

The same facts as for binary64 in `SoftFused64`. -/

variable {x y z : W}

/-- The sign of a word. -/
def sg (x : W) : Bool := decide (S.sign ≤ x.toNat)

/-- The word of a sign bit. -/
def signBit (s : Bool) : W := cond s 0x80000000#32 0#32

theorem sign_of (x : W) : x &&& 0x80000000#32 = signBit (sg x) := by
  have e := MathCore.sign_eq x
  have lx := x.isLt
  have s : S.sign = 2^31 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [e]
  unfold signBit sg
  rw [s]
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, Bool.cond_true]
    change _ = 2^31
    omega
  · rw [decide_eq_false h, Bool.cond_false]
    change _ = 0
    omega

theorem sign_mul (x y : W) : (x ^^^ y) &&& 0x80000000#32 = signBit (sg x ^^ sg y) := by
  have : (x ^^^ y) &&& 0x80000000#32 = (x &&& 0x80000000#32) ^^^ (y &&& 0x80000000#32) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases x[i] <;> cases y[i] <;> simp
  rw [this, sign_of, sign_of]
  cases sg x <;> cases sg y <;> decide +kernel

theorem sign_both (x y : W) : (x &&& y) &&& 0x80000000#32 = signBit (sg x && sg y) := by
  have : (x &&& y) &&& 0x80000000#32 = (x &&& 0x80000000#32) &&& (y &&& 0x80000000#32) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and]
    cases x[i] <;> cases y[i] <;> simp
  rw [this, sign_of, sign_of]
  cases sg x <;> cases sg y <;> decide +kernel

theorem sign_ne (s t : Bool) : (signBit s != signBit t) = (s ^^ t) := by
  cases s <;> cases t <;> decide +kernel

theorem sign_beq (s t : Bool) : (signBit s == signBit t) = (s == t) := by
  cases s <;> cases t <;> decide +kernel

/-- A sign bit in front of a code. -/
theorem signed_word (s : Bool) {c : W} (h : c.toNat ≤ S.inf) :
    signBit s ||| c = BitVec.ofNat 32 (S.pack s c.toNat) := by
  have inf : S.inf = 0x7f800000 := rfl
  have sn : S.sign = 2^31 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold Format.pack
  rw [sn]
  cases s
  · rw [MathCore.or_eq_add (k := 31) (by omega) (by decide)]
    change 0 + _ = c.toNat % 2^32
    omega
  · rw [MathCore.or_eq_add (k := 31) (by omega) (by decide)]
    change 2^31 + _ = (2^31 + c.toNat) % 2^32
    omega

theorem mag_eq (x : W) : (x &&& 0x7fffffff#32).toNat = x.toNat % S.sign := MathCore.mag_eq x

theorem nan_test (x : W) :
    soft32_nan (x &&& 0x7fffffff#32) = decide (S.inf < x.toNat % S.sign) := by
  unfold soft32_nan
  rw [← mag_eq]
  exact BitVec.ult_eq_decide ..

theorem mag_test (x c : W) :
    (x &&& 0x7fffffff#32 == c) = decide (x.toNat % S.sign = c.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, mag_eq]

theorem inf_test (x : W) :
    (x &&& 0x7fffffff#32 == 0x7f800000#32) = decide (x.toNat % S.sign = S.inf) := mag_test x _

theorem zero_test (x : W) : (x &&& 0x7fffffff#32 == 0#32) = decide (x.toNat % S.sign = 0) :=
  mag_test x _

theorem word_pack (x : W) : BitVec.ofNat 32 (S.pack (sg x) (x.toNat % S.sign)) = x := by
  have lx := x.isLt
  have s : S.sign = 2^31 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold Format.pack sg
  rw [s]
  by_cases c : 2^31 ≤ x.toNat
  · simp only [c, decide_true, ↓reduceIte]; omega
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem val_word (x : W) : Lane.val x = signed (sg x) (value S.n (x.toNat % S.sign)) := by
  unfold Lane.val signedVal signed sg
  simp only [decide_eq_true_eq]

theorem negative_sg (x : W) : negative (Lane.val x) (sg x) = sg x := by
  rw [val_word, negative_signed]

theorem negative_zero (s : Bool) : negative 0 s = s := by simp [negative]

/-! ## The kinds of words -/

theorem kinds (x : W) : S.inf < x.toNat % S.sign ∨ x.toNat % S.sign = S.inf ∨
    x.toNat % S.sign = 0 ∨ (0 < x.toNat % S.sign ∧ x.toNat % S.sign < S.inf) := by
  omega

theorem read_nan (h : S.inf < x.toNat % S.sign) : read S x.toNat = .nan := by
  unfold Fused.read
  exact ite_eq_left h

theorem read_inf (h : x.toNat % S.sign = S.inf) : read S x.toNat = .infinity (sg x) := by
  unfold Fused.read
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left h]
  rfl

theorem read_fin (h : x.toNat % S.sign < S.inf) : read S x.toNat = .finite (Lane.val x) (sg x) :=
  Lane.read_val h

theorem val_zero (h : x.toNat % S.sign = 0) : Lane.val x = 0 := by
  rw [val_word, h]
  cases sg x <;> simp [signed, value]

theorem read_zero (h : x.toNat % S.sign = 0) : read S x.toNat = .finite 0 (sg x) := by
  rw [read_fin (by rw [h]; exact S.pos), val_zero h]

theorem val_ne (h : 0 < x.toNat % S.sign) : Lane.val x ≠ 0 := by
  have := Division.positive S.nt h
  rw [val_word]
  cases sg x <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem inf_word (s : Bool) : signBit s ||| 0x7f800000#32 = BitVec.ofNat 32 (S.pack s S.inf) := by
  cases s <;> decide +kernel

theorem zero_word (s : Bool) : signBit s = BitVec.ofNat 32 (S.pack s 0) := by
  cases s <;> decide +kernel

theorem word_inf (h : x.toNat % S.sign = S.inf) : x = BitVec.ofNat 32 (S.pack (sg x) S.inf) := by
  have := word_pack x
  rw [h] at this
  exact this.symm

theorem word_zero (h : x.toNat % S.sign = 0) : x = signBit (sg x) := by
  have := word_pack x
  rw [h] at this
  rw [zero_word]
  exact this.symm

theorem facts_inf (h : x.toNat % S.sign = S.inf) : decide (S.inf < x.toNat % S.sign) = false ∧
    decide (x.toNat % S.sign = S.inf) = true ∧ decide (x.toNat % S.sign = 0) = false := by
  have := S.pos
  exact ⟨decide_eq_false (by omega), decide_eq_true h, decide_eq_false (by omega)⟩

theorem facts_zero (h : x.toNat % S.sign = 0) : decide (S.inf < x.toNat % S.sign) = false ∧
    decide (x.toNat % S.sign = S.inf) = false ∧ decide (x.toNat % S.sign = 0) = true := by
  have := S.pos
  exact ⟨decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true h⟩

theorem facts_fin (h : 0 < x.toNat % S.sign ∧ x.toNat % S.sign < S.inf) :
    decide (S.inf < x.toNat % S.sign) = false ∧ decide (x.toNat % S.sign = S.inf) = false ∧
      decide (x.toNat % S.sign = 0) = false :=
  ⟨decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)⟩

theorem round_zero {d : Nat} (hd : 0 < d) : round S d 0 = 0 := by
  simpa [value] using round_exact S hd (Nat.zero_le S.inf)

theorem write_zero (s : Bool) :
    BitVec.ofNat 32 (write S .nearest 0x7fc00000 (.finite 0 s)) = signBit s := by
  rw [zero_word]
  simp only [write, negative, magnitude, Int.natAbs_zero, Int.lt_irrefl, decide_false, decide_true,
    Bool.true_and, Bool.false_or]
  rw [round_zero (Nat.two_pow_pos _)]

/-! ## Significands -/

/-- **`soft32_part`**: the significand and the exponent of a finite magnitude. -/
theorem part_eq {i : W} (h : i.toNat < S.inf) :
    let u := soft32_part i
    u.m.toNat < 2^24 ∧ u.e.toNat = max 1 (i.toNat / 2^23) ∧ u.e.toNat ≤ 254 ∧
      (u.e.toNat = 1 ∨ 2^23 ≤ u.m.toNat) ∧ (u.m.toNat = 0 ↔ i.toNat = 0) ∧
      2 * value S.n i.toNat = u.m.toNat * 2^u.e.toNat := by
  have inf : S.inf = 0x7f800000 := rfl
  have n : S.n = 2^23 := rfl
  rw [inf] at h
  rw [n]
  unfold soft32_part
  dsimp only
  rw [show BitVec.ult i 0x800000#32 = decide (i.toNat < 2^23) from BitVec.ult_eq_decide ..]
  by_cases c : i.toNat < 2^23
  · rw [decide_eq_true c, Bool.cond_true]
    have e := (Dyadic.encoding (n := 2^23) (e := 0) (m := i.toNat) (by decide) (by omega)
      (.inl rfl)).1
    rw [Nat.mul_zero, Nat.zero_add] at e
    dsimp only
    rw [show (1#32).toNat = 1 from rfl, e]
    omega
  · rw [decide_eq_false c, Bool.cond_false]
    dsimp only
    have hm : ((i &&& 0x7fffff#32) ||| 0x800000#32).toNat = 2^23 + i.toNat % 2^23 := by
      have f := MathCore.frac_eq i
      rw [BitVec.or_comm, MathCore.or_eq_add (k := 23) (by omega) (by decide), f]
      rfl
    have he : (i >>> 23).toNat = i.toNat / 2^23 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have e := (Dyadic.encoding (n := 2^23) (e := i.toNat/2^23 - 1) (m := 2^23 + i.toNat % 2^23)
      (by decide) (by omega) (.inr (by omega))).1
    rw [show 2^23*(i.toNat/2^23 - 1) + (2^23 + i.toNat % 2^23) = i.toNat by omega] at e
    rw [hm, he, e]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [show 2^(i.toNat/2^23) = 2*2^(i.toNat/2^23 - 1) by
      rw [← Nat.pow_succ']; congr 1; omega]
    ac_rfl

/-! ## Sums of an integer and a neighbor -/

variable {A B K t : Nat}

theorem Near.add (h : Near B K t) (even : A % 2 = 0) : Near (A*K + B) K (A + t) := by
  unfold Near at *
  rw [Nat.add_mul]
  omega

theorem Near.sub (h : Near B K t) (even : A % 2 = 0) (le : t ≤ A) :
    B ≤ A*K ∧ Near (A*K - B) K (A - t) := by
  unfold Near at *
  have a := Nat.mul_le_mul_right K le
  rw [Nat.sub_mul]
  by_cases e : t = A
  · subst e; omega
  · have b := Nat.mul_le_mul_right K (show t + 1 ≤ A by omega)
    rw [Nat.add_mul, Nat.one_mul] at b
    omega

theorem Near.less (h : Near B K t) (even : A % 2 = 0) (hK : 0 < K) (lt : A < t) :
    A*K < B ∧ Near (B - A*K) K (t - A) := by
  unfold Near at *
  have a := Nat.mul_le_mul_right K (show A + 1 ≤ t from lt)
  rw [Nat.add_mul, Nat.one_mul] at a
  rw [Nat.sub_mul]
  omega

/-- One rounding of one ratio. -/
theorem round_ratio (f : Format) {d e a b : Nat} (hd : 0 < d) (he : 0 < e) (h : a*e = b*d) :
    round f d a = round f e b := by
  apply Nat.le_antisymm
  · exact round_mono f hd he (Nat.le_of_eq (by rw [Nat.mul_comm, h, Nat.mul_comm]))
  · exact round_mono f he hd (Nat.le_of_eq (by rw [Nat.mul_comm, ← h, Nat.mul_comm]))

/-! ## Sums and differences -/

theorem add_comm (a b : Exact) : a.add .nearest b = b.add .nearest a := by
  cases a <;> cases b <;> simp only [Exact.add, reduceCtorEq, ↓reduceIte]
  · rename_i s t
    cases s <;> cases t <;> rfl
  · rw [Int.add_comm, Bool.and_comm]

theorem fadd_comm (x y : W) : fadd x y = fadd y x := by
  unfold fadd Lane.add
  rw [add_comm]

/-- The steps after the operands are in order. -/
def addMain (g l : W) : W :=
  let i : W := (g &&& 0x7fffffff#32)
  cond (soft32_nan i)
      (0x7fc00000#32)
    <|
  cond (i == 0x7f800000#32)
      (cond ((g ^^^ l) == 0x80000000#32) 0x7fc00000#32 g)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part (l &&& 0x7fffffff#32))
  let m : W := (u.m <<< 6)
  let t : W := (soft32_odd (v.m <<< 6) (u.e - v.e))
  let r : W := (cond (((g ^^^ l) &&& 0x80000000#32) == 0#32) (m + t) (m - t))
  cond (r == 0#32)
      ((g &&& l) &&& 0x80000000#32)
    <|
  ((g &&& 0x80000000#32) ||| (soft32_store r (u.e + 1#32)))

theorem add_order (x y : W) : ∃ g l : W, soft32_add x y = addMain g l ∧ fadd x y = fadd g l ∧
    l.toNat % S.sign ≤ g.toNat % S.sign := by
  unfold soft32_add
  dsimp only
  rw [show BitVec.ult (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32) =
    decide (x.toNat % S.sign < y.toNat % S.sign) by
      rw [← mag_eq, ← mag_eq]; exact BitVec.ult_eq_decide ..]
  by_cases c : x.toNat % S.sign < y.toNat % S.sign
  · rw [decide_eq_true c]
    exact ⟨y, x, rfl, fadd_comm x y, Nat.le_of_lt c⟩
  · rw [decide_eq_false c]
    exact ⟨x, y, rfl, rfl, Nat.le_of_not_lt c⟩

theorem odd_zero (s : W) : soft32_odd 0#32 s = 0#32 := by
  unfold soft32_odd
  dsimp only
  cases BitVec.ult 31#32 s <;> simp

theorem Near.zero {K v : Nat} (h : Near B K v) (hK : 0 < K) : v = 0 ↔ B = 0 := by
  unfold Near at h
  constructor
  · rintro rfl
    omega
  · rintro rfl
    apply Nat.eq_zero_of_not_pos
    intro p
    have := Nat.mul_le_mul_right K (show 1 ≤ v from p)
    omega

/-- The significand of the sum or the difference, and its rounding. The larger operand comes first,
and `V`, `V'` are the two numbers. -/
theorem sum_eq {i j : W} (hi : i.toNat < S.inf) (le : j.toNat ≤ i.toNat) (same : Bool) :
    let u := soft32_part i
    let v := soft32_part j
    let t := soft32_odd (v.m <<< 6) (u.e - v.e)
    let r := cond same ((u.m <<< 6) + t) ((u.m <<< 6) - t)
    let N := cond same (value S.n i.toNat + value S.n j.toNat)
      (value S.n i.toNat - value S.n j.toNat)
    value S.n j.toNat ≤ value S.n i.toNat ∧ (r.toNat = 0 ↔ N = 0) ∧
      (0 < r.toNat → (soft32_store r (u.e + 1#32)).toNat = round S 1 N) := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := part_eq hi
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := part_eq (Nat.lt_of_le_of_lt le hi)
  have ord := monotone S.nt le
  dsimp only
  generalize soft32_part i = u at *
  generalize soft32_part j = v at *
  generalize value S.n i.toNat = V at *
  generalize value S.n j.toNat = V' at *
  have ee : v.e.toNat ≤ u.e.toNat := by omega
  have hA : (u.m <<< 6).toNat = u.m.toNat*2^6 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hB : (v.m <<< 6).toNat = v.m.toNat*2^6 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hk : (u.e - v.e).toNat = u.e.toNat - v.e.toNat := by rw [BitVec.toNat_sub]; omega
  have he : (u.e + 1#32).toNat = u.e.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]; omega
  -- The neighbor of the smaller operand, and where it lost bits.
  obtain ⟨tl, near, lost⟩ : (soft32_odd (v.m <<< 6) (u.e - v.e)).toNat ≤
      v.m.toNat*2^6/2^(u.e.toNat - v.e.toNat) + 1 ∧
      Near (v.m.toNat*2^6) (2^(u.e.toNat - v.e.toNat))
        (soft32_odd (v.m <<< 6) (u.e - v.e)).toNat ∧
      (v.m.toNat*2^6 ≠ (soft32_odd (v.m <<< 6) (u.e - v.e)).toNat*2^(u.e.toNat - v.e.toNat) →
        6 < u.e.toNat - v.e.toNat) := by
    by_cases z : v.m.toNat*2^6 = 0
    · rw [BitVec.eq_of_toNat_eq (show (v.m <<< 6).toNat = (0#32).toNat by rw [hB, z]; rfl),
        odd_zero, z]
      exact ⟨Nat.zero_le _, .inl (Nat.zero_mul _).symm, fun h => absurd (Nat.zero_mul _).symm h⟩
    · obtain ⟨_, a, b, c⟩ := odd_near (u.e - v.e) (m := v.m <<< 6) (by omega)
      rw [hB, hk] at a b c
      refine ⟨a, b, fun h => Nat.lt_of_not_le fun le => c h ?_⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (Nat.dvd_mul_left _ _))
  generalize soft32_odd (v.m <<< 6) (u.e - v.e) = t at *
  have tb : 6 < u.e.toNat - v.e.toNat → t.toNat ≤ 2^23 + 1 := by
    intro h
    have : v.m.toNat*2^6/2^(u.e.toNat - v.e.toNat) ≤ v.m.toNat*2^6/2^7 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by decide)
    omega
  have tb' : t.toNat ≤ 2^30 := by
    have := Nat.div_le_self (v.m.toNat*2^6) (2^(u.e.toNat - v.e.toNat))
    omega
  have hK := Nat.two_pow_pos (u.e.toNat - v.e.toNat)
  have hX := Nat.two_pow_pos v.e.toNat
  have ex : 2^u.e.toNat = 2^(u.e.toNat - v.e.toNat)*2^v.e.toNat := by
    rw [← Nat.pow_add]; congr 1; omega
  generalize hKK : 2^(u.e.toNat - v.e.toNat) = K at *
  have a1 : V*2^8 = u.m.toNat*2^6*K*(2*2^v.e.toNat) := by
    rw [show V*2^8 = 2*V*(2*2^6) by rw [Nat.mul_comm 2, Nat.mul_assoc], u6, ex]; ac_rfl
  have a2 : V'*2^8 = v.m.toNat*2^6*(2*2^v.e.toNat) := by
    rw [show V'*2^8 = 2*V'*(2*2^6) by rw [Nat.mul_comm 2, Nat.mul_assoc], v6]; ac_rfl
  have a3 : 2^(u.e + 1#32).toNat = K*(2*2^v.e.toNat) := by
    rw [he, Nat.pow_succ, ex]; ac_rfl
  have ord' : v.m.toNat*2^6 ≤ u.m.toNat*2^6*K := by
    apply Nat.le_of_mul_le_mul_right (c := 2*2^v.e.toNat) _ (by omega)
    rw [← a1, ← a2]
    exact Nat.mul_le_mul_right _ ord
  have even : u.m.toNat*2^6 % 2 = 0 := by omega
  have tA : t.toNat ≤ u.m.toNat*2^6 := by
    apply Nat.le_of_not_lt
    intro h
    exact Nat.not_lt.mpr ord' (near.less even hK h).1
  -- Both cases together.
  obtain ⟨R, M, eR, eN, nearR, bigR⟩ : ∃ R M,
      (cond same ((u.m <<< 6) + t) ((u.m <<< 6) - t)).toNat = R ∧
      (cond same (V + V') (V - V'))*2^8 = M*(2*2^v.e.toNat) ∧ Near M K R ∧
      (M ≠ R*K → 2^25 ≤ R) := by
    have b : v.m.toNat*2^6 ≠ t.toNat*K → 2^25 ≤ u.m.toNat*2^6 - t.toNat := by
      intro h
      have := lost h
      have := tb this
      omega
    cases same
    · refine ⟨u.m.toNat*2^6 - t.toNat, u.m.toNat*2^6*K - v.m.toNat*2^6, ?_, ?_,
        (near.sub even tA).2, fun h => b fun e => h ?_⟩
      · rw [Bool.cond_false, BitVec.toNat_sub, hA]; omega
      · rw [Bool.cond_false, Nat.sub_mul, a1, a2, Nat.sub_mul]
      · rw [Nat.sub_mul, e]
    · refine ⟨u.m.toNat*2^6 + t.toNat, u.m.toNat*2^6*K + v.m.toNat*2^6, ?_, ?_,
        near.add even, fun h => Nat.le_trans (b fun e => h ?_) (by omega)⟩
      · rw [Bool.cond_true, BitVec.toNat_add, hA]; omega
      · rw [Bool.cond_true, Nat.add_mul, a1, a2, Nat.add_mul]
      · rw [Nat.add_mul, e]
  generalize cond same ((u.m <<< 6) + t) ((u.m <<< 6) - t) = r at *
  generalize cond same (V + V') (V - V') = N at *
  subst eR
  refine ⟨ord, ?_, fun pos => ?_⟩
  · rw [nearR.zero hK]
    constructor
    · intro h; rw [h, Nat.zero_mul] at eN; omega
    · intro h
      rw [h, Nat.zero_mul] at eN
      rcases Nat.mul_eq_zero.mp eN.symm with h | h <;> omega
  · refine store_eq Nat.one_pos pos (by omega) ?_ fun ne => .inr (bigR fun e => ne ?_)
    · rw [a3]
      exact nearR.unit Nat.one_pos (Nat.mul_pos Nat.two_pos hX) (by rw [eN, Nat.mul_one])
        (by rw [Nat.one_mul, Nat.mul_one])
    · rw [eN, e, a3, Nat.one_mul, Nat.mul_assoc]

/-- An infinity and a word that is not a NaN. -/
theorem inf_sum (s : Bool) {l : W} (h : l.toNat % S.sign ≤ S.inf) :
    cond ((BitVec.ofNat 32 (S.pack s S.inf) ^^^ l) == 0x80000000#32) 0x7fc00000#32
      (BitVec.ofNat 32 (S.pack s S.inf)) = BitVec.ofNat 32 (write S .nearest 0x7fc00000
        (((Exact.infinity s).add .nearest (read S l.toNat)).scale 149)) := by
  by_cases e : l.toNat % S.sign = S.inf
  · rw [read_inf e]
    conv => lhs; rw [word_inf e]
    cases s <;> cases sg l <;> decide +kernel
  · have ne : (BitVec.ofNat 32 (S.pack s S.inf) ^^^ l == 0x80000000#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply e
      have : l = BitVec.ofNat 32 (S.pack s S.inf) ^^^ 0x80000000#32 := by
        rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [this]
      cases s <;> decide +kernel
    rw [ne, Bool.cond_false, read_fin (by omega)]
    rfl

/-- The operands in order. -/
theorem main_eq {g l : W} (le : l.toNat % S.sign ≤ g.toNat % S.sign) : addMain g l = fadd g l := by
  unfold addMain fadd Lane.add
  dsimp only
  change _ = BitVec.ofNat 32 (write S .nearest 0x7fc00000
    (((read S g.toNat).add .nearest (read S l.toNat)).scale 149))
  rw [nan_test, inf_test]
  by_cases h : S.inf < g.toNat % S.sign
  · rw [read_nan h, decide_eq_true h]
    cases read S l.toNat <;> rfl
  rw [decide_eq_false h, Bool.cond_false]
  by_cases h' : g.toNat % S.sign = S.inf
  · rw [read_inf h', decide_eq_true h', Bool.cond_true, ← inf_sum (sg g) (by omega), ← word_inf h']
  rw [decide_eq_false h', Bool.cond_false, sign_mul, sign_both, sign_of]
  have fg : g.toNat % S.sign < S.inf := by omega
  have fl : l.toNat % S.sign < S.inf := by omega
  obtain ⟨ord, zero, code⟩ := sum_eq (i := g &&& 0x7fffffff#32) (j := l &&& 0x7fffffff#32)
    (by rw [mag_eq]; exact fg) (by rw [mag_eq, mag_eq]; exact le) (sg g == sg l)
  rw [mag_eq, mag_eq] at ord zero code
  rw [show (signBit (sg g ^^ sg l) == 0#32) = (sg g == sg l) by
    cases sg g <;> cases sg l <;> decide +kernel]
  -- The exact sum.
  have total : Lane.val g + Lane.val l = signed (sg g) (cond (sg g == sg l)
      (value S.n (g.toNat % S.sign) + value S.n (l.toNat % S.sign))
      (value S.n (g.toNat % S.sign) - value S.n (l.toNat % S.sign))) := by
    rw [val_word g, val_word l]
    have a : (false == true) = false := rfl
    have b : (true == false) = false := rfl
    cases sg g <;> cases sg l <;> simp only [signed, beq_self_eq_true, Bool.cond_true,
      Bool.false_eq_true, ↓reduceIte, a, b, Bool.cond_false] <;> omega
  rw [read_fin fg, read_fin fl]
  change _ = Lane.store (Lane.val g + Lane.val l) (negative (Lane.val g) (sg g) &&
    negative (Lane.val l) (sg l))
  rw [negative_sg, negative_sg, total]
  generalize cond (sg g == sg l) (value S.n (g.toNat % S.sign) + value S.n (l.toNat % S.sign))
    (value S.n (g.toNat % S.sign) - value S.n (l.toNat % S.sign)) = N at *
  generalize soft32_part (g &&& 0x7fffffff#32) = u at *
  generalize soft32_part (l &&& 0x7fffffff#32) = v at *
  generalize cond (sg g == sg l) ((u.m <<< 6) + soft32_odd (v.m <<< 6) (u.e - v.e))
    ((u.m <<< 6) - soft32_odd (v.m <<< 6) (u.e - v.e)) = r at *
  by_cases r0 : r.toNat = 0
  · rw [BitVec.eq_of_toNat_eq (show r.toNat = (0#32).toNat from r0), beq_self_eq_true,
      Bool.cond_true, zero.mp r0]
    apply BitVec.eq_of_toNat_eq
    rw [Lane.stored, zero_word, show signed (sg g) 0 = 0 by cases sg g <;> rfl, negative_zero,
      Int.natAbs_zero, round_zero Nat.one_pos]
    cases sg g <;> cases sg l <;> decide +kernel
  · have ne : (r == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      exact r0 (by rw [h]; rfl)
    have c := code (Nat.pos_of_ne_zero r0)
    have n0 := mt zero.mpr r0
    rw [ne, Bool.cond_false, signed_word _ (by rw [c]; exact round_le Nat.one_pos), c]
    apply BitVec.eq_of_toNat_eq
    rw [Lane.stored, signed_natAbs, show negative (signed (sg g) N) (sg g && sg l) = sg g by
      cases sg g <;> simp [negative, signed, n0]; omega]
    have := round_le (d := 1) (N := N) Nat.one_pos
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    unfold Format.pack
    rw [show S.sign = 0x80000000 from rfl]
    split <;> omega

/-! ## Products -/

/-- **`soft32_high`** is the high half, or the odd one of its two neighbors. -/
theorem high_near (v : W64) : Near v.toNat (2^32) (soft32_high v).toNat ∧
    v.toNat / 2^32 ≤ (soft32_high v).toNat := by
  have lv := v.isLt
  have hh : (BitVec.setWidth 32 (v >>> 32)).toNat = v.toNat / 2^32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hl : (BitVec.setWidth 32 v).toNat = v.toNat % 2^32 := BitVec.toNat_setWidth _ _
  unfold soft32_high
  dsimp only
  generalize BitVec.setWidth 32 (v >>> 32) = h at hh ⊢
  generalize BitVec.setWidth 32 v = l at hl ⊢
  by_cases z : l = 0#32
  · rw [z, beq_self_eq_true, Bool.cond_true, hh]
    rw [z, show (0#32).toNat = 0 from rfl] at hl
    exact ⟨.inl (by omega), Nat.le_refl _⟩
  · have ne : v.toNat % 2^32 ≠ 0 := fun e => z (BitVec.eq_of_toNat_eq (hl.trans e))
    rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false, BitVec.toNat_or, hh,
      show (1#32).toNat = 1 from rfl]
    obtain ⟨a, b, _⟩ := or_near (N := v.toNat) (K := 2^32) (q := v.toNat / 2^32)
      (r := v.toNat % 2^32) (by omega) (by omega) ne
    exact ⟨a, b⟩

/-- The highest bit of a nonzero word moves to the top. -/
theorem shift_top {r : W64} (h0 : 0 < r.toNat) :
    (r <<< (clzll r).toNat).toNat = r.toNat*2^(clzll r).toNat ∧
      2^63 ≤ r.toNat*2^(clzll r).toNat ∧ (clzll r).toNat ≤ 63 ∧
      r.toNat < 2^(64 - (clzll r).toNat) := by
  have l1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have l2 := Nat.lt_log2_self (n := r.toNat)
  have l3 : r.toNat.log2 < 64 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr r.isLt
  rw [clzll_eq]
  generalize r.toNat.log2 = l at *
  have upper : r.toNat*2^(63-l) < 2^64 := by
    calc r.toNat*2^(63-l) < 2^(l+1)*2^(63-l) := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨?_, ?_, by omega, by rw [show 64 - (63-l) = l+1 by omega]; exact l2⟩
  · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt upper
  · calc 2^63 = 2^l*2^(63-l) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ l1

theorem sub_int {e n : W} (lo : -2^20 ≤ e.toInt) (hn : n.toNat ≤ 63) :
    (e - n).toInt = e.toInt - n.toNat := by
  have ni : n.toInt = n.toNat := by rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega)]
  have := e.toInt_lt
  rw [BitVec.toInt_sub, ni, Int.bmod_def]
  omega

/-- **The rounding of a word of 64 bits**: the shift to the left, the high half and `soft32_place`
are one rounding of the integer `r` in units of `2^(e-40)`. -/
theorem top_round {r : W64} {e : W} (h0 : 0 < r.toNat) (lo : -2^20 ≤ e.toInt)
    (hi : e.toInt ≤ 500) :
    (soft32_place (soft32_high (r <<< (clzll r).toNat)) (e - clzll r)).toNat =
      round S (2^(40 + (-e.toInt).toNat)) (r.toNat * 2^e.toInt.toNat) := by
  obtain ⟨a, b, c, _⟩ := shift_top h0
  obtain ⟨near, big⟩ := high_near (r <<< (clzll r).toNat)
  have k := sub_int lo c
  generalize clzll r = n at *
  rw [a] at near big
  generalize soft32_high (r <<< n.toNat) = m at *
  generalize e - n = k' at *
  have big' : 2^31 ≤ m.toNat := by omega
  refine place_eq (Nat.two_pow_pos _) (by omega) (by omega) ?_ fun _ => .inr (by omega)
  refine near.unit (Nat.two_pow_pos n.toNat)
    (Nat.two_pow_pos (e.toInt.toNat + 8 + (-k'.toInt).toNat)) ?_ ?_
  · rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  · rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega

theorem mul_wide (a b : W) (ha : a.toNat < 2^24) (hb : b.toNat < 2^24) :
    (BitVec.setWidth 64 a * BitVec.setWidth 64 b).toNat = a.toNat*b.toNat ∧
      a.toNat*b.toNat < 2^48 := by
  have := Nat.mul_le_mul (Nat.le_of_lt_succ (show a.toNat < (2^24-1)+1 from ha))
    (Nat.le_of_lt_succ (show b.toNat < (2^24-1)+1 from hb))
  have la : (BitVec.setWidth 64 a).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have lb : (BitVec.setWidth 64 b).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_mul, la, lb]
  omega

theorem val_mul (x y : W) : Lane.val x * Lane.val y = signed (sg x ^^ sg y)
    (value S.n (x.toNat % S.sign) * value S.n (y.toNat % S.sign)) := by
  rw [val_word, val_word, Fma.signed_mul]

/-- The product of two numbers from their significands and exponents. -/
theorem mul_units {V V' m n a b c d : Nat} (h : 2*V = m*2^a) (h' : 2*V' = n*2^b)
    (e : c + 2 = a + b + d) : m*n*2^c = V*V'*2^d := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^2 by decide)
  calc m*n*2^c*2^2 = m*n*2^(c+2) := by rw [Nat.mul_assoc, ← Nat.pow_add]
    _ = m*2^a*(n*2^b)*2^d := by rw [e, Nat.pow_add, Nat.pow_add]; ac_rfl
    _ = V*V'*2^d*(2*2) := by rw [← h, ← h']; ac_rfl

/-- The rounded product of nonzero finite magnitudes. -/
theorem product_eq {i j : W} (hi : 0 < i.toNat ∧ i.toNat < S.inf)
    (hj : 0 < j.toNat ∧ j.toNat < S.inf) :
    let u := soft32_part i
    let v := soft32_part j
    let p : W64 := BitVec.setWidth 64 u.m * BitVec.setWidth 64 v.m
    (soft32_place (soft32_high (p <<< (clzll p).toNat)) (u.e + v.e - 111#32 - clzll p)).toNat =
      round S (2^149) (value S.n i.toNat * value S.n j.toNat) := by
  obtain ⟨u1, u2, u3, _, u5, u6⟩ := part_eq hi.2
  obtain ⟨v1, v2, v3, _, v5, v6⟩ := part_eq hj.2
  dsimp only
  generalize soft32_part i = u at *
  generalize soft32_part j = v at *
  obtain ⟨hp, _⟩ := mul_wide u.m v.m u1 v1
  have pos : 0 < u.m.toNat*v.m.toNat := Nat.mul_pos (by omega) (by omega)
  have he : (u.e + v.e - 111#32).toInt = u.e.toNat + v.e.toNat - 111 := by
    have a : (u.e + v.e).toNat = u.e.toNat + v.e.toNat := by rw [BitVec.toNat_add]; omega
    have b : (u.e + v.e).toInt = u.e.toNat + v.e.toNat := by
      rw [BitVec.toInt_eq_toNat_cond, a, ite_eq_left (by omega)]; omega
    rw [BitVec.toInt_sub, b, show (111#32).toInt = 111 from rfl, Int.bmod_def]
    omega
  rw [top_round (by rw [hp]; exact pos) (by rw [he]; omega) (by rw [he]; omega), hp, he]
  apply round_ratio S (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact mul_units u6 v6 (by omega)

/-- A nonzero number as `write` gives it. -/
theorem write_signed {s f : Bool} {N : Nat} (h : N ≠ 0) :
    BitVec.ofNat 32 (write S .nearest 0x7fc00000 (.finite (signed s N) f)) =
      BitVec.ofNat 32 (S.pack s (round S (2^149) N)) := by
  have : negative (signed s N) f = s := by
    cases s <;> simp [negative, signed, h]; omega
  simp only [write, magnitude, this, signed_natAbs]
  rfl

theorem mag_range (h : 0 < x.toNat % S.sign ∧ x.toNat % S.sign < S.inf) :
    0 < (x &&& 0x7fffffff#32).toNat ∧ (x &&& 0x7fffffff#32).toNat < S.inf := by
  rw [mag_eq]
  exact h

/-- The rounded product of nonzero finite words. -/
theorem word_product (hx : 0 < x.toNat % S.sign ∧ x.toNat % S.sign < S.inf)
    (hy : 0 < y.toNat % S.sign ∧ y.toNat % S.sign < S.inf) (f : Bool) :
    let u := soft32_part (x &&& 0x7fffffff#32)
    let v := soft32_part (y &&& 0x7fffffff#32)
    let p : W64 := BitVec.setWidth 64 u.m * BitVec.setWidth 64 v.m
    signBit (sg x ^^ sg y) ||| soft32_place (soft32_high (p <<< (clzll p).toNat))
      (u.e + v.e - 111#32 - clzll p) =
      BitVec.ofNat 32 (write S .nearest 0x7fc00000 (.finite (Lane.val x * Lane.val y) f)) := by
  have e := product_eq (mag_range hx) (mag_range hy)
  dsimp only at e ⊢
  rw [signed_word _ (by rw [e]; exact round_le (Nat.two_pow_pos _)), e, val_mul, mag_eq, mag_eq,
    write_signed (Nat.ne_of_gt (Nat.mul_pos (Division.positive S.nt hx.1)
      (Division.positive S.nt hy.1)))]

/-! ## Fused products and sums -/

/-- `soft32_odd64` is the quotient by `2^s`, or the odd one of its two neighbors. -/
theorem odd64_near (m : W64) (s : W) : Near m.toNat (2^s.toNat) (soft32_odd64 m s).toNat ∧
    (soft32_odd64 m s).toNat ≤ m.toNat / 2^s.toNat + 1 ∧
      (m.toNat ≠ (soft32_odd64 m s).toNat*2^s.toNat → m.toNat % 2^s.toNat ≠ 0) := by
  have lm := m.isLt
  have pos := Nat.two_pow_pos s.toNat
  unfold soft32_odd64
  dsimp only
  rw [show BitVec.ult 63#32 s = decide (63 < s.toNat) from BitVec.ult_eq_decide ..]
  by_cases far : 63 < s.toNat
  · have : 2^64 ≤ 2^s.toNat := Nat.pow_le_pow_right (by decide) far
    rw [decide_eq_true far, Bool.cond_true, Nat.mod_eq_of_lt (a := m.toNat) (by omega)]
    by_cases z : m = 0#64
    · rw [z, beq_self_eq_true, Bool.cond_true]
      exact ⟨.inl (Nat.zero_mul _).symm, Nat.zero_le _, fun h => absurd (Nat.zero_mul _).symm h⟩
    · have n0 : m.toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
      rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false, show (1#64).toNat = 1 from rfl, Nat.one_mul]
      exact ⟨.inr (by omega), Nat.le_add_left _ _, fun _ => n0⟩
  rw [decide_eq_false far, Bool.cond_false]
  have dm := Nat.div_add_mod m.toNat (2^s.toNat)
  have rl := Nat.mod_lt m.toNat pos
  have cq : (m >>> s.toNat).toNat = m.toNat / 2^s.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_comm] at dm
  generalize m >>> s.toNat = w at cq
  generalize m.toNat / 2^s.toNat = q at *
  generalize m.toNat % 2^s.toNat = r at *
  have eq : ((w <<< s.toNat) == m) = decide (r = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, cq,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := q*2^s.toNat) (by omega)]
    omega
  rw [eq]
  by_cases z : r = 0
  · rw [decide_eq_true z, Bool.cond_true, cq]
    exact ⟨.inl (by omega), Nat.le_add_right _ _, fun h => absurd (by omega) h⟩
  · rw [decide_eq_false z, Bool.cond_false, BitVec.toNat_or, cq, show (1#64).toNat = 1 from rfl]
    obtain ⟨a, _, c⟩ := or_near dm.symm rl z
    exact ⟨a, c, fun _ => z⟩

/-- The sum of two terms of opposite signs. -/
theorem signed_diff {s t : Bool} (h : (s == t) = false) (a b : Nat) :
    (b ≤ a → signed s a + signed t b = signed s (a - b)) ∧
      (a ≤ b → signed s a + signed t b = signed t (b - a)) := by
  cases s <;> cases t <;> first
    | exact absurd h (by decide)
    | (simp only [signed, Bool.false_eq_true, ↓reduceIte]; omega)

/-- The sum of a term `G*2^E` with the sign `s` and a term `O*2^E'` with a smaller exponent and the
sign `t`: its sign, and its magnitude or the odd neighbor of that. -/
theorem term_sum {G O : W64} {d : W} {E E' N : Nat} {s t : Bool} {T : Int} (le : E' ≤ E)
    (hd : d.toNat = E - E') (hG : G.toNat < 2^63) (hO : O.toNat < 2^63) (g2 : G.toNat % 2 = 0)
    (o15 : O.toNat % 2^15 = 0) (big : 295 ≤ E → 2^62 ≤ G.toNat)
    (tot : T * ((N : Nat) : Int) = signed s (G.toNat*2^E) + signed t (O.toNat*2^E')) :
    let o := soft32_odd64 O d
    let less := BitVec.ult G o
    let r := cond (s == t) (G + o) (cond less (o - G) (G - o))
    ∃ u, u = cond (s == t) s (cond less t s) ∧ T * ((N : Nat) : Int) = signed u (T.natAbs*N) ∧
      Near (T.natAbs*N) (2^E) r.toNat ∧
        (T.natAbs*N ≠ r.toNat*2^E → E ≤ 294 ∨ 2^25 ≤ r.toNat) := by
  obtain ⟨near, bound, lost⟩ := odd64_near O d
  dsimp only
  generalize soft32_odd64 O d = o at *
  rw [hd] at near bound lost
  have hK := Nat.two_pow_pos (E - E')
  have hX := Nat.two_pow_pos E'
  have ex : 2^E = 2^(E-E')*2^E' := by rw [← Nat.pow_add]; congr 1; omega
  -- Lost bits need a long shift, and then the smaller term is small.
  have small : O.toNat ≠ o.toNat*2^(E-E') → o.toNat ≤ 2^47 + 1 := by
    intro h
    have : 15 < E - E' := Nat.lt_of_not_le fun le => lost h (Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 le) (Nat.dvd_of_mod_eq_zero o15)))
    have : O.toNat / 2^(E-E') ≤ O.toNat / 2^16 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) this) (by decide)
    omega
  have full : o.toNat ≤ 2^63 := by
    have := Nat.div_le_self O.toNat (2^(E-E'))
    omega
  rw [ex] at tot ⊢
  generalize 2^(E-E') = K at *
  generalize 2^E' = X at *
  suffices h : ∃ u M R, u = cond (s == t) s (cond (BitVec.ult G o) t s) ∧
      (cond (s == t) (G + o) (cond (BitVec.ult G o) (o - G) (G - o))).toNat = R ∧
      T * ((N : Nat) : Int) = signed u (M*X) ∧ Near M K R ∧ (M ≠ R*K → E ≤ 294 ∨ 2^25 ≤ R) by
    obtain ⟨u, M, R, eu, eR, eT, n, b⟩ := h
    have abs : T.natAbs*N = M*X := by
      rw [← signed_natAbs u (M*X), ← eT, Int.natAbs_mul, Int.natAbs_natCast]
    rw [eR, abs]
    refine ⟨u, eu, eT, n.unit Nat.one_pos hX (Nat.mul_one _) (Nat.mul_one _),
      fun h => b fun e => h ?_⟩
    rw [e, Nat.mul_assoc]
  have mul : G.toNat*(K*X) = G.toNat*K*X := (Nat.mul_assoc _ _ _).symm
  rw [mul] at tot
  by_cases st : (s == t) = true
  · have eq : s = t := by simpa using st
    subst eq
    rw [st, Bool.cond_true, Bool.cond_true]
    refine ⟨s, G.toNat*K + O.toNat, G.toNat + o.toNat, rfl, ?_, ?_, near.add g2, fun h => ?_⟩
    · rw [BitVec.toNat_add]; omega
    · rw [tot, Nat.add_mul]
      cases s <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    · by_cases l : 295 ≤ E
      · have := big l; omega
      · omega
  have st : (s == t) = false := by simpa using st
  rw [st, Bool.cond_false, Bool.cond_false,
    show BitVec.ult G o = decide (G.toNat < o.toNat) from BitVec.ult_eq_decide ..]
  by_cases l : G.toNat < o.toNat
  · obtain ⟨lt, n⟩ := near.less g2 hK l
    rw [decide_eq_true l, Bool.cond_true, Bool.cond_true]
    refine ⟨t, O.toNat - G.toNat*K, o.toNat - G.toNat, rfl, ?_, ?_, n, fun h => ?_⟩
    · rw [BitVec.toNat_sub]; omega
    · rw [tot, (signed_diff st _ _).2 (Nat.mul_le_mul_right _ (Nat.le_of_lt lt)), Nat.sub_mul]
    · have := small fun e => h (by rw [Nat.sub_mul, e])
      by_cases l : 295 ≤ E
      · have := big l; omega
      · omega
  · obtain ⟨le', n⟩ := near.sub g2 (Nat.le_of_not_lt l)
    rw [decide_eq_false l, Bool.cond_false, Bool.cond_false]
    refine ⟨s, G.toNat*K - O.toNat, G.toNat - o.toNat, rfl, ?_, ?_, n, fun h => ?_⟩
    · rw [BitVec.toNat_sub]; omega
    · rw [tot, (signed_diff st _ _).1 (Nat.mul_le_mul_right _ le'), Nat.sub_mul]
    · have := small fun e => h (by rw [Nat.sub_mul, e])
      by_cases l : 295 ≤ E
      · have := big l; omega
      · omega

/-- The product of two finite magnitudes as a term with 63 bits. -/
theorem fma_product {i j : W} (hi : i.toNat < S.inf) (hj : j.toNat < S.inf) :
    let u := soft32_part i
    let v := soft32_part j
    let p : W64 := BitVec.setWidth 64 u.m * BitVec.setWidth 64 v.m
    let n : W := clzll p - 1#32
    let e : W := cond (p == 0#64) 0#32 (u.e + v.e + 145#32 - n)
    (p <<< n.toNat).toNat < 2^63 ∧ (p <<< n.toNat).toNat % 2^15 = 0 ∧ e.toNat ≤ 638 ∧
      (0 < e.toNat → 2^62 ≤ (p <<< n.toNat).toNat) ∧
      (p <<< n.toNat).toNat*2^e.toNat = value S.n i.toNat * value S.n j.toNat * 2^147 := by
  obtain ⟨u1, u2, u3, _, u5, u6⟩ := part_eq hi
  obtain ⟨v1, v2, v3, _, v5, v6⟩ := part_eq hj
  dsimp only
  generalize soft32_part i = u at *
  generalize soft32_part j = v at *
  obtain ⟨hp, small⟩ := mul_wide u.m v.m u1 v1
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = u.e.toNat + v.e.toNat + 145 := ⟨_, rfl⟩
  have units := mul_units (c := c0) (d := 147) u6 v6 (by omega)
  generalize value S.n i.toNat * value S.n j.toNat * 2^147 = U at units ⊢
  clear u6 v6
  rw [← hp] at units small
  generalize BitVec.setWidth 64 u.m * BitVec.setWidth 64 v.m = p at *
  by_cases z : p = 0#64
  · rw [z, show (0#64).toNat = 0 from rfl, Nat.zero_mul] at units
    rw [z, beq_self_eq_true, Bool.cond_true, BitVec.zero_shiftLeft, ← units]
    decide
  · have p0 : 0 < p.toNat := Nat.pos_of_ne_zero fun h => z (BitVec.eq_of_toNat_eq h)
    obtain ⟨_, a, b, c⟩ := shift_top p0
    have c16 : 16 ≤ (clzll p).toNat := by
      apply Nat.le_of_not_lt
      intro h
      have : 2^(clzll p).toNat ≤ 2^15 := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul (Nat.le_of_lt small) this
      have := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos (clzll p).toNat)
      omega
    have hn : (clzll p - 1#32).toNat = (clzll p).toNat - 1 := by
      rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl]; omega
    generalize clzll p = q at *
    generalize q - 1#32 = n at *
    rw [show q.toNat = n.toNat + 1 by omega] at a b c c16
    have top : p.toNat*2^n.toNat < 2^63 := by
      calc p.toNat*2^n.toNat < 2^(64-(n.toNat+1))*2^n.toNat :=
            Nat.mul_lt_mul_of_pos_right c (Nat.two_pow_pos _)
        _ = 2^63 := by rw [← Nat.pow_add]; congr 1; omega
    have hs : (p <<< n.toNat).toNat = p.toNat*2^n.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    have he : (u.e + v.e + 145#32 - n).toNat = u.e.toNat + v.e.toNat + 145 - n.toNat := by
      have : (u.e + v.e + 145#32).toNat = u.e.toNat + v.e.toNat + 145 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (145#32).toNat = 145 from rfl]; omega
      rw [BitVec.toNat_sub, this]; omega
    rw [beq_eq_false_iff_ne.mpr z, Bool.cond_false, hs, he]
    refine ⟨top, ?_, by omega, fun _ => ?_, ?_⟩
    · rw [show n.toNat = n.toNat - 15 + 15 by omega, Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ _
    · rw [show 2^(n.toNat + 1) = 2^n.toNat*2 from Nat.pow_succ .., ← Nat.mul_assoc] at a
      omega
    · rw [Nat.mul_assoc, ← Nat.pow_add, ← units]; congr 2; omega

/-- A finite magnitude as a term with 63 bits. -/
theorem fma_number {i : W} (hi : i.toNat < S.inf) :
    let w := soft32_part i
    let c : W64 := BitVec.setWidth 64 w.m <<< 39
    let f : W := w.e + 256#32
    c.toNat < 2^63 ∧ c.toNat % 2^15 = 0 ∧ 257 ≤ f.toNat ∧ f.toNat ≤ 510 ∧
      (295 ≤ f.toNat → 2^62 ≤ c.toNat) ∧
      c.toNat*2^f.toNat = value S.n i.toNat * 2^149 * 2^147 := by
  obtain ⟨u1, u2, u3, u4, _, u6⟩ := part_eq hi
  dsimp only
  generalize soft32_part i = w at *
  have hc : (BitVec.setWidth 64 w.m <<< 39).toNat = w.m.toNat*2^39 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth]
    omega
  have hf : (w.e + 256#32).toNat = w.e.toNat + 256 := by
    rw [BitVec.toNat_add, show (256#32).toNat = 256 from rfl]; omega
  rw [hc, hf]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  calc w.m.toNat*2^39*2^(w.e.toNat + 256) = w.m.toNat*2^w.e.toNat*(2^39*2^256) := by
        rw [Nat.pow_add]; ac_rfl
    _ = value S.n i.toNat*(2*(2^39*2^256)) := by rw [← u6]; ac_rfl
    _ = _ := by rw [Nat.mul_assoc]

/-- The code of a sum `T` in units of `2^-298`. -/
theorem sum_code {r : W64} {k : W} {A : Nat} (h0 : 0 < r.toNat) (lo : 257 ≤ k.toNat)
    (hi : k.toNat ≤ 638) (near : Near (A*2^147) (2^k.toNat) r.toNat)
    (big : A*2^147 ≠ r.toNat*2^k.toNat → k.toNat ≤ 294 ∨ 2^25 ≤ r.toNat) :
    (soft32_place (soft32_high (r <<< (clzll r).toNat)) (k - 256#32 - clzll r)).toNat =
      round S (2^149) A := by
  have hk : (k - 256#32).toInt = k.toNat - 256 := by
    have : (k - 256#32).toNat = k.toNat - 256 := by
      rw [BitVec.toNat_sub, show (256#32).toNat = 256 from rfl]; omega
    rw [BitVec.toInt_eq_toNat_cond, this, ite_eq_left (by omega)]
    omega
  rw [top_round h0 (by omega) (by omega), hk, show (-((k.toNat : Int) - 256)).toNat = 0 by omega,
    show ((k.toNat : Int) - 256).toNat = k.toNat - 256 by omega, Nat.add_zero]
  symm
  have u1 : A*2^40*2^107 = A*2^147 := by rw [Nat.mul_assoc, ← Nat.pow_add]
  have u2 : 2^149*2^(k.toNat-256)*2^107 = 2^k.toNat := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  refine round_near (Nat.two_pow_pos _) (near.unit (Nat.two_pow_pos 107) Nat.one_pos
    (by rw [u1, Nat.mul_one]) (by rw [u2, Nat.mul_one])) fun ne => ?_
  refine (big fun e => ne ?_).imp (by omega) id
  apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 107)
  rw [u1, e, Nat.mul_assoc, u2]

/-- The end of the code, for a sum `T` in units of `2^-298`. -/
theorem sum_end {r : W64} {k : W} {T : Int} {s t u : Bool} (lo : 257 ≤ k.toNat) (hi : k.toNat ≤ 638)
    (sign : T * ((2^147 : Nat) : Int) = signed u (T.natAbs*2^147))
    (near : Near (T.natAbs*2^147) (2^k.toNat) r.toNat)
    (big : T.natAbs*2^147 ≠ r.toNat*2^k.toNat → k.toNat ≤ 294 ∨ 2^25 ≤ r.toNat) :
    cond (r == 0#64) (signBit s &&& signBit t)
      (signBit u ||| soft32_place (soft32_high (r <<< (clzll r).toNat)) (k - 256#32 - clzll r)) =
      BitVec.ofNat 32 (S.pack (negative T (s && t)) (round S (2^149) T.natAbs)) := by
  have p147 : 0 < 2^147 := Nat.two_pow_pos _
  have zero := near.zero (Nat.two_pow_pos _)
  by_cases r0 : r = 0#64
  · have t0 : T = 0 := by
      have := zero.mp (by rw [r0]; rfl)
      have := (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt p147)
      omega
    rw [r0, beq_self_eq_true, Bool.cond_true, t0, negative_zero, Int.natAbs_zero,
      round_zero (Nat.two_pow_pos _), ← zero_word]
    cases s <;> cases t <;> decide +kernel
  · have rn : r.toNat ≠ 0 := fun h => r0 (BitVec.eq_of_toNat_eq h)
    have t0 : T.natAbs ≠ 0 := fun h => rn (zero.mpr (by rw [h, Nat.zero_mul]))
    have c := sum_code (Nat.pos_of_ne_zero rn) lo hi near big
    have neg : negative T (s && t) = u := by
      rw [← negative_scale T p147, sign]
      have := Nat.mul_ne_zero t0 (Nat.ne_of_gt p147)
      generalize T.natAbs*2^147 = M at this
      cases u <;> simp [negative, signed, this]
      omega
    rw [beq_eq_false_iff_ne.mpr r0, Bool.cond_false,
      signed_word _ (by rw [c]; exact round_le (Nat.two_pow_pos _)), c, neg]

/-- The code after the special cases, with the magnitudes and the signs as arguments. -/
def fmaMain (i j l s t : W) : W :=
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part j)
  let w : Spart := (soft32_part l)
  let p : W64 := ((BitVec.setWidth 64 u.m) * (BitVec.setWidth 64 v.m))
  let n : W := ((clzll p) - 1#32)
  let e : W := (cond (p == 0#64) 0#32 (((u.e + v.e) + 145#32) - n))
  let f : W := (w.e + 256#32)
  let p := (p <<< n.toNat)
  let c : W64 := ((BitVec.setWidth 64 w.m) <<< 39)
  let b : Bool := (BitVec.ult e f)
  let g : W64 := (cond b c p)
  let o : W64 := (soft32_odd64 (cond b p c) (cond b (f - e) (e - f)))
  let k : W := (cond b f e)
  let less : Bool := (BitVec.ult g o)
  let r : W64 := (cond (s == t) (g + o) (cond less (o - g) (g - o)))
  let a : W := (cond ((s == t) || (b == less)) s t)
  cond (r == 0#64)
      (s &&& t)
    <|
  let n : W := (clzll r)
  (a ||| (soft32_place (soft32_high (r <<< n.toNat)) ((k - 256#32) - n)))

theorem fmaMain_eq {i j l : W} {s t : Bool} (hi : i.toNat < S.inf) (hj : j.toNat < S.inf)
    (hl : l.toNat < S.inf) {T : Int} (tot : T = signed s (value S.n i.toNat * value S.n j.toNat) +
      signed t (value S.n l.toNat * 2^149)) :
    fmaMain i j l (signBit s) (signBit t) =
      BitVec.ofNat 32 (S.pack (negative T (s && t)) (round S (2^149) T.natAbs)) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := fma_product hi hj
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := fma_number hl
  have tot : T * ((2^147 : Nat) : Int) = signed s (value S.n i.toNat * value S.n j.toNat * 2^147) +
      signed t (value S.n l.toNat * 2^149 * 2^147) := by
    rw [tot, Int.add_mul, ← Fma.signed_scale, ← Fma.signed_scale]
  unfold fmaMain
  dsimp only at p1 p2 p3 p4 p5 c1 c2 c3 c4 c5 c6 ⊢
  rw [← p5, ← c6] at tot
  clear p5 c6
  generalize soft32_part i = u at *
  generalize soft32_part j = v at *
  generalize soft32_part l = w at *
  generalize BitVec.setWidth 64 u.m * BitVec.setWidth 64 v.m = p at *
  generalize cond (p == 0#64) 0#32 (u.e + v.e + 145#32 - (clzll p - 1#32)) = e at *
  generalize p <<< (clzll p - 1#32).toNat = P at *
  generalize BitVec.setWidth 64 w.m <<< 39 = c at *
  generalize w.e + 256#32 = f at *
  rw [show BitVec.ult e f = decide (e.toNat < f.toNat) from BitVec.ult_eq_decide ..]
  by_cases b : e.toNat < f.toNat
  · have hd : (f - e).toNat = f.toNat - e.toNat := by rw [BitVec.toNat_sub]; omega
    obtain ⟨a, ea, sign, near, big⟩ := term_sum (G := c) (O := P) (s := t) (t := s)
      (Nat.le_of_lt b) hd c1 p1 (by omega) p2 c5 (by rw [tot, Int.add_comm])
    rw [decide_eq_true b]
    simp only [Bool.cond_true]
    rw [sign_beq, show (s == t) = (t == s) by cases s <;> cases t <;> rfl]
    rw [show cond ((t == s) || (true == BitVec.ult c (soft32_odd64 P (f - e)))) (signBit s)
        (signBit t) = signBit a by
      rw [ea]
      cases s <;> cases t <;> cases BitVec.ult c (soft32_odd64 P (f - e)) <;> rfl]
    exact sum_end c3 (by omega) sign near big
  · have hd : (e - f).toNat = e.toNat - f.toNat := by rw [BitVec.toNat_sub]; omega
    obtain ⟨a, ea, sign, near, big⟩ := term_sum (G := P) (O := c) (s := s) (t := t)
      (Nat.le_of_not_lt b) hd p1 c1 (by omega) c2 (fun _ => p4 (by omega)) tot
    rw [decide_eq_false b]
    simp only [Bool.cond_false]
    rw [sign_beq]
    rw [show cond ((s == t) || (false == BitVec.ult P (soft32_odd64 c (e - f)))) (signBit s)
        (signBit t) = signBit a by
      rw [ea]
      cases s <;> cases t <;> cases BitVec.ult P (soft32_odd64 c (e - f)) <;> rfl]
    exact sum_end (by omega) p3 sign near big

/-- **Finite operands**, zeros included. -/
theorem fma_finite (hx : x.toNat % S.sign < S.inf) (hy : y.toNat % S.sign < S.inf)
    (hz : z.toNat % S.sign < S.inf) :
    fmaMain (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32) (z &&& 0x7fffffff#32)
      (signBit (sg x ^^ sg y)) (signBit (sg z)) = Lane.fused x y z := by
  rw [Fmaf.fused_finite hx hy hz]
  have tot : Fmaf.total x y z = signed (sg x ^^ sg y) (value S.n (x &&& 0x7fffffff#32).toNat *
      value S.n (y &&& 0x7fffffff#32).toNat) +
        signed (sg z) (value S.n (z &&& 0x7fffffff#32).toNat * 2^149) := by
    unfold Fmaf.total
    rw [val_mul, val_word z, mag_eq, mag_eq, mag_eq, ← Fma.signed_scale]
  rw [fmaMain_eq (by rw [mag_eq]; exact hx) (by rw [mag_eq]; exact hy) (by rw [mag_eq]; exact hz)
    tot, val_mul, show (decide (S.sign ≤ x.toNat) ^^ decide (S.sign ≤ y.toNat)) =
      (sg x ^^ sg y) from rfl, negative_signed]
  rfl

/-- The third operand when the product is an infinity with the sign `s`. -/
theorem inf_plus (s : Bool) (z : W) :
    cond (decide (S.inf < z.toNat % S.sign)) 0x7fc00000#32
      (cond (decide (z.toNat % S.sign = S.inf) && (s ^^ sg z)) 0x7fc00000#32
        (BitVec.ofNat 32 (S.pack s S.inf))) =
      BitVec.ofNat 32 (write S .nearest 0x7fc00000
        ((Exact.infinity s).add .nearest ((read S z.toNat).scale 149))) := by
  rcases kinds z with hz | hz | hz | hz
  · rw [read_nan hz, decide_eq_true hz]; rfl
  · obtain ⟨a, b, c⟩ := facts_inf hz
    rw [read_inf hz, a, b]
    cases s <;> cases sg z <;> rfl
  · obtain ⟨a, b, c⟩ := facts_zero hz
    rw [read_zero hz, a, b]; rfl
  · obtain ⟨a, b, c⟩ := facts_fin hz
    rw [read_fin hz.2, a, b]; rfl

/-- A finite product, and a third operand that is not a number. -/
theorem fin_plus (v : Int) (s : Bool) {z w : W} (h : ¬ z.toNat % S.sign < S.inf) :
    cond (decide (S.inf < z.toNat % S.sign)) 0x7fc00000#32
      (cond (decide (z.toNat % S.sign = S.inf)) z w) =
      BitVec.ofNat 32 (write S .nearest 0x7fc00000
        ((Exact.finite v s).add .nearest ((read S z.toNat).scale 149))) := by
  rcases kinds z with hz | hz | hz | hz
  · rw [read_nan hz, decide_eq_true hz]; rfl
  · obtain ⟨a, b, c⟩ := facts_inf hz
    rw [read_inf hz, a, b]
    conv => lhs; rw [word_inf hz]
    rfl
  · rw [hz] at h; exact absurd S.pos h
  · exact absurd hz.2 h

theorem nan_plus (e : Exact) : (Exact.nan).add .nearest e = .nan := by cases e <;> rfl

theorem cond_same (b : Bool) (w : W) : cond b w w = w := by cases b <;> rfl

theorem kinds3 (x : W) : S.inf < x.toNat % S.sign ∨ x.toNat % S.sign = S.inf ∨
    x.toNat % S.sign < S.inf := by
  omega

theorem facts_small (h : x.toNat % S.sign < S.inf) :
    decide (S.inf < x.toNat % S.sign) = false ∧ decide (x.toNat % S.sign = S.inf) = false :=
  ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩

theorem val_zero_iff (x : W) : Lane.val x = 0 ↔ x.toNat % S.sign = 0 := by
  constructor
  · intro h
    apply Nat.eq_zero_of_not_pos
    exact fun p => val_ne p h
  · exact val_zero

end AsIf.Math64.Soft32

namespace AsIf.Math64
open Soft32 Grid Format Fused EFT Widen

/-- **`soft32_add` is the sum of binary32**, for all pairs of words. -/
theorem soft32_add_eq (x y : W) : soft32_add x y = fadd x y := by
  obtain ⟨g, l, a, b, le⟩ := add_order x y
  rw [a, b, main_eq le]

/-- **`soft32_sub` is the difference of binary32.** -/
theorem soft32_sub_eq (x y : W) : soft32_sub x y = fsub x y := soft32_add_eq x _

/-- **`soft32_mul` is the product of binary32.** -/
theorem soft32_mul_eq (x y : W) : soft32_mul x y = fmul x y := by
  unfold soft32_mul fmul Lane.mul
  dsimp only
  change _ = BitVec.ofNat 32 (write S .nearest 0x7fc00000
    ((read S x.toNat).mul (read S y.toNat)))
  rw [nan_test, nan_test, inf_test, inf_test, zero_test, zero_test, sign_mul, inf_word]
  rcases kinds x with hx | hx | hx | hx
  · rw [read_nan hx, decide_eq_true hx]
    cases read S y.toNat <;> rfl
  · obtain ⟨a, b, c⟩ := facts_inf hx
    rw [read_inf hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]; rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]; rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, val_ne hy.1, ↓reduceIte, negative_sg]; rfl
  · obtain ⟨a, b, c⟩ := facts_zero hx
    rw [read_zero hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]; rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.mul, Int.zero_mul, negative_zero, write_zero]; rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, Int.zero_mul, negative_zero, negative_sg, write_zero]; rfl
  · obtain ⟨a, b, c⟩ := facts_fin hx
    rw [read_fin hx.2, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy]; rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]
      simp only [Exact.mul, val_ne hx.1, ↓reduceIte, negative_sg, Bool.xor_comm (sg y)]; rfl
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f]
      simp only [Exact.mul, Int.mul_zero, negative_zero, negative_sg, write_zero]; rfl
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, Bool.or_self, Bool.cond_false]
      exact word_product hx hy _

/-- **`soft32_fma` is the fused operation of binary32**, with one rounding. -/
theorem soft32_fma_eq (x y z : W) : soft32_fma x y z = fmaf x y z := by
  change cond ((soft32_nan _ || soft32_nan _) || soft32_nan _) _ (cond _ _ (cond _ _
    (fmaMain (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32) (z &&& 0x7fffffff#32)
      ((x ^^^ y) &&& 0x80000000#32) (z &&& 0x80000000#32)))) = Lane.fused x y z
  rw [nan_test, nan_test, nan_test, inf_test, inf_test, inf_test, zero_test, zero_test,
    sign_mul, sign_of, sign_ne, inf_word]
  rcases kinds3 x with hx | hx | hx
  · unfold Lane.fused Fused.fma
    change _ = BitVec.ofNat 32 (write S .nearest 0x7fc00000
      (((read S x.toNat).mul (read S y.toNat)).add .nearest ((read S z.toNat).scale 149)))
    rw [read_nan hx, decide_eq_true hx, show Exact.nan.mul (read S y.toNat) = .nan by
      cases read S y.toNat <;> rfl, nan_plus]
    rfl
  · unfold Lane.fused Fused.fma
    change _ = BitVec.ofNat 32 (write S .nearest 0x7fc00000
      (((read S x.toNat).mul (read S y.toNat)).add .nearest ((read S z.toNat).scale 149)))
    obtain ⟨a, b, c⟩ := facts_inf hx
    rw [read_inf hx, a, b, c]
    rcases kinds y with hy | hy | hy | hy
    · rw [read_nan hy, decide_eq_true hy, show (Exact.infinity _).mul .nan = .nan from rfl,
        nan_plus]
      rfl
    · obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_inf hy, d, e, f]
      exact inf_plus _ z
    · obtain ⟨d, e, f⟩ := facts_zero hy
      rw [read_zero hy, d, e, f, show (Exact.infinity _).mul (.finite 0 _) = .nan from rfl,
        nan_plus]
      exact cond_same _ _
    · obtain ⟨d, e, f⟩ := facts_fin hy
      rw [read_fin hy.2, d, e, f]
      simp only [Exact.mul, val_ne hy.1, ↓reduceIte, negative_sg]
      exact inf_plus _ z
  · obtain ⟨a, b⟩ := facts_small hx
    rcases kinds3 y with hy | hy | hy
    · unfold Lane.fused Fused.fma
      change _ = BitVec.ofNat 32 (write S .nearest 0x7fc00000
        (((read S x.toNat).mul (read S y.toNat)).add .nearest ((read S z.toNat).scale 149)))
      rw [read_fin hx, read_nan hy, a, decide_eq_true hy,
        show (Exact.finite _ _).mul .nan = .nan from rfl, nan_plus]
      rfl
    · unfold Lane.fused Fused.fma
      change _ = BitVec.ofNat 32 (write S .nearest 0x7fc00000
        (((read S x.toNat).mul (read S y.toNat)).add .nearest ((read S z.toNat).scale 149)))
      obtain ⟨d, e, f⟩ := facts_inf hy
      rw [read_fin hx, read_inf hy, a, b, d, e, f]
      by_cases x0 : x.toNat % S.sign = 0
      · rw [val_zero x0, decide_eq_true x0,
          show (Exact.finite 0 _).mul (.infinity _) = .nan from rfl, nan_plus]
        exact cond_same _ _
      · rw [decide_eq_false x0]
        simp only [Exact.mul, mt (val_zero_iff x).mp x0, ↓reduceIte, negative_sg,
          Bool.xor_comm (sg y)]
        exact inf_plus _ z
    · obtain ⟨d, e⟩ := facts_small hy
      rw [a, b, d, e]
      by_cases hz : z.toNat % S.sign < S.inf
      · obtain ⟨f, g⟩ := facts_small hz
        rw [f, g]
        exact fma_finite hx hy hz
      · unfold Lane.fused Fused.fma
        change _ = BitVec.ofNat 32 (write S .nearest 0x7fc00000
          (((read S x.toNat).mul (read S y.toNat)).add .nearest ((read S z.toNat).scale 149)))
        rw [read_fin hx, read_fin hy]
        exact fin_plus _ _ hz

end AsIf.Math64
