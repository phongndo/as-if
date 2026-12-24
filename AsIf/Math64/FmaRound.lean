import AsIf.Math64.Parts
import AsIf.Math64.Source.Fma

/-!
The integer steps of `as_if_fma_cr`. A sum is kept as a multiple of a power of two, and an inexact
one as the odd one of its two neighbors. One rounding of that integer gives the code nearest to the
sum, since no midpoint of two codes is an odd multiple.
-/

namespace AsIf.Math64.Fma
open Grid Format Parts Widen

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- `v` is `N` in units of `K`, or it is odd, has 55 bits or more, and its neighbors enclose `N`. -/
def Sticky (N K v : Nat) : Prop :=
  N = v*K ∨ (v % 2 = 1 ∧ 2^54 ≤ v ∧ v*K < N + K ∧ N < v*K + K)

/-- `w` lies on the same side of every multiple of `2^73` as `N` in units of `K`. -/
def Agree (N K w : Nat) : Prop :=
  ∀ j t, 73 ≤ t → (j*2^t*K < N ↔ j*2^t < w) ∧ (j*2^t*K = N ↔ j*2^t = w)

theorem Sticky.scale {N K v X : Nat} (h : Sticky N K v) (hX : 0 < X) : Sticky (N*X) (K*X) v := by
  rcases h with h | ⟨o, l, a, b⟩
  · left; rw [h, Nat.mul_assoc]
  · right
    refine ⟨o, l, ?_, ?_⟩
    · rw [← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_lt_mul_of_pos_right a hX
    · rw [← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_lt_mul_of_pos_right b hX

/-- An even multiple of the unit compares with `N` as with the odd neighbor of `N`. -/
theorem Sticky.even {N K v M : Nat} (hK : 0 < K) (h : Sticky N K v) (even : N = v*K ∨ M % 2 = 0) :
    (M*K < N ↔ M < v) ∧ (M*K = N ↔ M = v) := by
  rcases h with h | ⟨o, _, a, b⟩
  · rw [h]
    exact ⟨Nat.mul_lt_mul_right hK, Nat.mul_right_cancel_iff hK⟩
  · rcases even with h | even
    · rw [h]
      exact ⟨Nat.mul_lt_mul_right hK, Nat.mul_right_cancel_iff hK⟩
    rcases Nat.lt_or_ge M v with lt | ge
    · have := Nat.mul_le_mul_right K (show M + 1 ≤ v by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have := Nat.mul_le_mul_right K (show v + 1 ≤ M by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega

/-- After a shift that puts the highest bit at position 126. -/
theorem Sticky.agree {N K v n : Nat} (h : Sticky N (K*2^n) v) (hK : 0 < K) (hv : v*2^n < 2^127) :
    Agree N K (v*2^n) := by
  intro j t ht
  have hn : 0 < 2^n := Nat.two_pow_pos n
  have unit : 0 < K*2^n := Nat.mul_pos hK hn
  by_cases exact : N = v*(K*2^n)
  · rw [exact, show v*(K*2^n) = v*2^n*K by ac_rfl]
    exact ⟨Nat.mul_lt_mul_right hK, Nat.mul_right_cancel_iff hK⟩
  · have big : 2^54 ≤ v := by
      rcases h with h | h
      · exact absurd h exact
      · exact h.2.1
    have small : n < 73 := by
      apply Nat.lt_of_not_le
      intro le
      have := Nat.mul_le_mul big (Nat.pow_le_pow_right (by decide : 0 < 2) le)
      omega
    have split : 2^t = 2^(t-n-1)*2*2^n := by
      rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have e : j*2^t = j*(2^(t-n-1)*2)*2^n := by rw [split, ← Nat.mul_assoc]
    obtain ⟨a, b⟩ := h.even (M := j*(2^(t-n-1)*2)) unit (.inr (by
      rw [← Nat.mul_assoc]; exact Nat.mul_mod_left _ _))
    rw [e, show j*(2^(t-n-1)*2)*2^n*K = j*(2^(t-n-1)*2)*(K*2^n) by ac_rfl, a, b]
    exact ⟨(Nat.mul_lt_mul_right hn).symm, (Nat.mul_right_cancel_iff hn).symm⟩

/-! The rounding step -/

/-- The nearest code of `N` from its quotient by the distance `2*H` of the codes around it. -/
theorem nearest_code {N b q d H : Nat} (hd : 0 < d) (unit : d*2^b = 2*H) (lo : b = 0 ∨ 2^52 ≤ q)
    (hi : q < 2^53) (below : 2*q*H ≤ N) (above : N < (2*q+2)*H) :
    NearestEven (fun i => d * value (2^52) i) N (b*2^52 + q +
      if (2*q+1)*H < N ∨ ((2*q+1)*H = N ∧ q % 2 = 1) then 1 else 0) := by
  have enc := Dyadic.encoding (n := 2^52) (e := b) (m := q) (by decide) (by omega) lo
  have v0 : d * value (2^52) (b*2^52 + q) = 2*q*H := by
    rw [Nat.mul_comm b, enc.1, Nat.mul_left_comm, unit]; ac_rfl
  have v1 : d * value (2^52) (b*2^52 + q + 1) = (2*q+2)*H := by
    rw [step (by decide), Nat.mul_add, v0, Nat.mul_comm b, enc.2, unit, Nat.add_mul]
  apply bracket (i := b*2^52 + q)
    (fun h => (Nat.mul_lt_mul_left hd).mpr (increasing (by decide) h))
  · rw [v0]; exact below
  · rw [v1]; exact Nat.le_of_lt above
  · split
    · exact .inr rfl
    · exact .inl (Nat.add_zero _)
  · rw [v0, v1]
    unfold Above
    rw [show (b*2^52 + q) % 2 = q % 2 by omega,
      show 2*q*H + (2*q+2)*H = 2*((2*q+1)*H) by
        rw [← Nat.add_mul, ← Nat.mul_assoc]; congr 1; omega]
    split <;> omega

/-- **`asif_m64_round_even`** gives the code nearest to `N`, ties to even. `N` counts units of
`2^-2324`, and those of the codes are `2^-1074`. -/
theorem round_even_eq {m : W128} {e : W64} {N : Nat} (lo : 2^126 ≤ m.toNat) (hi : m.toNat < 2^127)
    (he : e.toNat ≤ 4246) (h : Agree N (2^e.toNat) m.toNat) :
    (asif_m64_round_even m e).toNat = round D (2^1250) N := by
  -- The shift and the exponent of the result.
  obtain ⟨s, b, es, hs, hb, sum⟩ : ∃ s b : W64,
      (cond (BitVec.ult e 0x498#64) (0x4e2#64 - e, 0#64) (74#64, e - 0x498#64)) = (s, b) ∧
      74 ≤ s.toNat ∧ (b.toNat = 0 ∨ s.toNat = 74) ∧ b.toNat + 1250 = e.toNat + s.toNat := by
    rw [show BitVec.ult e 0x498#64 = decide (e.toNat < 1176) from BitVec.ult_eq_decide ..]
    by_cases c : e.toNat < 1176
    · rw [decide_eq_true c]
      have : (0x4e2#64 - e).toNat = 1250 - e.toNat := by
        rw [BitVec.toNat_sub, show (0x4e2#64).toNat = 1250 from rfl]; omega
      have zero : (0#64).toNat = 0 := rfl
      exact ⟨_, _, rfl, by omega, .inl rfl, by omega⟩
    · rw [decide_eq_false c]
      have : (e - 0x498#64).toNat = e.toNat - 1176 := by
        rw [BitVec.toNat_sub, show (0x498#64).toNat = 1176 from rfl]; omega
      have t : (74#64).toNat = 74 := rfl
      exact ⟨_, _, rfl, by omega, .inr rfl, by omega⟩
  have big : 0 < 2^1250 := Nat.two_pow_pos _
  generalize hd : 2^1250 = d at big
  obtain ⟨t, ht⟩ : ∃ t, s.toNat = t + 1 := ⟨s.toNat - 1, by omega⟩
  have unit : d*2^b.toNat = 2*(2^t*2^e.toNat) := by
    rw [← hd, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
  have half : 0 < 2^t := Nat.two_pow_pos t
  have two : 2^s.toNat = 2*2^t := by rw [ht, Nat.pow_succ']
  -- The quotient and the rest.
  have dm := Nat.div_add_mod m.toNat (2^s.toNat)
  have rl := Nat.mod_lt m.toNat (Nat.two_pow_pos s.toNat)
  have hq : m.toNat / 2^s.toNat < 2^53 := by
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_right (2^53) (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
    omega
  have hq0 : b.toNat = 0 ∨ 2^52 ≤ m.toNat / 2^s.toNat := by
    rcases hb with h | h
    · exact .inl h
    · right
      rw [h, Nat.le_div_iff_mul_le (by decide)]
      omega
  generalize hQ : m.toNat / 2^s.toNat = q at *
  generalize hR : m.toNat % 2^s.toNat = r at *
  have word : m.toNat = 2*q*2^t + r := by
    rw [← dm, two]; congr 1; ac_rfl
  have at_ (j : Nat) := h j t (by omega)
  have mid := at_ (2*q+1)
  have low := at_ (2*q)
  have top := at_ (2*q+2)
  have below : 2*q*(2^t*2^e.toNat) ≤ N := by
    have : 2*q*2^t ≤ m.toNat := by omega
    rw [← Nat.mul_assoc]
    generalize 2*q*2^t*2^e.toNat = P at low ⊢
    generalize 2*q*2^t = A at low this
    omega
  have above : N < (2*q+2)*(2^t*2^e.toNat) := by
    have : m.toNat < (2*q+2)*2^t := by rw [Nat.add_mul]; omega
    rw [← Nat.mul_assoc]
    generalize (2*q+2)*2^t*2^e.toNat = P at top ⊢
    generalize (2*q+2)*2^t = A at top this
    omega
  have near := nearest_code big unit hq0 hq below above
  have side : ((2*q+1)*(2^t*2^e.toNat) < N ∨ (2*q+1)*(2^t*2^e.toNat) = N ∧ q % 2 = 1) ↔
      (2^t < r ∨ r = 2^t ∧ q % 2 = 1) := by
    rw [← Nat.mul_assoc, mid.1, mid.2, word, Nat.add_mul]
    omega
  simp only [side] at near
  have res := round_of_nearest D big near
  rw [res]
  have inf : D.inf = 0x7ff0000000000000 := rfl
  unfold asif_m64_round_even
  dsimp only
  rw [es]
  dsimp only
  rw [show BitVec.ult 127#64 s = decide (127 < s.toNat) from BitVec.ult_eq_decide ..]
  by_cases far : 127 < s.toNat
  · -- Less than half of the smallest number.
    have : 2^127 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    have q0 : q = 0 := by
      rw [← hQ]
      exact Nat.div_eq_of_lt (by omega)
    have b0 : b.toNat = 0 := by omega
    rw [decide_eq_true far, Bool.cond_true, q0, b0, ite_eq_right (by omega)]
    simp
  have small : s.toNat < 128 := by omega
  have cq : (BitVec.setWidth 64 (m >>> s.toNat)).toNat = q := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hQ]
    exact Nat.mod_eq_of_lt (by omega)
  rw [decide_eq_false far, Bool.cond_false]
  generalize BitVec.setWidth 64 (m >>> s.toNat) = qw at cq
  have cr : (m - ((BitVec.setWidth 128 qw) <<< s.toNat)).toNat = r := by
    have : q*2^s.toNat = 2*q*2^t := by rw [two]; ac_rfl
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, toNat_widen, cq, Nat.shiftLeft_eq, this,
      Nat.mod_eq_of_lt (a := 2*q*2^t) (by omega)]
    omega
  have ch : (1#128 <<< (s - 1#64).toNat).toNat = 2^t := by
    have p : 2^t ≤ 2^126 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, show (1#64).toNat = 1 from rfl,
      show (1#128).toNat = 1 from rfl, show (2^64 - 1 + s.toNat) % 2^64 = t by omega,
      Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  generalize m - ((BitVec.setWidth 128 qw) <<< s.toNat) = rw_ at cr
  generalize 1#128 <<< (s - 1#64).toNat = hw at ch
  have c0 : ((b <<< 52) + qw).toNat = b.toNat*2^52 + q := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, cq]
    omega
  generalize (b <<< 52) + qw = cw at c0
  have odd : (qw &&& 1#64 != 0#64) = decide (q % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq, ← cq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and]
    change ¬ qw.toNat &&& 1 = 0 ↔ _
    rw [Nat.and_one_is_mod]
    omega
  have eq : (rw_ == hw) = decide (r = 2^t) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, cr, ch]
  rw [show BitVec.ult hw rw_ = decide (2^t < r) by rw [← ch, ← cr]; exact BitVec.ult_eq_decide ..,
    eq, odd, ← Bool.decide_and, ← Bool.decide_or]
  have clamp (c : W64) : (cond (BitVec.ult c 0x7ff0000000000000#64) c 0x7ff0000000000000#64).toNat =
      min c.toNat D.inf := by
    rw [show BitVec.ult c 0x7ff0000000000000#64 = decide (c.toNat < 0x7ff0000000000000) from
      BitVec.ult_eq_decide .., inf]
    by_cases l : c.toNat < 0x7ff0000000000000
    · rw [decide_eq_true l, Bool.cond_true]; omega
    · rw [decide_eq_false l, Bool.cond_false]
      change 0x7ff0000000000000 = _
      omega
  rw [clamp]
  congr 1
  by_cases up : 2^t < r ∨ r = 2^t ∧ q % 2 = 1
  · rw [decide_eq_true up, Bool.cond_true, ite_eq_left up, BitVec.toNat_add, c0,
      show (1#64).toNat = 1 from rfl]
    omega
  · rw [decide_eq_false up, Bool.cond_false, ite_eq_right up, c0, Nat.add_zero]

/-! The sum -/

/-- **`asif_m64_shift_odd`** gives the quotient by `2^s`, or the odd one of its two neighbors. -/
theorem shift_odd {m : W128} {s : W64} (h0 : 0 < m.toNat) (hm : m.toNat < 2^126) :
    let v := (asif_m64_shift_odd m s).toNat
    v ≤ m.toNat / 2^s.toNat + 1 ∧ (m.toNat = v*2^s.toNat ∨ (m.toNat % 2^s.toNat ≠ 0 ∧ v % 2 = 1 ∧
      v*2^s.toNat < m.toNat + 2^s.toNat ∧ m.toNat < v*2^s.toNat + 2^s.toNat)) := by
  unfold asif_m64_shift_odd
  dsimp only
  rw [show BitVec.ult 126#64 s = decide (126 < s.toNat) from BitVec.ult_eq_decide ..]
  have pos := Nat.two_pow_pos s.toNat
  by_cases far : 126 < s.toNat
  · have : 2^127 ≤ 2^s.toNat := Nat.pow_le_pow_right (by decide) far
    rw [decide_eq_true far, Bool.cond_true, show (1#128).toNat = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.le_add_left _ _, by omega⟩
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
    omega
  · rw [decide_eq_false z, Bool.cond_false, BitVec.toNat_or, cq, show (1#128).toNat = 1 from rfl]
    have o : (q ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (.inr rfl)
    have h : (q ||| 1) / 2 = q / 2 := by rw [Nat.or_div_two]; simp
    have cases_ : (q ||| 1) = q ∨ (q ||| 1) = q + 1 := by omega
    rcases cases_ with e | e
    · rw [e] at o ⊢
      omega
    · rw [e] at o ⊢
      rw [Nat.add_mul]
      omega

/-- The word of a sign bit. -/
def signBit (s : Bool) : W64 := cond s 0x8000000000000000#64 0#64

/-- The magnitude of a term, in units of `2^-2324`. -/
def size (t : Sterm) : Nat := t.m.toNat * 2^t.e.toNat

/-- **`asif_m64_add_odd`**: the sum of two signed terms has the magnitude `N`, and the result is
`N` or the odd one of the two integers next to it. The first term is a multiple of `2^20` and has
the larger exponent. -/
theorem add_odd {a b : Sterm} {p q : Bool} (sa : a.s = signBit p) (sb : b.s = signBit q)
    (le : b.e.toNat ≤ a.e.toNat) (la : 2^124 ≤ a.m.toNat) (ha : a.m.toNat < 2^126)
    (lb : 2^124 ≤ b.m.toNat) (hb : b.m.toNat < 2^126) (ma : a.m.toNat % 2^20 = 0)
    (mb : b.m.toNat % 2^20 = 0) :
    ∃ s N, (asif_m64_add_odd a b).s = signBit s ∧ (asif_m64_add_odd a b).e = a.e ∧
      (asif_m64_add_odd a b).m.toNat < 2^127 ∧
      signed p (size a) + signed q (size b) = signed s N ∧
      Sticky N (2^a.e.toNat) (asif_m64_add_odd a b).m.toNat := by
  have hk : (a.e - b.e).toNat = a.e.toNat - b.e.toNat := by rw [BitVec.toNat_sub]; omega
  obtain ⟨small, st⟩ := shift_odd (s := a.e - b.e) (by omega) hb
  unfold asif_m64_add_odd
  dsimp only
  generalize asif_m64_shift_odd b.m (a.e - b.e) = w at small st
  rw [hk] at small st
  generalize hd : a.e.toNat - b.e.toNat = k at small st
  have exp : 2^a.e.toNat = 2^k*2^b.e.toNat := by rw [← Nat.pow_add]; congr 1; omega
  have hX := Nat.two_pow_pos b.e.toNat
  have hK := Nat.two_pow_pos k
  -- An inexact shift is one by more than 20 bits, and leaves a small number.
  have far : b.m.toNat ≠ w.toNat*2^k → w.toNat ≤ 2^106 := by
    intro ne
    have ne := (st.resolve_left ne).1
    have : 20 < k := by
      apply Nat.lt_of_not_le
      intro le
      exact ne (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 le)
        (Nat.dvd_of_mod_eq_zero mb)))
    have : b.m.toNat / 2^k ≤ b.m.toNat / 2^21 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) this) (by decide)
    omega
  have full : w.toNat ≤ 2^126 := by
    have := Nat.div_le_self b.m.toNat (2^k)
    omega
  have sizes : size a = a.m.toNat*2^k*2^b.e.toNat := by unfold size; rw [exp, Nat.mul_assoc]
  have order : BitVec.ule w a.m = decide (w.toNat ≤ a.m.toNat) := BitVec.ule_eq_decide ..
  have same : (a.s == b.s) = (p == q) := by rw [sa, sb]; cases p <;> cases q <;> rfl
  rw [same, order, exp]
  have st : b.m.toNat = w.toNat*2^k ∨ (w.toNat % 2 = 1 ∧ w.toNat ≤ 2^106 ∧
      w.toNat*2^k < b.m.toNat + 2^k ∧ b.m.toNat < w.toNat*2^k + 2^k) := by
    by_cases e : b.m.toNat = w.toNat*2^k
    · exact .inl e
    · exact .inr ⟨(st.resolve_left e).2.1, far e, (st.resolve_left e).2.2⟩
  unfold size at *
  rw [sizes]
  generalize 2^b.e.toNat = X at *
  generalize 2^k = K at *
  by_cases pq : p = q
  · subst pq
    rw [beq_self_eq_true, Bool.cond_true]
    refine ⟨p, (a.m.toNat*K + b.m.toNat)*X, sa, rfl, ?_, ?_, ?_⟩
    · rw [BitVec.toNat_add]; omega
    · rw [Nat.add_mul]
      cases p <;> simp [signed] <;> omega
    · apply Sticky.scale _ hX
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      unfold Sticky
      rw [Nat.add_mul]
      omega
  rw [beq_eq_false_iff_ne.mpr pq, Bool.cond_false]
  have flip : q = !p := by cases p <;> cases q <;> simp_all
  by_cases c : w.toNat ≤ a.m.toNat
  · have mul := Nat.mul_le_mul_right K c
    have less : b.m.toNat ≤ a.m.toNat*K := by
      rcases st with st | ⟨o, _, l, u⟩
      · omega
      · have := Nat.mul_le_mul_right K (show w.toNat + 1 ≤ a.m.toNat by omega)
        rw [Nat.add_mul] at this
        omega
    rw [decide_eq_true c, Bool.cond_true]
    refine ⟨p, (a.m.toNat*K - b.m.toNat)*X, sa, rfl, ?_, ?_, ?_⟩
    · rw [BitVec.toNat_sub]; omega
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le less
      rw [hu, Nat.add_sub_cancel_left, Nat.add_mul, flip]
      generalize b.m.toNat*X = B
      generalize u*X = U
      cases p <;> simp [signed] <;> omega
    · apply Sticky.scale _ hX
      rw [BitVec.toNat_sub,
        show (2^128 - w.toNat + a.m.toNat) % 2^128 = a.m.toNat - w.toNat by omega]
      unfold Sticky
      rw [Nat.sub_mul]
      omega
  · have mul := Nat.mul_le_mul_right K (show a.m.toNat + 1 ≤ w.toNat by omega)
    rw [Nat.add_mul] at mul
    have less : a.m.toNat*K ≤ b.m.toNat := by omega
    rw [decide_eq_false c, Bool.cond_false]
    refine ⟨q, (b.m.toNat - a.m.toNat*K)*X, sb, rfl, ?_, ?_, ?_⟩
    · rw [BitVec.toNat_sub]; omega
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le less
      rw [hu, Nat.add_sub_cancel_left, Nat.add_mul, flip]
      generalize a.m.toNat*K*X = A
      generalize u*X = U
      cases p <;> simp [signed] <;> omega
    · apply Sticky.scale _ hX
      rw [BitVec.toNat_sub,
        show (2^128 - a.m.toNat + w.toNat) % 2^128 = w.toNat - a.m.toNat by omega]
      unfold Sticky
      rw [Nat.sub_mul]
      omega

/-! The highest bit -/

theorem zeros_eq {m : W128} (h0 : 0 < m.toNat) :
    (asif_m64_zeros m).toNat = 127 - m.toNat.log2 ∧ m.toNat.log2 < 128 := by
  have lt : m.toNat.log2 < 128 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr m.isLt
  refine ⟨?_, lt⟩
  have ch : (BitVec.setWidth 64 (m >>> 64)).toNat = m.toNat / 2^64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := m.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have cl : (BitVec.setWidth 64 m).toNat = m.toNat % 2^64 := BitVec.toNat_setWidth _ _
  unfold asif_m64_zeros
  dsimp only
  generalize BitVec.setWidth 64 (m >>> 64) = h at ch
  generalize BitVec.setWidth 64 m = l at cl
  by_cases z : h = 0#64
  · have : m.toNat / 2^64 = 0 := by rw [← ch, z]; rfl
    have small : m.toNat < 2^64 := by omega
    have : m.toNat.log2 < 64 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr small
    rw [z, show ((0#64 : W64) != 0#64) = false from rfl, Bool.cond_false, BitVec.toNat_add,
      Parts.zeros_eq, cl, Nat.mod_eq_of_lt small, show (64#64).toNat = 64 from rfl]
    omega
  · have hz : m.toNat / 2^64 ≠ 0 := by
      intro e
      exact z (BitVec.eq_of_toNat_eq (by rw [ch, e]; rfl))
    have up : m.toNat.log2 = (m.toNat / 2^64).log2 + 64 := by
      have a := Nat.log2_self_le hz
      have b := Nat.lt_log2_self (n := m.toNat / 2^64)
      generalize (m.toNat / 2^64).log2 = k at a b
      apply (Nat.log2_eq_iff (Nat.ne_of_gt h0)).mpr
      have : 2^(k+64+1) = 2^(k+1)*2^64 := by rw [← Nat.pow_add]
      rw [this, Nat.pow_add]
      omega
    rw [bne_iff_ne.mpr z, Bool.cond_true, Parts.zeros_eq, ch, up]
    omega

/-- The code of a sum after the shift to the left. -/
theorem lead {m : W128} {e : W64} {N : Nat} (h0 : 0 < m.toNat) (hm : m.toNat < 2^127)
    (lo : 126 ≤ e.toNat) (hi : e.toNat ≤ 4246) (h : Sticky N (2^e.toNat) m.toNat) :
    (asif_m64_round_even (m <<< (asif_m64_zeros m - 1#64).toNat)
      (e - (asif_m64_zeros m - 1#64))).toNat = round D (2^1250) N := by
  obtain ⟨z, _⟩ := zeros_eq h0
  have l3 : m.toNat.log2 < 127 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr hm
  have l1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have l2 := Nat.lt_log2_self (n := m.toNat)
  have hn : (asif_m64_zeros m - 1#64).toNat = 126 - m.toNat.log2 := by
    rw [BitVec.toNat_sub, z, show (1#64).toNat = 1 from rfl]
    omega
  generalize asif_m64_zeros m - 1#64 = n at hn
  generalize m.toNat.log2 = l at *
  have upper : m.toNat*2^n.toNat < 2^127 := by
    calc m.toNat*2^n.toNat < 2^(l+1)*2^n.toNat := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
      _ = 2^127 := by rw [← Nat.pow_add]; congr 1; omega
  have lower : 2^126 ≤ m.toNat*2^n.toNat := by
    calc 2^126 = 2^l*2^n.toNat := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ l1
  have hw : (m <<< n.toNat).toNat = m.toNat*2^n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have he : (e - n).toNat = e.toNat - n.toNat := by rw [BitVec.toNat_sub]; omega
  apply round_even_eq
  · rw [hw]; exact lower
  · rw [hw]; exact upper
  · omega
  · rw [hw, he]
    apply Sticky.agree _ (Nat.two_pow_pos _) upper
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact h

end AsIf.Math64.Fma
