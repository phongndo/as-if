import AsIf.MathCore.ErffMain

/-!
Arguments below `2^-25`: `erff` rounds `2/√π*x`. With `x = M/2^(23+K)` one sweep of `M` covers every `K`. A
midpoint is an odd multiple of `2^(s-24)`, where `s` is positive for subnormal results, so the product has
to stay away from all multiples of `2^-24`. The units are `2^-161`.
-/

namespace AsIf.Erf
open MathCore EFT EFT.Lane Alg Packed Sweep Poly
open Cell (forceInts forceInts_eq)

set_option maxRecDepth 100000
set_option exponentiation.threshold 6000
set_option Elab.async false

/-- `M*rate` is `2/√π*M/2^23`. -/
def rate : Nat := kappa*2^40

/-- The product of the stored constant with the significand `M/2^23`. -/
def tinyProd (M : Nat) : DF :=
  asif_df_mul_f (DF.mk (at1 ASIF_ERF0_HI 0#32) (at1 ASIF_ERF0_LO 0#32)) (BitVec.ofNat 32 (0x3f800000 + (M - 2^23)))

/-- The product reaches 2 at this significand. -/
def cross : Nat := 14868421

/-- The multiples of `2^-h` are the odd multiples and, after a shift, the even ones. -/
def tinies : List (Band × Bool) := [
  (⟨8388608, 6479813, 24, 15, 4, 141, 273114930522353762305, 50537934963169958019416981505, [10862662, 11153932, 11445202]⟩, false),
  (⟨8388608, 6479813, 24, 15, 4, 141, 273114930522353762305, 50537934963169958019416981505, [10717027, 11008297, 11299567, 11590837]⟩, true),
  (⟨14868421, 1908795, 23, 15, 4, 141, 7226134892929449985, 50537934963169958019416981505, []⟩, false),
  (⟨14868421, 1908795, 23, 15, 4, 141, 7226134892929449985, 50537934963169958019416981505, []⟩, true)]

def tinyLine (h : Nat) (even : Bool) : List Int := [cond even (2^(161-h)) 0, rate, 0, 0]

noncomputable def tinyClear (u : Band × Bool) : Bool :=
  Nat.beq u.1.e 141 && Nat.beq u.1.D (20902*2^81+1) && forceInts (tinyLine u.1.h u.2) fun L => u.1.clear L 161 0

/-- The product `V` and the exact value near `P` lie between the same multiples `q*H` and `(q+1)*H`, or `V` is
a tie for one `s` only, and the exact value is on the side of the even word. -/
def tinyInside (V P H : Int) : Bool :=
  let q := V/H
  decide (P + 2^111 ≤ (q+1)*H) &&
    ((decide (q*H < V) && decide (q*H + 2^111 ≤ P)) ||
      (decide (V = q*H) && decide ((q-1)*H + 2^111 ≤ P) && decide (P + 2^111 ≤ q*H) &&
        (List.range 160).all fun s => decide (q % 2^s ≠ 0) || decide (q/2^s % 2 = 0) || decide (q/2^s % 4 = 1)))

noncomputable def tinyRun (u : Band × Bool) (M : Nat) : Bool :=
  Nat.ble (u.1.lo+u.1.n) M || dfMulWordF (DF.mk (at1 ASIF_ERF0_HI 0#32) (at1 ASIF_ERF0_LO 0#32))
    (BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) fun r =>
  forceInt ((val r.hi + val r.lo)*2^12) fun V => forceInt (rate*M : Nat) fun P => tinyInside V P (2^(161-u.1.h))

theorem tiny_clear : (tinies.all tinyClear) = true := by decide +kernel
theorem tiny_runs : (tinies.all fun u => u.1.skip.all (tinyRun u)) = true := by decide +kernel

/-- The multiple `z*2^s*H` is on the same side of the product `V` and of everything near `P`. -/
def TinySide (V P H : Int) (s : Nat) (z : Int) : Prop :=
  (z*2^s*H < V ∧ z*2^s*H + 2^111 ≤ P) ∨ (V < z*2^s*H ∧ P + 2^111 ≤ z*2^s*H) ∨
    (V = z*2^s*H ∧ z%4 = 1 ∧ P + 2^111 ≤ z*2^s*H)

theorem tinyInside_sound {V P H : Int} (H0 : 0 < H) (h : tinyInside V P H = true) {s : Nat} (hs : s < 160) {z : Int}
    (hz : z % 2 = 1) : TinySide V P H s z := by
  unfold tinyInside at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨up, h⟩ := h
  have down := Int.ediv_mul_le V (show H ≠ 0 by omega)
  have lt := Int.lt_ediv_add_one_mul_self V H0
  generalize V/H = q at *
  unfold TinySide
  generalize hn : z*2^s = n
  have mono {a b : Int} (h : a ≤ b) : a*H ≤ b*H := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt H0)
  rcases Int.lt_trichotomy n q with c | c | c
  · left
    have := mono (show n ≤ q-1 by omega)
    have e : (q-1)*H = q*H - H := by grind
    rcases h with h | h <;> omega
  · subst c
    rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact .inl h
    · right; right
      refine ⟨h1, ?_, h3⟩
      have := h4 s hs
      rw [← hn, Int.mul_emod_left, Int.mul_ediv_cancel _ (by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)))] at this
      rcases this with (h | h) | h
      · exact absurd rfl h
      · omega
      · exact h
  · right; left
    have := mono (show q+1 ≤ n by omega)
    omega

/-- Every boundary is on the same side of the unrounded product and of the exact value. -/
theorem tiny_side {M : Nat} (lo : 2^23 ≤ M) (hi : M < 2^24)
    (near : ((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 - (rate*M : Nat)).natAbs ≤ 20902*2^101) {s : Nat} (hs : s < 160)
    {z : Int} (hz : z % 2 = 1) :
    TinySide ((val (tinyProd M).hi + val (tinyProd M).lo)*2^12) (rate*M : Nat) (if M < cross then 2^137 else 2^138) s z := by
  -- The band for the parity of the multiple.
  obtain ⟨u, hu, h1, h2, h3, h4⟩ : ∃ u ∈ tinies, u.1.lo ≤ M ∧ M < u.1.lo+u.1.n ∧
      (2:Int)^(161-u.1.h) = (if M < cross then 2^137 else 2^138) ∧ u.2 = decide (0 < s) := by
    unfold cross
    rcases Nat.lt_or_ge M 14868421 with c | c <;> rcases Nat.eq_zero_or_pos s with d | d
    · exact ⟨_, .head _, by change 8388608 ≤ M; omega, by change M < 8388608+6479813; omega,
        (ite_eq_left c).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨_, .tail _ (.head _), by change 8388608 ≤ M; omega, by change M < 8388608+6479813; omega,
        (ite_eq_left c).symm, (decide_eq_true d).symm⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), by change 14868421 ≤ M; omega, by change M < 14868421+1908795; omega,
        (ite_eq_right (by omega)).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by change 14868421 ≤ M; omega, by change M < 14868421+1908795; omega,
        (ite_eq_right (by omega)).symm, (decide_eq_true d).symm⟩
  rw [← h3]
  have H0 : (0:Int) < 2^(161-u.1.h) := by exact_mod_cast Nat.pow_pos (n := 161-u.1.h) (show 0 < 2 by decide)
  by_cases mem : M ∈ u.1.skip
  · have r := List.all_eq_true.mp (List.all_eq_true.mp tiny_runs u hu) M mem
    unfold tinyRun at r
    rw [show Nat.ble (u.1.lo+u.1.n) M = false by rw [Bool.eq_false_iff]; intro b; have := Nat.le_of_ble_eq_true b; omega,
      Bool.false_or, dfMulWordF_eq, forceInt_eq, forceInt_eq] at r
    exact tinyInside_sound H0 r hs hz
  · have c := List.all_eq_true.mp tiny_clear u hu
    simp only [tinyClear, forceInts_eq, Bool.and_eq_true, Nat.beq_eq] at c
    obtain ⟨⟨e, d⟩, c⟩ := c
    obtain ⟨y, y1, y2⟩ : ∃ y : Int, y%2 = 1 ∧ y = z*2^s + (if u.2 then 1 else 0) := by
      refine ⟨_, ?_, rfl⟩
      rw [h4]
      rcases Nat.eq_zero_or_pos s with rfl | p
      · simpa using hz
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' p
        rw [decide_eq_true p, ite_eq_left rfl, Int.pow_succ, ← Int.mul_assoc]
        omega
    have far := Band.clear_sound c h1 h2 mem y1
    have ev : eval (tinyLine u.1.h u.2) ((M:Int)-0) = (rate*M : Nat) + (if u.2 then (2:Int)^(161-u.1.h) else 0) := by
      unfold tinyLine
      simp only [eval]
      cases u.2 <;> simp <;> grind
    rw [ev, e, d, show 161-141 = 20 by decide, y2] at far
    generalize (val (tinyProd M).hi + val (tinyProd M).lo)*2^12 = V at *
    generalize ((rate*M : Nat) : Int) = P at *
    generalize (2:Int)^(161-u.1.h) = H at *
    unfold TinySide
    generalize z*2^s = n at *
    have far : (20902*2^81+1)*2^20 ≤ (P - n*H).natAbs := by
      cases hb : u.2
      · simpa [hb] using far
      · simp only [hb, ↓reduceIte] at far
        rwa [show P + H - (n+1)*H = P - n*H by grind] at far
    generalize n*H = B at *
    omega

end AsIf.Erf
