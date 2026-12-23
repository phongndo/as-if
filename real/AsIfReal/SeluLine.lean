import AsIfReal.Exp2m1Line
import AsIfReal.SeluConst
import AsIfReal.Sqrt1pm1
import AsIf.MathCore.SeluLine
import AsIf.MathCore.SeluLines

/-! The branches of `as_if_seluf_cr` that multiply the input by a constant. -/

namespace AsIfReal.Selu
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open Sqrt1pm1 (real_code finite_of)

set_option maxRecDepth 10000
set_option exponentiation.threshold 700

/-- A normal number `m*2^t` times `c`. `j` is 1 when the product is in the next binade. -/
theorem normal_step {m j : ℕ} {S c e2 e3 W G : ℝ} {t : ℤ} {w : BitVec 32} (N : Nearest W w) (ht : -149 ≤ t)
    (lo : 2^(23+j) + 1/2^20 ≤ c*m) (hi : c*m + 1/2^20 ≤ 2^(24+j)) (hG : |G - c*m*2^t| ≤ e3*2^t) (hW : |W - G| ≤ e2*2^t)
    (e2s : e2 ≤ 1/2^5) (e3s : e3 ≤ 1/2^20)
    (far : ∀ z : ℤ, z % 2 = 1 → S ≤ |c*m - z*2^j/2|) (room : e2 + e3 < S) : Nearest G w := by
  have T : (0:ℝ) < 2^t := by positivity
  have hG' := abs_le.mp hG
  have pw (k : ℕ) : (2:ℝ)^(t+(k:ℤ)) = 2^k*2^t := by rw [zpow_add₀ (by norm_num), zpow_natCast]; ring
  have e3t := mul_le_mul_of_nonneg_right e3s T.le
  have lo' := mul_le_mul_of_nonneg_right lo T.le
  have hi' := mul_le_mul_of_nonneg_right hi T.le
  refine Exp2m1.grid_transfer (K := t + ((23+j : ℕ) : ℤ)) N ?_ ?_ (hW.trans ?_) fun z hz => ?_
  · rw [pw]; linarith
  · rw [add_assoc, ← Nat.cast_succ, pw, show (23+j).succ = 24+j by omega]; linarith
  · rw [pw]
    have : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have : (1:ℝ)/2^5 ≤ 2^(23+j)/2^27 := by rw [pow_add]; norm_num; linarith
    calc e2*2^t ≤ 2^(23+j)/2^27*2^t := mul_le_mul_of_nonneg_right (e2s.trans this) T.le
      _ = _ := by ring
  · rw [half_normal (by push_cast; omega), pw]
    have f := mul_le_mul_of_nonneg_right (far z hz) T.le
    rw [← abs_of_pos T, ← abs_mul, abs_of_pos T] at f
    have e : (c*m - z*2^j/2)*2^t = -(G - c*m*2^t) + (G - 2^(23+j)*2^t*(z*(1/2^24))) := by
      rw [pow_add]; ring
    rw [e] at f
    have := abs_add_le (-(G - c*m*2^t)) (G - 2^(23+j)*2^t*(z*(1/2^24)))
    rw [abs_neg] at this
    have := mul_lt_mul_of_pos_right room T
    linarith

/-- What the sweeps give for a constant `c` near `Q/2^101`. -/
structure Lines (c : ℝ) (Q cross skip D : ℕ) : Prop where
  near : |c - Q/2^101| ≤ 1/2^90
  one : 21/20 ≤ c
  two : c ≤ 9/5
  below : c*((cross - 1 : ℕ) : ℝ) + 1/2^20 ≤ 2^24
  above : 2^24 + 1/2^20 ≤ c*cross
  range : 2^23 < cross
  small : D ≤ 2^77
  mid : ∀ m : ℕ, 2^23 ≤ m → m < cross → ∀ z : ℤ, z % 2 = 1 → D ≤ ((Q*m : ℕ) - z*2^100).natAbs
  high : ∀ m : ℕ, cross ≤ m → m < 2^24 → ∀ z : ℤ, z % 2 = 1 → 2^77 ≤ ((Q*m : ℕ) - z*2^101).natAbs
  low : ∀ m : ℕ, 1 ≤ m → m < 2^23 → m ≠ skip → ∀ z : ℤ, z % 2 = 1 → 2^78 ≤ ((Q*m : ℕ) - z*2^100).natAbs

/-- A distance in units of `2^-101`, as a real number. -/
theorem line_real {c : ℝ} {Q m j D : ℕ} (near : |c - Q/2^101| ≤ 1/2^90) (hm : m < 2^24) {z : ℤ}
    (h : D ≤ ((Q*m : ℕ) - z*2^(100+j)).natAbs) : (D:ℝ)/2^101 - 1/2^66 ≤ |c*m - z*2^j/2| := by
  have h : (D:ℝ) ≤ |((Q*m : ℕ) : ℝ) - z*2^(100+j)| := by
    have : (D:ℤ) ≤ |((Q*m : ℕ) : ℤ) - z*2^(100+j)| := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact_mod_cast this
  have T : (0:ℝ) < 2^101 := by positivity
  have h := div_le_div_of_nonneg_right h T.le
  rw [← abs_of_pos T, ← abs_div, abs_of_pos T] at h
  have e : (((Q*m : ℕ) : ℝ) - z*2^(100+j))/2^101 = (c*m - z*2^j/2) + -((c - Q/2^101)*m) := by
    push_cast; rw [pow_add]; field_simp; ring
  rw [e] at h
  have a := abs_add_le (c*m - z*2^j/2) (-((c - Q/2^101)*m))
  rw [abs_neg, abs_mul, Nat.abs_cast] at a
  have M : (m:ℝ) ≤ 2^24 := by exact_mod_cast hm.le
  have := mul_le_mul near M (Nat.cast_nonneg _) (by positivity)
  norm_num at *
  linarith

/-- The sweeps give this structure. -/
theorem lines_of {c : ℝ} {Q cross skip D : ℕ} (near : |c - Q/2^101| ≤ 1/2^90) {a b l : Power.Line}
    (ha : a.swept = true) (hb : b.swept = true) (hl : l.swept = true)
    (ea : a.mul = Q ∧ a.lo = 2^23 ∧ a.hi = cross ∧ a.h = 100 ∧ D ≤ a.D ∧ a.t = 78 ∧ a.skip = [])
    (eb : b.mul = Q ∧ b.lo = cross ∧ b.hi = 2^24 ∧ b.h = 101 ∧ 2^77 ≤ b.D ∧ b.t = 78 ∧ b.skip = [])
    (el : l.mul = Q ∧ l.lo = 1 ∧ l.hi = 2^23 ∧ l.h = 100 ∧ 2^78 ≤ l.D ∧ l.t = 78 ∧ l.skip = [skip - 1])
    (hs : 1 ≤ skip) (one : 21/20 + 1/2^90 ≤ (Q:ℝ)/2^101) (two : (Q:ℝ)/2^101 + 1/2^90 ≤ 9/5)
    (below : (Q:ℝ)/2^101*((cross - 1 : ℕ) : ℝ) + 1/2^19 ≤ 2^24) (above : 2^24 + 1/2^19 ≤ (Q:ℝ)/2^101*cross)
    (range : 2^23 < cross ∧ cross ≤ 2^24) (small : D ≤ 2^77) : Lines c Q cross skip D := by
  have n := abs_le.mp near
  have less {k : ℕ} (hk : k ≤ 2^24) : |(c - Q/2^101)*k| ≤ 1/2^66 := by
    rw [abs_mul, Nat.abs_cast]
    have K : (k:ℝ) ≤ 2^24 := by exact_mod_cast hk
    calc _ ≤ 1/2^90*2^24 := mul_le_mul near K (Nat.cast_nonneg _) (by positivity)
      _ = _ := by norm_num
  have s1 := abs_le.mp (less (k := cross - 1) (by omega))
  have s2 := abs_le.mp (less range.2)
  refine ⟨near, by linarith, by linarith, ?_, ?_, range.1, small, ?_, ?_, ?_⟩
  · rw [sub_mul] at s1; norm_num at *; linarith
  · rw [sub_mul] at s2; norm_num at *; linarith
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := ea
    intro m m1 m2 z hz
    have := Power.Line.clear (by omega) ha (m := m) (by omega) (by omega) (by rw [e7]; exact List.not_mem_nil) hz
    rw [e1, e4] at this
    exact e5.trans this
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := eb
    intro m m1 m2 z hz
    have := Power.Line.clear (by omega) hb (m := m) (by omega) (by omega) (by rw [e7]; exact List.not_mem_nil) hz
    rw [e1, e4] at this
    exact e5.trans this
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := el
    intro m m1 m2 ne z hz
    have := Power.Line.clear (by omega) hl (m := m) (by omega) (by omega)
      (by rw [e7, e2, List.mem_singleton]; omega) hz
    rw [e1, e4] at this
    exact e5.trans this

theorem lam_lines : Lines lam lamQ 15967641 3510691 (2^72) :=
  lines_of lam_near AsIf.Selu.lamMid_clear AsIf.Selu.lamHigh_clear AsIf.Selu.lamLow_clear
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by unfold lamQ; norm_num)
    (by unfold lamQ; norm_num) (by unfold lamQ; norm_num) (by unfold lamQ; norm_num) (by norm_num) (by norm_num)

theorem la_lines : Lines (lam*alpha) laQ 9542815 3758917 (2^77) :=
  lines_of la_near AsIf.Selu.laMid_clear AsIf.Selu.laHigh_clear AsIf.Selu.laLow_clear
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by unfold laQ; norm_num)
    (by unfold laQ; norm_num) (by unfold laQ; norm_num) (by unfold laQ; norm_num) (by norm_num) (by norm_num)

variable {x y : BitVec 32} {c : ℝ} {Q cross skip D : ℕ}

/-- `W` near `G`, and `G` near `c*|x|`: `W` and `G` round to the same word. -/
theorem line_nearest (L : Lines c Q cross skip D) {a : ℝ} (ha : |real x| = a) (hx : x.toNat % 2^31 ≠ 0)
    (fx : x.toNat % 2^31 < 0x7f800000) (soft : x.toNat % 2^31 ≠ skip) {W G r s : ℝ} (r0 : 0 ≤ r) (s0 : 0 ≤ s)
    (low : x.toNat % 2^31 < 2^23 → r + s ≤ 81/100/2^46)
    (normal : 2^23 ≤ x.toNat % 2^31 → (r + s)*2^24 + 1/2^60 ≤ D/2^101)
    (hW : |W - G| ≤ r*a) (hG : |G - c*a| ≤ s*a) {w : BitVec 32} (N : Nearest W w) : Nearest G w := by
  have T : (0:ℝ) < 2^149 := by positivity
  have one := L.one
  have two := L.two
  rcases Nat.lt_or_ge (x.toNat % 2^31) (2^23) with sub | nor
  · -- A subnormal input.
    have lw := low sub
    have va : a = ((x.toNat % 2^31 : ℕ) : ℝ)/2^149 := by
      rw [← ha]; unfold real
      rw [abs_div, Softsign.abs_int, (val_code x).1, value_low (by omega), abs_of_pos T]
    generalize x.toNat % 2^31 = m at *
    have M : (m:ℝ) ≤ 2^23 := by exact_mod_cast sub.le
    have M0 : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hx
    have a0 : 0 < a := by rw [va]; positivity
    have am : a*2^149 = m := by rw [va]; field_simp
    have hG' := abs_le.mp hG
    have c1 : 21/20*a ≤ c*a := mul_le_mul_of_nonneg_right one a0.le
    have c2 : c*a ≤ 9/5*a := mul_le_mul_of_nonneg_right two a0.le
    have sa : s*a ≤ 1/2^46*a := mul_le_mul_of_nonneg_right (by linarith) a0.le
    have ra : r*a ≤ 1/2^46*a := mul_le_mul_of_nonneg_right (by linarith) a0.le
    refine Exp2m1.low_nearest (S := (2^78 : ℕ)/2^101 - 1/2^66 - s*a*2^149) (c3 := 0) (e2 := r*a) N ?_ ?_ hW ?_ ?_ fun z hz => ?_
    · linarith
    · have : a ≤ 1/2^126 := by rw [va, div_le_iff₀ T]; norm_num; linarith
      have e : (2:ℝ)^(-125:ℤ) = 1/2^125 := by norm_num
      rw [e]; norm_num; linarith
    · norm_num; linarith
    · have : (r + s)*m ≤ 81/100/2^46*2^23 := mul_le_mul lw M (by linarith) (by positivity)
      rw [show r*a*2^149 = r*m by rw [← am]; ring, show s*a*2^149 = s*m by rw [← am]; ring]
      rw [add_mul] at this
      norm_num; linarith
    · have f := line_real (j := 0) L.near (by omega) (L.low m (by omega) sub soft z hz)
      have e : c*m - z*2^0/2 = -((G - c*a)*2^149) + (G*2^149 - z*2^99/2^100) := by rw [← am]; ring
      rw [e] at f
      have t := abs_add_le (-((G - c*a)*2^149)) (G*2^149 - z*2^99/2^100)
      rw [abs_neg, abs_mul, abs_of_pos T] at t
      have := mul_le_mul_of_nonneg_right hG T.le
      linarith
  · -- A normal input.
    have nm := normal nor
    have va := Hypot1.abs_fields nor
    rw [ha] at va
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = ((x.toNat % 2^31/2^23 : ℕ) : ℤ) - 150 := ⟨_, rfl⟩
    have T' : (0:ℝ) < 2^t := by positivity
    have va : a = ((2^23 + x.toNat % 2^23 : ℕ) : ℝ)*2^t := by
      rw [ht, zpow_sub₀ (by norm_num), zpow_natCast, ← mul_div_assoc, ← va]
      norm_num
    have t1 : -149 ≤ t := by omega
    generalize hm : 2^23 + x.toNat % 2^23 = m at *
    have m1 : 2^23 ≤ m := by omega
    have m2 : m < 2^24 := by omega
    have M : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
    have M1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
    have M0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have Ds : (D:ℝ) ≤ 2^77 := by exact_mod_cast L.small
    have rs : r*m + s*m ≤ (r+s)*2^24 := by rw [← add_mul]; exact mul_le_mul_of_nonneg_left M (by linarith)
    have r1 : 0 ≤ r*m := mul_nonneg r0 M0
    have s1 : 0 ≤ s*m := mul_nonneg s0 M0
    have hW : |W - G| ≤ r*m*2^t := by rw [mul_assoc, ← va]; exact hW
    have hG : |G - c*m*2^t| ≤ s*m*2^t := by rw [mul_assoc c, mul_assoc s, ← va]; exact hG
    have D1 : (D:ℝ)/2^101 ≤ 1/2^24 := by rw [div_le_iff₀ (by positivity)]; exact Ds.trans (by norm_num)
    have c1 : 21/20*(m:ℝ) ≤ c*m := mul_le_mul_of_nonneg_right one M0
    have c2 : c*(m:ℝ) ≤ 9/5*m := mul_le_mul_of_nonneg_right two M0
    have c0 : 0 ≤ c := by linarith
    rcases Nat.lt_or_ge m cross with less | more
    · refine normal_step (j := 0) (S := D/2^101 - 1/2^66) N t1 ?_ ?_ hG hW ?_ ?_ (fun z hz => ?_) ?_
      · norm_num; linarith
      · have : (m:ℝ) ≤ ((cross - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ cross - 1)
        have := mul_le_mul_of_nonneg_left this c0
        exact le_trans (by linarith) L.below
      · norm_num; linarith
      · norm_num; linarith
      · exact line_real (j := 0) L.near m2 (L.mid m m1 less z hz)
      · norm_num; linarith
    · refine normal_step (j := 1) (S := D/2^101 - 1/2^66) N t1 ?_ ?_ hG hW ?_ ?_ (fun z hz => ?_) ?_
      · have : (cross:ℝ) ≤ m := by exact_mod_cast more
        have := mul_le_mul_of_nonneg_left this c0
        exact L.above.trans this
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · exact line_real (j := 1) L.near m2 (L.small.trans (L.high m more m2 z hz))
      · norm_num; linarith

/-- **A branch that rounds the product once** rounds every number `G` close enough to `c*x`. -/
theorem once_rounds (L : Lines c Q cross skip D) {c0 c1 c2 : W} {E : ℕ} (O : AsIf.Selu.Once c0 c1 c2 x y E)
    (hC : ((AsIf.EFT.Lane.val c0 + val c1 + val c2) - Q*2^48).natAbs ≤ 2^75) (hx : x.toNat % 2^31 ≠ 0)
    (fx : x.toNat % 2^31 < 0x7f800000) (soft : x.toNat % 2^31 ≠ skip) {G s : ℝ} (s0 : 0 ≤ s)
    (low : x.toNat % 2^31 < 2^23 → E ≤ 838861 ∧ s ≤ 1/2^60)
    (normal : 2^23 ≤ x.toNat % 2^31 → E ≤ 1 ∧ 2*s*2^24 + 1/2^40 ≤ D/2^101)
    (hF : |G - c*real x| ≤ s*|real x|) : Rounds G y := by
  obtain ⟨S, p, q, ne, code, near⟩ := O
  have R := rounds_code ne code
  have T : (0:ℝ) < 2^149 := by positivity
  have P : (0:ℝ) < 2^p/2^q := by positivity
  have X0 : real x ≠ 0 := by
    intro h
    have := val_code x
    unfold real at h
    rw [div_eq_zero_iff, Int.cast_eq_zero] at h
    have := h.resolve_right T.ne'
    have := AsIf.EFT.Lane.value_low (c := 0) (by norm_num)
    have pos : value F.n 0 < value F.n (x.toNat % 2^31) := value_strict (Nat.pos_of_ne_zero hx)
    omega
  have a0 : 0 < |real x| := abs_pos.mpr X0
  -- The rounded number against the constant.
  have near : |(S:ℝ)/2^149*(2^p/2^q) - ((val c0 + val c1 + val c2 : ℤ) : ℝ)/2^149*real x| ≤ E/2^66*|real x| := by
    have h : (2:ℝ)^66*|2^149*((S:ℝ)*2^p) - val x*2^q*((val c0 + val c1 + val c2 : ℤ) : ℝ)| ≤ E*(2^149*|(val x:ℝ)*2^q|) := by
      have : (2:ℤ)^66*|2^149*(S*2^p) - val x*2^q*(val c0 + val c1 + val c2)| ≤ E*(2^149*|val x*2^q|) := by
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast near
      exact_mod_cast this
    have Q0 : (0:ℝ) < 2^q := by positivity
    have e1 : (S:ℝ)/2^149*(2^p/2^q) - ((val c0 + val c1 + val c2 : ℤ) : ℝ)/2^149*real x =
        (2^149*((S:ℝ)*2^p) - val x*2^q*((val c0 + val c1 + val c2 : ℤ) : ℝ))/(2^298*2^q) := by
      unfold real
      rw [show (2:ℝ)^298 = 2^149*2^149 by norm_num]; field_simp
    have e2 : |real x| = |(val x:ℝ)*2^q|/(2^149*2^q) := by
      unfold real
      rw [abs_mul, abs_div, abs_of_pos Q0, abs_of_pos T]; field_simp
    rw [e1, e2, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^298*2^q), div_le_iff₀ (by positivity)]
    rw [show E/2^66*(|(val x:ℝ)*2^q|/(2^149*2^q))*(2^298*2^q) = E*(2^149*|(val x:ℝ)*2^q|)/2^66 by
      rw [show (2:ℝ)^298 = 2^149*2^149 by norm_num]; field_simp, le_div_iff₀ (by positivity)]
    linarith
  generalize (S:ℝ)/2^149*(2^p/2^q) = V at R near
  have hc : |((val c0 + val c1 + val c2 : ℤ) : ℝ)/2^149 - c| ≤ 1/2^73 := by
    have h : |((val c0 + val c1 + val c2 : ℤ) : ℝ) - Q*2^48| ≤ 2^75 := by
      have : |(val c0 + val c1 + val c2) - (Q:ℤ)*2^48| ≤ 2^75 := by rw [← Int.natCast_natAbs]; exact_mod_cast hC
      exact_mod_cast this
    have h := div_le_div_of_nonneg_right h T.le
    rw [← abs_of_pos T, ← abs_div, abs_of_pos T] at h
    have n := L.near
    have t := abs_sub_le (((val c0 + val c1 + val c2 : ℤ) : ℝ)/2^149) ((Q:ℝ)/2^101) c
    rw [abs_sub_comm ((Q:ℝ)/2^101)] at t
    rw [show (((val c0 + val c1 + val c2 : ℤ) : ℝ) - Q*2^48)/2^149 = ((val c0 + val c1 + val c2 : ℤ) : ℝ)/2^149 - Q/2^101 by
      field_simp] at h
    push_cast at t ⊢; norm_num at h n t ⊢
    linarith
  generalize ((val c0 + val c1 + val c2 : ℤ) : ℝ)/2^149 = C at near hc
  have hV : |V - c*real x| ≤ (E/2^66 + 1/2^73)*|real x| := by
    have t := abs_sub_le V (C*real x) (c*real x)
    rw [← sub_mul C, abs_mul] at t
    have := mul_le_mul_of_nonneg_right hc a0.le
    linarith
  have hVF : |V - G| ≤ (E/2^66 + 1/2^73 + s)*|real x| := by
    have t := abs_sub_le V (c*real x) G
    rw [abs_sub_comm (c*real x) G] at t
    linarith
  have E0 : (0:ℝ) ≤ E := Nat.cast_nonneg E
  have Ds : (D:ℝ) ≤ 2^77 := by exact_mod_cast L.small
  have b : E/2^66 + 1/2^73 + s ≤ (1:ℝ)/2 ∧ s ≤ (1:ℝ)/2 := by
    rcases Nat.lt_or_ge (x.toNat % 2^31) (2^23) with h | h
    · obtain ⟨h1, h2⟩ := low h
      have : (E:ℝ) ≤ 838861 := by exact_mod_cast h1
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := normal h
      have : (E:ℝ) ≤ 1 := by exact_mod_cast h1
      have : (D:ℝ)/2^101 ≤ 1/2^24 := by rw [div_le_iff₀ (by positivity)]; exact Ds.trans (by norm_num)
      constructor <;> linarith
  have one := L.one
  have b1 := mul_le_mul_of_nonneg_right b.1 a0.le
  have b2 := mul_le_mul_of_nonneg_right b.2 a0.le
  refine rounds_map R ?_ fun w N => ?_
  · have hV := abs_le.mp hV
    have hF := abs_le.mp hF
    rcases lt_or_gt_of_ne X0 with n | n
    · rw [abs_of_neg n] at *
      have := mul_le_mul_of_nonneg_right one (neg_pos.mpr n).le
      right; constructor <;> linarith
    · rw [abs_of_pos n] at *
      have := mul_le_mul_of_nonneg_right one n.le
      left; constructor <;> linarith
  · refine line_nearest L rfl hx fx soft (r := E/2^66 + 1/2^73 + s) (s := s) (by positivity) s0 (fun h => ?_) (fun h => ?_)
      ((abs_abs_sub_abs_le _ _).trans hVF) ?_ N
    · obtain ⟨h1, h2⟩ := low h
      have : (E:ℝ) ≤ 838861 := by exact_mod_cast h1
      linarith
    · obtain ⟨h1, h2⟩ := normal h
      have : (E:ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    · have := abs_abs_sub_abs_le G (c*real x)
      rw [abs_mul c, abs_of_pos (by linarith : 0 < c)] at this
      exact this.trans hF

end AsIfReal.Selu
