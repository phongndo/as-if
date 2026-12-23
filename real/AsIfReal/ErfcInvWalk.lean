import AsIfReal.Erfcf
import AsIfReal.ErfInvTools
import AsIf.MathCore.ErfInvWalk

/-! What a strip of midpoints says about the real tail of the Gaussian. -/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Mills AsIf.ErfInv
open Erf (mills mills_pos tailAt line_value antitone_tail)

open AsIf.Poly (eval)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-- The constant factor of a side as a real number. -/
structure Factor (w : Side) (κ : ℝ) : Prop where
  c : w.c = 1 ∨ w.c = 2
  near : |κ - w.K/2^98| ≤ 1/2^97
  pos : 0 ≤ κ
  two : κ ≤ 2
  top : w.top = 1 ∨ w.top = 2
  base : w.base + w.slope*2^7 ≤ 2^20
  mid : w.mid ≤ 2^20

/-- The error that a strip allows for the tail `f`. -/
noncomputable def tolR (w : Side) (kind e : ℕ) (f : ℝ) : ℝ :=
  match kind with
  | 0 => (w.base+w.slope*2^e)/2^48*f
  | 1 => w.wide/2^48
  | _ => w.mid/2^48*(w.top/2 - f)

variable {w : Side} {κ : ℝ} {s : Strip}

/-- The midpoint `(2*n+1)/2^g`. -/
noncomputable def spotAt (s : Strip) (n : ℕ) : ℝ := ((2*n+1 : ℕ) : ℝ)/2^s.g

theorem place_spec {c : ℕ} (h : s.place c = true) : 6 ≤ s.g ∧ s.g ≤ 60 ∧ s.i ≤ limOf c ∧
    c*(2*(s.band.lo+s.band.n))^2*1025 ≤ 1024*2^(s.e+1+2*s.g) ∧ s.i*2^(s.g-5) ≤ 2*s.band.lo+1+2^(s.g-5) ∧
    2*(s.band.lo+s.band.n) ≤ (s.i+1)*2^(s.g-5)+1 ∧ 2^23 ≤ s.band.lo ∧ s.band.lo+s.band.n ≤ 2^24 ∧ 0 < s.band.n ∧
    s.H ≤ 149 ∧ s.band.h+(gaussAt c s.i).2 = s.H+1 ∧ 1 ≤ s.band.h ∧ s.e ≤ 7 := by
  simp only [Strip.place, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, l⟩, m⟩ := h
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩

/-- The polynomial at a midpoint, in units of `2^-T`. -/
theorem strip_value (F : Factor w κ) (pl : s.place w.c = true) {n : ℕ} (lo : s.band.lo ≤ n) (hi : n < s.band.lo+s.band.n) :
    |tailAt w.c κ (spotAt s n)*2^(tailScale s.g+(gaussAt w.c s.i).2) - (eval (oddLine w.c w.K s.i s.g) ((n:ℤ)-(s.i*2^(s.g-6) : ℕ)) : ℝ)| ≤
      2^(tailScale s.g-77) := by
  obtain ⟨g1, -, il, -, a, b, -⟩ := place_spec pl
  have := line_value F.c F.near F.pos F.two il (by omega : 5 ≤ s.g) (m := 2*n+1) (by omega) (by omega)
  rw [oddLine_eval _ _ _ g1]
  have T : (0:ℝ) < 2^(tailScale s.g+(gaussAt w.c s.i).2) := by positivity
  rw [← div_le_div_iff_of_pos_right T, ← abs_of_pos T, ← abs_div, abs_of_pos T, sub_div, mul_div_cancel_right₀ _ T.ne']
  refine this.trans (le_of_eq ?_)
  push_cast; rfl

theorem spot_mono {a b : ℕ} (h : a ≤ b) : spotAt s a ≤ spotAt s b := by
  unfold spotAt; gcongr

theorem tail_down (F : Factor w κ) {x y : ℝ} (h : x ≤ y) : tailAt w.c κ y ≤ tailAt w.c κ x :=
  mul_le_mul_of_nonneg_left (antitone_tail (by rcases F.c with h | h <;> rw [h] <;> norm_num) h) F.pos

theorem tail_nonneg (F : Factor w κ) (x : ℝ) : 0 ≤ tailAt w.c κ x :=
  mul_nonneg F.pos (mul_nonneg (exp_pos _).le (mills_pos (by rcases F.c with h | h <;> rw [h] <;> norm_num) _).le)

theorem tolR_zero (e : ℕ) (f : ℝ) : tolR w 0 e f = (w.base+w.slope*2^e)/2^48*f := rfl
theorem tolR_one (e : ℕ) (f : ℝ) : tolR w 1 e f = w.wide/2^48 := rfl
theorem tolR_two (k e : ℕ) (f : ℝ) : tolR w (k+2) e f = w.mid/2^48*(w.top/2 - f) := rfl
theorem tol_zero (e T : ℕ) (A B : ℤ) : w.tol 0 e T A B = ((w.base+w.slope*2^e : ℕ) : ℤ)*A := rfl
theorem tol_one (e T : ℕ) (A B : ℤ) : w.tol 1 e T A B = ((w.wide*2^T : ℕ) : ℤ) := rfl
theorem tol_two (k e T : ℕ) (A B : ℤ) : w.tol (k+2) e T A B = (w.mid:ℤ)*(((w.top*2^(T-1) : ℕ) : ℤ) - B) := rfl

theorem room_zero {c V P I Q : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 2^20) (h : V*P ≤ I+Q) (Q0 : 0 < Q) :
    c/2^48*V*P*2^48 + 2^49*Q ≤ c*I + 2^50*Q := by
  have a := mul_le_mul_of_nonneg_left h c0
  have b := mul_le_mul_of_nonneg_right c1 Q0.le
  have e : c/2^48*V*P*2^48 = c*(V*P) := by ring
  rw [e]; linarith
theorem room_one {c P Q : ℝ} (Q0 : 0 < Q) : c/2^48*P*2^48 + 2^49*Q ≤ c*P + 2^50*Q := by
  have e : c/2^48*P*2^48 = c*P := by ring
  rw [e]; linarith
theorem room_two {m t V P H I Q : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 2^20) (two : P = 2*H) (h : I - Q ≤ V*P) (Q0 : 0 < Q) :
    m/2^48*(t/2-V)*P*2^48 + 2^49*Q ≤ m*(t*H - I) + 2^50*Q := by
  have a := mul_le_mul_of_nonneg_left (show t*H - V*P ≤ t*H - I + Q by linarith) m0
  have b := mul_le_mul_of_nonneg_right m1 Q0.le
  have e : m/2^48*(t/2-V)*P*2^48 = m*(t*H - V*P) := by rw [two]; ring
  rw [e]; linarith

/-- The bounds that `clear` checks, for the real numbers. Units are `2^-T`. -/
theorem strip_room (F : Factor w κ) (cl : s.Clear w) {n : ℕ} (lo : s.band.lo ≤ n) (hi : n < s.band.lo+s.band.n) :
    ∃ N : ℝ, tolR w s.kind s.e (tailAt w.c κ (spotAt s n))*2^(tailScale s.g+(gaussAt w.c s.i).2)*2^48 + 2^(tailScale s.g-28) ≤ N ∧
      N ≤ s.band.D*2^(tailScale s.g-s.band.e+48) ∧ N ≤ 2^(tailScale s.g+(gaussAt w.c s.i).2-s.H+47) := by
  obtain ⟨pl, c1, c2, -, -, -⟩ := Strip.clear_spec cl
  obtain ⟨-, -, -, -, -, -, -, -, n0, -, -, -, e7⟩ := place_spec pl
  refine ⟨_, ?_, ((Int.cast_le (R := ℝ)).mpr c1).trans_eq (by rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]),
    ((Int.cast_le (R := ℝ)).mpr c2).trans_eq (by rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat])⟩
  have U1 : 318 ≤ tailScale s.g := by unfold tailScale; omega
  have A := strip_value F pl (n := s.band.lo) le_rfl (by omega)
  have B := strip_value F pl (n := s.band.lo+s.band.n-1) (by omega) (by omega)
  have a := tail_down F (spot_mono (s := s) lo)
  have b := tail_down F (spot_mono (s := s) (show n ≤ s.band.lo+s.band.n-1 by omega))
  have v0 := tail_nonneg F (spotAt s n)
  generalize tailAt w.c κ (spotAt s n) = V at *
  generalize tailAt w.c κ (spotAt s s.band.lo) = VA at *
  generalize tailAt w.c κ (spotAt s (s.band.lo+s.band.n-1)) = VB at *
  generalize eval (oddLine w.c w.K s.i s.g) ((s.band.lo:ℤ)-(s.i*2^(s.g-6) : ℕ)) = IA at *
  generalize eval (oddLine w.c w.K s.i s.g) (((s.band.lo+s.band.n-1 : ℕ):ℤ)-(s.i*2^(s.g-6) : ℕ)) = IB at *
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2^(tailScale s.g-77) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have q28 : (2:ℝ)^(tailScale s.g-28) = 2^49*Q := by rw [hQ, ← pow_add]; congr 1; omega
  have q27 : (2:ℝ)^(tailScale s.g-27) = 2^50*Q := by rw [hQ, ← pow_add]; congr 1; omega
  rw [← hQ] at A B
  push_cast
  rw [q28, q27]
  have T0 : (0:ℝ) < 2^(tailScale s.g+(gaussAt w.c s.i).2) := by positivity
  generalize hT : tailScale s.g+(gaussAt w.c s.i).2 = T at *
  have A := abs_le.mp A
  have B := abs_le.mp B
  have at' : V*2^T ≤ VA*2^T := by gcongr
  have bt : VB*2^T ≤ V*2^T := by gcongr
  match s.kind with
  | 0 =>
    have c1 : (w.base:ℝ)+w.slope*2^s.e ≤ 2^20 := by
      have : w.base+w.slope*2^s.e ≤ 2^20 := le_trans (by gcongr) F.base
      exact_mod_cast this
    rw [tolR_zero, tol_zero]; push_cast
    exact room_zero (by positivity) c1 (by linarith) Q0
  | 1 =>
    rw [tolR_one, tol_one]; push_cast
    exact room_one Q0
  | k+2 =>
    rw [tolR_two, tol_two]; push_cast
    exact room_two (by positivity) (by exact_mod_cast F.mid) (by rw [← pow_succ']; congr 1; omega) (by linarith) Q0

/-- **The code decides like the real tail** at every midpoint of a strip that is close to the input `z/2^H`. -/
theorem strip_side (F : Factor w κ) {code : ℕ → ℕ → (W → Bool) → Bool} (cl : s.Clear w) (rn : s.runs w code = true) {n : ℕ}
    (lo : s.band.lo ≤ n) (hi : n < s.band.lo+s.band.n) {z : ℕ} {y : W}
    (near : |tailAt w.c κ (spotAt s n) - z/2^s.H| ≤ tolR w s.kind s.e (tailAt w.c κ (spotAt s n)))
    (hy : ∀ k : W → Bool, code s.H z k = true → k y = true) :
    ((150-s.g)*2^23+n < y.toNat ↔ z/2^s.H < tailAt w.c κ (spotAt s n)) ∧ tailAt w.c κ (spotAt s n) ≠ z/2^s.H := by
  obtain ⟨N, r1, r2, r3⟩ := strip_room F cl lo hi
  obtain ⟨pl, -, -, -, -, cb⟩ := Strip.clear_spec cl
  obtain ⟨-, -, -, -, -, -, -, -, -, H1, hE, h1, -⟩ := place_spec pl
  have U1 : 318 ≤ tailScale s.g := by unfold tailScale; omega
  have S := strip_value F pl lo hi
  generalize tailAt w.c κ (spotAt s n) = V at *
  generalize tolR w s.kind s.e V = τ at *
  have T0 : (0:ℝ) < 2^(tailScale s.g+(gaussAt w.c s.i).2) := by positivity
  have sp : (2:ℝ)^(tailScale s.g+(gaussAt w.c s.i).2) = 2^s.H*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
    rw [← pow_add]; congr 1; omega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2^(tailScale s.g-77) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have q28 : (2:ℝ)^(tailScale s.g-28) = 2^49*Q := by rw [hQ, ← pow_add]; congr 1; omega
  have q76 : (2:ℝ)^(tailScale s.g-76) = 2*Q := by rw [hQ, ← pow_succ']; congr 1; omega
  rw [← hQ] at S
  rw [q28] at r1
  have zv : (z:ℝ)/2^s.H*2^(tailScale s.g+(gaussAt w.c s.i).2) = z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
    rw [sp]; field_simp
  -- The distance of the polynomial from the input.
  have dist : |V*2^(tailScale s.g+(gaussAt w.c s.i).2) - z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H)| ≤
      τ*2^(tailScale s.g+(gaussAt w.c s.i).2) := by
    rw [← zv, ← sub_mul, abs_mul, abs_of_pos T0]; gcongr
  have side : (z:ℝ)/2^s.H < V ↔ z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) < V*2^(tailScale s.g+(gaussAt w.c s.i).2) := by
    rw [← zv]; exact (mul_lt_mul_iff_left₀ T0).symm
  have eq : V = z/2^s.H ↔ V*2^(tailScale s.g+(gaussAt w.c s.i).2) = z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
    rw [← zv]; exact (mul_left_inj' T0.ne').symm
  rw [side, Ne, eq]
  generalize hv : V*2^(tailScale s.g+(gaussAt w.c s.i).2) = v at *
  generalize τ*2^(tailScale s.g+(gaussAt w.c s.i).2) = t at *
  by_cases sk : n ∈ s.band.skip
  · -- A listed midpoint: the code ran on the only input that is so close.
    obtain ⟨z1, r, e, half, big, run⟩ := Strip.runs_spec rn sk hi
    have half : 2*|(r:ℝ)| ≤ 2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
      have : ((2*r.natAbs : ℕ) : ℝ) ≤ ((2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) : ℕ) : ℝ) := by exact_mod_cast half
      push_cast [Nat.cast_natAbs] at this; exact this
    have big : 2*Q ≤ |(r:ℝ)| := by
      rw [← q76]
      have : ((2^(tailScale s.g-76) : ℕ) : ℝ) ≤ ((r.natAbs : ℕ) : ℝ) := by exact_mod_cast big
      push_cast [Nat.cast_natAbs] at this; exact this
    rw [e] at S
    push_cast at S
    have p47 : (2:ℝ)^(tailScale s.g+(gaussAt w.c s.i).2-s.H+47) = 2^(tailScale s.g+(gaussAt w.c s.i).2-s.H)*2^47 := pow_add _ _ _
    rw [p47] at r3
    have J0 : (0:ℝ) < 2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by positivity
    generalize (2:ℝ)^(tailScale s.g+(gaussAt w.c s.i).2-s.H) = J at *
    have same : z = z1 := by
      have a := abs_add_le (z1*J + r - v) (v - z*J)
      have b := abs_add_le (z1*J + r - z*J) (-(r:ℝ))
      rw [sub_add_sub_cancel, abs_sub_comm _ v] at a
      rw [show z1*J + r - z*J + -(r:ℝ) = ((z1:ℝ)-z)*J by ring, abs_neg, abs_mul, abs_of_pos J0] at b
      have : |(z1:ℝ)-z| *J < 1*J := by linarith
      have : |(z1:ℝ)-z| < 1 := lt_of_mul_lt_mul_right this J0.le
      have : |(z1:ℤ)-z| < 1 := by exact_mod_cast this
      have := Int.abs_lt_one_iff.mp this
      omega
    subst same
    have run := hy _ run
    rw [beq_iff_eq] at run
    have run : (150-s.g)*2^23+n < y.toNat ↔ 0 < r := by
      rw [← Nat.blt_eq, run, decide_eq_true_eq]
    have r0 : 0 < r ↔ (0:ℝ) < r := by exact_mod_cast Iff.rfl
    rw [run, r0]
    have S := abs_le.mp S
    rcases le_total 0 (r:ℝ) with c | c
    · rw [abs_of_nonneg c] at big
      exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, fun h => by linarith⟩
    · rw [abs_of_nonpos c] at big
      exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, fun h => by linarith⟩
  · -- No input is so close to the other midpoints.
    exfalso
    have f := cb lo hi sk (z:ℤ)
    rw [show tailScale s.g-s.band.h+1 = tailScale s.g+(gaussAt w.c s.i).2-s.H by omega] at f
    have f : (s.band.D:ℝ)*2^(tailScale s.g-s.band.e) ≤
        |((eval (oddLine w.c w.K s.i s.g) ((n:ℤ)-(s.i*2^(s.g-6) : ℕ)) : ℤ) : ℝ) - z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H)| := by
      have := (Nat.cast_le (α := ℝ)).mpr f
      push_cast [Nat.cast_natAbs] at this
      exact_mod_cast this
    have p48 : (2:ℝ)^(tailScale s.g-s.band.e+48) = 2^(tailScale s.g-s.band.e)*2^48 := pow_add _ _ _
    rw [p48, ← mul_assoc] at r2
    generalize ((eval (oddLine w.c w.K s.i s.g) ((n:ℤ)-(s.i*2^(s.g-6) : ℕ)) : ℤ) : ℝ) = P at *
    generalize (z:ℝ)*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) = Z at *
    have a := abs_add_le (P - v) (v - Z)
    rw [sub_add_sub_cancel, abs_sub_comm P v] at a
    generalize (s.band.D:ℝ)*2^(tailScale s.g-s.band.e) = D at *
    linarith

/-! ### The grid of the inputs -/

/-- A float that is not too small is a multiple of `2^-H`. -/
theorem float_grid {a : W} (ha : a.toNat < 0x7f800000) {H : ℕ} (hH : H ≤ 149) (h : H = 149 ∨ (2:ℝ)^23/2^H ≤ real a) : ∃ z : ℕ, real a = z/2^H ∧
    val a = ((z*2^(149-H) : ℕ) : ℤ) := by
  have v : val a = (value F.n a.toNat : ℤ) := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  have two : (2:ℝ)^149 = 2^H*2^(149-H) := by rw [← pow_add]; congr 1; omega
  suffices ∃ z : ℕ, value F.n a.toNat = z*2^(149-H) by
    obtain ⟨z, hz⟩ := this
    refine ⟨z, ?_, by rw [v, hz]⟩
    unfold real
    rw [v, hz, two]; push_cast; field_simp
  rcases h with rfl | h
  · exact ⟨value F.n a.toNat, by simp⟩
  have h : 2^23*2^(149-H) ≤ value F.n a.toNat := by
    unfold real at h
    rw [v, div_le_div_iff₀ (by positivity) (by positivity), two] at h
    have : (2:ℝ)^23*2^(149-H) ≤ value F.n a.toNat := by
      have P : (0:ℝ) < 2^H := by positivity
      refine le_of_mul_le_mul_right ?_ P
      push_cast at h; linarith
    exact_mod_cast this
  rcases Nat.lt_or_ge a.toNat (2^23) with c | c
  · have e : value F.n a.toNat = a.toNat := value_low (by omega)
    have : 0 < 2^(149-H) := by positivity
    rw [e] at h; nlinarith
  · rw [value_fields c] at h ⊢
    have : 149-H ≤ a.toNat/2^23-1 := by
      by_contra n
      have p : 2^(a.toNat/2^23-1)*2 ≤ 2^(149-H) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_lt_mul_of_pos_right (show 2^23+a.toNat%2^23 < 2^24 by omega) (show 0 < 2^(a.toNat/2^23-1) by positivity)
      omega
    exact ⟨(2^23+a.toNat%2^23)*2^(a.toNat/2^23-1-(149-H)), by rw [mul_assoc, ← pow_add]; congr 2; omega⟩

/-- The tolerance is at most half a step of the grid, and `gridOk` bounds the values from below. -/
theorem strip_low (F : Factor w κ) (cl : s.Clear w) {n : ℕ} (lo : s.band.lo ≤ n) (hi : n < s.band.lo+s.band.n) {p : ℝ}
    (near : |tailAt w.c κ (spotAt s n) - p| ≤ tolR w s.kind s.e (tailAt w.c κ (spotAt s n))) :
    (s.kind ≤ 1 → s.H = 149 ∨ (2:ℝ)^23/2^s.H ≤ p) ∧
    (2 ≤ s.kind → (25 ≤ s.H ∨ (2:ℝ)^23/2^s.H ≤ p) ∧ ((w.top = 1 ∧ 26 ≤ s.H) ∨ s.H = 149 ∨ (2:ℝ)^23/2^s.H ≤ w.top/2-p)) := by
  obtain ⟨N, r1, -, r3⟩ := strip_room F cl lo hi
  obtain ⟨pl, -, -, g1, g2, -⟩ := Strip.clear_spec cl
  obtain ⟨-, -, -, -, -, -, -, -, n0, H1, hE, h1, -⟩ := place_spec pl
  have U1 : 318 ≤ tailScale s.g := by unfold tailScale; omega
  have A := strip_value F pl (n := s.band.lo) le_rfl (by omega)
  have B := strip_value F pl (n := s.band.lo+s.band.n-1) (by omega) (by omega)
  have a := tail_down F (spot_mono (s := s) lo)
  have b := tail_down F (spot_mono (s := s) (show n ≤ s.band.lo+s.band.n-1 by omega))
  generalize tailAt w.c κ (spotAt s n) = V at *
  generalize tailAt w.c κ (spotAt s s.band.lo) = VA at *
  generalize tailAt w.c κ (spotAt s (s.band.lo+s.band.n-1)) = VB at *
  generalize tolR w s.kind s.e V = τ at *
  generalize eval (oddLine w.c w.K s.i s.g) ((s.band.lo:ℤ)-(s.i*2^(s.g-6) : ℕ)) = IA at *
  generalize eval (oddLine w.c w.K s.i s.g) (((s.band.lo+s.band.n-1 : ℕ):ℤ)-(s.i*2^(s.g-6) : ℕ)) = IB at *
  have near := abs_le.mp near
  have A := abs_le.mp A
  have B := abs_le.mp B
  have T1 : 1 ≤ tailScale s.g+(gaussAt w.c s.i).2 := by omega
  have HT : s.H ≤ tailScale s.g+(gaussAt w.c s.i).2 := by omega
  generalize hT : tailScale s.g+(gaussAt w.c s.i).2 = T at *
  have T0 : (0:ℝ) < 2^T := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2^(tailScale s.g-77) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have q28 : (2:ℝ)^(tailScale s.g-28) = 2^49*Q := by rw [hQ, ← pow_add]; congr 1; omega
  rw [q28] at r1
  rw [← hQ] at A B
  have J0 : (0:ℝ) < 2^(T-s.H) := by positivity
  have two : (2:ℝ)^T = 2^s.H*2^(T-s.H) := by rw [← pow_add]; congr 1; omega
  have p47 : (2:ℝ)^(T-s.H+47) = 2^(T-s.H)*2^47 := pow_add _ _ _
  rw [p47] at r3
  have at' : V*2^T ≤ VA*2^T := by gcongr
  have bt : VB*2^T ≤ V*2^T := by gcongr
  have t0 : 0 ≤ τ := by linarith [near.1, near.2]
  -- Both errors are at most half a step.
  have small : τ*2^T + Q ≤ 2^(T-s.H) := by
    have x : 0 ≤ τ*2^T := by positivity
    have r := r1.trans r3
    generalize τ*2^T = X at *
    generalize (2:ℝ)^(T-s.H) = J at *
    clear * - r x J0 Q0
    linarith
  have grid {I : ℤ} {X : ℝ} (g : gridOk T s.H I = true) (h : (I:ℝ) - 2^(T-s.H) ≤ X*2^T) : s.H = 149 ∨ (2:ℝ)^23/2^s.H ≤ X := by
    rw [gridOk, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq] at g
    refine g.imp id fun g => ?_
    have g : ((2:ℝ)^19+1)*2^(23+T) ≤ I*2^(s.H+19) := by exact_mod_cast g
    have g : ((2:ℝ)^19+1)*2^23*2^(T-s.H) ≤ I*2^19 := by
      have P : (0:ℝ) < 2^s.H := by positivity
      refine le_of_mul_le_mul_right ?_ P
      calc ((2:ℝ)^19+1)*2^23*2^(T-s.H)*2^s.H = ((2:ℝ)^19+1)*2^(23+T) := by rw [pow_add, two]; ring
        _ ≤ _ := g
        _ = _ := by rw [pow_add]; ring
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ J0
    rw [mul_assoc, ← two]
    generalize X*2^T = Y at *
    generalize (2:ℝ)^(T-s.H) = J at *
    clear * - g h J0
    linarith
  have pT1 : V*2^T - τ*2^T ≤ p*2^T := by rw [← sub_mul]; gcongr; linarith
  have pT2 : p*2^T ≤ V*2^T + τ*2^T := by rw [← add_mul]; gcongr; linarith
  refine ⟨fun k => grid (g1 k) (by linarith), fun k => ?_⟩
  obtain ⟨x, y⟩ := g2 k
  refine ⟨?_, ?_⟩
  · rcases x with x | x
    · exact .inl x
    · rcases grid (X := p) x (by linarith) with h | h
      · exact .inl (by omega)
      · exact .inr h
  · refine y.imp id fun y => grid y ?_
    have two' : (2:ℝ)^T = 2*2^(T-1) := by rw [← pow_succ']; congr 1; omega
    have e : ((w.top:ℝ)/2-p)*2^T = w.top*2^(T-1) - p*2^T := by rw [sub_mul, two']; ring
    rw [e]; push_cast; linarith

/-- The word index of a midpoint. -/
theorem cut_spot {n g : ℕ} (g1 : 22 ≤ g ∨ 1 ≤ g) (g2 : g ≤ 60) (lo : 2^23 ≤ n) (hi : n < 2^24) :
    cut ((150-g)*2^23+n) = ((2*n+1 : ℕ) : ℝ)/2^g := by
  have g1 : 1 ≤ g := by omega
  obtain ⟨G, N, m, hN, m1, m2, e, -, -, c⟩ := cut_word (i := (150-g)*2^23+n) (by omega) (by omega)
  have hm : m = n := by omega
  have hG : G = g := by omega
  rw [c, hm, hG, zpow_neg, zpow_natCast]; push_cast; field_simp

theorem cut_mono {i j : ℕ} (h : i ≤ j) : cut i ≤ cut j := by
  unfold cut mid
  have a : value F.n i ≤ value F.n j := value_le.mpr h
  have b : value F.n (i+1) ≤ value F.n (j+1) := value_le.mpr (by omega)
  gcongr

/-- **One result**, for an entry of a table. -/
theorem exact_nearest (F : Factor w κ) {z : ℕ} (h : s.exact w z = true) (strict : StrictAnti (tailAt w.c κ)) {G : ℝ}
    (hG : tailAt w.c κ G = z/2^s.H) {y : W} (hy : y.toNat = (150-s.g)*2^23+s.band.lo+1) : Nearest G y := by
  obtain ⟨pl, n2, a, b⟩ := Strip.exact_spec h
  obtain ⟨g1, g2, -, -, -, -, n1, n3, -, H1, hE, h1, -⟩ := place_spec pl
  have U1 : 318 ≤ tailScale s.g := by unfold tailScale; omega
  have A := abs_le.mp (strip_value F pl (n := s.band.lo) le_rfl (by omega))
  have B := abs_le.mp (strip_value F pl (n := s.band.lo+1) (by omega) (by omega))
  have a := (Int.cast_lt (R := ℝ)).mpr a
  have b := (Int.cast_lt (R := ℝ)).mpr b
  have c1 := cut_spot (n := s.band.lo) (.inr (by omega)) g2 n1 (by omega)
  have c2 := cut_spot (n := s.band.lo+1) (.inr (by omega)) g2 (by omega) (by omega)
  change _ = spotAt s _ at c1 c2
  have T0 : (0:ℝ) < 2^(tailScale s.g+(gaussAt w.c s.i).2) := by positivity
  have sp : (2:ℝ)^(tailScale s.g+(gaussAt w.c s.i).2) = 2^s.H*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
    rw [← pow_add]; congr 1; omega
  have zv : (z:ℝ)/2^s.H*2^(tailScale s.g+(gaussAt w.c s.i).2) = z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := by
    rw [sp]; field_simp
  push_cast at a b A B
  rw [← zv, ← hG] at a b
  have lo : cut (y.toNat-1) < G := by
    rw [show y.toNat-1 = (150-s.g)*2^23+s.band.lo by omega, c1]
    refine strict.lt_iff_gt.mp (lt_of_mul_lt_mul_right ?_ T0.le)
    linarith
  have hi : G < cut y.toNat := by
    rw [hy, Nat.add_assoc, c2]
    refine strict.lt_iff_gt.mp (lt_of_mul_lt_mul_right ?_ T0.le)
    linarith
  refine ⟨by omega, fun i _ => ⟨fun h => .inl (lt_of_le_of_lt (cut_mono (by omega)) lo), fun h => ?_⟩⟩
  by_contra c
  have := cut_mono (show y.toNat ≤ i by omega)
  rcases h with h | h
  · linarith
  · linarith [h.1]

/-- **The walk.** `G` has the tail `p`, the unrounded result `V` is within `E` of it, and `E` stays below the tolerance.
Then the word that `V` rounds to is the word of `G`. -/
theorem walk_nearest (F : Factor w κ) {code : ℕ → ℕ → (W → Bool) → Bool} {l : List Strip} (cl : ∀ s ∈ l, s.Clear w)
    (rn : ∀ s ∈ l, s.runs w code = true) {a b : ℕ} (cover : adjacent b l a = true) (a0 : 0 < a) {G V E : ℝ} {y : W}
    (N : Nearest V y) (hV : |V-G| ≤ E) (lo : cut (a-1) < G-E) (hi : G+E < cut b)
    (near : ∀ s ∈ l, ∀ n, s.band.lo ≤ n → n < s.band.lo+s.band.n → |spotAt s n - G| ≤ E →
      |tailAt w.c κ (spotAt s n) - tailAt w.c κ G| ≤ tolR w s.kind s.e (tailAt w.c κ (spotAt s n)) ∧
        ∃ z : ℕ, tailAt w.c κ G = z/2^s.H ∧ ∀ k : W → Bool, code s.H z k = true → k y = true)
    (strict : StrictAnti (tailAt w.c κ)) : Nearest G y := by
  refine nearest_shift N hV fun i _ hE => ?_
  have hE' := abs_le.mp hE
  have i1 : a ≤ i := by
    by_contra c
    have := cut_mono (show i ≤ a-1 by omega)
    linarith
  have i2 : i < b := by
    by_contra c
    have := cut_mono (not_lt.mp c)
    linarith
  obtain ⟨s, hs, b1, b2⟩ := adjacent_spec cover i1 i2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le b1
  obtain ⟨pl, -⟩ := Strip.clear_spec (cl s hs)
  obtain ⟨g1, g2, -, -, -, -, n1, n2, -⟩ := place_spec pl
  have c : cut ((150-s.g)*2^23+s.band.lo+n) = spotAt s (s.band.lo+n) := by
    rw [Nat.add_assoc]; exact cut_spot (.inr (by omega)) g2 (by omega) (by omega)
  rw [c] at hE ⊢
  obtain ⟨t, z, hz, hy⟩ := near s hs (s.band.lo+n) (by omega) (by omega) hE
  rw [hz] at t
  obtain ⟨x, x'⟩ := strip_side F (cl s hs) (rn s hs) (by omega) (by omega) t hy
  rw [← hz] at x x'
  rw [Nat.add_assoc]
  exact ⟨x.trans strict.lt_iff_gt, fun h => x' (by rw [h])⟩

end ErfInv
end AsIfReal
