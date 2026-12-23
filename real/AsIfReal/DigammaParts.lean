import AsIfReal.DigammaModel
import AsIfReal.BesselITight
import AsIfReal.Softsign
import AsIf.MathCore.DigammaParts1
import AsIf.MathCore.DigammaParts2
import AsIf.MathCore.DigammaParts3
import AsIf.MathCore.DigammaParts4

/-! The polynomials of `asif_digamma_ge1_df` as approximations of the digamma function on real numbers. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT.Lane Real AsIfReal.Stirling AsIfReal.Trigamma
open AsIf.Stirling AsIf.Digamma
open AsIf.Sweep (forceNat_eq)
open AsIf.Cell (forceInts_eq)
open AsIf.Erf (ints)
open AsIfReal.Softsign (dv)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {K : ℕ} {v : ℝ}

theorem abs_upper {P : ℕ} {a : Model} {y : ℝ} (hv : |v| ≤ 1) (near : Near P a v y) : |y| * 2^P ≤ (a.hi : ℝ) := by
  unfold Near at near
  have t := abs_add_le (y*2^P - ev a.c v) (ev a.c v)
  rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^P)] at t
  unfold Model.hi; push_cast; linarith [ev_abs hv a.c]

theorem exact_near {l : List ℤ} {y : ℝ} (h : y*2^149 = ev l v) : Near 149 ⟨l, 0⟩ v y := by
  unfold Near; rw [h, _root_.sub_self, abs_zero]; simp

theorem compose_near (hv : |v| ≤ 1) {w : Model} {x : ℝ} (hw : Near 149 w v x) (l : List DF) :
    Near 149 (compose (2^149) K w (ints l)) v (AsIfReal.Erf.poly l x) := by
  induction l with
  | nil => exact exact_near (by simp [AsIfReal.Erf.poly, ev])
  | cons c l ih =>
    have a : Near 149 ⟨[val c.hi + val c.lo], 0⟩ v (dv c) := exact_near (by
      unfold dv real; simp only [ev]; push_cast; ring)
    have := a.add (ih.mul (K := K) hv hw)
    rw [mul_comm] at this
    exact this

/-- The argument of the polynomial. -/
noncomputable def argAt (s : Piece) (X : ℝ) : ℝ := (X*s.p - s.q)/2

theorem models_sound {s : Piece} {f : Model → Model → Bool} (h : s.models f = true) :
    ∃ P y, f P y = true ∧ 0 < s.N ∧ 0 < s.A ∧ 2*s.H ≤ s.A ∧ ∀ v : ℝ, |v| ≤ 1 →
      Near 149 P v (AsIfReal.Erf.poly s.T (argAt s ((s.A + s.H*v)/s.N))) ∧ Near 149 y v (digamma ((s.A + s.H*v)/s.N)) := by
  unfold Piece.models at h
  simp only [forceNat_eq, ratioF_eq, forceInt_eq, forceInts_eq, composeF_eq, psiF_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, N0⟩, A0⟩, ok⟩, h⟩ := h
  have hH : 2*s.H ≤ s.A := by
    unfold psiOk at ok; simp only [Bool.and_eq_true, Nat.ble_eq] at ok; exact ok.1.1
  refine ⟨_, _, h, N0, A0, hH, fun v hv => ⟨?_, ?_⟩⟩
  · refine compose_near hv (exact_near ?_) s.T
    obtain ⟨g, hg⟩ : ∃ g, g = unitM/(2*s.N) := ⟨_, rfl⟩
    have M : unitM = 2*s.N*g := by rw [hg]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
    have M : (2:ℝ)^149 = 2*s.N*g := by
      have : ((unitM : ℕ) : ℝ) = 2^149 := by unfold unitM; norm_num
      rw [← this, M]; push_cast; rfl
    have n0 : (s.N:ℝ) ≠ 0 := by exact_mod_cast N0.ne'
    rw [← hg]
    unfold argAt
    simp only [ev]
    push_cast
    rw [M]
    field_simp
    ring
  · have := psi_near (P := 149) (K := s.K) hv (log_two (P := 149)) N0 A0 ok (G := s.H) (abs_of_nonneg (by omega))
    rw [Int.cast_natCast] at this; exact this

theorem close_sound {s : Piece} {tol : ℕ} (h : s.close tol = true) (hv : |v| ≤ 1) :
    |AsIfReal.Erf.poly s.T (argAt s ((s.A + s.H*v)/s.N)) - digamma ((s.A + s.H*v)/s.N)| ≤ tol/2^60*digamma ((s.A + s.H*v)/s.N) := by
  obtain ⟨P, y, h, -, -, -, near⟩ := models_sound h
  obtain ⟨n1, n2⟩ := near v hv
  simp only [modelAxpyF_eq, decide_eq_true_eq] at h
  have d := abs_upper hv (n2.axpy (-1) n1)
  have l := n2.lower hv
  generalize AsIfReal.Erf.poly s.T _ = p at *
  generalize digamma _ = q at *
  have h := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h d
  rw [abs_sub_comm, show q - p = q + -1*p by ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have t0 : (0:ℝ) ≤ tol := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left l t0
  have p0 : (0:ℝ) < 2^149 := by positivity
  refine le_of_mul_le_mul_right ?_ p0
  calc |q + -1*p| * 2^60*2^149 = |q + -1*p| * 2^149*2^60 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right d (by positivity)
    _ ≤ tol*(y.lo:ℝ) := by linarith [h]
    _ ≤ _ := this
    _ = _ := by ring

/-- The center of the root in the C function. -/
noncomputable def root : ℝ := rootAt/2^149

theorem away_sound {s : Piece} {tol : ℕ} (h : s.away tol = true) (hv : |v| ≤ 1) :
    |AsIfReal.Erf.poly s.T (argAt s ((s.A + s.H*v)/s.N))*((s.A + s.H*v)/s.N - root) - digamma ((s.A + s.H*v)/s.N)| ≤
      tol/2^60 * |(s.A + s.H*v)/s.N - root| := by
  obtain ⟨P, y, h, N0, -, -, near⟩ := models_sound h
  obtain ⟨n1, n2⟩ := near v hv
  simp only [forceNat_eq, forceInt_eq, mulF_eq, modelAxpyF_eq, decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  obtain ⟨g, hg⟩ : ∃ g, g = unitM/s.N := ⟨_, rfl⟩
  rw [← hg] at h h2
  have M : unitM = s.N*g := by rw [hg]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
  have M : (2:ℝ)^149 = s.N*g := by
    have : ((unitM : ℕ) : ℝ) = 2^149 := by unfold unitM; norm_num
    rw [← this, M]; push_cast; rfl
  have n0 : (s.N:ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have p0 : (0:ℝ) < 2^149 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = ((s.A*g : ℕ) : ℤ) - (rootAt : ℤ) := ⟨_, rfl⟩
  rw [← ha] at h h2
  have e : ((s.A + s.H*v)/s.N - root)*2^149 = a + s.H*g*v := by
    unfold root; rw [ha, _root_.sub_mul, div_mul_cancel₀ _ p0.ne', M]; push_cast; field_simp; ring
  have w : Near 149 ⟨[a, ((s.H*g : ℕ) : ℤ)], 0⟩ v ((s.A + s.H*v)/s.N - root) := exact_near (by
    rw [e]; simp only [ev]; push_cast; ring)
  have d := abs_upper hv (show Near 149 (y.axpy (-1) (P.mul unitM s.K ⟨[a, ((s.H*g : ℕ) : ℤ)], 0⟩)) v _ from n2.axpy (-1) (n1.mul (K := s.K) hv w))
  have far : (a.natAbs:ℝ) - s.H*g ≤ |(s.A + s.H*v)/s.N - root| * 2^149 := by
    rw [← abs_of_pos p0, ← abs_mul, e, Nat.cast_natAbs, Int.cast_abs]
    have t := abs_sub_abs_le_abs_sub (a:ℝ) (-(s.H*g*v))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ s.H*g)] at t
    have : (s.H*g:ℝ) * |v| ≤ s.H*g*1 := mul_le_mul_of_nonneg_left hv (by positivity)
    linarith
  generalize AsIfReal.Erf.poly s.T _ = p at *
  generalize digamma _ = q at *
  generalize (s.A + s.H*v)/s.N - root = z at *
  generalize a.natAbs = B at h h2 far
  have h := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul tol, Nat.cast_sub h2.le] at h
  push_cast at h d
  rw [abs_sub_comm, show q - p*z = q + -1*(p*z) by ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have t0 : (0:ℝ) ≤ tol := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left far t0
  refine le_of_mul_le_mul_right ?_ p0
  calc |q + -1*(p*z)| * 2^60*2^149 = |q + -1*(p*z)| * 2^149*2^60 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right d (by positivity)
    _ ≤ tol*((B:ℝ) - s.H*g) := by linarith [h]
    _ ≤ _ := this
    _ = _ := by ring

theorem root_sound {s : Piece} {x0 tol : ℕ} (h : s.root x0 tol = true) (x1 : 0 < x0) (hv : |v| ≤ 1)
    (far : (x0:ℝ)/2^149 ≤ |(s.A + s.H*v)/s.N - root|) :
    |AsIfReal.Erf.poly s.T (argAt s ((s.A + s.H*v)/s.N))*((s.A + s.H*v)/s.N - root) - digamma ((s.A + s.H*v)/s.N)| ≤
      tol/2^60 * |(s.A + s.H*v)/s.N - root| := by
  obtain ⟨P, y, h, N0, -, -, near⟩ := models_sound h
  obtain ⟨n1, n2⟩ := near v hv
  simp only [forceNat_eq, forceInt_eq, mulF_eq, modelAxpyF_eq, decide_eq_true_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
  obtain ⟨g, hg⟩ : ∃ g, g = unitM/s.N := ⟨_, rfl⟩
  rw [← hg] at h h2 h3
  have M : unitM = s.N*g := by rw [hg]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
  have M : (2:ℝ)^149 = s.N*g := by
    have : ((unitM : ℕ) : ℝ) = 2^149 := by unfold unitM; norm_num
    rw [← this, M]; push_cast; rfl
  have n0 : (s.N:ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have p0 : (0:ℝ) < 2^149 := by positivity
  have h2 : (s.A:ℝ)*g = rootAt := by
    have : ((s.A*g : ℕ) : ℤ) = rootAt := by omega
    exact_mod_cast this
  obtain ⟨b, hb⟩ : ∃ b, b = s.H*g := ⟨_, rfl⟩
  rw [← hb] at h h3
  have b0 : (0:ℝ) < b := by exact_mod_cast h3
  have e : ((s.A + s.H*v)/s.N - root)*2^149 = b*v := by
    unfold root; rw [_root_.sub_mul, div_mul_cancel₀ _ p0.ne', M, ← h2, hb]; push_cast; field_simp; ring
  have w : Near 149 ⟨[0, (b : ℤ)], 0⟩ v ((s.A + s.H*v)/s.N - root) := exact_near (by
    rw [e]; simp only [ev]; push_cast; ring)
  have d : Near 149 (y.axpy (-1) (P.mul unitM s.K ⟨[0, (b : ℤ)], 0⟩)) v _ := n2.axpy (-1) (n1.mul (K := s.K) hv w)
  have ez : |(s.A + s.H*v)/s.N - root| * 2^149 = b * |v| := by
    rw [← abs_of_pos p0, ← abs_mul, e, abs_mul, abs_of_pos b0]
  generalize AsIfReal.Erf.poly s.T _ = p at *
  generalize digamma _ = q at *
  generalize (s.A + s.H*v)/s.N - root = z at *
  change _ ≤ _ at h
  generalize y.axpy (-1) (P.mul unitM s.K ⟨[0, (b : ℤ)], 0⟩) = D at *
  -- The constant term and the rest.
  have split : ∃ c : ℤ, c = D.c.headD 0 ∧ ev D.c v = c + v*ev D.c.tail v := by
    refine ⟨_, rfl, ?_⟩
    cases D.c with
    | nil => simp [ev]
    | cons c l => simp [ev]
  obtain ⟨c, hc, ec⟩ := split
  rw [← hc] at h
  have T := ev_abs hv D.c.tail
  have v0 := abs_nonneg v
  have big : |q + -1*(p*z)| * 2^149 ≤ |(c:ℝ)| + D.e + |v| * AsIf.Stirling.norm D.c.tail := by
    unfold Near at d
    push_cast at d
    rw [ec] at d
    have t1 := abs_add_le ((q + -1*(p*z))*2^149 - (c + v*ev D.c.tail v)) (c + v*ev D.c.tail v)
    rw [sub_add_cancel, abs_mul, abs_of_pos p0] at t1
    have t2 := abs_add_le (c:ℝ) (v*ev D.c.tail v)
    rw [abs_mul] at t2
    have : |v| * |ev D.c.tail v| ≤ |v| * AsIf.Stirling.norm D.c.tail := mul_le_mul_of_nonneg_left T v0
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = c.natAbs := ⟨_, rfl⟩
  rw [← hB] at h
  have hB : (B:ℝ) = |(c:ℝ)| := by rw [hB, Nat.cast_natAbs, Int.cast_abs]
  have h := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h
  rw [hB] at h
  rw [div_le_iff₀ p0, ez] at far
  rw [abs_sub_comm, show q - p*z = q + -1*(p*z) by ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ p0
  rw [mul_assoc (tol:ℝ), ez]
  obtain ⟨C, hC⟩ : ∃ C, C = |(c:ℝ)| + D.e := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  rw [← hC] at h big
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = AsIf.Stirling.norm D.c.tail := ⟨_, rfl⟩
  rw [← ht] at h big
  have x1 : (0:ℝ) < x0 := by exact_mod_cast x1
  have k0 : 0 ≤ tol*(b:ℝ) - t*2^60 := by
    by_contra n
    have n := mul_neg_of_neg_of_pos (not_le.mp n) x1
    have : 0 ≤ C*2^60*b := by positivity
    linarith
  have k1 := mul_le_mul_of_nonneg_left far k0
  have : C*2^60*b ≤ (tol*(b:ℝ) - t*2^60)*(b * |v|) := le_trans (by linarith) k1
  have : (C*2^60)*b ≤ ((tol*(b:ℝ) - t*2^60) * |v|)*b := by linarith
  have := le_of_mul_le_mul_right this b0
  calc |q + -1*(p*z)| * 2^60*2^149 = |q + -1*(p*z)| * 2^149*2^60 := by ring
    _ ≤ (C + |v| * t)*2^60 := mul_le_mul_of_nonneg_right big (by positivity)
    _ ≤ _ := by linarith

/-! The cells cover the ranges. -/

theorem follow_in {b : ℕ} {l : Cells} {a : ℕ} (h : follow b l a = true) {x : ℝ} (h0 : a + 1/2^6 < x) (h1 : x ≤ b + 1/2^6) :
    ∃ r ∈ l, |x - r.2| ≤ r.1 + 1/2^6 := by
  induction l generalizing a with
  | nil => simp only [follow, Nat.beq_eq] at h; subst h; exact absurd h1 (not_le.mpr h0)
  | cons r l ih =>
    simp only [follow, Bool.and_eq_true, Nat.beq_eq] at h
    have e : (a:ℝ) + r.1 = r.2 := by exact_mod_cast h.1
    by_cases c : x ≤ r.2 + r.1 + 1/2^6
    · exact ⟨r, List.mem_cons_self .., by rw [abs_le]; constructor <;> linarith⟩
    · obtain ⟨s, m, hs⟩ := ih h.2 (by push_cast; linarith)
      exact ⟨s, List.mem_cons_of_mem _ m, hs⟩

theorem follow_all_in {b : ℕ} {l : Cells} {a : ℕ} (h : follow b l a = true) (ne : l ≠ []) {x : ℝ} (h0 : a - 1/2^6 ≤ x)
    (h1 : x ≤ b + 1/2^6) : ∃ r ∈ l, |x - r.2| ≤ r.1 + 1/2^6 := by
  cases l with
  | nil => exact absurd rfl ne
  | cons r l =>
    simp only [follow, Bool.and_eq_true, Nat.beq_eq] at h
    have e : (a:ℝ) + r.1 = r.2 := by exact_mod_cast h.1
    by_cases c : x ≤ r.2 + r.1 + 1/2^6
    · exact ⟨r, List.mem_cons_self .., by rw [abs_le]; constructor <;> linarith⟩
    · obtain ⟨s, m, hs⟩ := follow_in h.2 (x := x) (by push_cast; linarith) h1
      exact ⟨s, List.mem_cons_of_mem _ m, hs⟩

/-- A number in a cell. -/
theorem in_piece {T : List DF} {p q n : ℕ} {r : ℕ × ℕ} {X : ℝ} (h : |X*2^12 - (r.2:ℝ)| ≤ (r.1:ℝ) + 1/2^6) :
    ∃ v : ℝ, |v| ≤ 1 ∧ (((piece T p q n r).A : ℝ) + (piece T p q n r).H*v)/(piece T p q n r).N = X := by
  have p0 : (0:ℝ) < r.1*2^10+16 := by positivity
  refine ⟨(X*2^22 - r.2*2^10)/(r.1*2^10+16), ?_, ?_⟩
  · rw [abs_div, abs_of_pos p0, div_le_one p0, show X*2^22 - (r.2:ℝ)*2^10 = (X*2^12 - r.2)*2^10 by ring, abs_mul,
      abs_of_pos (by positivity : (0:ℝ) < 2^10)]
    calc _ ≤ ((r.1:ℝ) + 1/2^6)*2^10 := by gcongr
      _ = _ := by ring
  · unfold piece; dsimp only; push_cast; field_simp; ring

theorem follows : follow 5888 cells12a 4096 = true ∧ follow 8192 cells12b 6080 = true ∧ follow 16384 cells24 8192 = true ∧
    follow 24576 cells46 16384 = true ∧ follow 40960 cells610 24576 = true := by
  have := follow_all
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

variable {X : ℝ}

theorem value_24 (h0 : 2 - 1/2^20 ≤ X) (h1 : X ≤ 4 + 1/2^20) :
    |AsIfReal.Erf.poly T24 (X-3) - digamma X| ≤ 9216/2^60*digamma X := by
  obtain ⟨r, m, hr⟩ := follow_all_in follows.2.2.1 (by decide) (x := X*2^12) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨v, hv, e⟩ := in_piece (T := T24) (p := 2) (q := 6) (n := 10) hr
  have := close_sound (List.all_eq_true.mp close_24 r m) hv
  rw [e, show argAt (piece T24 2 6 10 r) X = X-3 by unfold argAt piece; push_cast; ring] at this
  push_cast at this; exact this

theorem value_46 (h0 : 4 - 1/2^20 ≤ X) (h1 : X ≤ 6 + 1/2^20) :
    |AsIfReal.Erf.poly T46 (X-5) - digamma X| ≤ 3072/2^60*digamma X := by
  obtain ⟨r, m, hr⟩ := follow_all_in follows.2.2.2.1 (by decide) (x := X*2^12) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨v, hv, e⟩ := in_piece (T := T46) (p := 2) (q := 10) (n := 8) hr
  have := close_sound (List.all_eq_true.mp close_46 r m) hv
  rw [e, show argAt (piece T46 2 10 8 r) X = X-5 by unfold argAt piece; push_cast; ring] at this
  push_cast at this; exact this

theorem value_610 (h0 : 6 - 1/2^20 ≤ X) (h1 : X ≤ 10 + 1/2^20) :
    |AsIfReal.Erf.poly T610 (X/2-4) - digamma X| ≤ 10240/2^60*digamma X := by
  obtain ⟨r, m, hr⟩ := follow_all_in follows.2.2.2.2 (by decide) (x := X*2^12) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨v, hv, e⟩ := in_piece (T := T610) (p := 1) (q := 8) (n := 8) hr
  have := close_sound (List.all_eq_true.mp close_610 r m) hv
  rw [e, show argAt (piece T610 1 8 8 r) X = X/2-4 by unfold argAt piece; push_cast; ring] at this
  push_cast at this; exact this

theorem root_place : (1461632144/10^9 : ℝ) ≤ root ∧ root ≤ 1461632145/10^9 := by
  have : (1461632144*2^149 ≤ rootAt*10^9) ∧ rootAt*10^9 ≤ 1461632145*2^149 := by decide +kernel
  unfold root
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem value_12 (h0 : 1 - 1/2^20 ≤ X) (h1 : X ≤ 2 + 1/2^20) (far : 1/2^27 ≤ |X - root|) :
    |AsIfReal.Erf.poly T12 (2*X-3)*(X - root) - digamma X| ≤ 5120/2^60 * |X - root| := by
  have rp := root_place
  by_cases c1 : X ≤ 5888/2^12
  · obtain ⟨r, m, hr⟩ := follow_all_in follows.1 (by decide) (x := X*2^12) (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨v, hv, e⟩ := in_piece (T := T12) (p := 4) (q := 6) (n := 10) hr
    have := away_sound (List.all_eq_true.mp away_12a r m) hv
    rw [e, show argAt (piece T12 4 6 10 r) X = 2*X-3 by unfold argAt piece; push_cast; ring] at this
    push_cast at this; exact this
  by_cases c2 : 6080/2^12 ≤ X
  · obtain ⟨r, m, hr⟩ := follow_all_in follows.2.1 (by decide) (x := X*2^12) (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨v, hv, e⟩ := in_piece (T := T12) (p := 4) (q := 6) (n := 10) hr
    have := away_sound (List.all_eq_true.mp away_12b r m) hv
    rw [e, show argAt (piece T12 4 6 10 r) X = 2*X-3 by unfold argAt piece; push_cast; ring] at this
    push_cast at this; exact this
  · have hA : (rootAt/2^73)*2^73 = rootAt := by decide +kernel
    have hA : ((rootAt/2^73 : ℕ) : ℝ) = root*2^76 := by
      unfold root
      have : ((rootAt/2^73 : ℕ) : ℝ)*2^73 = rootAt := by
        have := congrArg (Nat.cast : ℕ → ℝ) hA
        rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
      rw [← this]; ring
    have e : ((pieceRoot.A:ℝ) + pieceRoot.H*((X - root)*2^5))/pieceRoot.N = X := by
      unfold pieceRoot; dsimp only; rw [hA]; push_cast; ring
    have hv : |(X - root)*2^5| ≤ 1 := by
      rw [abs_le]
      constructor <;> norm_num at c1 c2 rp ⊢ <;> linarith
    have := root_sound root_12 (by decide) hv (by rw [e]; refine le_trans (le_of_eq ?_) far; push_cast; norm_num)
    rw [e, show argAt pieceRoot X = 2*X-3 by unfold argAt pieceRoot; push_cast; ring] at this
    push_cast at this; exact this

end AsIfReal.Digamma
