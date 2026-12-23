import AsIfReal.Pi
import AsIf.MathCore.TanfPack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
The powers of the tangent as power series: `(tan h / h)^k` is a series in `h^2` with nonnegative coefficients, and `tanRows` holds them.
-/

namespace AsIfReal.Tanf
open AsIfReal Real

set_option maxRecDepth 10000

/-! ### Polynomials as lists of coefficients -/

noncomputable def ev : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a::l, z => a + z*ev l z

def ladd : List ℚ → List ℚ → List ℚ
  | [], l => l
  | l, [] => l
  | a::l, b::m => (a+b) :: ladd l m

def lmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a::l, m => ladd (m.map (a * ·)) (0 :: lmul l m)

theorem ev_add (l m : List ℚ) (z : ℝ) : ev (ladd l m) z = ev l z + ev m z := by
  induction l generalizing m with
  | nil => simp [ladd, ev]
  | cons a l ih =>
    cases m with
    | nil => simp [ladd, ev]
    | cons b m => simp only [ladd, ev, ih]; push_cast; ring

theorem ev_smul (a : ℚ) (l : List ℚ) (z : ℝ) : ev (l.map (a * ·)) z = a*ev l z := by
  induction l with
  | nil => simp [ev]
  | cons b l ih => simp only [List.map_cons, ev, ih]; push_cast; ring

theorem ev_mul (l m : List ℚ) (z : ℝ) : ev (lmul l m) z = ev l z * ev m z := by
  induction l with
  | nil => simp [lmul, ev]
  | cons a l ih => simp only [lmul, ev_add, ev_smul, ev, ih]; push_cast; ring

/-- The sum of the sizes of the coefficients. -/
def size (l : List ℚ) : ℚ := (l.map (|·|)).sum

theorem ev_size {z : ℝ} (hz : |z| ≤ 1) (l : List ℚ) : |ev l z| ≤ size l := by
  induction l with
  | nil => simp [ev, size]
  | cons a l ih =>
    have e : size (a::l) = |a| + size l := by simp [size]
    rw [e, ev]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_mul hz ih (abs_nonneg _) zero_le_one).trans (one_mul _).le

/-- A polynomial without its first `n` terms. -/
theorem ev_zeros (z : ℝ) : ∀ (n : ℕ) (l : List ℚ), (l.take n).all (· == 0) = true → ev l z = z^n*ev (l.drop n) z
  | 0, l, _ => by simp
  | n+1, [], _ => by simp [ev]
  | n+1, a::l, h => by
    rw [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
    have a0 : a = 0 := by simpa using h.1
    rw [ev, ev_zeros z n l h.2, a0, List.drop_succ_cons]
    push_cast; ring

/-! ### The tangent -/

/-- The first eight coefficients of `tan h / h` in `h^2`. -/
def G : List ℚ := [1, 1/3, 2/15, 17/315, 62/2835, 1382/155925, 21844/6081075, 929569/638512875]

/-- The series of `sin h / h` and `cos h` in `h^2`. -/
def sinS : List ℚ := [1, -1/6, 1/120, -1/5040, 1/362880, -1/39916800, 1/6227020800, -1/1307674368000, 1/355687428096000]
def cosS : List ℚ := [1, -1/2, 1/24, -1/720, 1/40320, -1/3628800, 1/479001600, -1/87178291200, 1/20922789888000]

theorem sin_list (h : ℝ) : series false 19 h = h*ev sinS (h^2) := by
  simp only [ev, sinS, series, Finset.sum_range_succ, Finset.sum_range_zero, coeff, Nat.factorial]
  norm_num
  ring

theorem cos_list (h : ℝ) : series true 18 h = ev cosS (h^2) := by
  simp only [ev, cosS, series, Finset.sum_range_succ, Finset.sum_range_zero, coeff, Nat.factorial]
  norm_num
  ring

/-- `sin h/h - G*cos h` has no terms below `h^16`. -/
def rest : List ℚ := ladd sinS ((lmul G cosS).map (-1 * ·))

theorem rest_ok : (rest.take 8).all (· == 0) = true ∧ size (rest.drop 8) ≤ 1 ∧ size G ≤ 2 := by decide +kernel

theorem tan_near {h : ℝ} (hh : |h| ≤ 1/64) : |tan h - h*ev G (h^2)| ≤ |h|/2^90 := by
  have z0 : 0 ≤ h^2 := sq_nonneg h
  have z1 : h^2 ≤ 1/2^12 := by rw [← sq_abs]; nlinarith [abs_nonneg h]
  have za : |h^2| ≤ 1 := by rw [abs_of_nonneg z0]; linarith [show (1:ℝ)/2^12 ≤ 1 by norm_num]
  have s1 := trig_near false (x := h) (n := 19) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
  have c1 := trig_near true (x := h) (n := 18) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
  rw [sin_list] at s1
  rw [cos_list] at c1
  simp only [trig, ↓reduceIte, Bool.false_eq_true] at s1 c1
  have p18 : |h|^18 ≤ 1/2^108 := by
    calc |h|^18 ≤ (1/64)^18 := by gcongr
      _ = _ := by norm_num
  have s2 : |sin h - h*ev sinS (h^2)| ≤ |h|/2^100 := by
    refine s1.trans ?_
    rw [pow_succ]
    have : |h|^18 * |h|/((Nat.factorial 19 : ℕ) : ℝ)*2 = |h|^18 * (|h| * (2/((Nat.factorial 19 : ℕ) : ℝ))) := by ring
    rw [this]
    calc |h|^18 * (|h| * (2/((Nat.factorial 19 : ℕ) : ℝ))) ≤ 1/2^108*(|h| * 1) := by gcongr; norm_num [Nat.factorial]
      _ ≤ _ := by rw [mul_one, one_div_mul_eq_div]; gcongr <;> norm_num
  have c2 : |cos h - ev cosS (h^2)| ≤ 1/2^100 := by
    refine c1.trans ?_
    calc |h|^18/((Nat.factorial 18 : ℕ) : ℝ)*2 = |h|^18 * (2/((Nat.factorial 18 : ℕ) : ℝ)) := by ring
      _ ≤ 1/2^108*1 := by gcongr; norm_num [Nat.factorial]
      _ ≤ _ := by norm_num
  obtain ⟨r1, r2, r3⟩ := rest_ok
  have g1 : |ev G (h^2)| ≤ 2 := (ev_size za G).trans (by exact_mod_cast r3)
  have r4 : |ev sinS (h^2) - ev G (h^2)*ev cosS (h^2)| ≤ 1/2^96 := by
    have e : ev sinS (h^2) - ev G (h^2)*ev cosS (h^2) = ev rest (h^2) := by
      unfold rest; rw [ev_add, ev_smul, ev_mul]; push_cast; ring
    rw [e, ev_zeros _ 8 _ r1, abs_mul, abs_of_nonneg (pow_nonneg z0 8)]
    have b := (ev_size za (rest.drop 8)).trans (by exact_mod_cast r2 : ((size (rest.drop 8) : ℚ) : ℝ) ≤ 1)
    calc (h^2)^8 * |ev (rest.drop 8) (h^2)| ≤ (1/2^12)^8*1 := by gcongr
      _ = _ := by norm_num
  have cl : 9/10 ≤ cos h := by
    have := Real.one_sub_sq_div_two_le_cos (x := h)
    linarith [show (1:ℝ)/2^12 ≤ 1/10 by norm_num]
  have cp : 0 < cos h := by linarith
  have e : tan h - h*ev G (h^2) = ((sin h - h*ev sinS (h^2)) + h*(ev sinS (h^2) - ev G (h^2)*ev cosS (h^2)) -
      h*(ev G (h^2)*(cos h - ev cosS (h^2))))/cos h := by rw [tan_eq_sin_div_cos]; field_simp; ring
  rw [e, abs_div, abs_of_pos cp, div_le_iff₀ cp]
  have t2 : |h*(ev sinS (h^2) - ev G (h^2)*ev cosS (h^2))| ≤ |h| * (1/2^96) := by rw [abs_mul]; gcongr
  have t3 : |h*(ev G (h^2)*(cos h - ev cosS (h^2)))| ≤ |h| * (2*(1/2^100)) := by
    rw [abs_mul, abs_mul]; gcongr
  have t := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s2 t2)) t3)
  refine t.trans ?_
  have h0 := abs_nonneg h
  have k : |h|/2^100 + |h| * (1/2^96) + |h| * (2*(1/2^100)) = |h| * (1/2^100 + 1/2^96 + 2*(1/2^100)) := by ring
  rw [k, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
  have n : ((1:ℝ)/2^100 + 1/2^96 + 2*(1/2^100))*2^90 ≤ 9/10 := by norm_num
  exact mul_le_mul_of_nonneg_left (n.trans cl) h0

/-! ### Its powers -/

/-- The coefficients of `G^k`. -/
def gp : ℕ → List ℚ
  | 0 => [1]
  | k+1 => lmul G (gp k)

theorem ev_gp (z : ℝ) (k : ℕ) : ev (gp k) z = ev G z^k := by
  induction k with
  | zero => simp [gp, ev]
  | succ k ih => rw [gp, ev_mul, ih, pow_succ']

/-- The words are the coefficients in units of `2^-56`, rounded down; there are no negative ones. -/
def rowOk : List ℕ → List ℚ → Bool
  | [], l => l.all (0 ≤ ·)
  | t::ts, g::l => decide ((t:ℚ) ≤ 2^56*g) && decide (2^56*g ≤ t+1) && rowOk ts l
  | _::_, [] => false

theorem rows_ok : ((List.range 15).all fun k => rowOk (AsIf.Tanf.tanRows.getD k []) (gp (k+1)) && ((AsIf.Tanf.tanRows.getD k []).length == (15-(k+1))/2+1)
    && decide ((AsIf.Tanf.tanRows.getD k []).sum ≤ 2^60)) = true ∧ AsIf.Tanf.tanRows.length = 15 := by decide +kernel

theorem ev_nonneg {l : List ℚ} (h : ∀ a ∈ l, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ ev l z := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [ev]
    have := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have : (0:ℝ) ≤ a := by exact_mod_cast h a List.mem_cons_self
    positivity

theorem ev_mono {l : List ℚ} (h : ∀ a ∈ l, 0 ≤ a) {z w : ℝ} (hz : 0 ≤ z) (hw : z ≤ w) : ev l z ≤ ev l w := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have h' : ∀ a ∈ l, 0 ≤ a := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [ev, ev]
    have := mul_le_mul hw (ih h') (ev_nonneg h' hz) (hz.trans hw)
    linarith

/-- The terms from `n` on: with `z ≤ δ*w` they are at most `δ^n` times the value at `w`. -/
theorem ev_tail {l : List ℚ} (h : ∀ a ∈ l, 0 ≤ a) {z w δ : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hd : z ≤ δ*w) :
    ∀ n, z^n*ev (l.drop n) z ≤ δ^n*ev l w := by
  have zw : z ≤ w := hd.trans (by nlinarith)
  intro n
  induction n generalizing l with
  | zero => simpa using ev_mono h hz zw
  | succ n ih =>
    cases l with
    | nil => simp [ev]
    | cons a l =>
      have h' : ∀ a ∈ l, 0 ≤ a := fun a ha => h a (List.mem_cons_of_mem _ ha)
      have a0 : (0:ℝ) ≤ a := by exact_mod_cast h a List.mem_cons_self
      rw [List.drop_succ_cons, ev]
      have i := ih h'
      have e1 := ev_nonneg h' hw
      have e2 : 0 ≤ ev (l.drop n) z := ev_nonneg (fun a ha => h' a (List.mem_of_mem_drop ha)) hz
      calc z^(n+1)*ev (l.drop n) z = z*(z^n*ev (l.drop n) z) := by ring
        _ ≤ (δ*w)*(δ^n*ev l w) := mul_le_mul hd i (by positivity) (by positivity)
        _ = δ^(n+1)*(w*ev l w) := by ring
        _ ≤ _ := by gcongr; linarith

theorem gp_one (k : ℕ) : ev (gp k) (1/16) ≤ (17/16)^k := by
  rw [ev_gp]
  have : ev G (1/16) ≤ 17/16 := by simp only [ev, G]; norm_num
  have p : 0 ≤ ev G (1/16) := by simp only [ev, G]; norm_num
  gcongr

end AsIfReal.Tanf
