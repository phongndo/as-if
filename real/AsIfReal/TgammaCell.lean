import AsIf.MathCore.TgammaSweep
import AsIfReal.ErfTools
import AsIfReal.ExpCore

/-!
The real numbers behind `AsIf/MathCore/{TgammaCell,TgammaLane}.lean`: polynomials that are near a function on `[-1, 1]`,
and a block of lanes that keeps a function away from the rounding midpoints.
-/

namespace AsIfReal.Tgamma
open AsIf AsIf.Tgamma AsIf.Poly AsIf.Sweep AsIf.EFT.Lane AsIfReal.Erf
open AsIf.Erf (total zoom)

set_option maxRecDepth 10000

/-- On `[-1, 1]` the polynomial `l` is within `e` of `f`. -/
def Near (l : List ℤ) (e : ℕ) (f : ℝ → ℝ) : Prop := ∀ w : ℝ, |w| ≤ 1 → |ev l w - f w| ≤ e

theorem Near.congr {l : List ℤ} {e : ℕ} {f g : ℝ → ℝ} (h : Near l e f) (eq : ∀ w : ℝ, |w| ≤ 1 → f w = g w) : Near l e g :=
  fun w hw => eq w hw ▸ h w hw

theorem ev_split (n : ℕ) (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) : |ev (l.take n) x - ev l x| ≤ total (l.drop n) := by
  induction n generalizing l with
  | zero => simpa [ev] using ev_total l hx
  | succ n ih =>
    cases l with
    | nil => simp [ev, total]
    | cons a l =>
      simp only [List.take_succ_cons, List.drop_succ_cons, ev]
      rw [show (a:ℝ) + x*ev (l.take n) x - (a + x*ev l x) = x*(ev (l.take n) x - ev l x) by ring]
      exact unit_mul hx (ih l)

/-- The argument on a part of the interval. -/
theorem unit_part {g : ℕ} {c : ℤ} (hc : |c| + 1 ≤ 2^g) {w : ℝ} (hw : |w| ≤ 1) : |(w+c)/2^g| ≤ 1 := by
  have P : (0:ℝ) < 2^g := by positivity
  have c' : (|(c:ℝ)| + 1 : ℝ) ≤ 2^g := by exact_mod_cast hc
  rw [abs_div, abs_of_pos P, div_le_one P]
  linarith [abs_add_le w (c:ℝ)]

theorem Near.part_at {l : List ℤ} {e g : ℕ} (n : ℕ) {c : ℤ} {f : ℝ → ℝ} (h : Near l e f) {w : ℝ} (hw : |w| ≤ 1) (hp : |(w+c)/2^g| ≤ 1) :
    |ev ((zoom g c l).take n) w - f ((w+c)/2^g)| ≤ (total ((zoom g c l).drop n) + (e + l.length) : ℕ) := by
  have a := ev_split n (zoom g c l) hw
  have b := ev_zoom g c l hw
  have d := h _ hp
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]

theorem Near.part {l : List ℤ} {e g : ℕ} (n : ℕ) {c : ℤ} {f : ℝ → ℝ} (h : Near l e f) (hc : |c| + 1 ≤ 2^g) :
    Near ((zoom g c l).take n) (total ((zoom g c l).drop n) + (e + l.length)) fun w => f ((w+c)/2^g) :=
  fun _ hw => h.part_at n hw (unit_part hc hw)

theorem quot_near {s : ℤ} (hs : s = 1 ∨ s = -1) {a : ℕ} (ha : 0 < a) (r : ℕ) (l : List ℤ) (c : ℤ) {w : ℝ} (hw : |w| ≤ 1) :
    |ev (quot s a r c l) w*(a + s*w) + s*c - 2^r*ev l w| ≤ l.length*a + |(final s a r c l : ℝ)| := by
  induction l generalizing c with
  | nil => rcases hs with rfl | rfl <;> simp [quot, final, ev]
  | cons p l ih =>
    have ih := ih ((2^r*p - s*c)/(a:ℤ))
    have m := Int.mul_ediv_add_emod (2^r*p - s*c) a
    have m0 := Int.emod_nonneg (2^r*p - s*c) (show (a:ℤ) ≠ 0 by omega)
    have m1 := Int.emod_lt_of_pos (2^r*p - s*c) (show (0:ℤ) < a by omega)
    simp only [quot, final, ev, List.length_cons]
    generalize (2^r*p - s*c)/(a:ℤ) = q at *
    generalize (2^r*p - s*c)%(a:ℤ) = d at *
    have m : (a:ℝ)*q + d = 2^r*p - s*c := by exact_mod_cast m
    have m0 : (0:ℝ) ≤ d := by exact_mod_cast m0
    have m1 : (d:ℝ) < a := by exact_mod_cast m1
    generalize ev (quot s a r q l) w = Q at *
    generalize ev l w = L at *
    generalize |(final s a r q l : ℝ)| = F at *
    have k := unit_mul hw ih
    have e : ((q:ℝ) + w*Q)*(a + s*w) + s*c - 2^r*(p + w*L) = w*(Q*(a + s*w) + s*q - 2^r*L) - d := by linear_combination m
    rw [e]
    push_cast
    rw [abs_le] at *
    constructor <;> linarith [k.1, k.2]

theorem Near.divide {l : List ℤ} {e a r : ℕ} {s : ℤ} {f : ℝ → ℝ} (h : Near l e f) (hs : s = 1 ∨ s = -1) (ha : 2 ≤ a) :
    Near (quot s a r 0 l) (quotErr s a r l e) fun w => 2^r*f w/(a + s*w) := by
  intro w hw
  have q := quot_near (a := a) hs (by omega) r l 0 hw
  have a2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have sw : |(s:ℝ)*w| ≤ 1 := by rcases hs with rfl | rfl <;> simpa using hw
  have low : (a:ℝ) - 1 ≤ a + s*w := by linarith [neg_abs_le ((s:ℝ)*w)]
  have pos : (0:ℝ) < a + s*w := by linarith
  have f1 := mul_le_mul_of_nonneg_left (h w hw) (show (0:ℝ) ≤ 2^r by positivity)
  rw [← abs_of_pos (show (0:ℝ) < 2^r by positivity), ← abs_mul, abs_of_pos (show (0:ℝ) < 2^r by positivity)] at f1
  dsimp only
  have cut := Nat.lt_mul_div_succ (e*2^r + l.length*a + (final s a r 0 l).natAbs) (show 0 < a-1 by omega)
  have cut : ((e*2^r + l.length*a + (final s a r 0 l).natAbs : ℕ) : ℝ) < ((a-1 : ℕ) : ℝ)*(quotErr s a r l e : ℕ) := by
    exact_mod_cast cut
  rw [Nat.cast_sub (by omega)] at cut
  push_cast [Nat.cast_natAbs] at cut
  generalize ev (quot s a r 0 l) w = Q at *
  generalize ev l w = L at *
  generalize f w = F at *
  generalize ((quotErr s a r l e : ℕ) : ℝ) = B at *
  generalize |(final s a r 0 l : ℝ)| = D at *
  have B0 : 0 ≤ B := by
    by_contra n
    have : ((a:ℝ) - 1)*B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 0 ≤ (e:ℝ)*2^r + l.length*a + D := by
      have := (abs_nonneg _).trans q
      have := (abs_nonneg _).trans f1
      nlinarith
    linarith
  rw [show Q - 2^r*F/(a + s*w) = (Q*(a + s*w) - 2^r*F)/(a + s*w) by field_simp, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  have m := mul_le_mul_of_nonneg_left low B0
  have t := abs_add_le (Q*(a + s*w) + s*((0:ℤ):ℝ) - 2^r*L) (2^r*(L - F))
  rw [show Q*(a + s*w) + s*((0:ℤ):ℝ) - 2^r*L + 2^r*(L - F) = Q*(a + s*w) - 2^r*F by push_cast; ring] at t
  linarith

/-! ### Blocks -/

/-- The value `Y` is not zero, and its distance from every midpoint is more than `need*2^-60*Y`. The midpoints near `Y` are the odd
multiples of `2^(h-24)`, or of `2^low` for a small `Y`. -/
def FarAt (need low : ℕ) (Y : ℝ) : Prop := ∃ h : ℕ, 2^h ≤ Y ∧ Y < 2^(h+1) ∧ 24 ≤ h ∧
  ∀ z : ℤ, z % 2 = 1 → need/2^60*Y < |Y - z*2^(max (h-24) low)|

theorem ev_scaled (k : ℕ) (l : List ℤ) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    |ev (scaled (2^k) l d) j - ev l ((j:ℝ)/2^k)/d| ≤ Cell.ones j l.length := by
  induction l generalizing d with
  | nil => simp [scaled, ev, Cell.ones]
  | cons a l ih =>
    have ih := ih (d := d*2^k) (Nat.mul_pos hd (by positivity))
    have f := floor_near a hd
    have d0 : (0:ℝ) < d := by exact_mod_cast hd
    simp only [scaled, ev, List.length_cons, Cell.ones]
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have g := mul_le_mul_of_nonneg_left ih j0
    rw [← abs_of_nonneg j0, ← abs_mul, abs_of_nonneg j0] at g
    have e : ((a/(d:ℤ) : ℤ) : ℝ) + j*ev (scaled (2^k) l (d*2^k)) j - (a + (j:ℝ)/2^k*ev l ((j:ℝ)/2^k))/d =
        (((a/(d:ℤ) : ℤ) : ℝ) - a/d) + j*(ev (scaled (2^k) l (d*2^k)) j - ev l ((j:ℝ)/2^k)/((d*2^k : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [e]
    push_cast at g ⊢
    exact (abs_add_le _ _).trans (add_le_add f g)

theorem ones_mono {a b m n : ℕ} (h : a ≤ b) (le : m ≤ n) : Cell.ones a m ≤ Cell.ones b n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => simp only [Cell.ones]; have := Nat.mul_le_mul h (ih (show m ≤ n by omega)); omega

/-- **One block of one function.** The value for lane `j` is `C*2^T/(M0+j)` plus the rest `p/2^δ`. -/
theorem block_sound {u : Lanes} (ok : u.Ok) {T M0 C V lo hi E γ e δ need low : ℕ} {c : ℤ} {L : List ℤ} {l : List ℕ} {f : ℝ → ℝ}
    (c0 : -2^γ ≤ c) (c1 : c + 1 ≤ 2^γ) (hV : C = 0 ∨ Holds u.w u.τ T E (2^u.k) M0 V) (hL : Near L e f)
    (h : u.block C (C*V) lo hi E γ c L e δ need low l = true) {j : ℕ} (hj : j < 2^u.k) (hl : j ∉ l) {Y : ℝ}
    (M1 : C = 0 ∨ 0 < M0) (low' : (lo:ℝ) ≤ C*2^T/((M0+j : ℕ) : ℝ)) (high : C*2^T/((M0+j : ℕ) : ℝ) ≤ hi)
    (hY : Y = C*2^T/((M0+j : ℕ) : ℝ) + f (((j:ℝ)/2^u.k + c)/2^γ)/2^δ) : FarAt need low Y := by
  have K0 : (0:ℝ) < 2^u.k := by positivity
  have D0 : (0:ℝ) < 2^δ := by positivity
  have y0 : (0:ℝ) ≤ (j:ℝ)/2^u.k := by positivity
  have y1 : (j:ℝ)/2^u.k ≤ 1 := by rw [div_le_one K0]; exact_mod_cast hj.le
  have hy : |(j:ℝ)/2^u.k| ≤ 1 := by rw [abs_of_nonneg y0]; exact y1
  obtain ⟨r, V', eV, hp, hr⟩ : ∃ r V', C*V = C*V' ∧ Packs u.w u.τ (2^u.k) V' r ∧
      |(C:ℝ)*r j - C*2^T/((M0+j : ℕ) : ℝ)| ≤ C*E := by
    rcases (show C = 0 ∨ (0 < M0 ∧ Holds u.w u.τ T E (2^u.k) M0 V) from hV.elim .inl fun h => M1.imp id fun m => ⟨m, h⟩) with rfl | ⟨M1, r, p, q⟩
    · exact ⟨fun _ => 0, _, by simp, rfl, by simp⟩
    · refine ⟨r, V, rfl, p, ?_⟩
      have q := q j hj
      have M : (0:ℝ) < ((M0+j : ℕ) : ℝ) := by exact_mod_cast (show 0 < M0+j by omega)
      have q : |(r j:ℝ)*((M0+j : ℕ) : ℝ) - 2^T| ≤ E*((M0+j : ℕ) : ℝ) := by
        have c : (((r j*((M0+j : ℕ) : ℤ) - 2^T).natAbs : ℕ) : ℝ) ≤ ((E*(M0+j) : ℕ) : ℝ) := by exact_mod_cast q
        rw [Nat.cast_natAbs] at c
        push_cast at c ⊢
        exact c
      generalize ((M0+j : ℕ) : ℝ) = m at *
      rw [show (C:ℝ)*r j - C*2^T/m = C*((r j*m - 2^T)/m) by field_simp, abs_mul, abs_div, abs_of_pos M, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ M).mpr q) (Nat.cast_nonneg C)
  have G0 : (0:ℝ) < 2^γ := by positivity
  have near := hL.part_at (g := γ) (c := c) u.n hy (by
    have a : (-2^γ : ℝ) ≤ c := by exact_mod_cast c0
    have b : (c + 1 : ℝ) ≤ 2^γ := by exact_mod_cast c1
    rw [abs_le, le_div_iff₀ G0, div_le_iff₀ G0]; constructor <;> linarith)
  rw [Lanes.block, part_eq] at h
  generalize total ((zoom γ c L).drop u.n) + (e + L.length) = e1 at *
  match hz : (zoom γ c L).take u.n, h with
  | [], h => exact Bool.noConfusion h
  | a::t, h =>
  rw [hz] at near
  dsimp only at h near
  simp only [totalF_eq, forceNat_eq, mulAdd_eq, divI_eq (Nat.pow_pos (n := δ) (show 0 < 2 by decide)), Bool.and_eq_true, Bool.or_eq_true,
    Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨big, h24⟩, len⟩, inside⟩, few⟩, test⟩, over⟩ := h
  have tl := unit_mul hy (ev_total t hy)
  have sc := ev_scaled u.k (a::t) (d := 2^δ) (by positivity) j
  have om : ((Cell.ones j (a::t).length : ℕ) : ℝ) ≤ Cell.ones (2^u.k) u.n := by exact_mod_cast ones_mono hj.le len
  have fh := Int.lt_ediv_add_one_mul_self (a + 1*((total t + e1 : ℕ) : ℤ)) (show (0:ℤ) < ((2^δ : ℕ) : ℤ) by positivity)
  have fl := Int.ediv_mul_le (a + -1*((total t + e1 : ℕ) : ℤ)) (show ((2^δ : ℕ) : ℤ) ≠ 0 by positivity)
  have fe := Nat.lt_mul_div_succ e1 (show 0 < 2^δ by positivity)
  -- everything as real numbers
  obtain ⟨X, hX⟩ : ∃ X, C*2^T/((M0+j : ℕ) : ℝ) = X := ⟨_, rfl⟩
  obtain ⟨p, hp'⟩ : ∃ p, f (((j:ℝ)/2^u.k + c)/2^γ) = p := ⟨_, rfl⟩
  rw [hX] at low' high hY hr
  rw [hp'] at near hY
  rw [eV] at test over
  simp only [ev] at near
  have fh : ((a:ℝ) + (total t + e1 : ℕ)) < (((a + 1*((total t + e1 : ℕ) : ℤ))/((2^δ : ℕ) : ℤ) : ℤ) + 1)*2^δ := by exact_mod_cast (by simpa using fh)
  have fl : (((a + -1*((total t + e1 : ℕ) : ℤ))/((2^δ : ℕ) : ℤ) : ℤ) : ℝ)*2^δ ≤ (a:ℝ) - (total t + e1 : ℕ) := by
    have : (((a + -1*((total t + e1 : ℕ) : ℤ))/((2^δ : ℕ) : ℤ)*((2^δ : ℕ) : ℤ) : ℤ) : ℝ) ≤ ((a + -1*((total t + e1 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast fl
    push_cast at this ⊢
    linarith
  have fe : (e1:ℝ) < 2^δ*((e1/2^δ : ℕ) + 1) := by exact_mod_cast fe
  generalize (a + 1*((total t + e1 : ℕ) : ℤ))/((2^δ : ℕ) : ℤ) = qh at *
  generalize (a + -1*((total t + e1 : ℕ) : ℤ))/((2^δ : ℕ) : ℤ) = ql at *
  generalize e1/2^δ = qe at *
  push_cast at fh fl
  obtain ⟨HI, hHI⟩ : ∃ H, Nat.succ ((hi:ℤ) + 1*qh).toNat = H := ⟨_, rfl⟩
  obtain ⟨LO, hLO⟩ : ∃ L, ((lo:ℤ) + 1*ql).toNat = L := ⟨_, rfl⟩
  rw [hHI] at test over
  rw [hLO] at big h24 test over
  generalize length LO = H at *
  have pH : 0 < 2^H := by positivity
  have up : Y < HI := by
    have a1 : ((hi:ℤ) + 1*qh + 1 : ℤ) ≤ HI := by omega
    have a1 : (hi:ℝ) + qh + 1 ≤ HI := by have := (Int.cast_le (R := ℝ)).mpr a1; push_cast at this; linarith
    have a2 : p/2^δ < qh + 1 := by rw [div_lt_iff₀ D0]; linarith [abs_le.mp near, abs_le.mp tl]
    linarith
  have dn : (LO:ℝ) ≤ Y := by
    have a1 : (LO:ℤ) = lo + 1*ql := by omega
    have a1 : (LO:ℝ) = lo + ql := by have := congrArg (fun x : ℤ => (x:ℝ)) a1; push_cast at this; linarith
    have a2 : (ql:ℝ) ≤ p/2^δ := by rw [le_div_iff₀ D0]; linarith [abs_le.mp near, abs_le.mp tl]
    linarith
  have base : (2:ℝ)^H ≤ Y := le_trans (by exact_mod_cast big) dn
  have Y0 : 0 < Y := lt_of_lt_of_le (by positivity) base
  -- a passed test keeps `Y` away from the midpoints
  have away {g : ℕ} (ht : u.test g C (C*V') (HI*need/2^60 + (C*E + Cell.ones (2^u.k) u.n + qe + 3)) (a::t) δ l = true) {z : ℤ}
      (hz : z % 2 = 1) : need/2^60*Y < |Y - z*2^g| := by
    have far := Lanes.test_sound ok len hp few inside ht hj hl hz
    have far : ((HI*need/2^60 + (C*E + Cell.ones (2^u.k) u.n + qe + 3) : ℕ) : ℝ) ≤
        |(C:ℝ)*r j + ev (scaled (2^u.k) (a::t) (2^δ)) j - z*2^g| := by
      have c := (Nat.cast_le (α := ℝ)).mpr far
      rw [Nat.cast_natAbs] at c
      have e := ev_int (scaled (2^u.k) (a::t) (2^δ)) (j:ℤ)
      push_cast at c e ⊢
      rw [e]
      exact c
    have cut := Nat.lt_div_mul_add (a := HI*need) (show 0 < 2^60 by norm_num)
    have cut : (HI:ℝ)*need < (HI*need/2^60 : ℕ)*2^60 + 2^60 := by exact_mod_cast cut
    have cut : (HI:ℝ)*need/2^60 < (HI*need/2^60 : ℕ) + 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    push_cast at far
    have s1 : need/2^60*Y ≤ (HI:ℝ)*need/2^60 := by
      rw [show (HI:ℝ)*need/2^60 = need/2^60*HI by ring]
      exact mul_le_mul_of_nonneg_left up.le (by positivity)
    have s2 : |ev (a::t) ((j:ℝ)/2^u.k)/((2^δ : ℕ) : ℝ) - p/2^δ| ≤ qe + 1 := by
      push_cast
      rw [← sub_div, abs_div, abs_of_pos D0, div_le_iff₀ D0]
      simp only [ev]
      linarith
    rw [abs_le] at sc hr s2
    generalize ev (scaled (2^u.k) (a::t) (2^δ)) j = W at *
    generalize ev (a::t) ((j:ℝ)/2^u.k)/((2^δ : ℕ) : ℝ) = W' at *
    have tri : |(C:ℝ)*r j + W - z*2^g| ≤ |Y - z*2^g| + |(C:ℝ)*r j + W - Y| := by
      have := abs_add_le (Y - z*2^g) ((C:ℝ)*r j + W - Y)
      rwa [show Y - z*2^g + ((C:ℝ)*r j + W - Y) = (C:ℝ)*r j + W - z*2^g by ring] at this
    have small : |(C:ℝ)*r j + W - Y| ≤ C*E + Cell.ones (2^u.k) u.n + (qe + 1) := by
      rw [abs_le, hY]; constructor <;> linarith [sc.1, sc.2, hr.1, hr.2, s2.1, s2.2]
    push_cast at cut
    linarith
  by_cases below : Y < 2^(H+1)
  · exact ⟨H, base, below, h24, fun z hz => away test hz⟩
  · rcases over with over | ⟨over, test'⟩
    · exact absurd (up.trans (by exact_mod_cast over)) below
    · refine ⟨H+1, not_lt.mp below, up.trans (by exact_mod_cast over), by omega, fun z hz => ?_⟩
      have := away test' hz
      rwa [show H-23 = H+1-24 by omega] at this

/-- `n`, counted from the first input of the sweep, is in the list of the function `q`. -/
def Listed (k : ℕ) (S : List Skips) (q n : ℕ) : Prop := ∃ l, (q, l) ∈ S.getD (n/2^k) [] ∧ n%2^k ∈ l

/-- **A node.** Every function of the list stays away from the midpoints, except at the listed inputs. -/
theorem node_far {u : Lanes} (uk : u.Ok) {cb : Comb} {pole one : Bool} {R B0 γ δ T m i : ℕ} {Fs : List Fn} {S : List Skips}
    (ok : pole = true → cb.Ok u.τ T ∧ (one = true → cb.B = 1 ∧ 1 ≤ cb.E) ∧ R*cb.B = 2^u.k ∧ cb.w = u.w)
    (zero : pole = false → ∀ F ∈ Fs, F.C = 0) (size : i+m ≤ 2^(γ+1))
    (h : u.node cb pole one R B0 γ δ Fs m i S = true) {n : ℕ} (hn : n < m*2^u.k) {q : ℕ} {F : Fn} (hq : Fs[q]? = some F)
    {f : ℝ → ℝ} (hf : Near F.L F.e f) : Listed u.k S q n ∨
      FarAt F.need F.low (F.C*2^T/((B0+i*2^u.k+n : ℕ) : ℝ) + f (((i*2^u.k+n : ℕ) : ℝ)/2^(γ+u.k) - 1)/2^δ) := by
  have K0 : 0 < 2^u.k := by positivity
  have ha : n/2^u.k < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have split := Nat.div_add_mod n (2^u.k)
  have hj := Nat.mod_lt n K0
  obtain ⟨l, V, lo, hi, E, mem, h, p⟩ := Lanes.node_sound (τ := u.τ) (T := T) (fun e => ⟨(ok e).1, (ok e).2.1, (ok e).2.2.1⟩) h ha hq
  by_cases hl : n%2^u.k ∈ l
  · rcases mem with rfl | mem
    · simp at hl
    · exact .inl ⟨l, mem, hl⟩
  right
  generalize n/2^u.k = a at *
  generalize n%2^u.k = j at *
  have eM : B0+i*2^u.k+n = B0+(i+a)*2^u.k+j := by rw [← split]; ring
  have eN : i*2^u.k+n = (i+a)*2^u.k+j := by rw [← split]; ring
  have K : (0:ℝ) < 2^u.k := by positivity
  have G : (0:ℝ) < 2^γ := by positivity
  have hc : -2^γ ≤ ((i+a : ℕ) : ℤ) - (2^γ : ℕ) ∧ ((i+a : ℕ) : ℤ) - (2^γ : ℕ) + 1 ≤ 2^γ := by
    have e : (2:ℤ)^γ = ((2^γ : ℕ) : ℤ) := by push_cast; rfl
    rw [Nat.pow_succ] at size
    rw [e]
    generalize 2^γ = g at *
    omega
  have arg : (((i*2^u.k+n : ℕ) : ℝ)/2^(γ+u.k) - 1) = ((j:ℝ)/2^u.k + (((i+a : ℕ) : ℤ) - (2^γ : ℕ) : ℤ))/2^γ := by
    rw [eN, pow_add]; push_cast; field_simp; ring
  rw [arg, eM]
  cases pole with
  | false =>
    obtain ⟨rfl, rfl⟩ := p
    have c0 := zero rfl F (List.mem_of_getElem? hq)
    refine block_sound uk hc.1 hc.2 (.inl c0) hf h hj hl (.inl c0) ?_ ?_ rfl <;> simp [c0]
  | true =>
    obtain ⟨M0, hV, rfl, rfl⟩ := p
    rw [(ok rfl).2.2.2] at hV
    generalize B0+(i+a)*2^u.k = M at *
    have C0 : (0:ℝ) ≤ F.C := Nat.cast_nonneg _
    have Mr : (0:ℝ) < M := by exact_mod_cast M0
    have Mj : (0:ℝ) < ((M+j : ℕ) : ℝ) := by push_cast; positivity
    refine block_sound uk hc.1 hc.2 (.inr hV) hf h hj hl (.inr M0) ?_ ?_ rfl
    · push_cast
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ C0
      have d := Nat.div_mul_le_self (2^T) (M+2^u.k)
      have d : ((2^T/(M+2^u.k) : ℕ) : ℝ)*((M:ℝ)+2^u.k) ≤ 2^T := by exact_mod_cast d
      rw [le_div_iff₀ (by exact_mod_cast Mj)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) d
      have : (j:ℝ) < 2^u.k := by exact_mod_cast hj
      linarith
    · push_cast
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ C0
      have d := Nat.lt_mul_div_succ (2^T) M0
      have d : (2:ℝ)^T < M*((2^T/M : ℕ) + 1) := by exact_mod_cast d
      have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have q0 : (0:ℝ) ≤ (2^T/M : ℕ) := Nat.cast_nonneg _
      rw [div_le_iff₀ (by exact_mod_cast Mj)]
      nlinarith

/-! ### Rounding -/

/-- Two values `u` and `x` near `v` round alike, when `v` is far from the midpoints. `2^Q` makes `v` an integer polynomial. -/
theorem nearest_across {need : ℕ} {Q : ℤ} {u v x : ℝ} {y : BitVec 32} (small : need ≤ 2^30) (far : FarAt need (Q-150).toNat (v*2^Q))
    (near : |u - v| ≤ need/2^60*v) (nearx : |x - v| ≤ need/2^60*v) (h : Nearest u y) : Nearest x y := by
  obtain ⟨H, lo, hi, h24, far⟩ := far
  have two (a b : ℤ) : (2:ℝ)^a*2^b = 2^(a+b) := (zpow_add₀ two_ne_zero a b).symm
  have PQ : (0:ℝ) < 2^Q := by positivity
  have PK : (0:ℝ) < 2^((H:ℤ)-Q) := by positivity
  have PH : (0:ℝ) < 2^H := by positivity
  have eK : (2:ℝ)^((H:ℤ)-Q)*2^Q = 2^H := by rw [two, sub_add_cancel, zpow_natCast]
  -- `v = 2^K*w` with `w` in `[1, 2)`
  obtain ⟨w, hw⟩ : ∃ w, v = 2^((H:ℤ)-Q)*w := ⟨v/2^((H:ℤ)-Q), by field_simp⟩
  obtain ⟨U, hU⟩ : ∃ U, u = 2^((H:ℤ)-Q)*U := ⟨u/2^((H:ℤ)-Q), by field_simp⟩
  obtain ⟨X, hX⟩ : ∃ X, x = 2^((H:ℤ)-Q)*X := ⟨x/2^((H:ℤ)-Q), by field_simp⟩
  have vw : v*2^Q = 2^H*w := by rw [hw, ← eK]; ring
  rw [vw] at lo hi far
  have w1 : 1 ≤ w := by by_contra n; nlinarith
  have w2 : w < 2 := by rw [pow_succ] at hi; by_contra n; nlinarith
  have e0 : (need:ℝ)/2^60 ≤ 1/2^30 := by
    have : (need:ℝ) ≤ 2^30 := by exact_mod_cast small
    rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith
  have move {u U : ℝ} (hU : u = 2^((H:ℤ)-Q)*U) (near : |u - v| ≤ need/2^60*v) : |U - w| ≤ need/2^60*w := by
    rw [hU, hw, ← mul_sub, abs_mul, abs_of_pos PK] at near
    have : (2:ℝ)^((H:ℤ)-Q)*|U - w| ≤ 2^((H:ℤ)-Q)*(need/2^60*w) := by linarith
    exact le_of_mul_le_mul_left this PK
  have near := move hU near
  have nearx := move hX nearx
  have tiny : (need:ℝ)/2^60*w ≤ 1/2^29 := by
    calc _ ≤ 1/2^30*2 := mul_le_mul e0 w2.le (by linarith) (by positivity)
      _ = _ := by norm_num
  have n1 : (1:ℝ)/2^29 ≤ 1/2^26 := by norm_num
  rw [hX]
  rw [hU] at h
  refine nearest_of_sides h ?_ ?_ ?_ ?_ fun z hz => ?_
  · linarith [abs_le.mp near]
  · linarith [abs_le.mp near]
  · linarith [abs_le.mp nearx]
  · linarith [abs_le.mp nearx]
  have grid : 2^H*half ((H:ℤ)-Q) = 2^(max (H-24) (Q-150).toNat) := by
    rw [Erf.half_eq]
    have e : H + (-126-((H:ℤ)-Q)).toNat = max (H-24) (Q-150).toNat + 24 := by omega
    rw [mul_div_assoc', ← pow_add, e, pow_add]
    field_simp
  have f := far z hz
  rw [← grid, show (2:ℝ)^H*w - z*(2^H*half ((H:ℤ)-Q)) = 2^H*(w - z*half ((H:ℤ)-Q)) by ring, abs_mul, abs_of_pos PH,
    show (need:ℝ)/2^60*(2^H*w) = 2^H*(need/2^60*w) by ring] at f
  have f := lt_of_mul_lt_mul_left f PH.le
  generalize (z:ℝ)*half ((H:ℤ)-Q) = m at *
  have near := abs_le.mp near
  have nearx := abs_le.mp nearx
  rcases lt_abs.mp f with c | c
  · exact .inl ⟨by linarith [near.1], by linarith [nearx.1]⟩
  · exact .inr (.inl ⟨by linarith [near.2], by linarith [nearx.2]⟩)

end AsIfReal.Tgamma
