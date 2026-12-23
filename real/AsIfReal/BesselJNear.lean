import AsIfReal.BesselJ
import AsIfReal.BesselJSame
import AsIfReal.BesselJAmp
import AsIfReal.LogTools
import AsIf.MathCore.BesselJNear

/-!
The range below 8 for `j0f`, `j1f`, `y0f` and `y1f`, for the checks of `AsIf/MathCore/BesselJNear.lean`. The theorem `zone_rounds`
turns the checks of one zone of inputs and an error bound of the code into correct rounding.
-/

namespace AsIfReal.BesselJ
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIfReal.Erf AsIfReal.BesselI
open AsIf.Alg hiding chain pointsOk
open _root_.AsIfReal.Softsign
open _root_.AsIf.Softsign hiding between pointsOk
open AsIf.Poly (scale)
open AsIf.Sweep (forceNat_eq)
open AsIf.Cell (moveI_eq forceInts_eq)
open AsIf.Arc (lineFrom evalI_eq)
open AsIf.BesselJ.Run (IsD sameR)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The exact functions -/

theorem ev_alt (s : ℤ) (l : List ℤ) (x : ℝ) : ev (alt s l) x = s*ev l (-x) := by
  induction l generalizing s with
  | nil => simp [alt, ev]
  | cons a l ih => simp only [alt, ev, ih]; push_cast; ring

/-- **The power series as an integer polynomial**, for `x = 8*v`. -/
theorem jList_near {n : ℕ} (hn : n ≤ 1) {v : ℝ} (hv : |v| ≤ 1) : |ev (jList n) v/2^130 - besselJ n (8*v)| ≤ 1/2^121 := by
  have w1 : |(-(v^2))| ≤ 1 := by rw [abs_neg, abs_of_nonneg (sq_nonneg v)]; exact (sq_le_one_iff_abs_le_one v).mpr hv
  have h := besList_near hn w1
  rw [besselJ_eq, show -((8*v)^2/4) = 16*(-(v^2)) by ring]
  interval_cases n
  · rw [show jList 0 = even (alt 1 (besList 0)) from rfl, ev_even, ev_alt, pow_zero, one_mul, Int.cast_one, one_mul]
    exact h.trans (by norm_num)
  · rw [show jList 1 = 0 :: even (alt 1 (scale 4 (besList 1))) from rfl, ev, ev_even, ev_alt, ev_scale]
    push_cast
    rw [show (0 + v*(1*(4*ev (besList 1) (-(v^2)))))/2^130 - (8*v/2)^1*BesselI.F 1 (16*(-(v^2))) =
      4*v*(ev (besList 1) (-(v^2))/2^130 - BesselI.F 1 (16*(-(v^2)))) by ring, abs_mul]
    have : |4*v| ≤ 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
    calc _ ≤ 4*((1:ℝ)/2^124) := mul_le_mul this h (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num

/-- The polynomial `D` is the function `f`. -/
structure Near (D : Local) (f : ℝ → ℝ) : Prop where
  low : 130 ≤ D.U
  top : D.E ≤ 30
  len : D.L.length ≤ 2^10
  near : ∀ x : ℝ, |2^D.s*x - D.c| ≤ 2^D.b → |ev D.L ((2^D.s*x - D.c)/2^D.b)/2^D.U - f x/2^D.E| ≤ 1/2^121

theorem jLocal_near {n : ℕ} (hn : n ≤ 1) : Near (jLocal n) (besselJ n) where
  low := show 130 ≤ 130 from le_rfl
  top := show 0 ≤ 30 by norm_num
  len := by interval_cases n <;> decide +kernel
  near x hx := by
    have hx : |2^4*x - ((0:ℕ):ℝ)| ≤ 2^7 := hx
    have h := jList_near hn (v := (2^4*x - ((0:ℕ):ℝ))/2^7) (by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^7), div_le_one (by positivity)]; exact hx)
    rw [show 8*((2^4*x - ((0:ℕ):ℝ))/2^7) = x by push_cast; ring] at h
    change |ev (jList n) ((2^4*x - ((0:ℕ):ℝ))/2^7)/2^130 - besselJ n x/2^0| ≤ 1/2^121
    rwa [pow_zero, div_one]

/-- The sign of a zone. -/
noncomputable def sg (neg : Bool) : ℝ := cond neg (-1) 1

theorem ev_sign (neg : Bool) (l : List ℤ) (x : ℝ) : ev (signL neg l) x = sg neg*ev l x := by
  cases neg
  · simp [signL, sg]
  · simp only [signL, sg, Bool.cond_true, ev_scale]; push_cast; ring

theorem sg_abs (neg : Bool) (x : ℝ) : |sg neg*x| = |x| := by cases neg <;> simp [sg]

theorem scale_length (a : ℤ) (l : List ℤ) : (scale a l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scale, ih]

theorem sign_length (neg : Bool) (l : List ℤ) : (signL neg l).length = l.length := by
  cases neg
  · rfl
  · exact scale_length _ _

/-- The argument of `D.L`. -/
noncomputable def spot (D : Local) (x : ℝ) : ℝ := (2^D.s*x - D.c)/2^D.b

theorem line_eq (D : Local) (neg : Bool) {g : ℕ} (hg : D.s ≤ g) (m : ℕ) :
    ev (D.line neg g) (((m:ℤ) - ((D.start g : ℕ) : ℤ) : ℤ) : ℝ)/2^(D.unit g) = sg neg*(ev D.L (spot D ((m:ℝ)/2^g))/2^D.U) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hg
  have pl : D.place (D.s+h) = h+D.b := by unfold Local.place; omega
  unfold Local.line Local.unit Local.start
  rw [ev_line _ _ _ _ (by rw [sign_length]; omega), ev_sign, pl, show D.s+h-D.s = h by omega, pow_add 2 D.U]
  have e : (((m:ℤ) - ((D.c*2^h : ℕ) : ℤ) : ℤ) : ℝ)/2^(h+D.b) = spot D ((m:ℝ)/2^(D.s+h)) := by
    unfold spot
    push_cast
    rw [pow_add, pow_add]; field_simp
  rw [e]
  have p : (0:ℝ) < 2^((h+D.b)*(D.L.length-1)) := by positivity
  generalize (2:ℝ)^((h+D.b)*(D.L.length-1)) = K at *
  field_simp

/-! ### Polynomials on an interval -/

theorem ev_wide (w k : ℕ) (l : List ℤ) (x : ℝ) : ev (wide w k l) x = k*ev l (w*x) := by
  induction l generalizing k with
  | nil => simp [wide, ev]
  | cons a l ih => simp only [wide, ev, ih]; push_cast; ring

theorem wide_length (w k : ℕ) (l : List ℤ) : (wide w k l).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [wide, ih]

theorem span_near (q : ℕ) (c : ℤ) (w : ℕ) (l : List ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (span q c w l) t - ev l ((c + w*t)/2^q)| ≤ l.length := by
  have h := ev_floor (M := 2^(q*(l.length-1))) (by positivity) (wide w 1 (Sweep.move c (lineFrom q (l.length-1) l))) ht
  rw [ev_wide, ev_move, ev_line _ _ _ _ (by omega), wide_length, Sweep.move_length, line_length] at h
  push_cast at h
  rw [one_mul, mul_div_cancel_left₀ _ (by positivity), add_comm ((w:ℝ)*t)] at h
  exact h

theorem pos_sound {q : ℕ} {c : ℤ} {w : ℕ} {l : List ℤ} (h : posF q c w l = true) {t : ℝ} (ht : |t| ≤ 1) :
    0 ≤ ev l ((c + w*t)/2^q) := by
  rw [posF, spanF_eq, forceInts_eq] at h
  have b := below_sound h ht
  have s := (abs_le.mp (span_near q c w l ht)).2
  rw [ev_lower, show ev [] t = 0 from rfl, abs_zero] at b
  linarith

theorem ev_cont (l : List ℤ) (I : Set ℝ) : ContinuousOn (ev l) I :=
  (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_ev l x).continuousAt).continuousOn

theorem ev_diff (l : List ℤ) (I : Set ℝ) : DifferentiableOn ℝ (ev l) I := fun x _ => (hasDerivAt_ev l x).differentiableAt.differentiableWithinAt

theorem ev_deriv (l : List ℤ) : deriv (ev l) = ev (der l) := funext fun x => (hasDerivAt_ev l x).deriv

/-- The interval of `arcOk`. -/
noncomputable def arc (q : ℕ) (c : ℤ) (w : ℕ) : Set ℝ := Icc (((c:ℝ) - w)/2^q) (((c:ℝ) + w)/2^q)

theorem arc_mem {q : ℕ} {c : ℤ} {w : ℕ} (w0 : 0 < w) {v : ℝ} (hv : v ∈ arc q c w) : ∃ t : ℝ, |t| ≤ 1 ∧ v = (c + w*t)/2^q := by
  have w0 : (0:ℝ) < w := by exact_mod_cast w0
  have P : (0:ℝ) < 2^q := by positivity
  obtain ⟨a, b⟩ := hv
  rw [div_le_iff₀ P] at a
  rw [le_div_iff₀ P] at b
  refine ⟨(v*2^q - c)/w, ?_, by field_simp; ring⟩
  rw [abs_le, le_div_iff₀ w0, div_le_iff₀ w0]
  constructor <;> linarith

theorem arc_shape {U cap q : ℕ} {c : ℤ} {w : ℕ} {l : List ℤ} (w0 : 0 < w) (h : arcOk U cap q c w l = true) :
    (MonotoneOn (ev l) (arc q c w) ∨ AntitoneOn (ev l) (arc q c w)) ∨
    (cap ≠ 0 ∧ ConcaveOn ℝ (arc q c w) (ev l) ∧ ∀ v ∈ arc q c w, ev l v ≤ 2^(U+1-cap) - 2^(U-110) + l.length) := by
  have conv : Convex ℝ (arc q c w) := convex_Icc _ _
  have ins : interior (arc q c w) ⊆ arc q c w := interior_subset
  rw [arcOk, forceInts_eq] at h
  by_cases z : cap = 0
  · left
    subst z
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, Bool.or_eq_true, forceInts_eq] at h
    rcases h with h | h
    · refine .inl (monotoneOn_of_deriv_nonneg conv (ev_cont _ _) (ev_diff _ _) fun v hv => ?_)
      obtain ⟨t, ht, rfl⟩ := arc_mem w0 (ins hv)
      rw [ev_deriv]; exact pos_sound h ht
    · refine .inr (antitoneOn_of_deriv_nonpos conv (ev_cont _ _) (ev_diff _ _) fun v hv => ?_)
      obtain ⟨t, ht, rfl⟩ := arc_mem w0 (ins hv)
      have := pos_sound h ht
      rw [ev_scale] at this
      rw [ev_deriv]; push_cast at this; linarith
  · right
    rw [show Nat.beq cap 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact z, Bool.cond_false, Bool.and_eq_true, forceInts_eq,
      spanF_eq] at h
    refine ⟨z, concaveOn_of_deriv2_nonpos conv (ev_cont _ _) (ev_diff _ _) (by rw [ev_deriv]; exact ev_diff _ _) fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := arc_mem w0 (ins hv)
      have := pos_sound h.1 ht
      rw [ev_scale] at this
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, ev_deriv, ev_deriv]; push_cast at this; linarith
    · obtain ⟨t, ht, rfl⟩ := arc_mem w0 hv
      have b := (abs_le.mp (below_sound h.2 ht)).2
      have s := (abs_le.mp (span_near q c w l ht)).1
      simp only [ev] at b
      push_cast at b
      linarith

/-! ### Zones -/

/-- The polynomial of a zone. -/
noncomputable def zonePoly (D : Local) (z : Zone) (i : ℕ) : ℝ := sg z.neg*ev D.L (spot D ((i:ℝ)/2^z.g))

theorem shape_sound {D : Local} {z : Zone} (g4 : D.s ≤ z.g) (w0 : z.lo < z.hi) (h : shapeOk D z = true) :
    (∀ i, z.lo ≤ i → i ≤ z.hi → |2^D.s*((i:ℝ)/2^z.g) - D.c| ≤ 2^D.b) ∧
    ∀ a i b, z.lo ≤ a → a ≤ i → i ≤ b → b ≤ z.hi → (zonePoly D z a ≤ zonePoly D z i ∨ zonePoly D z b ≤ zonePoly D z i) ∧
      (zonePoly D z i ≤ zonePoly D z a ∨ zonePoly D z i ≤ zonePoly D z b ∨
        (z.cap ≠ 0 ∧ zonePoly D z i ≤ 2^(D.U+1-z.cap) - 2^(D.U-110) + D.L.length)) := by
  simp only [shapeOk, forceInts_eq, forceNat_eq, forceInt_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨size, h⟩ := h
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = ((z.lo+z.hi : ℕ) : ℤ) - ((2*D.start z.g : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hc] at h size
  have wr : ((z.hi-z.lo : ℕ) : ℝ) = z.hi - z.lo := Nat.cast_sub w0.le
  have cr : (c:ℝ) = z.lo + z.hi - 2*(D.start z.g : ℕ) := by rw [hc]; push_cast; ring
  -- The arguments in the units of the check.
  have at' (i : ℕ) : spot D ((i:ℝ)/2^z.g) = (2*i - 2*(D.start z.g : ℕ))/2^(D.place z.g+1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le g4
    unfold spot Local.start Local.place
    rw [hk, show D.s+k-D.s = k by omega, show D.s+k+D.b-D.s = k+D.b by omega]
    push_cast
    rw [pow_succ, pow_add, pow_add]; field_simp
  have P : (0:ℝ) < 2^(D.place z.g+1) := by positivity
  have mem (i : ℕ) (h1 : z.lo ≤ i) (h2 : i ≤ z.hi) : spot D ((i:ℝ)/2^z.g) ∈ arc (D.place z.g+1) c (z.hi-z.lo) := by
    have h1 : (z.lo:ℝ) ≤ i := by exact_mod_cast h1
    have h2 : (i:ℝ) ≤ z.hi := by exact_mod_cast h2
    rw [at', arc, wr, cr]
    constructor <;> apply div_le_div_of_nonneg_right _ P.le <;> linarith
  have mono (i j : ℕ) (h : i ≤ j) : spot D ((i:ℝ)/2^z.g) ≤ spot D ((j:ℝ)/2^z.g) := by
    have h : (i:ℝ) ≤ j := by exact_mod_cast h
    rw [at', at']; apply div_le_div_of_nonneg_right _ P.le; linarith
  refine ⟨fun i h1 h2 => ?_, fun a i b ha h1 h2 hb => ?_⟩
  · obtain ⟨t, ht, e⟩ := arc_mem (by omega) (mem i h1 h2)
    have B : (0:ℝ) < 2^D.b := by positivity
    have size : |(c:ℝ)| + ((z.hi-z.lo : ℕ) : ℝ) ≤ 2^(D.place z.g+1) := by rw [abs_int]; exact_mod_cast size
    have k : |spot D ((i:ℝ)/2^z.g)| ≤ 1 := by
      rw [e, abs_div, abs_of_pos P, div_le_one P]
      refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) size)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) ht
    unfold spot at k
    rwa [abs_div, abs_of_pos B, div_le_one B] at k
  · have ma := mem a ha (by omega)
    have mi := mem i (by omega) (by omega)
    have mb := mem b (by omega) hb
    have ai := mono a i h1
    have ib := mono i b h2
    have e (j : ℕ) : zonePoly D z j = ev (signL z.neg D.L) (spot D ((j:ℝ)/2^z.g)) := (ev_sign _ _ _).symm
    rw [e, e, e]
    rcases arc_shape (by omega) h with (M | M) | ⟨c0, C, top⟩
    · exact ⟨.inl (M ma mi ai), .inr (.inl (M mi mb ib))⟩
    · exact ⟨.inr (M mi mb ib), .inl (M ma mi ai)⟩
    · refine ⟨min_le_iff.mp (C.min_le_of_mem_Icc ma mb ⟨ai, ib⟩), .inr (.inr ⟨c0, ?_⟩)⟩
      have := top _ mi
      rwa [sign_length] at this

theorem chain_le {l : List Piece} {a z : ℕ} (h : chain z l a = true) : a ≤ z := by
  induction l generalizing a with
  | nil => exact (Nat.beq_eq.mp h).le
  | cons u l ih =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at h
    have := ih h.2; omega

theorem chain_in {l : List Piece} {a z : ℕ} (h : chain z l a = true) {u : Piece} (hu : u ∈ l) :
    a ≤ u.band.lo ∧ u.band.lo+u.band.n ≤ z := by
  induction l generalizing a with
  | nil => cases hu
  | cons v l ih =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · have := chain_le h.2; omega
    · have := ih h.2 hu; omega

/-- The value nearest to `y` that is within `ε` of `x`. -/
noncomputable def clamp (x ε y : ℝ) : ℝ := max (x-ε) (min (x+ε) y)

theorem clamp_near {x ε y : ℝ} (e0 : 0 ≤ ε) : |x - clamp x ε y| ≤ ε := by
  unfold clamp
  rw [abs_le]
  constructor
  · have : max (x-ε) (min (x+ε) y) ≤ x+ε := max_le (by linarith) (min_le_left _ _)
    linarith
  · have := le_max_left (x-ε) (min (x+ε) y); linarith

theorem clamp_self {x ε y : ℝ} (h : |x - y| ≤ ε) : clamp x ε y = y := by
  obtain ⟨a, b⟩ := abs_le.mp h
  unfold clamp
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem clamp_le {x x' ε y : ℝ} (h : |x - y| ≤ ε) (le : x' ≤ x) : clamp x' ε y ≤ y := by
  have := (abs_le.mp h).2
  exact max_le (by linarith) (min_le_right _ _)

theorem le_clamp {x x' ε y : ℝ} (h : |x - y| ≤ ε) (le : x ≤ x') : y ≤ clamp x' ε y := by
  have := (abs_le.mp h).1
  exact le_max_of_le_right (le_min (by linarith) le_rfl)

/-- A piece keeps its polynomial above `2^-j` at both ends. -/
theorem piece_low {L : List ℤ} {U need : ℕ} {o E : ℤ} {u : Piece} (ok : u.ok L U o E need = true) :
    (1-1/2^28)/2^u.j ≤ ev L ((u.band.lo:ℤ)-o : ℤ)/2^U ∧ (1-1/2^28)/2^u.j ≤ ev L ((u.band.last:ℤ)-o : ℤ)/2^U ∧
    (need:ℝ)/2^(60+u.g) ≤ 1/2^28/2^u.j ∧ 0 < u.band.n := by
  simp only [Piece.ok, evalI_eq, between, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, j28⟩, n0⟩, -⟩, small⟩, a1, -⟩, b1, -⟩, -⟩ := ok
  have low {a : ℤ} (h : (2^28-1)*((2^(U-u.j-28) : ℕ) : ℤ) ≤ a) : (1-1/2^28)/2^u.j ≤ (a:ℝ)/2^U := by
    have h : ((2:ℝ)^28-1)*2^(U-u.j-28) ≤ a := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by positivity))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le j28
    rw [show u.j+28+d-u.j-28 = d by omega, pow_add, pow_add]
    ring
  rw [ev_int, ev_int]
  refine ⟨low a1, low b1, ?_, n0⟩
  have : (need:ℝ)*2^(u.j+28) ≤ 2^(60+u.g) := by exact_mod_cast small
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, Nat.add_comm 28]
  exact this

theorem dist_le {lo m last c : ℕ} (h1 : lo ≤ m) (h2 : m ≤ last) : BesselJ.dist m c ≤ Nat.max (BesselJ.dist lo c) (BesselJ.dist last c) := by
  have a : BesselJ.dist lo c ≤ Nat.max (BesselJ.dist lo c) (BesselJ.dist last c) := Nat.le_max_left _ _
  have b : BesselJ.dist last c ≤ Nat.max (BesselJ.dist lo c) (BesselJ.dist last c) := Nat.le_max_right _ _
  generalize Nat.max (BesselJ.dist lo c) (BesselJ.dist last c) = M at *
  unfold BesselJ.dist at *; omega

/-- The distance of an input from the zero `z/2^149`. -/
theorem zero_dist {g z m : ℕ} (hg : g ≤ 149) : |(m:ℝ)/2^g - (z:ℝ)/2^149| ≤ (((BesselJ.dist m (z/2^(149-g)) : ℕ) : ℝ) + 1)/2^g := by
  have P : (0:ℝ) < 2^g := by positivity
  have Q : 0 < 2^(149-g) := by positivity
  have d1 := Nat.div_mul_le_self z (2^(149-g))
  have d2 := Nat.lt_div_mul_add (a := z) Q
  generalize z/2^(149-g) = c at *
  have d1 : (c:ℝ)*2^(149-g) ≤ z := by exact_mod_cast d1
  have d2 : (z:ℝ) < c*2^(149-g) + 2^(149-g) := by exact_mod_cast d2
  have e : (z:ℝ)/2^149 = z/2^(149-g)/2^g := by rw [div_div, ← pow_add]; congr 2; omega
  have Q : (0:ℝ) < 2^(149-g) := by positivity
  have l1 : (c:ℝ) ≤ z/2^(149-g) := by rw [le_div_iff₀ Q]; exact d1
  have l2 : (z:ℝ)/2^(149-g) ≤ c+1 := by rw [div_le_iff₀ Q]; linarith
  rw [e, ← sub_div, abs_div, abs_of_pos P]
  apply div_le_div_of_nonneg_right _ P.le
  generalize (z:ℝ)/2^(149-g) = y at *
  have : |(m:ℝ) - c| ≤ (BesselJ.dist m c : ℕ) := by
    unfold BesselJ.dist
    rcases Nat.le_total m c with h | h
    · have h' : (m:ℝ) ≤ c := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith), Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h]; linarith
    · have h' : (c:ℝ) ≤ m := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith), Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h]
  rw [abs_le] at *
  constructor <;> linarith

theorem isD_real {V : DF} {s t : ℤ} (h : IsD V s t) : finite V.hi ∧ finite V.lo ∧ dv V = ((s+t : ℤ) : ℝ)/2^149 := by
  refine ⟨h.hi.fin, h.lo.fin, ?_⟩
  rw [dv_val, h.hi.eq, h.lo.eq]

/-- A floor of `2^100` times the function, from its polynomial. -/
theorem point_near {D : Local} {f : ℝ → ℝ} (N : Near D f) {g m : ℕ} (g4 : D.s ≤ g) (range : |2^D.s*((m:ℝ)/2^g) - D.c| ≤ 2^D.b) :
    |f ((m:ℝ)/2^g) - ((Poly.eval (D.line false g) ((m:ℤ) - ((D.start g : ℕ) : ℤ)) >>> (D.unit g - 100 - D.E) : ℤ) : ℝ)/2^100| ≤ 1/2^66 := by
  have low := N.low
  have top := N.top
  have fl := floor_near (Poly.eval (D.line false g) ((m:ℤ) - ((D.start g : ℕ) : ℤ))) (M := 2^(D.unit g - 100 - D.E)) (by positivity)
  rw [← ev_int] at fl
  have un : D.unit g = (D.unit g - 100 - D.E) + (100 + D.E) := by unfold Local.unit; omega
  have le := line_eq D false g4 m
  rw [un, pow_add, ← div_div] at le
  push_cast at fl le
  have p := N.near _ range
  change |ev D.L (spot D ((m:ℝ)/2^g))/2^D.U - _| ≤ _ at p
  rw [show sg false = 1 from rfl, one_mul] at le
  rw [← le] at p
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  generalize ev (D.line false g) ((m:ℝ) - (D.start g : ℕ))/2^(D.unit g - 100 - D.E) = X at *
  generalize (((Poly.eval (D.line false g) ((m:ℤ) - ((D.start g : ℕ) : ℤ))/2^(D.unit g - 100 - D.E) : ℤ)) : ℝ) = Y at *
  generalize f ((m:ℝ)/2^g) = y at *
  have E0 : (0:ℝ) < 2^D.E := by positivity
  have E1 : (2:ℝ)^D.E ≤ 2^30 := pow_le_pow_right₀ (by norm_num) top
  have h1 : |Y/2^100 - X/2^100| ≤ 1/2^100 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^100)]
    exact div_le_div_of_nonneg_right fl (by positivity)
  have h2 : |X/2^100 - y| ≤ 1/2^91 := by
    rw [show X/2^100 - y = 2^D.E*(X/2^(100+D.E) - y/2^D.E) by rw [pow_add]; field_simp, abs_mul, abs_of_pos E0]
    calc _ ≤ (2:ℝ)^30*(1/2^121) := mul_le_mul E1 p (abs_nonneg _) (by positivity)
      _ = _ := by norm_num
  have t := abs_sub_le (Y/2^100) (X/2^100) y
  rw [abs_sub_comm]
  norm_num [-abs_nonneg] at *; linarith

/-- **A zone.** The checks hold, and the code is within the error of its segment. -/
theorem zone_rounds {D : Local} {S : Seg} {run : W → (ℤ → Bool) → Bool} {hard : List (List W)} {z : Zone} {l : List Piece}
    (O : ZoneOk D S run hard z l) {f : ℝ → ℝ} (N : Near D f) {V : DF} (o1 : finite V.hi) (o2 : finite V.lo) {m : ℕ} (m1 : z.lo ≤ m) (m2 : m < z.hi)
    (_ : 1 ≤ S.a) (near : |dv V - f ((m:ℝ)/2^z.g)| ≤ (((S.a:ℝ)-1)/2^60 + S.b*|(m:ℝ)/2^z.g - (S.z:ℝ)/2^149|/2^48)*2^D.E)
    (code : ∀ k, run (AsIf.BesselI.wordOf z.g m) k = true → ∃ s t, IsD V s t ∧ k (s+t) = true)
    (tab : ∀ l ∈ hard, l.getD 0 0 ≠ AsIf.BesselI.wordOf z.g m) : Rounds (f ((m:ℝ)/2^z.g)) (fadd V.hi V.lo) := by
  obtain ⟨size, shape, cover, slice, points⟩ := O
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at size
  obtain ⟨⟨⟨g4, g149⟩, w0⟩, cap⟩ := size
  obtain ⟨range, shape⟩ := shape_sound g4 w0 shape
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨u1, u2⟩ := chain_in cover hu
  have low := N.low
  -- The polynomial is the function.
  have poly (i : ℕ) (h1 : z.lo ≤ i) (h2 : i ≤ z.hi) : |zonePoly D z i/2^D.U - sg z.neg*(f ((i:ℝ)/2^z.g)/2^D.E)| ≤ 1/2^121 := by
    unfold zonePoly
    rw [mul_div_assoc, ← mul_sub, sg_abs]
    exact N.near _ (range i h1 h2)
  by_cases skip : m ∈ u.band.skip
  · simp only [pointsOk, Local.lineF_eq, forceNat_eq, forceInt_eq, List.all_eq_true, Bool.or_eq_true, forceWord_eq, List.any_eq_true,
      beq_iff_eq, evalI_eq] at points
    rcases points u hu m skip with h | h | h
    · exact absurd (Nat.ble_eq.mp h) (by omega)
    · obtain ⟨r, hr, e⟩ := h; exact absurd e (tab r hr)
    obtain ⟨s, t, d, k⟩ := code _ h
    obtain ⟨-, -, e⟩ := isD_real d
    obtain ⟨big, -, R⟩ := sameR_sound k
    have ne : real V.hi + real V.lo ≠ 0 := by
      change dv V ≠ 0
      rw [e]
      have : s+t ≠ 0 := by intro c; rw [c] at big; simp at big
      have : ((s+t : ℤ) : ℝ) ≠ 0 := by exact_mod_cast this
      positivity
    have sum := nearest_sum o1 o2 ne
    change Rounds (dv V) _ at sum
    rw [e] at sum
    have := R (y := f ((m:ℝ)/2^z.g)) (k := 0) (by norm_num) (point_near N g4 (range m m1 m2.le)) (by rw [pow_zero, div_one]; exact sum)
    rwa [pow_zero, div_one] at this
  · simp only [sliceOk, Local.lineF_eq, forceNat_eq, forceInt_eq, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at slice
    obtain ⟨⟨ug, uj⟩, ok⟩ := slice u hu
    obtain ⟨lo1, lo2, small, n0⟩ := piece_low ok
    have line (i : ℕ) : ev (D.line z.neg z.g) (((i:ℤ) - ((D.start z.g : ℕ) : ℤ) : ℤ) : ℝ)/2^(D.unit z.g) = zonePoly D z i/2^D.U := by
      rw [line_eq D z.neg g4 i, zonePoly, mul_div_assoc]
    rw [line] at lo1 lo2
    have last : u.band.last = u.band.lo+u.band.n-1 := rfl
    have PE : (0:ℝ) < 2^D.E := by positivity
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun i => zonePoly D z i/2^D.U := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = sg z.neg*(f ((m:ℝ)/2^z.g)/2^D.E) := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = sg z.neg*(dv V/2^D.E) := ⟨_, rfl⟩
    have Gm : |G m - v| ≤ 1/2^121 := by rw [hG, hv]; exact poly m m1 m2.le
    have PU : (0:ℝ) < 2^D.U := by positivity
    have PJ : (0:ℝ) < 2^u.j := by positivity
    obtain ⟨least, most⟩ := shape u.band.lo m u.band.last u1 ul (by omega) (by omega)
    have least : G u.band.lo ≤ G m ∨ G u.band.last ≤ G m := by
      rw [hG]; exact least.imp (fun h => div_le_div_of_nonneg_right h PU.le) fun h => div_le_div_of_nonneg_right h PU.le
    -- The errors.
    obtain ⟨e2, he2⟩ : ∃ e2, e2 = ((S.a:ℝ)-1)/2^60 + S.b*|(m:ℝ)/2^z.g - (S.z:ℝ)/2^149|/2^48 := ⟨_, rfl⟩
    have hV : |X - v| ≤ e2 := by
      rw [hX, hv, ← mul_sub, sg_abs, ← sub_div, abs_div, abs_of_pos PE, div_le_iff₀ PE, he2]; exact near
    have room : (1:ℝ)/2^121 + e2 ≤ (S.need z.g (S.z/2^(149-z.g)) u.band : ℕ)/2^(60+u.g) := by
      have d := zero_dist (g := z.g) (z := S.z) (m := m) (by omega)
      have d' : ((BesselJ.dist m (S.z/2^(149-z.g)) : ℕ) : ℝ) ≤ (Nat.max (BesselJ.dist u.band.lo (S.z/2^(149-z.g))) (BesselJ.dist u.band.last (S.z/2^(149-z.g))) : ℕ) := by
        exact_mod_cast dist_le ul (by omega)
      rw [ug, he2, Seg.need]
      generalize Nat.max (BesselJ.dist u.band.lo (S.z/2^(149-z.g))) (BesselJ.dist u.band.last (S.z/2^(149-z.g))) = M at *
      generalize |(m:ℝ)/2^z.g - (S.z:ℝ)/2^149| = Y at *
      have P : (0:ℝ) < 2^z.g := by positivity
      have X1 : Y ≤ ((M:ℝ)+1)/2^z.g := d.trans (div_le_div_of_nonneg_right (by linarith) P.le)
      have b0 : (0:ℝ) ≤ S.b := Nat.cast_nonneg _
      have : ((S.a*2^z.g + S.b*2^12*(M+1) : ℕ) : ℝ)/2^(60+z.g) = S.a/2^60 + S.b*(((M:ℝ)+1)/2^z.g)/2^48 := by
        push_cast; rw [pow_add]; field_simp; ring
      rw [this]
      have k : S.b*Y/2^48 ≤ S.b*(((M:ℝ)+1)/2^z.g)/2^48 := by gcongr
      have : (1:ℝ)/2^121 ≤ 1/2^60 := by norm_num
      have : ((S.a:ℝ)-1)/2^60 = S.a/2^60 - 1/2^60 := by ring
      linarith
    have e20 : 0 ≤ e2 := (abs_nonneg _).trans hV
    -- The function at the ends.
    have F (i : ℕ) : |G i - clamp (G i) (1/2^121) v| ≤ 1/2^121 := clamp_near (by positivity)
    have Fm : clamp (G m) (1/2^121) v = v := clamp_self Gm
    have least' : clamp (G u.band.lo) (1/2^121) v ≤ v ∨ clamp (G u.band.last) (1/2^121) v ≤ v :=
      least.imp (clamp_le Gm) (clamp_le Gm)
    have most' : v ≤ clamp (G u.band.lo) (1/2^121) v ∨ v ≤ clamp (G u.band.last) (1/2^121) v ∨ v*2^u.j ≤ 2 := by
      rcases most with h | h | ⟨c0, h⟩
      · exact .inl (le_clamp Gm (by rw [hG]; exact div_le_div_of_nonneg_right h PU.le))
      · exact .inr (.inl (le_clamp Gm (by rw [hG]; exact div_le_div_of_nonneg_right h PU.le)))
      · refine .inr (.inr ?_)
        have hj : u.j = z.cap := uj.resolve_left c0
        have len : (D.L.length : ℝ) ≤ 2^10 := by exact_mod_cast N.len
        have U110 : (2:ℝ)^D.U = 2^(D.U-110)*2^110 := by rw [← pow_add]; congr 1; omega
        have U1 : (2:ℝ)^11 ≤ 2^(D.U-110) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h1 : G m ≤ 2/2^u.j - 1/2^121 := by
          rw [hG, hj]
          change zonePoly D z m/2^D.U ≤ _
          rw [div_le_iff₀ PU, sub_mul, show (2:ℝ)/2^z.cap*2^D.U = 2^(D.U+1-z.cap) by
            rw [div_mul_eq_mul_div, div_eq_iff (by positivity), ← pow_add, show D.U+1-z.cap+z.cap = D.U+1 by omega]; ring]
          have e : (1:ℝ)/2^121*2^D.U = 2^(D.U-110)/2^11 := by rw [U110]; field_simp
          rw [e]
          generalize (2:ℝ)^(D.U-110) = K at *
          generalize (2:ℝ)^(D.U+1-z.cap) = K' at *
          linarith
        have h2 : v ≤ 2/2^u.j := by have := (abs_le.mp Gm).1; linarith
        rwa [le_div_iff₀ PJ] at h2
    have big : (1-1/2^26)/2^u.j ≤ v ∧ 0 < X := by
      have e1 : (1:ℝ)/2^121 + e2 ≤ 1/2^28*(1/2^u.j) := (room.trans small).trans (div_eq_mul_one_div _ _).le
      have j0 : (0:ℝ) < 1/2^u.j := by positivity
      have f1 := abs_le.mp (F u.band.lo)
      have f2 := abs_le.mp (F u.band.last)
      have f3 := abs_le.mp hV
      have g1 : (1-1/2^28)/2^u.j ≤ G u.band.lo := by rw [hG]; exact lo1
      have g2 : (1-1/2^28)/2^u.j ≤ G u.band.last := by rw [hG]; exact lo2
      rw [div_eq_mul_one_div] at g1 g2 ⊢
      generalize (1:ℝ)/2^u.j = J at *
      have : (0:ℝ) ≤ 1/2^121 := by positivity
      have vb : (1-1/2^27)*J ≤ v := by rcases least' with h | h <;> norm_num at * <;> linarith [f1.1, f1.2, f2.1, f2.2]
      constructor
      · norm_num [-abs_nonneg] at *; linarith
      · norm_num [-abs_nonneg] at *; linarith [f3.1]
    have eX : (2:ℝ)^D.E*X = sg z.neg*dv V := by rw [hX]; field_simp
    have ev' : (2:ℝ)^D.E*v = sg z.neg*f ((m:ℝ)/2^z.g) := by rw [hv]; field_simp
    have go {y : W} (n : Nearest (sg z.neg*dv V) y) : Nearest (sg z.neg*f ((m:ℝ)/2^z.g)) y := by
      have := piece_between ok (f := fun i => clamp (G i) (1/2^121) v) (e1 := 1/2^121) (e2 := e2) (fun i _ _ => by rw [line]; rw [hG]; exact clamp_near (by positivity))
        room ul uh skip (by rw [Fm]; exact least') (by rw [Fm]; exact most') (V := X) (by rw [Fm]; exact hV)
        (y := y) (by rw [zpow_natCast, eX]; exact n)
      rwa [zpow_natCast, Fm, ev'] at this
    have v0 : 0 < sg z.neg*f ((m:ℝ)/2^z.g) := by
      rw [← ev']; exact mul_pos PE (lt_of_lt_of_le (div_pos (by norm_num) PJ) big.1)
    have b0 : 0 < sg z.neg*dv V := by rw [← eX]; exact mul_pos PE big.2
    have ne : real V.hi + real V.lo ≠ 0 := fun c => by
      rw [show dv V = real V.hi + real V.lo from rfl, c, mul_zero] at b0
      exact lt_irrefl _ b0
    have sum := nearest_sum o1 o2 ne
    change Rounds (dv V) _ at sum
    rcases hn : z.neg with _ | _
    · rw [hn, show sg false = 1 from rfl, one_mul] at b0 v0
      rw [hn, show sg false = 1 from rfl, one_mul, one_mul] at go
      rcases sum with ⟨_, n⟩ | ⟨s, _⟩
      · exact .inl ⟨v0, go n⟩
      · exact absurd b0 (not_lt.mpr s.le)
    · rw [hn, show sg true = -1 from rfl, neg_one_mul] at b0 v0
      rw [hn, show sg true = -1 from rfl, neg_one_mul, neg_one_mul] at go
      rcases sum with ⟨s, _⟩ | ⟨_, h31, n⟩
      · linarith
      · exact .inr ⟨by linarith, h31, go n⟩

/-- **An input of the table.** -/
theorem entry_rounds {D : Local} {f : ℝ → ℝ} (N : Near D f) {g m : ℕ} {w : W} (g4 : D.s ≤ g) (range : |2^D.s*((m:ℝ)/2^g) - D.c| ≤ 2^D.b)
    (h : entryOk D g m w = true) : Rounds (f ((m:ℝ)/2^g)) w := by
  simp only [BesselJ.entryOk, Local.lineF_eq, forceNat_eq, forceInt_eq, Bool.and_eq_true, decide_eq_true_eq, evalI_eq] at h
  obtain ⟨fw, k⟩ := h
  obtain ⟨big, -, R⟩ := sameR_sound k
  have sum : Rounds (((val w : ℤ) : ℝ)/2^149/2^0) w := by
    rw [pow_zero, div_one]; exact AsIfReal.Log.rounds_exact fw (by intro c; rw [c] at big; simp at big)
  have := R (y := f ((m:ℝ)/2^g)) (by norm_num) (point_near N g4 range) sum
  rwa [pow_zero, div_one] at this

end AsIfReal.BesselJ
