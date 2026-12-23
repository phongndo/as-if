import AsIfReal.E1Cells
import AsIfReal.E1Inverse
import AsIf.MathCore.E1Walk

/-!
What the runs prove. Every input above 5/4 is listed with its result, or the function stays away from all rounding
midpoints there. For the inputs up to 5/4 the same holds for every midpoint of a run.
-/

namespace AsIfReal.E1
open AsIf AsIf.E1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Poly Real
open AsIfReal.Erf (ev)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

theorem ev_neg {l : List ℤ} {v : ℕ} (h : eval l (-1) = v) : ev l (-1) = v := by
  have := Erf.ev_int l (-1)
  rw [h] at this
  push_cast at this
  exact this

theorem ev_zero {l : List ℤ} {v : ℕ} (h : eval l 0 = v) : ev l 0 = v := by
  have := Erf.ev_int l 0
  rw [h] at this
  push_cast at this
  exact this

theorem ev_unit {l : List ℤ} {v : ℕ} (h : eval l 1 = v) : ev l 1 = v := by
  have := Erf.ev_int l 1
  rw [h] at this
  push_cast at this
  exact this

/-! ### Runs over inputs -/

/-- The function of a run. -/
noncomputable def fnOf : Kind → ℝ → ℝ
  | .up => E1
  | .lin _ => G

/-- The state at `b` is right. -/
def Good (kind : Kind) (U : ℕ) (b : ℝ) (f y κ : ℕ) : Prop :=
  match kind with
  | .up => Holds U b f y κ
  | .lin _ => |(y:ℝ) - 2^U*G b| ≤ κ

/-- An input of a run, `n*2^w/2^(g+r)`. -/
noncomputable def Run.at (u : Run) (n : ℕ) : ℝ := (n:ℝ)*2^u.P.w/2^(u.P.g+u.P.r)

/-- The claim of a run for the input number `n`. -/
def Settled (u : Run) (n : ℕ) : Prop :=
  (∃ w, (n, w) ∈ u.list ∧ Nearest (fnOf u.kind (Run.at u n)) (BitVec.ofNat 32 w)) ∨
  (n ∉ u.list.map Prod.fst ∧ Far u.P.T (fnOf u.kind (Run.at u n)))

theorem skip_listed (l : List (ℕ × ℕ)) : ∀ n ∈ l.map Prod.fst, ∃ w, (n, w) ∈ l := by
  intro n h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p.2, hp⟩

/-- The input number `X*2^r - 2^r + j` in the variable of its cell. -/
theorem cell_input {X r g w j : ℕ} (X1 : 1 ≤ X) :
    ((X:ℝ) + ((j:ℝ) - 2^r)/2^r)*2^w/2^g = ((X*2^r - 2^r + j : ℕ) : ℝ)*2^w/2^(g+r) := by
  have le : 2^r ≤ X*2^r := Nat.le_mul_of_pos_left _ X1
  have R0 : (0:ℝ) < 2^r := by positivity
  rw [Nat.cast_add, Nat.cast_sub le, pow_add]
  push_cast
  field_simp
  ring

theorem up_walk (u : Run) (hk : u.kind = .up) (g1 : 1 ≤ u.P.g) (w0 : u.P.w = 0) (T1 : u.P.T ≤ 2^24) {m : List ℕ}
    (hm : m = u.P.lanes) (i : ℕ) {X e f y κ : ℕ} {cuts : List ℕ}
    (hX : i < X) (h : u.P.up m u.list (u.list.map Prod.fst) (fun s => s.same u.b) i X e f y κ cuts = true)
    (s : Holds u.P.U (X/2^u.P.g) f y κ) :
    Holds u.P.U (u.b.X/2^u.P.g) u.b.f u.b.y u.b.κ ∧ ∀ n, (X-i)*2^u.P.r ≤ n → n < X*2^u.P.r → Settled u n := by
  induction i generalizing X e f y κ cuts with
  | zero =>
    have same := State.same_eq h
    rw [← same]
    exact ⟨s, fun n h1 h2 => absurd h1 (by rw [Nat.sub_zero]; omega)⟩
  | succ i ih =>
    obtain ⟨f1, y1, c, cuts', L, B, h⟩ := up_step hm h
    have X1 : 1 ≤ X := by omega
    have G0 : (0:ℝ) < 2^u.P.g := by positivity
    have cell {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) := up_cell g1 L s h1 h2
    have U0 : (0:ℝ) < 2^u.P.U := by positivity
    -- the state at the lower end
    have next : Holds u.P.U (((X-1 : ℕ) : ℝ)/2^u.P.g) f1 y1 (κ+2) := by
      have c := cell (t := -1) le_rfl (by norm_num)
      have e1 : ev (u.P.polyF X f) (-1) = f1 := ev_neg L.endF
      have e2 : ev (u.P.polyY X f y) (-1) = y1 := ev_neg L.endY
      rw [e1, e2] at c
      rw [Nat.cast_sub X1]
      unfold Holds
      push_cast at c ⊢
      exact c
    obtain ⟨r1, r2⟩ := ih (X := X-1) (by omega) h next
    refine ⟨r1, fun n h1 h2 => ?_⟩
    by_cases low : n < (X-1)*2^u.P.r
    · exact r2 n (by rw [show X-1-i = X-(i+1) by omega]; exact h1) low
    -- this cell
    have cutX : (X-1)*2^u.P.r = X*2^u.P.r - 2^u.P.r := by rw [Nat.sub_mul, Nat.one_mul]
    have le : 2^u.P.r ≤ X*2^u.P.r := Nat.le_mul_of_pos_left _ X1
    obtain ⟨j, hj, rfl⟩ : ∃ j < 2^u.P.r, n = X*2^u.P.r - 2^u.P.r + j :=
      ⟨n - (X*2^u.P.r - 2^u.P.r), by omega, by omega⟩
    have y1e : ev (u.P.polyY X f y) (-1) = y1 := ev_neg L.endY
    have y0e : ev (u.P.polyY X f y) 0 = y := by unfold Par.polyY; simp [ev]
    have F := band_far B T1 X1 (skip_listed u.list) (V := fun t => E1 (((X:ℝ)+t)/2^u.P.g))
      (fun s t h1 h2 h3 => ?_) (fun t h1 h2 => ?_) y0e y1e hj
    · have e := cell_input (r := u.P.r) (g := u.P.g) (w := u.P.w) (j := j) X1
      rw [w0, pow_zero, mul_one, mul_one] at e
      simp only [e] at F
      have at' : Run.at u (X*2^u.P.r - 2^u.P.r + j) = ((X*2^u.P.r - 2^u.P.r + j : ℕ) : ℝ)/2^(u.P.g+u.P.r) := by
        unfold Run.at; rw [w0, pow_zero, mul_one]
      unfold Settled
      rw [hk, at']
      exact F
    · have X2 : (2:ℝ) ≤ X := by exact_mod_cast L.X2
      have a : 0 < ((X:ℝ)+s)/2^u.P.g := div_pos (by linarith) G0
      have b : ((X:ℝ)+s)/2^u.P.g ≤ ((X:ℝ)+t)/2^u.P.g := by gcongr
      rcases eq_or_lt_of_le b with e | l
      · rw [e]
      · exact (anti (show _ ∈ Set.Ioi (0:ℝ) from a) (show _ ∈ Set.Ioi (0:ℝ) from a.trans l) l).le
    · -- the error of the polynomial against the bound of the cell
      have c := (cell h1 h2).2
      have X2 : (2:ℝ) ≤ X := by exact_mod_cast L.X2
      have a : 0 < ((X:ℝ)+t)/2^u.P.g := div_pos (by linarith) G0
      have low : (((X:ℝ)+(-1))/2^u.P.g) ≤ ((X:ℝ)+t)/2^u.P.g := by gcongr
      have a1 : 0 < ((X:ℝ)+(-1))/2^u.P.g := div_pos (by linarith) G0
      have m1 : E1 (((X:ℝ)+t)/2^u.P.g) ≤ E1 (((X:ℝ)+(-1))/2^u.P.g) := by
        rcases eq_or_lt_of_le low with e | l
        · rw [e]
        · exact (anti (show _ ∈ Set.Ioi (0:ℝ) from a1) (show _ ∈ Set.Ioi (0:ℝ) from a) l).le
      have c1 := abs_le.mp (cell (t := -1) le_rfl (by norm_num)).2
      rw [y1e] at c1
      have κ1 : ((κ:ℝ)+2)/2^66 ≤ 1/2^25 := by
        have : (κ:ℝ) ≤ 2^40 := by exact_mod_cast L.κ1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc ((κ:ℝ)+2)*2^25 ≤ (2^40+2)*2^25 := by gcongr
          _ ≤ 1*2^66 := by norm_num
      have κ0 : (0:ℝ) ≤ ((κ:ℝ)+2)/2^66 := by positivity
      obtain ⟨q, hq⟩ : ∃ q, q = 2^u.P.U*E1 (((X:ℝ)+(-1))/2^u.P.g) := ⟨_, rfl⟩
      have q0 : 0 ≤ q := by rw [hq]; exact mul_nonneg U0.le (nonneg a1)
      rw [← hq] at c1
      have q1 : q ≤ 2*y1 := by
        have : ((κ:ℝ)+2)/2^66*q ≤ 1/2^25*q := mul_le_mul_of_nonneg_right κ1 q0
        norm_num at this c1 ⊢; linarith [c1.1]
      refine c.trans ?_
      calc ((κ:ℝ)+2)/2^66*(2^u.P.U*E1 (((X:ℝ)+t)/2^u.P.g)) ≤ ((κ:ℝ)+2)/2^66*q := by rw [hq]; gcongr
        _ ≤ ((κ:ℝ)+2)/2^66*(2*y1) := by gcongr
        _ = (((κ+2)*y1 : ℕ) : ℝ)/((2^65 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (((κ+2)*(y1+1) : ℕ) : ℝ)/((2^65 : ℕ) : ℝ) := by gcongr; omega
        _ ≤ (spread (κ+2) y1 : ℕ) := by
          unfold spread
          have := floor_gt ((κ+2)*(y1+1)) (show 0 < 2^65 by positivity)
          push_cast at this ⊢
          linarith

theorem lin_walk (u : Run) {back : Bool} (hk : u.kind = .lin back) (T1 : u.P.T ≤ 2^24) {m : List ℕ}
    (hm : m = u.P.lanes) (i : ℕ) {X e y β : ℕ} {cuts : List ℕ}
    (hX : i < X) (h : u.P.lin m back u.list (u.list.map Prod.fst) (fun s => s.same u.b) i X e y β cuts = true)
    (s : |(y:ℝ) - 2^u.P.U*G (X*2^u.P.w/2^u.P.g)| ≤ β) :
    |(u.b.y:ℝ) - 2^u.P.U*G (u.b.X*2^u.P.w/2^u.P.g)| ≤ u.b.κ ∧ ∀ n, (X-i)*2^u.P.r ≤ n → n < X*2^u.P.r → Settled u n := by
  induction i generalizing X e y β cuts with
  | zero =>
    have same := State.same_eq h
    rw [← same]
    exact ⟨s, fun n h1 h2 => absurd h1 (by rw [Nat.sub_zero]; omega)⟩
  | succ i ih =>
    obtain ⟨y0, y1, c, cuts', X2, e1, e0, B, h⟩ := lin_step hm h
    have X1 : 1 ≤ X := by omega
    have G0 : (0:ℝ) < 2^u.P.g := by positivity
    have W0 : (0:ℝ) < 2^u.P.w := by positivity
    have cell {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) := lin_cell (Y := u.P.polyG back X y) X2 s h1 h2
    have y1e : ev (u.P.polyG back X y) (-1) = y1 := ev_neg e1
    have y0e : ev (u.P.polyG back X y) 0 = y0 := ev_zero e0
    have next : |(y1:ℝ) - 2^u.P.U*G (((X-1 : ℕ) : ℝ)*2^u.P.w/2^u.P.g)| ≤ (u.P.nextG (u.P.polyG back X y) X y β : ℕ) := by
      have c := cell (t := -1) le_rfl (by norm_num)
      rw [y1e] at c
      rw [Nat.cast_sub X1]
      push_cast at c ⊢
      exact c
    obtain ⟨r1, r2⟩ := ih (X := X-1) (by omega) h next
    refine ⟨r1, fun n h1 h2 => ?_⟩
    by_cases low : n < (X-1)*2^u.P.r
    · exact r2 n (by rw [show X-1-i = X-(i+1) by omega]; exact h1) low
    have cutX : (X-1)*2^u.P.r = X*2^u.P.r - 2^u.P.r := by rw [Nat.sub_mul, Nat.one_mul]
    have le : 2^u.P.r ≤ X*2^u.P.r := Nat.le_mul_of_pos_left _ X1
    obtain ⟨j, hj, rfl⟩ : ∃ j < 2^u.P.r, n = X*2^u.P.r - 2^u.P.r + j :=
      ⟨n - (X*2^u.P.r - 2^u.P.r), by omega, by omega⟩
    have F := band_far B T1 X1 (skip_listed u.list) (V := fun t => G (((X:ℝ)+t)*2^u.P.w/2^u.P.g))
      (fun s t h1 h2 h3 => ?_) (fun t h1 h2 => cell h1 h2) y0e y1e hj
    · simp only [cell_input (r := u.P.r) (g := u.P.g) (w := u.P.w) (j := j) X1] at F
      unfold Settled
      rw [hk]
      exact F
    · have X2 : (2:ℝ) ≤ X := by exact_mod_cast X2
      have a : 0 < ((X:ℝ)+s)*2^u.P.w/2^u.P.g := div_pos (mul_pos (by linarith) W0) G0
      have b : ((X:ℝ)+s)*2^u.P.w/2^u.P.g ≤ ((X:ℝ)+t)*2^u.P.w/2^u.P.g := by gcongr
      rcases eq_or_lt_of_le b with e | l
      · rw [e]
      · exact (anti_G (show _ ∈ Set.Ioi (0:ℝ) from a) (show _ ∈ Set.Ioi (0:ℝ) from a.trans l) l).le

/-- The state at the upper end, and the one at the lower end. -/
def Run.starts (u : Run) : Prop := Good u.kind u.P.U (u.a.X*2^u.P.w/2^u.P.g) u.a.f u.a.y u.a.κ
def Run.ends (u : Run) : Prop := Good u.kind u.P.U (u.b.X*2^u.P.w/2^u.P.g) u.b.f u.b.y u.b.κ

/-- **A run.** -/
theorem run_sound {u : Run} (ok : u.ok = true) (w0 : u.kind = .up → u.P.w = 0) (h : u.sweep = true) (s : Run.starts u) :
    Run.ends u ∧ ∀ n, u.b.X*2^u.P.r ≤ n → n < u.a.X*2^u.P.r → Settled u n := by
  simp only [Run.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at ok
  obtain ⟨g1, T1, n1, nX, -, -⟩ := ok
  unfold Run.sweep at h
  rw [Cell.powers_eq] at h
  have hm : Cell.spec (Cell.wide u.P.r u.P.t u.P.d) (2^u.P.r) 0 u.P.d = u.P.lanes := rfl
  have eX : u.a.X - u.n = u.b.X := by omega
  unfold Run.starts Good at s
  unfold Run.ends Good
  cases hk : u.kind with
  | up =>
    have w0 := w0 hk
    rw [hk] at h s
    dsimp only at h s ⊢
    rw [w0, pow_zero, mul_one] at s ⊢
    have := up_walk u hk g1 w0 T1 hm u.n n1 h s
    rwa [eX] at this
  | lin back =>
    rw [hk] at h s
    dsimp only at h s ⊢
    have := lin_walk u hk T1 hm u.n n1 h s
    rwa [eX] at this

theorem link_sound {u v : Run} (kk : u.kind = .up ↔ v.kind = .up) (h : u.link v = true)
    (e : Run.ends u) : Run.starts v := by
  simp only [Run.link, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨U, f, y, κ, X⟩ := h
  have pos : (u.b.X:ℝ)*2^u.P.w/2^u.P.g = (v.a.X:ℝ)*2^v.P.w/2^v.P.g := by
    have X : (u.b.X:ℝ)*2^u.P.w*2^v.P.g = v.a.X*2^v.P.w*2^u.P.g := by exact_mod_cast X
    rw [div_eq_div_iff (by positivity) (by positivity)]; exact X
  unfold Run.ends at e
  unfold Run.starts
  rw [← pos, ← U, ← f, ← y, ← κ]
  unfold Good at *
  cases hu : u.kind <;> cases hv : v.kind <;> rw [hu] at e kk <;> rw [hv] at kk <;> simp at kk ⊢
  · exact e
  · exact e

/-- What is known about each run of a list. -/
structure Ran (kinds : Kind → Prop) (u : Run) : Prop where
  kind : kinds u.kind
  ok : u.ok = true
  flat : u.kind = .up → u.P.w = 0
  sweep : u.sweep = true

/-- **A chain of runs.** -/
theorem chain_sound {kinds : Kind → Prop} (one : ∀ a b, kinds a → kinds b → fnOf a = fnOf b ∧ (a = .up ↔ b = .up)) :
    ∀ (l : List Run), (∀ u ∈ l, Ran kinds u) → linked l = true → (∀ u ∈ l.head?, Run.starts u) →
      ∀ u ∈ l, ∀ n, u.b.X*2^u.P.r ≤ n → n < u.a.X*2^u.P.r → Settled u n := by
  intro l
  induction l with
  | nil => intro _ _ _ u hu; cases hu
  | cons u l ih =>
    intro ran link start v hv
    have ru := ran u (by simp)
    obtain ⟨e, s⟩ := run_sound ru.ok ru.flat ru.sweep (start u (by simp))
    rcases List.mem_cons.mp hv with rfl | hv
    · exact s
    refine ih (fun w hw => ran w (List.mem_cons_of_mem _ hw)) ?_ ?_ v hv
    · cases l with
      | nil => rfl
      | cons w l => simp only [linked, Bool.and_eq_true] at link; exact link.2
    · cases l with
      | nil => intro w hw; cases hw
      | cons w l =>
        intro z hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        subst hz
        simp only [linked, Bool.and_eq_true] at link
        have o := one _ _ ru.kind (ran w (by simp)).kind
        exact link_sound o.2 link.1 e

/-! ### Runs over midpoints -/

/-- The claim of a run for the midpoint number `s` and the input word `w`. A word that is listed for `s` has its result, and
any other word is far from the midpoint. -/
def Fenced (F : ℝ → ℝ) (u : Back) (s : ℕ) (w : W) : Prop :=
  (∃ c ∈ u.list, c.x = w.toNat ∧ Nearest (F (real w)) (BitVec.ofNat 32 c.w)) ∨
  ((u.P.T:ℝ)/2^52*F (real w) < |F (real w) - (2*(s:ℝ)+1)/2^(u.P.g+u.P.r+1)| ∧ ∀ c ∈ u.list, c.s = s → c.x ≠ w.toNat)

theorem hits_pick (l : List Hit) (w : W) : ∀ s ∈ l.map Hit.s, ∃ c ∈ l, c.s = s ∧
    ((∃ d ∈ l, d.s = c.s ∧ d.x = w.toNat) → c.x = w.toNat) := by
  intro n h
  by_cases p : ∃ d ∈ l, d.s = n ∧ d.x = w.toNat
  · obtain ⟨d, hd, ds, dx⟩ := p
    exact ⟨d, hd, ds, fun _ => dx⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨c, hc, rfl, fun q => absurd q p⟩

theorem inv_walk {F k : ℝ → ℝ} (u : Back) (mode : Mode u.own F k) (T1 : u.P.T ≤ 2^24) (q5 : 5 ≤ u.P.g + u.P.r)
    (q35 : u.P.g + u.P.r ≤ 35) {m : List ℕ} (hm : m = u.P.lanes) (i : ℕ)
    {M x e κ η a : ℕ} (s1 : 2^23 ≤ M*2^u.P.r) (s2 : (M+i)*2^u.P.r ≤ 2^24)
    (h : u.P.inv u.own m u.list (u.list.map Hit.s) (fun s => s.same u.b) i M x e κ η a = true)
    (st : Start u.own F u.P.U u.P.g M x e κ η) :
    Start u.own F u.P.U u.P.g u.b.M u.b.x u.b.e u.b.κ u.b.η ∧
      ∀ s, M*2^u.P.r ≤ s → s < (M+i)*2^u.P.r → ∀ w : W, 0 < w.toNat → w.toNat < 0x7f800000 → Fenced F u s w := by
  induction i generalizing M x e κ η a with
  | zero =>
    have same := Mark.same_eq h
    rw [← same]
    exact ⟨st, fun s h1 h2 => absurd h1 (by rw [Nat.add_zero] at h2; omega)⟩
  | succ i ih =>
    obtain ⟨X, E, x1, e1, κ', η', a', xl, xh, el, T, h⟩ := inv_step hm h
    have R0 : 0 < 2^u.P.r := by positivity
    have grow : M*2^u.P.r ≤ (M+1)*2^u.P.r := Nat.mul_le_mul_right _ (by omega)
    have next : Start u.own F u.P.U u.P.g (M+1) x1 e1 κ' η' := by
      have A := tile_at mode T st (t := 1) (by norm_num) le_rfl
      have ex : ev X 1 = x1 := ev_unit T.last
      refine ⟨?_, fun o => ?_⟩
      · have := A.near
        rw [ex] at this
        push_cast; exact this
      · have := A.own o
        have ee : ev E 1 = e1 := ev_unit (T.lastE o)
        rw [ex, ee] at this
        exact this
    obtain ⟨r1, r2⟩ := ih (M := M+1) (by omega) (by rw [show M+1+i = M+(i+1) by omega]; exact s2) h next
    refine ⟨r1, fun s h1 h2 w w0 w1 => ?_⟩
    by_cases up : (M+1)*2^u.P.r ≤ s
    · exact r2 s up (by rw [show M+1+i = M+(i+1) by omega]; exact h2) w w0 w1
    have split : (M+1)*2^u.P.r = M*2^u.P.r + 2^u.P.r := by rw [Nat.add_mul, Nat.one_mul]
    obtain ⟨j, hj, rfl⟩ : ∃ j < 2^u.P.r, s = M*2^u.P.r + j := ⟨s - M*2^u.P.r, by omega, by omega⟩
    have top : (M+1)*2^u.P.r ≤ 2^24 := (Nat.mul_le_mul_right _ (by omega)).trans s2
    rcases tile_word mode T st T1 q5 q35 s1 top (hits_pick u.list w) hj w0 w1 with a | ⟨a, b⟩
    · exact .inl a
    · refine .inr ⟨a, fun c hc cs cx => ?_⟩
      obtain ⟨d, ds, hd, ne⟩ := b (by rw [← cs]; exact List.mem_map_of_mem hc)
      exact ne (hd ⟨c, hc, by rw [cs, ds], cx⟩)

def Back.starts (F : ℝ → ℝ) (u : Back) : Prop := Start u.own F u.P.U u.P.g u.a.M u.a.x u.a.e u.a.κ u.a.η
def Back.ends (F : ℝ → ℝ) (u : Back) : Prop := Start u.own F u.P.U u.P.g u.b.M u.b.x u.b.e u.b.κ u.b.η

theorem back_sound {F k : ℝ → ℝ} {u : Back} (mode : Mode u.own F k) (ok : u.ok = true) (h : u.sweep = true)
    (st : Back.starts F u) : Back.ends F u ∧ ∀ s, u.a.M*2^u.P.r ≤ s → s < u.b.M*2^u.P.r →
      ∀ w : W, 0 < w.toNat → w.toNat < 0x7f800000 → Fenced F u s w := by
  simp only [Back.ok, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
  obtain ⟨T1, q5, q35, nM, s1, s2⟩ := ok
  unfold Back.sweep at h
  rw [Cell.powers_eq] at h
  have hm : Cell.spec (Cell.wide u.P.r u.P.t u.P.d) (2^u.P.r) 0 u.P.d = u.P.lanes := rfl
  have := inv_walk u mode T1 q5 q35 hm u.n s1 (by rw [nM]; exact s2) h st
  rwa [nM] at this

theorem back_link {F : ℝ → ℝ} {u v : Back} (h : u.link v = true) (e : Back.ends F u) : Back.starts F v := by
  simp only [Back.link, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  obtain ⟨own, U, x, e', κ, η, M⟩ := h
  have pos : (u.b.M:ℝ)/2^u.P.g = (v.a.M:ℝ)/2^v.P.g := by
    have M : (u.b.M:ℝ)*2^v.P.g = v.a.M*2^u.P.g := by exact_mod_cast M
    rw [div_eq_div_iff (by positivity) (by positivity)]; exact M
  unfold Back.ends Start at e
  unfold Back.starts Start
  rw [← pos, ← U, ← x, ← κ, ← η, ← e', ← own]
  exact e

structure RanB (own : Bool) (u : Back) : Prop where
  own : u.own = own
  ok : u.ok = true
  sweep : u.sweep = true

theorem chain_back {F k : ℝ → ℝ} {own : Bool} (mode : Mode own F k) :
    ∀ (l : List Back), (∀ u ∈ l, RanB own u) → linkedB l = true → (∀ u ∈ l.head?, Back.starts F u) →
      ∀ u ∈ l, ∀ s, u.a.M*2^u.P.r ≤ s → s < u.b.M*2^u.P.r →
        ∀ w : W, 0 < w.toNat → w.toNat < 0x7f800000 → Fenced F u s w := by
  intro l
  induction l with
  | nil => intro _ _ _ u hu; cases hu
  | cons u l ih =>
    intro ran link start v hv
    have ru := ran u (by simp)
    obtain ⟨e, s⟩ := back_sound (by rw [ru.own]; exact mode) ru.ok ru.sweep (start u (by simp))
    rcases List.mem_cons.mp hv with rfl | hv
    · exact s
    refine ih (fun w hw => ran w (List.mem_cons_of_mem _ hw)) ?_ ?_ v hv
    · cases l with
      | nil => rfl
      | cons w l => simp only [linkedB, Bool.and_eq_true] at link; exact link.2
    · cases l with
      | nil => intro w hw; cases hw
      | cons w l =>
        intro z hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
        subst hz
        simp only [linkedB, Bool.and_eq_true] at link
        exact back_link link.1 e

end AsIfReal.E1
