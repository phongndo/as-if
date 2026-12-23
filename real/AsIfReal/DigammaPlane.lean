import AsIfReal.DigammaTile

/-! The sweeps keep the digamma function away from the rounding midpoints, except at listed inputs. -/

namespace AsIfReal.Digamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling
open AsIf.Cell (forceInts_eq moveI_eq stretchI_eq eval_stretch)

set_option maxRecDepth 10000

variable {z : Plane} {s E1 E2 : ℕ} {hard : List ℕ} {δ : ℝ → ℝ → ℝ} {Ψ Γ : ℕ → ℝ}

/-! ### Polynomials in the number of the input -/

theorem lineF_sound {J L : ℕ} {c : List ℤ} {f : List ℤ → Bool} (H : lineF J L c f = true) :
    ∃ p, f p = true ∧ ∀ x : ℤ, ((Poly.eval p x : ℤ):ℝ) = 2^J*ev c (((x - 2^L : ℤ):ℝ)/2^L) := by
  unfold lineF at H
  simp only [forceNat_eq, forceInts_eq, stretchI_eq, moveI_eq, Bool.and_eq_true, Nat.ble_eq] at H
  refine ⟨_, H.2, fun x => ?_⟩
  have J1 : J = J - L*(c.length-1) + L*(c.length-1) := by omega
  rw [eval_move, eval_stretch, one_mul, ← sub_eq_add_neg, Int.cast_mul, ev_lineFrom _ _ _ (by omega), ← mul_assoc, Int.cast_pow, Int.cast_ofNat,
    ← pow_add, ← J1]

theorem near_line {P J : ℕ} {a : Model} {v y : ℝ} {n : ℤ} (h : Near P a v y) (e : (n:ℝ) = 2^J*ev a.c v) :
    |y*2^(P+J) - n| ≤ ((a.e*2^J : ℕ):ℝ) := by
  unfold Near at h
  rw [e, pow_add, show y*(2^P*2^J) - 2^J*ev a.c v = (y*2^P - ev a.c v)*2^J by ring, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^J)]
  push_cast; gcongr

/-- The place of number `x` in a block of `2^b`. -/
noncomputable def place (b x : ℕ) : ℝ := (((x:ℤ) - 2^(b-1) : ℤ):ℝ)/2^(b-1)

theorem place_small {b x : ℕ} (hx : x < 2^b) : |place b x| ≤ 1 := by
  unfold place
  have p : (0:ℝ) < 2^(b-1) := by positivity
  rw [abs_div, abs_of_pos p, div_le_one p]
  have : 2^b ≤ 2*2^(b-1) := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : (x:ℝ) ≤ 2*2^(b-1) := by exact_mod_cast (by omega : x ≤ 2*2^(b-1))
  push_cast; rw [abs_le]; constructor <;> linarith [show (0:ℝ) ≤ x from Nat.cast_nonneg x]

theorem half_line {b x c : ℕ} (hx : x < 2^b) : ((c + 2^b/2 : ℕ):ℝ) + ((2^b/2 : ℕ):ℤ)*place b x = ((c+x : ℕ):ℝ) := by
  unfold place
  rcases b with _ | b
  · obtain rfl : x = 0 := by simpa using hx
    simp
  · rw [show 2^(b+1)/2 = 2^b by rw [pow_succ]; omega, Nat.add_sub_cancel]
    have p : (2:ℝ)^b ≠ 0 := by positivity
    push_cast; field_simp; ring

/-! ### The blocks of fractions -/

/-- The fraction number `y`. -/
noncomputable def spot (z : Plane) (y : ℕ) : ℝ := (y:ℝ)/2^z.g

/-- The polynomial of a block is close to `π*cot (π*r)`. -/
def Close (z : Plane) (u : Col) : Prop := ∀ j < 2^u.b, |turn (spot z (u.c+j))*2^(z.P+z.J) - (Poly.eval u.q (j:ℤ) : ℤ)| ≤ u.e

theorem smooth_sound {K0 : ℕ} {L : Model} (hL : ∀ t, |t| ≤ 1 → Near z.P L t (Real.log 2)) (g0 : 0 < z.g) {f : Row → Bool}
    (H : z.smooth K0 L f = true) : ∃ S E p, f S = true ∧ RowOk z (2^z.g) 1 E p S ∧ S.K = p.length ∧ ∀ x < 2^z.g,
      |(digamma (2 - spot z x) - digamma (1 + spot z x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E := by
  unfold Plane.smooth at H
  simp only [forceNat_eq, forceInt_eq, psiF_eq, modelAxpyF_eq, Bool.and_eq_true] at H
  obtain ⟨o, H⟩ := H
  obtain ⟨p, H, hp⟩ := lineF_sound H
  obtain ⟨S, H, ok, all⟩ := rowF_sound H
  refine ⟨S, _, p, H, ok, all, fun x hx => ?_⟩
  have G : 0 < 2^z.g := Nat.pow_pos (by decide)
  have A : 0 < 2^z.g + 2^(z.g-1) := Nat.add_pos_left G _
  have hv := place_small hx
  have a := psi_near (P := z.P) (K := K0) hv hL G A o (G := -((2^(z.g-1) : ℕ):ℤ)) (by rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg _))
  have b := psi_near (P := z.P) (K := K0) hv hL G A o (G := ((2^(z.g-1) : ℕ):ℤ)) (abs_of_nonneg (Int.natCast_nonneg _))
  have h := half_line (c := 2^z.g) hx
  have two : 2^z.g/2 = 2^(z.g-1) := by
    obtain ⟨k, hk⟩ : ∃ k, z.g = k+1 := ⟨z.g-1, by omega⟩
    rw [hk, pow_succ, Nat.add_sub_cancel]; omega
  have twice : ((2^z.g : ℕ):ℝ) = 2*((2^(z.g-1) : ℕ):ℝ) := by
    have : 2^z.g = 2*2^(z.g-1) := by rw [← pow_succ']; congr 1; omega
    exact_mod_cast this
  rw [two] at h
  have p0 : ((2^z.g : ℕ):ℝ) ≠ 0 := by positivity
  have sp : spot z x = (x:ℝ)/((2^z.g : ℕ):ℝ) := by unfold spot; push_cast; rfl
  rw [show (((2^z.g + 2^(z.g-1) : ℕ):ℝ) + ((-((2^(z.g-1) : ℕ):ℤ) : ℤ):ℝ)*place z.g x)/((2^z.g : ℕ):ℝ) = 2 - spot z x by
    rw [sp, eq_sub_iff_add_eq, ← add_div, div_eq_iff p0]
    rw [Nat.cast_add] at h ⊢
    rw [Nat.cast_add] at h
    rw [Int.cast_neg]; linarith] at a
  rw [h, show ((2^z.g + x : ℕ):ℝ)/((2^z.g : ℕ):ℝ) = 1 + spot z x by rw [sp, Nat.cast_add, add_div, div_self p0]] at b
  have := a.axpy (-1) b
  rw [show digamma (2 - spot z x) + ((-1:ℤ):ℝ)*digamma (1 + spot z x) = digamma (2 - spot z x) - digamma (1 + spot z x) by push_cast; ring] at this
  exact near_line (J := z.J) this (hp x)

variable {E : ℕ} {S : Row} {p : List ℤ}

theorem cols1_sound {K : ℕ} (hS : RowOk z (2^z.g) 1 E p S) (all : S.K = p.length) (near : ∀ x < 2^z.g,
      |(digamma (2 - spot z x) - digamma (1 + spot z x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E)
    {f : ℕ → List Col → Bool} {b c0 m c : ℕ} {r : List Col}
    (H : z.cols1 K S b m c r f = true) (ok : ∀ u ∈ r, ColOk z c u ∧ Close z u) (cover : ∀ y, c0 ≤ y → y < c → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b)
    (le : c0 ≤ c) : ∃ c r, f c r = true ∧ (∀ u ∈ r, ColOk z c u ∧ Close z u) ∧ (∀ y, c0 ≤ y → y < c → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b) ∧ c0 ≤ c := by
  induction m generalizing c r with
  | zero => exact ⟨c, r, H, ok, cover, le⟩
  | succ m ih =>
    unfold Plane.cols1 at H
    simp only [forceNat_eq, Bool.and_eq_true, polesF_eq, Nat.ble_eq, Nat.blt_eq] at H
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, H⟩ := H
    obtain ⟨q, H, hq⟩ := lineF_sound H
    have top : c + 2^b/2 + 2^b/2 ≤ 2^z.g := by omega
    have cX : c ≤ 2^z.g := by omega
    have H := shifted_sound hS cX H
    rw [List.take_of_length_le (by rw [move_length, all])] at H
    simp only [forceInts_eq, modF_eq, addI_eq, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨len, H⟩ := H
    refine ih H (fun u hu => ?_) (fun y y1 y2 => ?_) (by omega)
    · rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨⟨whole_part len _, le_rfl⟩, fun j hj => ?_⟩
        dsimp only at hj ⊢
        have cj : c + j < 2^z.g := by
          rcases b with _ | b
          · have : j = 0 := by simpa using hj
            omega
          · have : 2^(b+1)/2 = 2^b := by rw [pow_succ]; omega
            have : 2^(b+1) = 2*2^b := pow_succ' _ _
            omega
        have t := poles_near (P := z.P) (K := K) (place_small hj) h1 h2 h3 h4
        obtain ⟨i0, i1⟩ := inner (place_small hj) h1 h2 h3 h4
        rw [half_line hj, show ((c+j : ℕ):ℝ)/((2^z.g : ℕ):ℝ) = spot z (c+j) by unfold spot; push_cast; rfl] at t i0 i1
        have n1 := near_line (J := z.J) t (hq j)
        have n2 := near _ cj
        have n3 := hS.tail c cX 0 (Nat.zero_le _)
        have n3 : (E:ℝ) ≤ S.e := by
          have := abs_nonneg (Poly.eval (move c p) ((0:ℕ):ℤ) - Poly.eval ((move c p).take S.K) ((0:ℕ):ℤ))
          exact_mod_cast (by linarith : (E:ℤ) ≤ S.e)
        have n4 := cut_bound (K := K) (Nat.le_sub_one_of_lt hj) (addL q (move c p))
        have n4 := (Int.cast_le (R := ℝ)).mpr n4
        rw [Int.cast_abs, Int.cast_sub, eval_add, eval_move, show (j:ℤ) + (c:ℤ) = ((c+j : ℕ):ℤ) by push_cast; ring, Int.cast_add, Int.cast_natCast] at n4
        rw [turn_eq i0 i1, Nat.cast_add, Nat.cast_add]
        generalize ((Poly.eval p ((c+j : ℕ):ℤ) : ℤ):ℝ) = P at *
        generalize ((Poly.eval ((addL q (move c p)).take K) (j:ℤ) : ℤ):ℝ) = T at *
        generalize ((Poly.eval q (j:ℤ) : ℤ):ℝ) = Q at *
        generalize 1/spot z (c+j) - 1/(1 - spot z (c+j)) = u at *
        generalize digamma (2 - spot z (c+j)) = v at *
        generalize digamma (1 + spot z (c+j)) = w at *
        generalize (2:ℝ)^(z.P+z.J) = U at *
        have a1 := abs_add_le ((v - w)*U - P) (Q + P - T)
        have a2 := abs_add_le (u*U - Q) ((v - w)*U - P + (Q + P - T))
        rw [show (u + v - w)*U - T = u*U - Q + ((v - w)*U - P + (Q + P - T)) by ring]
        linarith
      · have := (ok u hu).1
        exact ⟨⟨this.part, this.stop.trans (Nat.le_add_right _ _)⟩, (ok u hu).2⟩
    · by_cases k : y < c
      · obtain ⟨u, hu, h⟩ := cover y y1 k; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩

theorem cols_sound {K : ℕ} (hS : RowOk z (2^z.g) 1 E p S) (all : S.K = p.length) (near : ∀ x < 2^z.g,
      |(digamma (2 - spot z x) - digamma (1 + spot z x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E)
    {f : List Col → Bool} {l : List (ℕ × ℕ)} {c0 c : ℕ} {r : List Col}
    (H : z.cols K S l c r f = true) (ok : ∀ u ∈ r, ColOk z c u ∧ Close z u) (cover : ∀ y, c0 ≤ y → y < c → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b)
    (le : c0 ≤ c) : ∃ r, f r = true ∧ (∀ u ∈ r, ColOk z (2^z.g) u ∧ Close z u) ∧ ∀ y, c0 ≤ y → y < 2^z.g → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b := by
  induction l generalizing c r with
  | nil =>
    unfold Plane.cols at H
    rw [Bool.and_eq_true, Nat.beq_eq] at H
    obtain ⟨rfl, H⟩ := H
    exact ⟨r, H, ok, cover⟩
  | cons u l ih =>
    obtain ⟨b, m⟩ := u
    obtain ⟨c, r, H, ok, cover, le⟩ := cols1_sound hS all near H ok cover le
    exact ih H ok cover le

theorem tabs_sound {k : ℕ} {f : List Tab → Bool} {l : List (ℕ × ℕ)} (H : z.tabs k (specs z.w z.d k) l f = true) :
    ∃ ts, f ts = true ∧ ∀ T ∈ ts, TabOk z T := by
  induction l generalizing f with
  | nil => exact ⟨[], H, by simp⟩
  | cons u l ih =>
    obtain ⟨a, b⟩ := u
    unfold Plane.tabs at H
    rw [Bool.and_eq_true, Nat.ble_eq, forceNat_eq] at H
    rw [specs_get _ _ H.1, lanesF_eq, forceNat_eq] at H
    obtain ⟨ts, h, ok⟩ := ih H.2
    refine ⟨_, h, fun T m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨rfl, rfl, rfl⟩
    · exact ok T m

theorem listed_tail {l : Marks} {ex : List (ℕ × Tree) × List (ℕ × ℕ × ℕ)} {y : ℕ} (h : y ∈ listed hard l) : y ∈ listed hard (ex::l) := by
  unfold listed at *
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · rw [List.flatMap_cons]; exact List.mem_append_right _ (List.mem_append_right _ h)

theorem listed_head {l : Marks} {ex : List (ℕ × Tree) × List (ℕ × ℕ × ℕ)} {y : ℕ} (h : y ∈ hard ++ ex.2.map (fun h => h.1)) :
    y ∈ listed hard (ex::l) := by
  unfold listed
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · rw [List.flatMap_cons]; exact List.mem_append_right _ (List.mem_append_left _ h)

/-! ### All integers of a binade -/

theorem rows_sound (mg : Weighs z δ) {tabs : List Tab} (ok : ∀ T ∈ tabs, TabOk z T) {cs : List Col} (hc : ∀ u ∈ cs, ColOk z (2^z.g) u ∧ Close z u)
    {c0 : ℕ} (cover : ∀ y, c0 ≤ y → y < 2^z.g → ∃ u ∈ cs, u.c ≤ y ∧ y < u.c + 2^u.b) (g0 : 0 < z.g) {K Kt Y : ℕ}
    {L : Model} (hL : ∀ t, |t| ≤ 1 → Near z.P L t (Real.log 2)) {n e a m stop i : ℕ} {l : Marks}
    (places : ∀ u ∈ cs, last (2^z.g) a u.b ≤ Y) (H : z.rows tabs hard cs K Kt Y L n e a m stop l i = true) :
    (∀ y, i*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c0 ≤ y % 2^z.g → y ∉ listed hard l →
      Good δ (fun y => digamma (1 + (m + spot z y))) (fun y => turn (m + spot z y)) y) ∧
    ∀ ex ∈ l, ∀ h ∈ ex.2, Lands (turn (m + spot z h.1) + digamma (1 + (m + spot z h.1))) h.2.1 := by
  induction l generalizing i with
  | nil =>
    unfold Plane.rows at H
    rw [Nat.beq_eq] at H
    subst H; exact ⟨fun y a b => by omega, by simp⟩
  | cons ex l ih =>
    unfold Plane.rows at H
    simp only [forceNat_eq, Bool.and_eq_true, psiF_eq] at H
    obtain ⟨⟨o, H⟩, H2⟩ := H
    obtain ⟨ih1, ih2⟩ := ih H2
    obtain ⟨p, H, hp⟩ := lineF_sound H
    obtain ⟨r, H, hr, -⟩ := rowF_sound H
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨Kd, H, hit⟩ := H
    rw [forceList_eq] at H
    have G : 0 < 2^z.g := Nat.pow_pos (by decide)
    have ag : 2^(a+z.g) = 2^a*2^z.g := by rw [pow_add]
    have half : 2^(a+z.g)/2 = 2^(a+z.g-1) := by
      obtain ⟨k, hk⟩ : ∃ k, a + z.g = k+1 := ⟨a+z.g-1, by omega⟩
      rw [hk, pow_succ, Nat.add_sub_cancel]; omega
    have P2 : (2:ℝ)^z.g ≠ 0 := by positivity
    have S : ∀ x < 2^a*2^z.g, |digamma (1 + (m + spot z (i*2^a*2^z.g+x)))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤
        ((AsIf.Digamma.psi (2^z.P) K L n e (2^z.g) ((2^(a+z.g-1) : ℕ):ℤ) ((1+m+i*2^a)*2^z.g + 2^(a+z.g-1))).e*2^z.J : ℕ) := by
      intro x hx
      have hx : x < 2^(a+z.g) := by rw [ag]; exact hx
      have t := psi_near (P := z.P) (K := K) (place_small hx) hL G (by positivity) o (G := ((2^(a+z.g-1) : ℕ):ℤ)) (abs_of_nonneg (Int.natCast_nonneg _))
      have h := half_line (c := (1+m+i*2^a)*2^z.g) hx
      rw [half] at h
      rw [h, show ((((1+m+i*2^a)*2^z.g + x : ℕ):ℝ))/((2^z.g : ℕ):ℝ) = 1 + (m + spot z (i*2^a*2^z.g+x)) by
        unfold spot; push_cast; field_simp; ring] at t
      exact near_line (J := z.J) t (hp x)
    have in_row {i j : ℕ} {u : Col} (hu : u ∈ cs) (hi : i < 2^a) (hj : j < 2^u.b) : i*2^z.g+(u.c+j) < 2^a*2^z.g := by
      have := (hc u hu).1.stop
      calc i*2^z.g+(u.c+j) < i*2^z.g + 2^z.g := by omega
        _ = (i+1)*2^z.g := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    have one : 2^z.g ≤ 2^a*2^z.g := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have F : Fits z (fun y => digamma (1 + (m + spot z y))) (fun y => turn (m + spot z y)) _ a (i*2^a*2^z.g) p cs :=
      fun u hu i' hi j hj => ⟨S _ (in_row hu hi hj), by
        have w := (hc u hu).2 j hj
        have e : (m:ℝ) + spot z (i*2^a*2^z.g+(i'*2^z.g+(u.c+j))) = ((m+i*2^a+i' : ℕ):ℝ) + spot z (u.c+j) := by
          unfold spot; push_cast; field_simp; ring
        dsimp only; rw [e, turn_add]; exact w⟩
    refine ⟨fun y y0 y1 frac ns => ?_, fun ex' he => ?_⟩
    · by_cases c : (i+1)*2^a*2^z.g ≤ y
      · exact ih1 y c y1 frac fun k => ns (listed_tail k)
      obtain ⟨x, rfl⟩ : ∃ x, y = i*2^a*2^z.g + x := ⟨y - i*2^a*2^z.g, by omega⟩
      have hx : x < 2^a*2^z.g := by
        have : (i+1)*2^a*2^z.g = i*2^a*2^z.g + 2^a*2^z.g := by ring
        omega
      have fr : c0 ≤ x % 2^z.g := by rwa [Nat.add_comm, Nat.add_mul_mod_self_right] at frac
      obtain ⟨u, hu, u0, u1⟩ := cover (x % 2^z.g) fr (Nat.mod_lt _ G)
      obtain ⟨j, hj⟩ : ∃ j, x % 2^z.g = u.c + j := ⟨x % 2^z.g - u.c, by omega⟩
      have xe : x = x/2^z.g*2^z.g + (u.c + j) := by rw [← hj, mul_comm]; exact (Nat.div_add_mod _ _).symm
      have := row_sound ok mg hr Kd (fun u hu => ⟨⟨(hc u hu).1.part, (hc u hu).1.stop.trans one⟩, places u hu⟩) F H u hu (x/2^z.g)
        (by rw [Nat.div_lt_iff_lt_mul G]; exact hx) j (by omega) (by rw [← xe]; exact fun k => ns (listed_head k))
      rwa [← xe] at this
    · rcases List.mem_cons.mp he with rfl | he
      · exact hits_sound F hit
      · exact ih2 ex' he

/-- **A checked binade below 0.** The input is `-(m + y/2^g)`. -/
theorem plane_sound (mg : Weighs z δ) {k K0 K1 K2 Kt Y n e a m c start stop : ℕ} {sizes cs : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks}
    (H : z.run k K0 K1 K2 Kt Y n e a m c sizes cs hard cuts start stop = true) :
    (∀ y, start*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c ≤ y % 2^z.g → y ∉ listed hard cuts →
      Clear (δ (turn (m + spot z y)) (digamma (1 + (m + spot z y)))) (turn (m + spot z y) + digamma (1 + (m + spot z y)))) ∧
    ∀ ex ∈ cuts, ∀ h ∈ ex.2, Lands (turn (m + spot z h.1) + digamma (1 + (m + spot z h.1))) h.2.1 := by
  unfold Plane.run withLog at H
  rw [ratioF_eq, Bool.and_eq_true, Nat.blt_eq] at H
  obtain ⟨g0, H⟩ := H
  obtain ⟨S, E, p, H, hS, all, near⟩ := smooth_sound log_two g0 H
  rw [specsF_eq] at H
  obtain ⟨ts, H, ok⟩ := tabs_sound H
  obtain ⟨cs, H, oc, cover⟩ := cols_sound (c0 := c) hS all near H (by simp) (fun y a b => by omega) le_rfl
  rw [Bool.and_eq_true, forceNat_eq, List.all_eq_true] at H
  exact rows_sound mg ok oc cover g0 log_two (fun u hu => Nat.ble_eq.mp (H.1 u hu)) H.2

/-! ### Parts of a binade -/

theorem blocksF_sound {b m c : ℕ} {r : List Col} {f : List Col → Bool} (H : blocksF b m c r f = true)
    (ok : ∀ u ∈ r, ColOk z c u ∧ u.b = b ∧ u.q = []) (cover : ∀ y < c, ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b) :
    ∃ r, f r = true ∧ (∀ u ∈ r, ColOk z (c+m*2^b) u ∧ u.b = b ∧ u.q = []) ∧ ∀ y < c+m*2^b, ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b := by
  induction m generalizing c r with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact ⟨r, H, ok, cover⟩
  | succ m ih =>
    unfold blocksF at H
    rw [forceNat_eq] at H
    have := ih H (fun u hu => ?_) (fun y y2 => ?_)
    · rwa [show c + 2^b + m*2^b = c + (m+1)*2^b by ring] at this
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨⟨⟨rfl, Nat.zero_le _, fun x _ => by simp [Poly.eval]⟩, le_rfl⟩, rfl, rfl⟩
      · have := (ok u hu).1
        exact ⟨⟨this.part, this.stop.trans (Nat.le_add_right _ _)⟩, (ok u hu).2⟩
    · by_cases k : y < c
      · obtain ⟨u, hu, h⟩ := cover y k; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩

/-- The value at the magnitude `x`. -/
noncomputable def valueOf (k : Kind) (x : ℝ) : ℝ := match k with
  | .far | .low => digamma x
  | .left => digamma (-x)

theorem model_sound {k : Kind} {P K n e N H A : ℕ} {L : Model} (hL : ∀ t, |t| ≤ 1 → Near P L t (Real.log 2)) (N0 : 0 < N) (A0 : 0 < A)
    {f : Model → Bool} (h : k.model P K L n e N H A f = true) :
    ∃ m, f m = true ∧ ∀ v : ℝ, |v| ≤ 1 → Near P m v (valueOf k ((A + (H:ℤ)*v)/N)) := by
  have hH : |(H:ℤ)| = H := abs_of_nonneg (Int.natCast_nonneg _)
  have N1 : (N:ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  cases k with
  | far =>
    simp only [Kind.model, psiF_eq, Bool.and_eq_true] at h
    exact ⟨_, h.2, fun v hv => psi_near hv hL N0 A0 h.1 hH⟩
  | low =>
    simp only [Kind.model, forceNat_eq, psiF_eq, recipF_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h⟩ := h
    refine ⟨_, h, fun v hv => ?_⟩
    have a := psi_near (K := K) hv hL N0 (by omega) h2 hH
    have b := (recip_near (P := P) (K := K) (N := N) (H := (H:ℤ)) A0 (by rw [hH]; exact_mod_cast h1) hv).1
    have p := line_pos A0 (H := (H:ℤ)) (by rw [hH]; exact_mod_cast h1) hv
    have x0 : 0 < (A + (H:ℤ)*v)/N := div_pos p (by exact_mod_cast N0)
    have := a.axpy (-1) b
    have e : digamma ((((N+A : ℕ):ℝ) + (H:ℤ)*v)/N) + ((-1:ℤ):ℝ)*(N/(A + (H:ℤ)*v)) = digamma ((A + (H:ℤ)*v)/N) := by
      rw [show (((N+A : ℕ):ℝ) + (H:ℤ)*v)/N = (A + (H:ℤ)*v)/N + 1 by push_cast; field_simp; ring, digamma_add_one (not_pole x0), one_div_div]
      push_cast; ring
    rwa [e] at this
  | left =>
    simp only [Kind.model, forceNat_eq, forceInt_eq, psiF_eq, polesF_eq, addF_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h⟩ := h
    refine ⟨_, h, fun v hv => ?_⟩
    have a := psi_near (K := K) (G := -(H:ℤ)) hv hL N0 (by omega) h4 (by rw [abs_neg]; exact hH)
    have b := poles_near (P := P) (K := K) hv h1 h2 A0 h3
    have k := inner hv h1 h2 A0 h3
    have := b.add a
    rw [show (((2*N-A : ℕ):ℝ) + ((-(H:ℤ) : ℤ):ℝ)*v)/N = 2 - (A + (H:ℤ)*v)/N by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring, ← digamma_first k.1 k.2] at this
    exact this

theorem part_sound (mg : Weighs z δ) {ts : List Tab} (ok : ∀ T ∈ ts, TabOk z T) {k : Kind} {K Kt n e c u b i : ℕ} {cs : List Col}
    (hc : ∀ v ∈ cs, ColOk z (2^u) v ∧ v.b = b ∧ v.q = []) (cover : ∀ y < 2^u, ∃ v ∈ cs, v.c ≤ y ∧ y < v.c + 2^v.b)
    {L : Model} (hL : ∀ t, |t| ≤ 1 → Near z.P L t (Real.log 2)) {ex : List (ℕ × Tree) × List (ℕ × ℕ × ℕ)} (H : z.part ts cs hard k L K Kt n e c u b ex i = true) :
    (∀ x < 2^u, i*2^u+x ∉ hard ++ ex.2.map (fun h => h.1) → Good δ (fun y => valueOf k (mag c y)) (fun _ => 0) (i*2^u+x)) ∧
      ∀ h ∈ ex.2, Lands (0 + valueOf k (mag c h.1)) h.2.1 := by
  unfold Plane.part at H
  simp only [forceNat_eq] at H
  have s0 := unitS_pos c
  obtain ⟨m, H, near⟩ := model_sound hL (unitN_pos c) (Nat.mul_pos (by positivity) s0) H
  obtain ⟨p, H, hp⟩ := lineF_sound H
  obtain ⟨r, H, hr, -⟩ := rowF_sound H
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨Kd, H, hit⟩ := H
  rw [forceList_eq] at H
  have S : ∀ x < 2^u, |valueOf k (mag c (i*2^u+x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ ((m.e*2^z.J : ℕ):ℝ) := by
    intro x hx
    have t := near _ (place_small hx)
    rw [show (((2^23 + i*2^u + 2^(u-1))*unitS c : ℕ):ℝ) + ((2^(u-1)*unitS c : ℕ):ℤ)*place u x = (((2^23+(i*2^u+x))*unitS c : ℕ):ℝ) by
      unfold place
      have p : (2:ℝ)^(u-1) ≠ 0 := by positivity
      push_cast; field_simp; ring] at t
    exact near_line (J := z.J) t (hp x)
  have F : Fits z (fun y => valueOf k (mag c y)) (fun _ => 0) _ 0 (i*2^u) p cs := fun v hv i' hi j hj => by
    obtain rfl : i' = 0 := by rw [pow_zero] at hi; omega
    have := (hc v hv).1.stop
    rw [Nat.zero_mul, Nat.zero_add]
    refine ⟨S _ (by omega), ?_⟩
    rw [(hc v hv).2.2]; simp [Poly.eval]
  refine ⟨fun x hx ns => ?_, hits_sound F hit⟩
  obtain ⟨v, hv, v0, v1⟩ := cover x hx
  have := row_sound ok mg hr Kd (fun v hv => ⟨(hc v hv).1, by
      unfold last; rw [(hc v hv).2.1, pow_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_add]; exact Nat.sub_le _ _⟩)
    F H v hv 0 (by decide) (x - v.c) (by omega) (by rwa [Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel' v0])
  rwa [Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel' v0] at this

theorem parts_sound (mg : Weighs z δ) {ts : List Tab} (ok : ∀ T ∈ ts, TabOk z T) {k : Kind} {K Kt n e c u b stop : ℕ} {cs : List Col}
    (hc : ∀ v ∈ cs, ColOk z (2^u) v ∧ v.b = b ∧ v.q = []) (cover : ∀ y < 2^u, ∃ v ∈ cs, v.c ≤ y ∧ y < v.c + 2^v.b)
    {L : Model} (hL : ∀ t, |t| ≤ 1 → Near z.P L t (Real.log 2)) {l : Marks} {i : ℕ}
    (H : z.parts ts cs hard k L K Kt n e c u b stop l i = true) :
    (∀ y, i*2^u ≤ y → y < stop*2^u → y ∉ listed hard l → Good δ (fun y => valueOf k (mag c y)) (fun _ => 0) y) ∧
      ∀ ex ∈ l, ∀ h ∈ ex.2, Lands (0 + valueOf k (mag c h.1)) h.2.1 := by
  induction l generalizing i with
  | nil =>
    unfold Plane.parts at H
    rw [Nat.beq_eq] at H
    subst H; exact ⟨fun y a b => by omega, by simp⟩
  | cons ex l ih =>
    unfold Plane.parts at H
    rw [Bool.and_eq_true, forceNat_eq] at H
    obtain ⟨p1, p2⟩ := part_sound mg ok hc cover hL H.1
    obtain ⟨ih1, ih2⟩ := ih H.2
    refine ⟨fun y y0 y1 ns => ?_, fun ex' he => ?_⟩
    · by_cases c : (i+1)*2^u ≤ y
      · exact ih1 y c y1 fun k => ns (listed_tail k)
      · obtain ⟨x, rfl⟩ : ∃ x, y = i*2^u + x := ⟨y - i*2^u, by omega⟩
        exact p1 x (by rw [Nat.add_mul, one_mul] at c; omega) fun k => ns (listed_head k)
    · rcases List.mem_cons.mp he with rfl | he
      · exact p2
      · exact ih2 ex' he

/-- **A checked binade.** -/
theorem sweep_sound (mg : Weighs z δ) {k : Kind} {K Kt n e c u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks}
    (H : z.sweep k K Kt n e c u b top sizes hard cuts start stop = true) :
    (∀ y, start*2^u ≤ y → y < stop*2^u → y ∉ listed hard cuts → Clear (δ 0 (valueOf k (mag c y))) (valueOf k (mag c y))) ∧
      ∀ ex ∈ cuts, ∀ h ∈ ex.2, Lands (valueOf k (mag c h.1)) h.2.1 := by
  unfold Plane.sweep withLog at H
  rw [ratioF_eq, specsF_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at H
  obtain ⟨⟨bu, -⟩, H⟩ := H
  obtain ⟨ts, H, ok⟩ := tabs_sound H
  obtain ⟨cs, H, oc, cover⟩ := blocksF_sound (z := z) H (by simp) (fun y a => by omega)
  have e : 0 + 2^(u-b)*2^b = 2^u := by rw [Nat.zero_add, ← pow_add, Nat.sub_add_cancel bu]
  rw [e] at oc cover
  obtain ⟨a, b⟩ := parts_sound mg ok oc cover log_two H
  refine ⟨fun y y0 y1 ns => ?_, fun ex he h hh => ?_⟩
  · have := a y y0 y1 ns
    unfold Good at this
    rwa [zero_add] at this
  · have := b ex he h hh
    rwa [zero_add] at this

/-! ### The margins -/

theorem weighs_value {q : ℕ} (h : z.margin = byValue q) : Weighs z fun C ψ => q/2^48 * |C+ψ| := by
  intro C ψ Q S V _ _ hv
  rw [h]; unfold byValue; push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have k := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) q)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem weighs_near (h : z.margin = nearZero) : Weighs z fun C ψ => 130*(|C+ψ| + 1)/2^48 := by
  intro C ψ Q S V _ _ hv
  rw [h]; unfold nearZero; push_cast
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem weighs_sum (h : z.margin = fromSum) (big : (10000:ℝ) ≤ 2^(z.P+z.J)) : Weighs z fun C ψ => (cost (|C+ψ| + 599/1000) + 18)/2^48 := by
  intro C ψ Q S V _ _ hv
  have f : ((6*2^(z.P+z.J) : ℕ):ℝ) < 10*((6*2^(z.P+z.J)/10 : ℕ):ℝ) + 10 := by
    exact_mod_cast (by omega : 6*2^(z.P+z.J) < 10*(6*2^(z.P+z.J)/10) + 10)
  have w := weigh_le (P := z.P+z.J) (c := |C+ψ| + 599/1000) (n := V + 6*2^(z.P+z.J)/10) (by positivity) (by push_cast at f ⊢; linarith)
  rw [h]; unfold fromSum
  rw [div_mul_eq_mul_div]
  gcongr
  push_cast at w ⊢; linarith

theorem weighs_parts (h : z.margin = byParts) : Weighs z fun C ψ => (cost |C| + 30 * |ψ|)/2^48 := by
  intro C ψ Q S V hq hs _
  have w := weigh_le (P := z.P+z.J) (abs_nonneg C) hq
  rw [h]; unfold byParts
  rw [div_mul_eq_mul_div]
  gcongr
  push_cast; linarith

theorem weighs_one (h : z.margin = byConst) : Weighs z fun _ _ => 1/2^48 := by
  intro C ψ Q S V _ _ _
  rw [h]; unfold byConst; push_cast; rw [one_div, inv_mul_eq_div]

end AsIfReal.Digamma
