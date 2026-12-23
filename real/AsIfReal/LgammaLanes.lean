import AsIfReal.DigammaPlane
import AsIf.MathCore.LgammaLanes

/-!
What the sweeps of `AsIf/MathCore/LgammaLanes.lean` say about `C r + D r + S (m+r)`, and about a function of one number, for any
generators of Taylor models.
-/

namespace AsIfReal.Lgamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Lgamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling AsIfReal.Digamma
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 10000

variable {z : Plane} {hard : List ℕ} {δ : ℝ → ℝ → ℝ} {C D S : Gen} {F G G1 G2 : ℝ → ℝ}

/-- The generator passes on models of the function `F`. -/
def Models (P : ℕ) (g : Gen) (F : ℝ → ℝ) : Prop := ∀ {N H A : ℕ} {f : Model → Bool}, 0 < N → 0 < A → g N H A f = true →
  ∃ m, f m = true ∧ ∀ v : ℝ, |v| ≤ 1 → Near P m v (F ((A + (H:ℤ)*v)/N))

/-- The fraction of number `y`. -/
noncomputable def frac (z : Plane) (y : ℕ) : ℝ := spot z (y % 2^z.g)

/-- The polynomial of a block is close to `G`. -/
def Close (z : Plane) (G : ℝ → ℝ) (u : Col) : Prop := ∀ j < 2^u.b, |G (spot z (u.c+j))*2^(z.P+z.J) - (Poly.eval u.q (j:ℤ) : ℤ)| ≤ u.e

theorem smooth_sound (hD : Models z.P D G2) (g0 : 0 < z.g) {f : Row → Bool} (H : smooth z D f = true) :
    ∃ T E p, f T = true ∧ RowOk z (2^z.g) 1 E p T ∧ T.K = p.length ∧ ∀ x < 2^z.g, |G2 (spot z x)*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E := by
  unfold smooth at H
  simp only [forceNat_eq] at H
  obtain ⟨m, H, near⟩ := hD (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) H
  obtain ⟨p, H, hp⟩ := lineF_sound H
  obtain ⟨T, H, ok, all⟩ := rowF_sound H
  refine ⟨T, _, p, H, ok, all, fun x hx => ?_⟩
  have h := half_line (c := 0) hx
  have two : 2^z.g/2 = 2^(z.g-1) := by
    obtain ⟨k, hk⟩ : ∃ k, z.g = k+1 := ⟨z.g-1, by omega⟩
    rw [hk, pow_succ, Nat.add_sub_cancel]; omega
  rw [two, Nat.zero_add, Nat.zero_add] at h
  have t := near _ (place_small hx)
  rw [h, show ((x : ℕ):ℝ)/((2^z.g : ℕ):ℝ) = spot z x by unfold spot; push_cast; rfl] at t
  exact near_line (J := z.J) t (hp x)

theorem cols1_sound (hC : Models z.P C G1) {K E : ℕ} {T : Row} {p : List ℤ} (hT : RowOk z (2^z.g) 1 E p T) (all : T.K = p.length)
    (nearT : ∀ x < 2^z.g, |G2 (spot z x)*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E) {f : ℕ → List Col → Bool} {b c0 m c : ℕ} {r : List Col}
    (H : cols1 z C K T b m c r f = true) (ok : ∀ u ∈ r, ColOk z c u ∧ Close z (fun r => G1 r + G2 r) u)
    (cover : ∀ y, c0 ≤ y → y < c → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b) (le : c0 ≤ c) :
    ∃ c r, f c r = true ∧ (∀ u ∈ r, ColOk z c u ∧ Close z (fun r => G1 r + G2 r) u) ∧
      (∀ y, c0 ≤ y → y < c → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b) ∧ c0 ≤ c := by
  induction m generalizing c r with
  | zero => exact ⟨c, r, H, ok, cover, le⟩
  | succ m ih =>
    unfold cols1 at H
    simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at H
    obtain ⟨⟨h1, h2⟩, H⟩ := H
    obtain ⟨a, H, near⟩ := hC (Nat.pow_pos (by decide)) h2 H
    obtain ⟨q, H, hq⟩ := lineF_sound H
    have cX : c ≤ 2^z.g := le_trans (Nat.le_add_right _ _) h1
    have H := shifted_sound hT cX H
    rw [List.take_of_length_le (by rw [move_length, all])] at H
    simp only [forceInts_eq, modF_eq, addI_eq, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨len, H⟩ := H
    refine ih H (fun u hu => ?_) (fun y y1 y2 => ?_) (le.trans (Nat.le_add_right _ _))
    · rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨⟨whole_part len _, le_rfl⟩, fun j hj => ?_⟩
        dsimp only at hj ⊢
        have t := near _ (place_small hj)
        rw [half_line hj, show ((c+j : ℕ):ℝ)/((2^z.g : ℕ):ℝ) = spot z (c+j) by unfold spot; push_cast; rfl] at t
        have n1 := near_line (J := z.J) t (hq j)
        have n2 := nearT _ (lt_of_lt_of_le (Nat.add_lt_add_left hj c) h1)
        have n3 := hT.tail c cX 0 (Nat.zero_le _)
        have n3 : (E:ℝ) ≤ T.e := by
          have := abs_nonneg (Poly.eval (move c p) ((0:ℕ):ℤ) - Poly.eval ((move c p).take T.K) ((0:ℕ):ℤ))
          exact_mod_cast (by linarith : (E:ℤ) ≤ T.e)
        have n4 := cut_bound (K := K) (Nat.le_sub_one_of_lt hj) (addL q (move c p))
        have n4 := (Int.cast_le (R := ℝ)).mpr n4
        rw [Int.cast_abs, Int.cast_sub, eval_add, eval_move, show (j:ℤ) + (c:ℤ) = ((c+j : ℕ):ℤ) by push_cast; ring, Int.cast_add, Int.cast_natCast] at n4
        rw [Nat.cast_add, Nat.cast_add]
        generalize ((Poly.eval p ((c+j : ℕ):ℤ) : ℤ):ℝ) = P at *
        generalize ((Poly.eval ((addL q (move c p)).take K) (j:ℤ) : ℤ):ℝ) = R at *
        generalize ((Poly.eval q (j:ℤ) : ℤ):ℝ) = Q at *
        generalize G1 (spot z (c+j)) = u at *
        generalize G2 (spot z (c+j)) = v at *
        generalize (2:ℝ)^(z.P+z.J) = U at *
        have a1 := abs_add_le (v*U - P) (Q + P - R)
        have a2 := abs_add_le (u*U - Q) (v*U - P + (Q + P - R))
        rw [show (u + v)*U - R = u*U - Q + (v*U - P + (Q + P - R)) by ring]
        linarith
      · have := (ok u hu).1
        exact ⟨⟨this.part, this.stop.trans (Nat.le_add_right _ _)⟩, (ok u hu).2⟩
    · by_cases k : y < c
      · obtain ⟨u, hu, h⟩ := cover y y1 k; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩

theorem cols_sound (hC : Models z.P C G1) {K E : ℕ} {T : Row} {p : List ℤ} (hT : RowOk z (2^z.g) 1 E p T) (all : T.K = p.length)
    (nearT : ∀ x < 2^z.g, |G2 (spot z x)*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E) {f : List Col → Bool} {l : List (ℕ × ℕ)}
    {c0 c : ℕ} {r : List Col} (H : cols z C K T l c r f = true) (ok : ∀ u ∈ r, ColOk z c u ∧ Close z (fun r => G1 r + G2 r) u)
    (cover : ∀ y, c0 ≤ y → y < c → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b) (le : c0 ≤ c) :
    ∃ r, f r = true ∧ (∀ u ∈ r, ColOk z (2^z.g) u ∧ Close z (fun r => G1 r + G2 r) u) ∧
      ∀ y, c0 ≤ y → y < 2^z.g → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b := by
  induction l generalizing c r with
  | nil =>
    unfold cols at H
    rw [Bool.and_eq_true, Nat.beq_eq] at H
    obtain ⟨rfl, H⟩ := H
    exact ⟨r, H, ok, cover⟩
  | cons u l ih =>
    obtain ⟨b, m⟩ := u
    obtain ⟨c, r, H, ok, cover, le⟩ := cols1_sound hC hT all nearT H ok cover le
    exact ih H ok cover le

theorem rows_sound (hS : Models z.P S F) (mg : Weighs z δ) {tabs : List Tab} (ok : ∀ T ∈ tabs, TabOk z T) {cs : List Col}
    (hc : ∀ u ∈ cs, ColOk z (2^z.g) u ∧ Close z G u) {c0 : ℕ} (cover : ∀ y, c0 ≤ y → y < 2^z.g → ∃ u ∈ cs, u.c ≤ y ∧ y < u.c + 2^u.b)
    (g0 : 0 < z.g) {Kt Y a m stop i : ℕ} {l : Marks} (places : ∀ u ∈ cs, last (2^z.g) a u.b ≤ Y)
    (H : rows z tabs hard cs S Kt Y a m stop l i = true) :
    (∀ y, i*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c0 ≤ y % 2^z.g → y ∉ listed hard l → Good δ (fun y => F (m + spot z y)) (fun y => G (frac z y)) y) ∧
    ∀ ex ∈ l, ∀ h ∈ ex.2, Lands (G (frac z h.1) + F (m + spot z h.1)) h.2.1 := by
  induction l generalizing i with
  | nil =>
    unfold rows at H
    rw [Nat.beq_eq] at H
    subst H; exact ⟨fun y a b => by omega, by simp⟩
  | cons ex l ih =>
    unfold rows at H
    simp only [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at H
    obtain ⟨⟨A0, H⟩, H2⟩ := H
    obtain ⟨ih1, ih2⟩ := ih H2
    have P0 : 0 < 2^z.g := Nat.pow_pos (by decide)
    obtain ⟨w, H, near⟩ := hS P0 A0 H
    obtain ⟨p, H, hp⟩ := lineF_sound H
    obtain ⟨r, H, hr, -⟩ := rowF_sound H
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨Kd, H, hit⟩ := H
    rw [forceList_eq] at H
    have ag : 2^(a+z.g) = 2^a*2^z.g := by rw [pow_add]
    have half : 2^(a+z.g)/2 = 2^(a+z.g-1) := by
      obtain ⟨k, hk⟩ : ∃ k, a + z.g = k+1 := ⟨a+z.g-1, by omega⟩
      rw [hk, pow_succ, Nat.add_sub_cancel]; omega
    have P2 : (2:ℝ)^z.g ≠ 0 := by positivity
    have T : ∀ x < 2^a*2^z.g, |F (m + spot z (i*2^a*2^z.g+x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ ((w.e*2^z.J : ℕ):ℝ) := by
      intro x hx
      have hx : x < 2^(a+z.g) := by rw [ag]; exact hx
      have t := near _ (place_small hx)
      have h := half_line (c := (m+i*2^a)*2^z.g) hx
      rw [half] at h
      rw [h, show ((((m+i*2^a)*2^z.g + x : ℕ):ℝ))/((2^z.g : ℕ):ℝ) = m + spot z (i*2^a*2^z.g+x) by
        unfold spot; push_cast; field_simp; ring] at t
      exact near_line (J := z.J) t (hp x)
    have in_row {i j : ℕ} {u : Col} (hu : u ∈ cs) (hi : i < 2^a) (hj : j < 2^u.b) : i*2^z.g+(u.c+j) < 2^a*2^z.g := by
      have := (hc u hu).1.stop
      calc i*2^z.g+(u.c+j) < i*2^z.g + 2^z.g := by omega
        _ = (i+1)*2^z.g := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    have one : 2^z.g ≤ 2^a*2^z.g := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have R : Fits z (fun y => F (m + spot z y)) (fun y => G (frac z y)) _ a (i*2^a*2^z.g) p cs :=
      fun u hu i' hi j hj => ⟨T _ (in_row hu hi hj), by
        have w := (hc u hu).2 j hj
        have lt : u.c + j < 2^z.g := lt_of_lt_of_le (Nat.add_lt_add_left hj _) (hc u hu).1.stop
        have e : (i*2^a*2^z.g+(i'*2^z.g+(u.c+j))) % 2^z.g = u.c+j := by
          rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
        dsimp only [frac]; rw [e]; exact w⟩
    refine ⟨fun y y0 y1 fr ns => ?_, fun ex' he => ?_⟩
    · by_cases c : (i+1)*2^a*2^z.g ≤ y
      · exact ih1 y c y1 fr fun k => ns (listed_tail k)
      obtain ⟨x, rfl⟩ : ∃ x, y = i*2^a*2^z.g + x := ⟨y - i*2^a*2^z.g, by omega⟩
      have hx : x < 2^a*2^z.g := by
        have : (i+1)*2^a*2^z.g = i*2^a*2^z.g + 2^a*2^z.g := by ring
        omega
      have fr : c0 ≤ x % 2^z.g := by rwa [Nat.add_comm, Nat.add_mul_mod_self_right] at fr
      obtain ⟨u, hu, u0, u1⟩ := cover (x % 2^z.g) fr (Nat.mod_lt _ P0)
      obtain ⟨j, hj⟩ : ∃ j, x % 2^z.g = u.c + j := ⟨x % 2^z.g - u.c, by omega⟩
      have xe : x = x/2^z.g*2^z.g + (u.c + j) := by rw [← hj, mul_comm]; exact (Nat.div_add_mod _ _).symm
      have := row_sound ok mg hr Kd (fun u hu => ⟨⟨(hc u hu).1.part, (hc u hu).1.stop.trans one⟩, places u hu⟩) R H u hu (x/2^z.g)
        (by rw [Nat.div_lt_iff_lt_mul P0]; exact hx) j (by omega) (by rw [← xe]; exact fun k => ns (listed_head k))
      rwa [← xe] at this
    · rcases List.mem_cons.mp he with rfl | he
      · exact hits_sound R hit
      · exact ih2 ex' he

/-- **Integers and fractions.** For the numbers `m + y/2^g` with a fraction `r = (y % 2^g)/2^g ≥ c/2^g`, the value
`G1 r + G2 r + F (m + y/2^g)` keeps the distance `δ` from the midpoints, and the hits have the listed results. -/
theorem lanes_sound (hC : Models z.P C G1) (hD : Models z.P D G2) (hS : Models z.P S F) (mg : Weighs z δ)
    {k K Kt Y a m c start stop : ℕ} {sizes cs : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks}
    (H : AsIf.Lgamma.lanes z C D S k K Kt Y a m c sizes cs hard cuts start stop = true) :
    (∀ y, start*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c ≤ y % 2^z.g → y ∉ listed hard cuts →
      Digamma.Clear (δ (G1 (frac z y) + G2 (frac z y)) (F (m + spot z y))) (G1 (frac z y) + G2 (frac z y) + F (m + spot z y))) ∧
    ∀ ex ∈ cuts, ∀ h ∈ ex.2, Lands (G1 (frac z h.1) + G2 (frac z h.1) + F (m + spot z h.1)) h.2.1 := by
  unfold AsIf.Lgamma.lanes at H
  rw [Bool.and_eq_true, Nat.blt_eq] at H
  obtain ⟨g0, H⟩ := H
  obtain ⟨T, E, p, H, hT, all, near⟩ := smooth_sound hD g0 H
  rw [specsF_eq] at H
  obtain ⟨ts, H, ok⟩ := tabs_sound H
  obtain ⟨cs, H, oc, cover⟩ := cols_sound (c0 := c) hC hT all near H (by simp) (fun y a b => by omega) le_rfl
  rw [Bool.and_eq_true, forceNat_eq, List.all_eq_true] at H
  exact rows_sound (G := fun r => G1 r + G2 r) hS mg ok oc cover g0 (fun u hu => Nat.ble_eq.mp (H.1 u hu)) H.2

/-! ### One function of one number -/

/-- The number `x` of a strip. -/
noncomputable def spotOf (N s M x : ℕ) : ℝ := (((M+x)*s : ℕ):ℝ)/N

theorem part_sound (hS : Models z.P S F) (mg : Weighs z δ) {ts : List Tab} (ok : ∀ T ∈ ts, TabOk z T) {Kt N s M u b i : ℕ} (N0 : 0 < N)
    (s0 : 0 < s) {cs : List Col} (hc : ∀ v ∈ cs, ColOk z (2^u) v ∧ v.b = b ∧ v.q = []) (cover : ∀ y < 2^u, ∃ v ∈ cs, v.c ≤ y ∧ y < v.c + 2^v.b)
    (_u0 : 0 < u) {ex : List (ℕ × Tree) × List (ℕ × ℕ × ℕ)} (H : part z ts cs hard S Kt N s M u b ex i = true) :
    (∀ x < 2^u, i*2^u+x ∉ hard ++ ex.2.map (fun h => h.1) → Good δ (fun y => F (spotOf N s M y)) (fun _ => 0) (i*2^u+x)) ∧
      ∀ h ∈ ex.2, Lands (0 + F (spotOf N s M h.1)) h.2.1 := by
  unfold part at H
  simp only [forceNat_eq] at H
  have half : 0 < 2^(u-1) := Nat.pow_pos (by decide)
  obtain ⟨m, H, near⟩ := hS N0 (Nat.mul_pos (by omega) s0) H
  obtain ⟨p, H, hp⟩ := lineF_sound H
  obtain ⟨r, H, hr, -⟩ := rowF_sound H
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨Kd, H, hit⟩ := H
  rw [forceList_eq] at H
  have T : ∀ x < 2^u, |F (spotOf N s M (i*2^u+x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ ((m.e*2^z.J : ℕ):ℝ) := by
    intro x hx
    have t := near _ (place_small hx)
    rw [show (((M + i*2^u + 2^(u-1))*s : ℕ):ℝ) + ((2^(u-1)*s : ℕ):ℤ)*place u x = (((M+(i*2^u+x))*s : ℕ):ℝ) by
      unfold place
      have p : (2:ℝ)^(u-1) ≠ 0 := by positivity
      push_cast; field_simp; ring] at t
    exact near_line (J := z.J) t (hp x)
  have R : Fits z (fun y => F (spotOf N s M y)) (fun _ => 0) _ 0 (i*2^u) p cs := fun v hv i' hi j hj => by
    obtain rfl : i' = 0 := by rw [pow_zero] at hi; omega
    have := (hc v hv).1.stop
    rw [Nat.zero_mul, Nat.zero_add]
    refine ⟨T _ (by omega), ?_⟩
    rw [(hc v hv).2.2]; simp [Poly.eval]
  refine ⟨fun x hx ns => ?_, hits_sound R hit⟩
  obtain ⟨v, hv, v0, v1⟩ := cover x hx
  have := row_sound ok mg hr Kd (fun v hv => ⟨(hc v hv).1, by
      unfold last; rw [(hc v hv).2.1, pow_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_add]; exact Nat.sub_le _ _⟩)
    R H v hv 0 (by decide) (x - v.c) (by omega) (by rwa [Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel' v0])
  rwa [Nat.zero_mul, Nat.zero_add, Nat.add_sub_cancel' v0] at this

theorem parts_sound (hS : Models z.P S F) (mg : Weighs z δ) {ts : List Tab} (ok : ∀ T ∈ ts, TabOk z T) {Kt N s M u b stop : ℕ} (N0 : 0 < N)
    (s0 : 0 < s) {cs : List Col} (hc : ∀ v ∈ cs, ColOk z (2^u) v ∧ v.b = b ∧ v.q = []) (cover : ∀ y < 2^u, ∃ v ∈ cs, v.c ≤ y ∧ y < v.c + 2^v.b)
    (u0 : 0 < u) {l : Marks} {i : ℕ} (H : parts z ts cs hard S Kt N s M u b stop l i = true) :
    (∀ y, i*2^u ≤ y → y < stop*2^u → y ∉ listed hard l → Good δ (fun y => F (spotOf N s M y)) (fun _ => 0) y) ∧
      ∀ ex ∈ l, ∀ h ∈ ex.2, Lands (0 + F (spotOf N s M h.1)) h.2.1 := by
  induction l generalizing i with
  | nil =>
    unfold parts at H
    rw [Nat.beq_eq] at H
    subst H; exact ⟨fun y a b => by omega, by simp⟩
  | cons ex l ih =>
    unfold parts at H
    rw [Bool.and_eq_true, forceNat_eq] at H
    obtain ⟨p1, p2⟩ := part_sound hS mg ok N0 s0 hc cover u0 H.1
    obtain ⟨ih1, ih2⟩ := ih H.2
    refine ⟨fun y y0 y1 ns => ?_, fun ex' he => ?_⟩
    · by_cases c : (i+1)*2^u ≤ y
      · exact ih1 y c y1 fun k => ns (listed_tail k)
      · obtain ⟨x, rfl⟩ : ∃ x, y = i*2^u + x := ⟨y - i*2^u, by omega⟩
        exact p1 x (by rw [Nat.add_mul, one_mul] at c; omega) fun k => ns (listed_head k)
    · rcases List.mem_cons.mp he with rfl | he
      · exact p2
      · exact ih2 ex' he

/-- **One function.** The values at the numbers `(M+y)*s/N` keep the distance `δ 0` from the midpoints, and the hits have the listed
results. -/
theorem strip_sound (hS : Models z.P S F) (mg : Weighs z δ) {Kt N s M u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} {hard : List ℕ}
    {cuts : Marks} (H : strip z S Kt N s M u b top sizes hard cuts start stop = true) :
    (∀ y, start*2^u ≤ y → y < stop*2^u → y ∉ listed hard cuts → Digamma.Clear (δ 0 (F (spotOf N s M y))) (F (spotOf N s M y))) ∧
      ∀ ex ∈ cuts, ∀ h ∈ ex.2, Lands (F (spotOf N s M h.1)) h.2.1 := by
  unfold strip at H
  rw [specsF_eq] at H
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at H
  obtain ⟨⟨⟨⟨bu, u0⟩, N0⟩, s0⟩, H⟩ := H
  obtain ⟨ts, H, ok⟩ := tabs_sound H
  obtain ⟨cs, H, oc, cover⟩ := blocksF_sound (z := z) H (by simp) (fun y a => by omega)
  have e : 0 + 2^(u-b)*2^b = 2^u := by rw [Nat.zero_add, ← pow_add, Nat.sub_add_cancel bu]
  rw [e] at oc cover
  obtain ⟨a, b⟩ := parts_sound hS mg ok N0 s0 oc cover u0 H
  refine ⟨fun y y0 y1 ns => ?_, fun ex he h hh => ?_⟩
  · have := a y y0 y1 ns
    unfold Good at this
    rwa [zero_add] at this
  · have := b ex he h hh
    rwa [zero_add] at this

end AsIfReal.Lgamma
