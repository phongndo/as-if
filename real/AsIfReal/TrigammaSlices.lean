import AsIfReal.TrigammaTiles
import AsIfReal.LgammaLanes
import AsIf.MathCore.TrigammaSlices

/-! `slices` proves for a part of the fractions what `Lgamma.lanes` proves for all of them. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Trigamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling AsIfReal.Digamma
open AsIf.Lgamma (Gen)
open AsIfReal.Lgamma (Models Close frac)
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 10000

variable {z : Plane} {hard : List ℕ} {δ : ℝ → ℝ → ℝ} {C D S : Gen} {F G G1 G2 : ℝ → ℝ} {dX c L : ℕ}

theorem smoothS_sound (hD : Models z.P D G2) {f : Row → Bool} (H : smoothS z D c L f = true) :
    ∃ T E p, f T = true ∧ RowOk z (2^L) 1 E p T ∧ T.K = p.length ∧
      ∀ x < 2^L, |G2 (spot z (c+x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E := by
  unfold smoothS at H
  simp only [forceNat_eq] at H
  rw [Bool.and_eq_true, Nat.blt_eq] at H
  obtain ⟨A0, H⟩ := H
  obtain ⟨m, H, near⟩ := hD (Nat.pow_pos (by decide)) A0 H
  obtain ⟨p, H, hp⟩ := lineF_sound H
  obtain ⟨T, H, ok, all⟩ := rowF_sound H
  refine ⟨T, _, p, H, ok, all, fun x hx => ?_⟩
  have t := near _ (place_small hx)
  rw [half_line hx, show ((c+x : ℕ):ℝ)/((2^z.g : ℕ):ℝ) = spot z (c+x) by unfold spot; push_cast; rfl] at t
  exact near_line (J := z.J) t (hp x)

theorem cols1S_sound (hC : Models z.P C G1) {K E : ℕ} {T : Row} {p : List ℤ} (hT : RowOk z (2^L) 1 E p T) (all : T.K = p.length)
    (nearT : ∀ x < 2^L, |G2 (spot z (c+x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E) {f : ℕ → List Col → Bool} {b m o : ℕ} {r : List Col}
    (H : cols1S z C K c L T b m o r f = true) (ok : ∀ u ∈ r, ColOk z (c+o) u ∧ Close z (fun r => G1 r + G2 r) u)
    (cover : ∀ y, c ≤ y → y < c+o → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b) :
    ∃ o r, f o r = true ∧ (∀ u ∈ r, ColOk z (c+o) u ∧ Close z (fun r => G1 r + G2 r) u) ∧
      ∀ y, c ≤ y → y < c+o → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b := by
  induction m generalizing o r with
  | zero => exact ⟨o, r, H, ok, cover⟩
  | succ m ih =>
    unfold cols1S at H
    simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at H
    obtain ⟨⟨h1, h2⟩, H⟩ := H
    obtain ⟨a, H, near⟩ := hC (Nat.pow_pos (by decide)) h2 H
    obtain ⟨q, H, hq⟩ := lineF_sound H
    have cX : o ≤ 2^L := le_trans (Nat.le_add_right _ _) h1
    have H := shifted_sound hT cX H
    rw [List.take_of_length_le (by rw [move_length, all])] at H
    simp only [forceInts_eq, modF_eq, addI_eq, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨len, H⟩ := H
    refine ih H (fun u hu => ?_) (fun y y1 y2 => ?_)
    · rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨⟨whole_part len _, by dsimp only; omega⟩, fun j hj => ?_⟩
        dsimp only at hj ⊢
        have t := near _ (place_small hj)
        rw [half_line hj, show ((c+o+j : ℕ):ℝ)/((2^z.g : ℕ):ℝ) = spot z (c+o+j) by unfold spot; push_cast; rfl] at t
        have n1 := near_line (J := z.J) t (hq j)
        have n2 := nearT _ (lt_of_lt_of_le (Nat.add_lt_add_left hj o) h1)
        rw [← Nat.add_assoc] at n2
        have n3 := hT.tail o cX 0 (Nat.zero_le _)
        have n3 : (E:ℝ) ≤ T.e := by
          have := abs_nonneg (Poly.eval (move o p) ((0:ℕ):ℤ) - Poly.eval ((move o p).take T.K) ((0:ℕ):ℤ))
          exact_mod_cast (by linarith : (E:ℤ) ≤ T.e)
        have n4 := cut_bound (K := K) (Nat.le_sub_one_of_lt hj) (addL q (move o p))
        have n4 := (Int.cast_le (R := ℝ)).mpr n4
        rw [Int.cast_abs, Int.cast_sub, eval_add, eval_move, show (j:ℤ) + (o:ℤ) = ((o+j : ℕ):ℤ) by push_cast; ring, Int.cast_add, Int.cast_natCast] at n4
        rw [Nat.cast_add, Nat.cast_add]
        generalize ((Poly.eval p ((o+j : ℕ):ℤ) : ℤ):ℝ) = P at *
        generalize ((Poly.eval ((addL q (move o p)).take K) (j:ℤ) : ℤ):ℝ) = R at *
        generalize ((Poly.eval q (j:ℤ) : ℤ):ℝ) = Q at *
        generalize G1 (spot z (c+o+j)) = u at *
        generalize G2 (spot z (c+o+j)) = v at *
        generalize (2:ℝ)^(z.P+z.J) = U at *
        have a1 := abs_add_le (v*U - P) (Q + P - R)
        have a2 := abs_add_le (u*U - Q) (v*U - P + (Q + P - R))
        rw [show (u + v)*U - R = u*U - Q + (v*U - P + (Q + P - R)) by ring]
        linarith
      · have := (ok u hu).1
        exact ⟨⟨this.part, this.stop.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩, (ok u hu).2⟩
    · by_cases k : y < c+o
      · obtain ⟨u, hu, h⟩ := cover y y1 k; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
      · exact ⟨_, List.mem_cons_self, by dsimp only; omega, by dsimp only; omega⟩

theorem colsS_sound (hC : Models z.P C G1) {K E c1 : ℕ} {T : Row} {p : List ℤ} (hT : RowOk z (2^L) 1 E p T) (all : T.K = p.length)
    (nearT : ∀ x < 2^L, |G2 (spot z (c+x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E) {f : List Col → Bool} {l : List (ℕ × ℕ)}
    {o : ℕ} {r : List Col} (H : colsS z C K c L c1 T l o r f = true) (ok : ∀ u ∈ r, ColOk z (c+o) u ∧ Close z (fun r => G1 r + G2 r) u)
    (cover : ∀ y, c ≤ y → y < c+o → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b) :
    ∃ r, f r = true ∧ (∀ u ∈ r, ColOk z (2^z.g) u ∧ Close z (fun r => G1 r + G2 r) u) ∧
      ∀ y, c ≤ y → y < c1 → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b := by
  induction l generalizing o r with
  | nil =>
    unfold colsS at H
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at H
    obtain ⟨⟨rfl, top⟩, H⟩ := H
    exact ⟨r, H, fun u hu => ⟨⟨(ok u hu).1.part, (ok u hu).1.stop.trans top⟩, (ok u hu).2⟩, cover⟩
  | cons u l ih =>
    obtain ⟨b, m⟩ := u
    obtain ⟨o, r, H, ok, cover⟩ := cols1S_sound hC hT all nearT H ok cover
    exact ih H ok cover

theorem rowsS_sound (dz : dX ≤ z.d) (hS : Models z.P S F) (mg : Weighs z δ) {tabs : List Tab} (ok : ∀ T ∈ tabs, TilesOk dX z T) {cs : List Col}
    (hc : ∀ u ∈ cs, ColOk z (2^z.g) u ∧ Close z G u) {c0 c1 : ℕ} (cover : ∀ y, c0 ≤ y → y < c1 → ∃ u ∈ cs, u.c ≤ y ∧ y < u.c + 2^u.b)
    (g0 : 0 < z.g) {Kt Y a m stop i : ℕ} {l : Marks} (places : ∀ u ∈ cs, last (2^z.g) a u.b ≤ Y)
    (H : rowsS z dX tabs hard cs S Kt Y a m stop l i = true) :
    (∀ y, i*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c0 ≤ y % 2^z.g → y % 2^z.g < c1 → y ∉ listed hard l → Good δ (fun y => F (m + spot z y)) (fun y => G (frac z y)) y) ∧
    ∀ ex ∈ l, ∀ h ∈ ex.2, Lands (G (frac z h.1) + F (m + spot z h.1)) h.2.1 := by
  induction l generalizing i with
  | nil =>
    unfold rowsS at H
    rw [Nat.beq_eq] at H
    subst H; exact ⟨fun y a b => by omega, by simp⟩
  | cons ex l ih =>
    unfold rowsS at H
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
    refine ⟨fun y y0 y1 fr fr1 ns => ?_, fun ex' he => ?_⟩
    · by_cases c : (i+1)*2^a*2^z.g ≤ y
      · exact ih1 y c y1 fr fr1 fun k => ns (listed_tail k)
      obtain ⟨x, rfl⟩ : ∃ x, y = i*2^a*2^z.g + x := ⟨y - i*2^a*2^z.g, by omega⟩
      have hx : x < 2^a*2^z.g := by
        have : (i+1)*2^a*2^z.g = i*2^a*2^z.g + 2^a*2^z.g := by ring
        omega
      have fr : c0 ≤ x % 2^z.g := by rwa [Nat.add_comm, Nat.add_mul_mod_self_right] at fr
      have fr1 : x % 2^z.g < c1 := by rwa [Nat.add_comm, Nat.add_mul_mod_self_right] at fr1
      obtain ⟨u, hu, u0, u1⟩ := cover (x % 2^z.g) fr fr1
      obtain ⟨j, hj⟩ : ∃ j, x % 2^z.g = u.c + j := ⟨x % 2^z.g - u.c, by omega⟩
      have xe : x = x/2^z.g*2^z.g + (u.c + j) := by rw [← hj, mul_comm]; exact (Nat.div_add_mod _ _).symm
      have := row_tiles ok dz mg hr Kd (fun u hu => ⟨⟨(hc u hu).1.part, (hc u hu).1.stop.trans one⟩, places u hu⟩) R H u hu (x/2^z.g)
        (by rw [Nat.div_lt_iff_lt_mul P0]; exact hx) j (by omega) (by rw [← xe]; exact fun k => ns (listed_head k))
      rwa [← xe] at this
    · rcases List.mem_cons.mp he with rfl | he
      · exact hits_sound R hit
      · exact ih2 ex' he

/-- **Integers and a part of the fractions.** For the numbers `m + y/2^g` with a fraction `r = (y % 2^g)/2^g` between `c/2^g` and
`c1/2^g`, the value `G1 r + G2 r + F (m + y/2^g)` keeps the distance `δ` from the midpoints, and the hits have the listed results. -/
theorem slices_sound (hC : Models z.P C G1) (hD : Models z.P D G2) (hS : Models z.P S F) (mg : Weighs z δ)
    {k K Kt Y a m c1 start stop : ℕ} {sizes cs : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks}
    (H : slices z C D S dX k K Kt Y a m c L c1 sizes cs hard cuts start stop = true) :
    (∀ y, start*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c ≤ y % 2^z.g → y % 2^z.g < c1 → y ∉ listed hard cuts →
      Digamma.Clear (δ (G1 (frac z y) + G2 (frac z y)) (F (m + spot z y))) (G1 (frac z y) + G2 (frac z y) + F (m + spot z y))) ∧
    ∀ ex ∈ cuts, ∀ h ∈ ex.2, Lands (G1 (frac z h.1) + G2 (frac z h.1) + F (m + spot z h.1)) h.2.1 := by
  unfold slices at H
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at H
  obtain ⟨⟨g0, dz⟩, H⟩ := H
  obtain ⟨T, E, p, H, hT, all, near⟩ := smoothS_sound hD H
  rw [specsF_eq] at H
  obtain ⟨ts, H, ok⟩ := tabs_tiles dz H
  obtain ⟨cs, H, oc, cover⟩ := colsS_sound hC hT all near H (by simp) (fun y a b => by omega)
  rw [Bool.and_eq_true, forceNat_eq, List.all_eq_true] at H
  exact rowsS_sound (G := fun r => G1 r + G2 r) dz hS mg ok oc cover g0 (fun u hu => Nat.ble_eq.mp (H.1 u hu)) H.2

end AsIfReal.Trigamma
