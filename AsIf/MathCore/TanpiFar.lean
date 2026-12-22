import AsIf.MathCore.TanpiTile

/-! What the checks of a tile say. -/

namespace AsIf.Tanpi
open MathCore Real32 Poly Sincos Packed Sweep
open EFT.Lane (forceInt forceInt_eq)

/-- The distance to the nearest odd multiple of `H` is the distance to all of them. -/
theorem far_of_mod {P H z : Int} {d : Nat} (hH : 0 < H) (h : (d:Int) ≤ (P % (2*H) - H).natAbs)
    (hz : z % 2 = 1) : d ≤ (P - z*H).natAbs := by
  have r0 := Int.emod_nonneg P (show 2*H ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos P (show 0 < 2*H by omega)
  have e := Int.mul_ediv_add_emod P (2*H)
  obtain ⟨k, hk⟩ : ∃ k, z = 2*(P/(2*H)) + 1 + 2*k := ⟨(z - 2*(P/(2*H)) - 1)/2, by omega⟩
  generalize P % (2*H) = r at *
  generalize P/(2*H) = q at *
  have e2 : P - z*H = r - H - 2*(k*H) := by rw [← e, hk]; grind
  rw [e2]
  rcases Int.lt_trichotomy k 0 with lt | rfl | gt
  · have := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.le_of_lt hH)
    generalize k*H = A at *
    omega
  · omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.le_of_lt hH)
    generalize k*H = A at *
    omega

/-- `X` is far from `z*H`, and `T/B` is close to `X`. -/
theorem far_of_close {X P B M T ρ D H z : Int} {d : Nat} (hM : 0 < M) (hB : M ≤ B)
    (ρ0 : 0 ≤ ρ) (lo : P*B ≤ T) (hi : T < P*B + B) (near : (X*B - T).natAbs ≤ ρ)
    (room : ((d:Int)+1)*M + ρ ≤ D*M) (far : D ≤ (X - z*H).natAbs) : d ≤ (P - z*H).natAbs := by
  apply Nat.le_of_not_lt
  intro lt
  generalize z*H = Z at *
  have r1 : (d+1)*M ≤ D*M := by omega
  have r2 := Int.le_of_mul_le_mul_right r1 hM
  have e : (D - d - 1)*M = D*M - ((d:Int)+1)*M := by grind
  have key : ∀ δ : Int, D - d ≤ δ - 1 → (δ-1)*B ≤ ρ → False := fun δ h1 h2 => by
    have a := Int.mul_le_mul_of_nonneg_left hB (show 0 ≤ δ - 1 by omega)
    have b := Int.mul_le_mul_of_nonneg_right (show D - d ≤ δ - 1 by omega) (Int.le_of_lt hM)
    have c : (D-d)*M = (D-d-1)*M + M := by grind
    omega
  rcases Int.le_total P X with le | le
  · refine key (X-P) (by omega) ?_
    have : (X-P-1)*B = X*B - (P*B + B) := by grind
    omega
  · refine key (P-X) (by omega) ?_
    have : (P-X-1)*B = P*B - B - X*B := by grind
    omega

theorem size_nonneg (l : List Int) (h : Nat) : (0:Int) ≤ (size l h : Nat) := Int.natCast_nonneg _

namespace Tile
variable {t : Tile}

theorem half_pos : 0 < t.half := by unfold half; exact Int.pow_pos (by decide)

theorem single_sound {skip : List Nat} {n a : Nat} (h : t.single skip n a = true) {m : Nat}
    (lo : a ≤ m) (hi : m < a+n) (hm : m ∉ skip) {z : Int} (hz : z % 2 = 1) :
    t.margin ≤ (t.target m - z*t.half).natAbs := by
  unfold single at h
  simp only [forceInts_eq, forceInt_eq, forceNat_eq] at h
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases e : a = m
    · subst e
      rcases h.1 with c | c
      · rw [List.contains_eq_mem] at c; exact absurd (of_decide_eq_true c) hm
      · exact far_of_mod half_pos c hz
    · exact ih (a := a+1) (by omega) (by omega) h.2

/-- Exact division of the target. -/
theorem target_spec {m : Int} (pos : 0 < t.bot m) :
    t.target m*t.bot m ≤ t.top m*2^(t.unit-t.p) ∧
      t.top m*2^(t.unit-t.p) < t.target m*t.bot m + t.bot m := by
  unfold target
  have e := Int.mul_ediv_add_emod (t.top m*2^(t.unit-t.p)) (t.bot m)
  have a := Int.emod_nonneg (t.top m*2^(t.unit-t.p)) (show t.bot m ≠ 0 by omega)
  have b := Int.emod_lt_of_pos (t.top m*2^(t.unit-t.p)) pos
  rw [Int.mul_comm (t.bot m)] at e
  omega

theorem clear_sound {a : Nat} {M : Int} {c : Piece} (h : t.clear a M c = true) (hM : 0 < M)
    {n : Nat} (hn : n < c.len) (hB : M ≤ t.bot (a+n : Nat)) (hm : n ∉ c.skip) {z : Int}
    (hz : z % 2 = 1) : t.margin ≤ (t.target (a+n : Nat) - z*t.half).natAbs := by
  unfold clear at h
  cases he : c.q.isEmpty with
  | true =>
    rw [he, Bool.cond_true] at h
    exact single_sound h (by omega) (by omega) (by
      intro mem
      obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
      rw [show x = n by omega] at hx
      exact hm hx) hz
  | false =>
    rw [he, Bool.cond_false] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, forceMoments_eq] at h
    obtain ⟨⟨⟨⟨close, w1⟩, w2⟩, len⟩, sw⟩ := h
    have far := sweep_sound (moments_of (73+3*c.k) c.k) sw (show n < c.blocks*2^c.k by omega) hm hz
    rw [show c.w-t.h-71+71 = c.w-t.h by omega] at far
    unfold Tile.close at close
    rw [forceInts_eq, forceInts_eq, product_eq, forceInts_eq, decide_eq_true_eq] at close
    have near := size_bound (add (scale (2^(t.unit-c.w)) (mul c.q (move a (line (!t.flip) t.g))))
      (scale (-2^(t.unit-t.p)) (move a (line t.flip t.g)))) (x := (n:Int)) (h := c.len) (by omega)
    have cast : ((n:Nat):Int) + (a:Nat) = ((a+n : Nat) : Int) := by omega
    rw [eval_add, eval_scale, eval_scale, eval_mul, eval_move, eval_move, cast] at near
    change (_*(_*t.bot (a+n : Nat)) + _*t.top (a+n : Nat)).natAbs ≤ _ at near
    generalize size (add (scale (2^(t.unit-c.w)) (mul c.q (move a (line (!t.flip) t.g))))
      (scale (-2^(t.unit-t.p)) (move a (line t.flip t.g)))) c.len = ρ at *
    have s := target_spec (t := t) (m := (a+n : Nat)) (by omega)
    generalize t.target (a+n : Nat) = P at *
    generalize t.top (a+n : Nat) = T at *
    generalize t.bot (a+n : Nat) = B at *
    have p : (0:Int) < 2^(t.unit-c.w) := Int.pow_pos (by decide)
    have eH : t.half = 2^(c.w-t.h)*2^(t.unit-c.w) := by
      unfold half; rw [← Int.pow_add]; congr 1; omega
    refine far_of_close (X := eval c.q n*2^(t.unit-c.w)) (ρ := (ρ:Int)) (D := (c.D:Int)*2^(t.unit-c.w))
      hM hB (Int.natCast_nonneg _) s.1 s.2 ?_ close ?_
    · rw [show eval c.q n*2^(t.unit-c.w)*B - T*2^(t.unit-t.p) =
        2^(t.unit-c.w)*(eval c.q n*B) + -2^(t.unit-t.p)*T by grind]
      omega
    · rw [eH]
      generalize (2:Int)^(t.unit-c.w) = S at *
      rw [show eval c.q n*S - z*(2^(c.w-t.h)*S) = (eval c.q n - z*2^(c.w-t.h))*S by grind,
        Int.natAbs_mul, Int.natCast_mul, show ((S.natAbs : Nat) : Int) = S by omega]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt p)

theorem clearFrom_sound {M : Int} (hM : 0 < M) (hB : ∀ m : Nat, t.m0 ≤ m → m < t.m1 → M ≤ t.bot m)
    {a : Nat} {l : List Piece} (h : t.clearFrom M a l = true) (ha : t.m0 ≤ a) {m : Nat} (lo : a ≤ m)
    (hi : m < t.m1) (hm : m ∉ pointsFrom a l) {z : Int} (hz : z % 2 = 1) :
    t.margin ≤ (t.target m - z*t.half).natAbs := by
  induction l generalizing a with
  | nil =>
    unfold clearFrom at h
    have := Nat.le_of_ble_eq_true h
    omega
  | cons c l ih =>
    simp only [clearFrom, Bool.and_eq_true, forceNat_eq] at h
    simp only [pointsFrom, List.mem_append, List.mem_map, not_or] at hm
    by_cases inside : m < a + c.len
    · have := clear_sound h.1 hM (n := m-a) (by omega)
        (by rw [show a+(m-a) = m by omega]; exact hB m (by omega) hi)
        (fun mem => hm.1 ⟨m-a, mem, by omega⟩) hz
      rwa [show a+(m-a) = m by omega] at this
    · exact ih h.2 (by omega) (by omega) hm.2

/-- The conditions of `inside`. -/
theorem inside_spec (h : t.inside = true) : 25 ≤ t.g ∧ t.g + t.sh ≤ 48 ∧ t.m1-1 ≤ 2^(t.g-2) ∧ 1 ≤ t.m0 ∧
    t.m0 < t.m1 ∧ t.p ≤ 100 ∧ t.h ≤ 150 ∧ t.e ≤ 200 ∧ t.es ≤ 200 ∧ t.ec ≤ 200 := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩ := h
  exact ⟨a, b, c, d, e, f, g, h, i, j⟩

/-- Both polynomials are monotone. -/
theorem mono (h : t.inside = true) {m : Nat} (lo : t.m0 ≤ m) (hi : m < t.m1) :
    t.top t.least ≤ t.top m ∧ t.top m ≤ t.top t.most ∧ t.bot t.most ≤ t.bot m ∧
      t.bot m ≤ t.bot t.least := by
  obtain ⟨g1, g2, top, -⟩ := inside_spec h
  unfold least most Tile.top bot
  have a1 := sin_mono (g := t.g) (by omega) lo (by omega)
  have a2 := sin_mono (g := t.g) (a := m) (b := t.m1-1) (by omega) (by omega) top
  have b1 := cos_anti (g := t.g) (by omega) lo (by omega)
  have b2 := cos_anti (g := t.g) (a := m) (b := t.m1-1) (by omega) (by omega) top
  cases t.flip
  · exact ⟨a1, a2, b2, b1⟩
  · exact ⟨b2, b1, a1, a2⟩

theorem far_sound (ok : t.inside = true) (pos : 0 < t.bot t.most) (h : t.far = true) {m : Nat}
    (lo : t.m0 ≤ m) (hi : m < t.m1) (hm : m ∉ t.points) {z : Int} (hz : z % 2 = 1) :
    t.margin ≤ (t.target m - z*t.half).natAbs := by
  unfold far at h
  rw [forceInt_eq] at h
  exact clearFrom_sound pos (fun m lo hi => (mono ok lo hi).2.2.1) h (Nat.le_refl _) lo hi hm hz

end Tile
end AsIf.Tanpi
