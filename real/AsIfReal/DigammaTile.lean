import AsIfReal.DigammaCell
import AsIf.MathCore.DigammaPlane

/-! A tile keeps a sum of two functions away from the rounding midpoints. -/

namespace AsIfReal.Digamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling
open AsIf.Cell (forceInts_eq spec ones moveI_eq stretchI_eq stretch_length eval_stretch)

set_option maxRecDepth 10000

/-- From a bound at the smallest step to all steps. -/
theorem away_of {Y δ : ℝ} {h : ℕ} (h24 : 24 ≤ h) (hD : δ*2^25 < 2^h) (lo : 2^h ≤ |Y|)
    (H : (|Y| < 2^(h+1) ∧ ∀ z : ℤ, z % 2 = 1 → δ < |Y - z*2^(h-24)|) ∨ ∀ z : ℤ, δ < |Y - z*2^(h-24)|) : Away δ Y := by
  intro z j z0 z1 odd
  have flip (m : ℤ) : |(|Y| - m*2^(h-24))| = |Y - m*2^(h-24)| ∨ |(|Y| - m*2^(h-24))| = |Y - (-m : ℤ)*2^(h-24)| := by
    rcases abs_cases Y with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact .inl rfl
    · right; rw [← abs_neg]; congr 1; push_cast; ring
  rcases lt_or_ge j ((h:ℤ)-24) with lt | ge
  · exact below hD lo z1 (by omega)
  rcases H with ⟨up, H⟩ | H
  · rcases ge.eq_or_lt with eq | gt
    · rw [← eq, show (h:ℤ) - 24 = ((h-24 : ℕ) : ℤ) by omega, zpow_natCast]
      have f := flip z
      push_cast at f
      rcases f with e | e <;> rw [e]
      · have := H z (by omega); push_cast at this; exact this
      · have := H (-z) (by omega); push_cast at this; exact this
    · exact beyond hD up z0 (by omega)
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, (z:ℝ)*2^j = q*2^(h-24) := by
      refine ⟨z*2^(j - ((h:ℤ)-24)).toNat, ?_⟩
      push_cast
      rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 2; omega
    rw [hq]
    have f := flip q
    push_cast at f
    rcases f with e | e <;> rw [e]
    · have := H q; push_cast at this; exact this
    · have := H (-q); push_cast at this; exact this

/-! ### Bounds of polynomials -/

theorem size_bound {B x : ℕ} (hx : x ≤ B) (l : List ℤ) : |Poly.eval l x| ≤ AsIf.Digamma.size B l := by
  induction l with
  | nil => simp [Poly.eval, AsIf.Digamma.size]
  | cons a l ih =>
    simp only [Poly.eval, AsIf.Digamma.size]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg x)]
    exact mul_le_mul (by exact_mod_cast hx) ih (abs_nonneg _) (Int.natCast_nonneg B)

theorem head_bound {B x : ℕ} (hx : x ≤ B) (l : List ℤ) : |Poly.eval l x - l.headD 0| ≤ (B*AsIf.Digamma.size B l.tail : ℕ) := by
  cases l with
  | nil => simp [Poly.eval, AsIf.Digamma.size]
  | cons a l =>
    simp only [Poly.eval, List.headD_cons, List.tail_cons, add_sub_cancel_left]
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg x)]; push_cast
    exact mul_le_mul (by exact_mod_cast hx) (size_bound hx l) (abs_nonneg _) (Int.natCast_nonneg B)

theorem ones_mono (B : ℕ) {m n : ℕ} (h : m ≤ n) : ones B m ≤ ones B n := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := by omega
            exact le_rfl
  | succ n ih => cases m with
    | zero => exact Nat.zero_le _
    | succ m => exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (ih (by omega))) _

/-! ### Coefficients modulo a power of two -/

theorem same_iff {m : ℕ} {a : List ℕ} {b : List ℤ} : Same m a b ↔ List.Forall₂ (fun (x : ℕ) (y : ℤ) => (x:ℤ) ≡ y [ZMOD ((2^m : ℕ) : ℤ)]) a b := by
  unfold Same
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x a ih => cases b with
    | nil => simp
    | cons y b => rw [List.map_cons, List.map_cons, List.cons.injEq, ih, List.forall₂_cons, Int.natCast_emod]; rfl

theorem _root_.AsIf.Digamma.Same.mono {m m' : ℕ} {a : List ℕ} {b : List ℤ} (h : Same m a b) (le : m' ≤ m) : Same m' a b := by
  rw [same_iff] at h ⊢
  exact h.imp fun x y e => e.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 le))

theorem _root_.AsIf.Digamma.Same.twice {m : ℕ} {a : List ℕ} {b : List ℤ} (h : Same m a b) : Same m (a.map (· * 2)) (b.map (· * 2)) := by
  rw [same_iff] at h ⊢
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (by push_cast; exact h.mul_right 2) ih

theorem _root_.AsIf.Digamma.Same.bump {m : ℕ} {a : List ℕ} {b : List ℤ} (h : Same m a b) (c : ℕ) :
    Same m ((a.headD 0 + c)::a.tail) ((b.headD 0 + (c:ℤ))::b.tail) := by
  rw [same_iff] at h ⊢
  cases h with
  | nil => exact .cons (by simp only [List.headD_nil]; push_cast; exact Int.ModEq.rfl) .nil
  | cons h t => exact .cons (by simp only [List.headD_cons]; push_cast; exact h.add_right _) t

theorem same_residues (m : ℕ) (b : List ℤ) : Same m (b.map (residue (2^m))) b := by
  rw [same_iff]
  induction b with
  | nil => exact .nil
  | cons y b ih => exact .cons (by rw [residue_cast (Nat.pow_pos (by decide))]; exact Int.mod_modEq _ _) ih

theorem eval_twice (b : List ℤ) (x : ℤ) : Poly.eval (b.map (· * 2)) x = Poly.eval b x*2 := by
  induction b with
  | nil => simp [Poly.eval]
  | cons a b ih => simp only [List.map_cons, Poly.eval, ih]; ring

theorem eval_bump (b : List ℤ) (c x : ℤ) : Poly.eval ((b.headD 0 + c)::b.tail) x = Poly.eval b x + c := by
  cases b with
  | nil => simp [Poly.eval]
  | cons a b => simp only [List.headD_cons, List.tail_cons, Poly.eval]; ring

theorem modF_eq {α : Type} (M : ℕ) (l : List ℤ) (f : List ℕ → α) : modF M l f = f (l.map (residue M)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [modF, forceNat_eq, ih, List.map_cons]

/-! ### One tile -/

variable {z : Plane} {a b s E1 E2 : ℕ} {p q : List ℤ} {skip : List ℕ} {δ : ℝ → ℝ → ℝ} {Ψ Γ : ℕ → ℝ}

/-- `h` holds the coefficients of `p`, `c0` is the first one, and `v` bounds the rest of the values for places up to `B` with
the error `E`. -/
structure Part (z : Plane) (B : ℕ) (h : List ℕ) (c0 : ℤ) (v E : ℕ) (p : List ℤ) : Prop where
  same : Same (z.W-1) h p
  len : p.length ≤ z.d
  head : ∀ x : ℕ, x ≤ B → |Poly.eval p x - c0| + E ≤ v

/-- A table holds the packed powers. -/
structure TabOk (z : Plane) (T : Tab) : Prop where
  X : T.X = specOf z.w (at2 (2^z.g) T.b) (2^(T.b+T.a)) 0 z.d
  R : T.R = specOf z.w (fun k => k%2^T.b) (2^(T.b+T.a)) 0 z.d
  O : T.O = ones (last (2^z.g) T.a T.b) z.d + ones (2^T.b-1) z.d

/-- The margin of the plane is at least `δ`, a function of both parts. -/
def Weighs (z : Plane) (δ : ℝ → ℝ → ℝ) : Prop := ∀ (C ψ : ℝ) (Q S V : ℕ), |C| * 2^(z.P+z.J) ≤ Q → |ψ| * 2^(z.P+z.J) ≤ S →
  |C+ψ| * 2^(z.P+z.J) ≤ V → δ C ψ * 2^(z.P+z.J) ≤ (z.margin (z.P+z.J) Q S V : ℝ)/2^48

theorem place_le {N a b i j : ℕ} (hi : i < 2^a) (hj : j < 2^b) : i*N+j ≤ last N a b := by
  unfold last
  have : i ≤ 2^a-1 := by omega
  have := Nat.mul_le_mul_right N this
  omega

theorem lane_at {a b i j N : ℕ} (hi : i < 2^a) (hj : j < 2^b) :
    ∃ k, k < 2^(b+a) ∧ k%2^b = j ∧ at2 N b k = i*N+j := by
  have pb : 0 < 2^b := Nat.pow_pos (by decide)
  have d : (i*2^b+j)/2^b = i := by rw [mul_comm, Nat.mul_add_div pb, Nat.div_eq_of_lt hj, add_zero]
  have m : (i*2^b+j)%2^b = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  refine ⟨i*2^b+j, ?_, m, by unfold at2; rw [d, m]⟩
  calc i*2^b + j < i*2^b + 2^b := by omega
    _ = (i+1)*2^b := by ring
    _ ≤ 2^a*2^b := Nat.mul_le_mul_right _ hi
    _ = _ := by rw [pow_add]; ring

theorem at_le {N a b k : ℕ} (hk : k < 2^(b+a)) : at2 N b k ≤ last N a b := by
  have pb : 0 < 2^b := Nat.pow_pos (by decide)
  exact place_le (by rw [Nat.div_lt_iff_lt_mul pb, ← pow_add, add_comm a]; exact hk) (Nat.mod_lt k pb)

/-- `y` is away from the midpoints, `δ` is small, and `y` is not tiny. -/
def Clear (δ y : ℝ) : Prop := Away δ y ∧ δ*2^25 < |y| ∧ 1/2^100 ≤ |y|

set_option simprocs false in
theorem leaf_sound {T : Tab} (ok : TabOk z T) (mg : Weighs z δ) (d0 : 0 < z.d) {ph qh : List ℕ} {p0 q0 : ℤ} {v1 v2 : ℕ}
    (hp : Part z (last (2^z.g) T.a T.b) ph p0 v1 E1 p) (hq : Part z (2^T.b-1) qh q0 v2 E2 q)
    (H : z.leaf T skip s ph p0 v1 E1 qh q0 v2 E2 = true) {i j : ℕ} (hi : i < 2^T.a) (hj : j < 2^T.b)
    (ns : s+(i*2^z.g+j) ∉ skip) {C ψ : ℝ} (h1 : |ψ*2^(z.P+z.J) - (Poly.eval p ((i*2^z.g+j : ℕ) : ℤ) : ℤ)| ≤ E1)
    (h2 : |C*2^(z.P+z.J) - (Poly.eval q (j : ℤ) : ℤ)| ≤ E2) : Clear (δ C ψ) (C+ψ) := by
  obtain ⟨k, kl, km, ka⟩ := lane_at (N := 2^z.g) hi hj
  have pb : 0 < 2^T.b := Nat.pow_pos (by decide)
  have b1 := hp.head _ (place_le (N := 2^z.g) hi hj)
  have b2 := hq.head _ (Nat.le_sub_one_of_lt hj)
  unfold Plane.leaf at H
  simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at H
  obtain ⟨c, hc⟩ : ∃ c, c = (p0+q0).natAbs := ⟨_, rfl⟩
  rw [← hc] at H
  obtain ⟨m, hm⟩ : ∃ m, m = z.margin (z.P+z.J) (q0.natAbs+v2) (p0.natAbs+v1) (c+(v1+v2)) := ⟨_, rfl⟩
  rw [← hm] at H
  obtain ⟨D, hD⟩ : ∃ D, D = m/2^48 + 1 + E1 + E2 := ⟨_, rfl⟩
  rw [← hD] at H
  generalize Nat.log2 (c-(v1+v2)) = h at H
  obtain ⟨v, hv⟩ : ∃ v, v = h - 24 - z.t := ⟨_, rfl⟩
  rw [← hv] at H
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, H⟩ := H
  have vt : v + z.t = h - 24 := by omega
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2^(z.P+z.J) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  have w := mg C ψ (q0.natAbs+v2) (p0.natAbs+v1) (c+(v1+v2))
  rw [← hm, ← hU] at w
  rw [← hU] at h1 h2
  obtain ⟨x, hx⟩ : ∃ x, x = Poly.eval p ((i*2^z.g+j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Poly.eval q (j:ℤ) := ⟨_, rfl⟩
  rw [← hx] at h1 b1
  rw [← hy] at h2 b2
  have b1 : |(x:ℝ) - p0| + E1 ≤ v1 := by exact_mod_cast b1
  have b2 : |(y:ℝ) - q0| + E2 ≤ v2 := by exact_mod_cast b2
  have hc : (c:ℝ) = |(p0:ℝ) + q0| := by rw [hc, Nat.cast_natAbs, Int.cast_abs, Int.cast_add]
  have e1 : |ψ*U| ≤ ((p0.natAbs + v1 : ℕ):ℝ) := by
    have t := abs_add_le (ψ*U - x) ((x - p0) + p0)
    have t2 := abs_add_le ((x:ℝ) - p0) p0
    rw [show ψ*U - x + ((x - p0) + p0) = ψ*U by ring] at t
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; linarith
  have e2 : |C*U| ≤ ((q0.natAbs + v2 : ℕ):ℝ) := by
    have t := abs_add_le (C*U - y) ((y - q0) + q0)
    have t2 := abs_add_le ((y:ℝ) - q0) q0
    rw [show C*U - y + ((y - q0) + q0) = C*U by ring] at t
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; linarith
  have e3 : |(C+ψ)*U - (x+y)| ≤ E1 + E2 := by
    have t := abs_add_le (ψ*U - x) (C*U - y)
    rw [show ψ*U - x + (C*U - y) = (C+ψ)*U - (x+y) by ring] at t; linarith
  have e4 : |(C+ψ)*U - (p0+q0)| ≤ v1 + v2 := by
    have t := abs_add_le ((C+ψ)*U - (x+y)) ((x - p0) + (y - q0))
    have t2 := abs_add_le ((x:ℝ) - p0) (y - q0)
    rw [show (C+ψ)*U - (x+y) + ((x - p0) + (y - q0)) = (C+ψ)*U - (p0+q0) by ring] at t
    linarith
  have up : |(C+ψ)*U| ≤ ((c + (v1+v2) : ℕ):ℝ) := by
    have t := abs_add_le ((C+ψ)*U - (p0+q0)) (p0+q0)
    rw [sub_add_cancel, ← hc] at t; push_cast; linarith
  have low : (2:ℝ)^h ≤ |(C+ψ)*U| := by
    have t := abs_add_le ((p0+q0) - (C+ψ)*U) ((C+ψ)*U)
    rw [sub_add_cancel, ← hc, abs_sub_comm] at t
    have n : 2^h + (v1+v2) ≤ c := by
      have : 0 < 2^h := Nat.pow_pos (by decide)
      omega
    have n : (2:ℝ)^h + (v1+v2) ≤ c := by exact_mod_cast n
    linarith
  -- The margin.
  rw [abs_mul, abs_of_pos U0] at e1 e2
  have w := w e2 e1 (by rw [← abs_of_pos U0, ← abs_mul]; exact up)
  have room : δ C ψ*U + (E1 + E2) < D := by
    have f : (m:ℝ)/2^48 < ((m/2^48 + 1 : ℕ):ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_mul_div_succ m (show 0 < 2^48 by decide)
      rw [mul_comm] at this
      have := (Nat.cast_lt (α := ℝ)).mpr this
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [hD]; push_cast at f ⊢; linarith
  have E0 : (0:ℝ) ≤ E1 + E2 := by positivity
  have c2 : (D:ℝ)*2^25 < 2^h := by
    have := (Nat.cast_lt (α := ℝ)).mpr c2
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have tight : δ C ψ*2^25 < |C+ψ| := by
    refine lt_of_mul_lt_mul_right (a := U) ?_ U0.le
    calc δ C ψ*2^25*U = δ C ψ*U*2^25 := by ring
      _ ≤ (D:ℝ)*2^25 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < 2^h := c2
      _ ≤ |C+ψ| * U := by rwa [abs_mul, abs_of_pos U0] at low
  have large : 1/2^100 ≤ |C+ψ| := by
    refine le_of_mul_le_mul_right (a := U) ?_ U0
    have : U ≤ 2^h*2^100 := by rw [hU, ← pow_add]; exact pow_le_pow_right₀ one_le_two c5
    rw [abs_mul, abs_of_pos U0] at low
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  suffices K : Away (δ C ψ*U) ((C+ψ)*U) by
    refine ⟨?_, tight, large⟩
    have := K.scale (-((z.P+z.J : ℕ):ℤ))
    rwa [zpow_neg, zpow_natCast, ← hU, mul_assoc, mul_assoc, mul_inv_cancel₀ U0.ne', mul_one, mul_one] at this
  refine away_of (h := h) (by omega) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) c2) low ?_
  -- The lanes.
  obtain ⟨r, H, own⟩ := ownP_true H
  have kr : k ∉ r := fun mem => ns (by have := own k mem; rwa [ka] at this)
  have hO : ones (last (2^z.g) T.a T.b) p.length + ones (2^T.b-1) q.length ≤ T.O := by
    rw [ok.O]; exact Nat.add_le_add (ones_mono _ hp.len) (ones_mono _ hq.len)
  have hsp := hp.same.mono (show v+z.t+1 ≤ z.W-1 by omega)
  have hsq := hq.same.mono (show v+z.t+1 ≤ z.W-1 by omega)
  have bx : ∀ k < 2^(T.b+T.a), at2 (2^z.g) T.b k ≤ last (2^z.g) T.a T.b := fun k hk => at_le hk
  have br : ∀ k < 2^(T.b+T.a), k%2^T.b ≤ 2^T.b-1 := fun k _ => Nat.le_sub_one_of_lt (Nat.mod_lt k pb)
  rw [ok.X, ok.R] at H
  rcases o : Nat.blt (c+(v1+v2)) (2^(h+1)) with _ | _ <;> rw [o] at H
  · right; intro n
    simp only [Bool.cond_false, dupF_map] at H
    have hO' : ones (last (2^z.g) T.a T.b) (((p.map (· * 2)).headD 0 + ((2^(h-24) : ℕ):ℤ))::(p.map (· * 2)).tail).length +
        ones (2^T.b-1) (q.map (· * 2)).length ≤ T.O := by
      rw [ok.O, List.length_map, List.length_cons, List.length_tail, List.length_map]
      exact Nat.add_le_add (ones_mono _ (by have := hp.len; omega)) (ones_mono _ hq.len)
    have t := once2_sound (z := 2*n+1) (by
        rw [List.length_cons, List.length_tail, List.length_map]; have := hp.len; omega) (by rw [List.length_map]; exact hq.len) d0
      bx br hO' (hsp.twice.bump _) hsq.twice H kl kr (by omega)
    rw [ka, km, eval_bump, eval_twice, eval_twice, ← hx, ← hy, vt] at t
    have t := (Nat.cast_le (α := ℝ)).mpr t
    rw [Nat.cast_natAbs, Int.cast_abs, show ((x*2 + ((2^(h-24) : ℕ):ℤ) + y*2 - (2*n+1)*2^(h-24) : ℤ):ℝ) = 2*((x+y) - n*2^(h-24)) by
      push_cast; ring, abs_mul, abs_two] at t
    push_cast at t
    have w := abs_add_le ((x+y) - (C+ψ)*U) ((C+ψ)*U - n*2^(h-24))
    rw [show ((x+y) - (C+ψ)*U) + ((C+ψ)*U - n*2^(h-24)) = (x+y) - n*2^(h-24) by ring, abs_sub_comm ((x:ℝ)+y) ((C+ψ)*U)] at w
    linarith
  · left
    refine ⟨up.trans_lt ?_, fun n odd => ?_⟩
    · have := (Nat.cast_lt (α := ℝ)).mpr (Nat.blt_eq.mp o)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at this
    rw [Bool.cond_true] at H
    have t := once2_sound hp.len hq.len d0 bx br hO hsp hsq H kl kr odd
    rw [ka, km, ← hx, ← hy, vt] at t
    have t := (Nat.cast_le (α := ℝ)).mpr t
    rw [Nat.cast_natAbs, Int.cast_abs] at t
    push_cast at t
    have w := abs_add_le ((x+y) - (C+ψ)*U) ((C+ψ)*U - n*2^(h-24))
    rw [show ((x+y) - (C+ψ)*U) + ((C+ψ)*U - n*2^(h-24)) = (x+y) - n*2^(h-24) by ring, abs_sub_comm ((x:ℝ)+y) ((C+ψ)*U)] at w
    linarith

theorem findTab_sound {a b : ℕ} {tabs : List Tab} {f : Tab → Bool} (H : findTab a b f tabs = true) :
    ∃ T ∈ tabs, T.a = a ∧ T.b = b ∧ f T = true := by
  induction tabs with
  | nil => cases H
  | cons T l ih =>
    unfold findTab at H
    cases c : Nat.beq T.b b && Nat.beq T.a a <;> rw [c] at H
    · obtain ⟨T', m, h⟩ := ih H; exact ⟨T', List.mem_cons_of_mem _ m, h⟩
    · rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at c
      exact ⟨T, List.mem_cons_self, c.2, c.1, H⟩

/-! ### Tiles that are cut -/

/-- The polynomials for a tile from number `s` on. `Ψ` and `Γ` are the parts as functions of the number of the input. -/
def State (z : Plane) (Ψ Γ : ℕ → ℝ) (E1 E2 a b s : ℕ) (p q : List ℤ) : Prop := ∀ i < 2^a, ∀ j < 2^b,
  |Ψ (s+(i*2^z.g+j))*2^(z.P+z.J) - (Poly.eval p ((i*2^z.g+j : ℕ) : ℤ) : ℤ)| ≤ E1 ∧
  |Γ (s+(i*2^z.g+j))*2^(z.P+z.J) - (Poly.eval q (j : ℤ) : ℤ)| ≤ E2

/-- What a tile shows for an input. -/
def Good (δ : ℝ → ℝ → ℝ) (Ψ Γ : ℕ → ℝ) (y : ℕ) : Prop := Clear (δ (Γ y) (Ψ y)) (Γ y + Ψ y)

theorem whole_part {B : ℕ} {p : List ℤ} (len : p.length ≤ z.d) (E : ℕ) :
    Part z B (p.map (residue (2^z.W))) (p.headD 0) (B*AsIf.Digamma.size B p.tail + E) E p :=
  ⟨(same_residues z.W p).mono (Nat.sub_le _ _), len, fun x hx => by have := head_bound hx p; push_cast at this ⊢; linarith⟩

theorem walk_sound {tabs : List Tab} (ok : ∀ T ∈ tabs, TabOk z T) (mg : Weighs z δ) (t : Tree) :
    ∀ {a b s : ℕ} {p q : List ℤ}, z.walk tabs skip E1 E2 t a b s p q = true → State z Ψ Γ E1 E2 a b s p q →
      ∀ i < 2^a, ∀ j < 2^b, s+(i*2^z.g+j) ∉ skip → Good δ Ψ Γ (s+(i*2^z.g+j)) := by
  induction t with
  | cell =>
    intro a b s p q H S i hi j hj ns
    unfold Plane.walk at H
    obtain ⟨T, m, rfl, rfl, h⟩ := findTab_sound H
    simp only [forceNat_eq, modF_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨l0, l1⟩, l2⟩, h⟩ := h
    obtain ⟨S1, S2⟩ := S i hi j hj
    exact leaf_sound (ok T m) mg (lt_of_lt_of_le l0 l1) (whole_part l1 E1) (whole_part l2 E2) h hi hj ns S1 S2
  | gone =>
    intro a b s p q H S i hi j hj n
    unfold Plane.walk at H
    rw [List.all_eq_true] at H
    obtain ⟨k, kl, -, ka⟩ := lane_at (N := 2^z.g) hi hj
    have := H k (List.mem_range.mpr kl)
    rw [List.contains_iff_mem, ka] at this
    exact absurd this n
  | rows t u h1 h2 =>
    intro a b s p q H S i hi j hj n
    unfold Plane.walk at H
    simp only [forceNat_eq, moveI_eq, Bool.and_eq_true, Nat.blt_eq] at H
    obtain ⟨a0, H1, H2⟩ := H
    obtain ⟨a, rfl⟩ : ∃ c, a = c+1 := ⟨a-1, by omega⟩
    rw [Nat.add_sub_cancel] at H1 H2
    have two : 2^(a+1) = 2^a + 2^a := by rw [pow_succ]; ring
    by_cases c : i < 2^a
    · exact h1 H1 (fun i hi j hj => S i (by omega) j hj) i c j hj n
    · obtain ⟨i, rfl⟩ : ∃ k, i = 2^a + k := ⟨i-2^a, by omega⟩
      have e (i j : ℕ) : s + ((2^a+i)*2^z.g+j) = s + 2^a*2^z.g + (i*2^z.g+j) := by ring
      rw [e] at n ⊢
      refine h2 H2 (fun i hi j hj => ?_) i (by omega) j hj n
      have := S (2^a+i) (by omega) j hj
      rw [e] at this
      rw [eval_move]
      rwa [show (((2^a+i)*2^z.g+j : ℕ):ℤ) = ((i*2^z.g+j : ℕ):ℤ) + ((2^a*2^z.g : ℕ):ℤ) by push_cast; ring] at this
  | cols t u h1 h2 =>
    intro a b s p q H S i hi j hj n
    unfold Plane.walk at H
    simp only [forceNat_eq, moveI_eq, Bool.and_eq_true, Nat.blt_eq] at H
    obtain ⟨b0, H1, H2⟩ := H
    obtain ⟨b, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
    rw [Nat.add_sub_cancel] at H1 H2
    have two : 2^(b+1) = 2^b + 2^b := by rw [pow_succ]; ring
    by_cases c : j < 2^b
    · exact h1 H1 (fun i hi j hj => S i hi j (by omega)) i hi j c n
    · obtain ⟨j, rfl⟩ : ∃ k, j = 2^b + k := ⟨j-2^b, by omega⟩
      have e (i j : ℕ) : s + (i*2^z.g+(2^b+j)) = s + 2^b + (i*2^z.g+j) := by ring
      rw [e] at n ⊢
      refine h2 H2 (fun i hi j hj => ?_) i hi j (by omega) n
      have := S i hi (2^b+j) (by omega)
      rw [e] at this
      rw [eval_move, eval_move]
      rwa [show ((i*2^z.g+(2^b+j) : ℕ):ℤ) = ((i*2^z.g+j : ℕ):ℤ) + ((2^b : ℕ):ℤ) by push_cast; ring,
        show ((2^b+j : ℕ):ℤ) = (j:ℤ) + ((2^b : ℕ):ℤ) by push_cast; ring] at this

/-! ### A polynomial as one number -/

theorem modEq_of_eq {M a b : ℤ} (h : a = b) : a ≡ b [ZMOD M] := by rw [h]

theorem eval_append (a b : List ℤ) (x : ℤ) : Poly.eval (a ++ b) x = Poly.eval a x + x^a.length*Poly.eval b x := by
  induction a with
  | nil => simp [Poly.eval]
  | cons c a ih => simp only [List.cons_append, Poly.eval, ih, List.length_cons]; ring

theorem eval_split (K : ℕ) (l : List ℤ) (x : ℤ) :
    Poly.eval l x = Poly.eval (l.take K) x + x^(l.take K).length*Poly.eval (l.drop K) x := by
  have := eval_append (l.take K) (l.drop K) x
  rwa [List.take_append_drop] at this

theorem hornerN_sound {M S : ℕ} {f : ℕ → Bool} (l : List ℕ) (p : ℕ) (H : hornerN M S l p f = true) :
    ∃ n : ℕ, f n = true ∧ (n:ℤ) ≡ Poly.eval ((l.map (Nat.cast : ℕ → ℤ)).reverse ++ [(p:ℤ)]) S [ZMOD M] := by
  induction l generalizing p with
  | nil => exact ⟨p, H, by simp [Poly.eval]⟩
  | cons a l ih =>
    simp only [hornerN, forceNat_eq] at H
    obtain ⟨n, h, e⟩ := ih _ H
    refine ⟨n, h, e.trans ?_⟩
    rw [List.map_cons, List.reverse_cons, List.append_assoc, eval_append, eval_append]
    refine (Int.ModEq.mul_left _ ?_).add_left _
    change ((((p*S+a)%M : ℕ):ℤ) + (S:ℤ)*0) ≡ (a:ℤ) + S*(p + S*0) [ZMOD M]
    rw [Int.natCast_emod, mul_zero, add_zero, add_zero]
    refine (Int.mod_modEq _ _).trans (modEq_of_eq ?_)
    push_cast; ring

theorem eval_congr {M : ℤ} (l : List ℤ) (f : ℤ → ℤ) (h : ∀ a, f a ≡ a [ZMOD M]) (x : ℤ) : Poly.eval (l.map f) x ≡ Poly.eval l x [ZMOD M] := by
  induction l with
  | nil => exact Int.ModEq.rfl
  | cons a l ih => exact (h a).add (ih.mul_left x)

theorem digitsF_sound {B : ℕ} (B0 : 0 < B) (n : ℕ) : ∀ {p : ℕ} {f : List ℕ → Bool} {l : List ℤ}, digitsF B n p f = true → n ≤ l.length →
    (∀ a ∈ l.take n, 0 ≤ a ∧ a < B) → (p:ℤ) ≡ Poly.eval l B [ZMOD (B:ℤ)^n] →
    ∃ r : List ℕ, f r = true ∧ r.map (Nat.cast : ℕ → ℤ) = l.take n := by
  induction n with
  | zero => intro p f l H _ _ _; exact ⟨[], H, by simp⟩
  | succ n ih =>
    intro p f l H len small e
    cases l with
    | nil => simp at len
    | cons a l =>
      simp only [digitsF, forceNat_eq] at H
      rw [List.take_succ_cons] at small ⊢
      obtain ⟨a0, a1⟩ := small a List.mem_cons_self
      have m : ((p%B : ℕ):ℤ) = a := by
        rw [Int.natCast_emod, ← Int.emod_eq_of_lt a0 a1]
        have := e.of_dvd (Dvd.intro_left ((B:ℤ)^n) (pow_succ _ _).symm)
        refine (this.trans ?_).eq
        rw [Poly.eval]
        exact Int.modEq_iff_dvd.mpr ⟨-Poly.eval l B, by ring⟩
      have dm : (p:ℤ) = a + B*((p/B : ℕ):ℤ) := by
        rw [← m]; exact_mod_cast (Nat.mod_add_div p B).symm
      have q : ((p/B : ℕ):ℤ) ≡ Poly.eval l B [ZMOD (B:ℤ)^n] := by
        refine Int.ModEq.mul_left_cancel' (c := (B:ℤ)) (by exact_mod_cast B0.ne') ?_
        rw [dm, Poly.eval, pow_succ'] at e
        exact e.add_left_cancel' a
      obtain ⟨r, h, er⟩ := ih H (by simpa using len) (fun c hc => small c (List.mem_cons_of_mem _ hc)) q
      exact ⟨_, h, by rw [List.map_cons, er]; exact congrArg (· :: _) m⟩

theorem eval_shift (h : ℤ) (l : List ℤ) (B : ℕ) : Poly.eval (l.map (· + h)) B = Poly.eval l B + h*(ones B l.length : ℕ) := by
  induction l with
  | nil => simp [Poly.eval, ones]
  | cons a l ih => simp only [List.map_cons, Poly.eval, ih, List.length_cons, ones]; push_cast; ring

/-- The moved polynomials have smaller coefficients than the moved bound. -/
theorem move_abs {c X : ℕ} (hc : c ≤ X) (p : List ℤ) :
    List.Forall₂ (fun a b : ℤ => |a| ≤ b) (move c p) (move X (p.map fun a => (a.natAbs : ℤ))) := by
  have bl {x y u v : List ℤ} (h1 : List.Forall₂ (fun a b : ℤ => |a| ≤ b) x y) (h2 : List.Forall₂ (fun a b : ℤ => |a| ≤ b) u v) :
      List.Forall₂ (fun a b : ℤ => |a| ≤ b) (blend c x u) (blend X y v) := by
    induction h1 generalizing u v with
    | nil => cases h2 <;> exact .nil
    | cons h t1 ih => cases h2 with
      | nil => exact .cons h t1
      | cons k t =>
        refine .cons ?_ (ih t)
        refine (abs_add_le _ _).trans (add_le_add h ?_)
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
        exact mul_le_mul (by exact_mod_cast hc) k (abs_nonneg _) (Int.natCast_nonneg X)
  induction p with
  | nil => exact .nil
  | cons a p ih =>
    rw [List.map_cons, move, move]
    exact bl (.cons (le_of_eq (Int.abs_eq_natAbs a)) ih) ih

theorem exists_bound {l m : List ℤ} (h : List.Forall₂ (fun a b : ℤ => |a| ≤ b) l m) {a : ℤ} (ha : a ∈ l) : ∃ b ∈ m, |a| ≤ b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, m, le⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ m, le⟩

theorem tail_bound {l m : List ℤ} (h : List.Forall₂ (fun a b : ℤ => |a| ≤ b) l m) : List.Forall₂ (fun a b : ℤ => |a| ≤ b) l.tail m.tail := by
  cases h with
  | nil => exact .nil
  | cons _ t => exact t

theorem size_mono (Y : ℕ) {a b : List ℤ} (h : List.Forall₂ (fun a b : ℤ => |a| ≤ b) a b) : AsIf.Digamma.size Y a ≤ AsIf.Digamma.size Y b := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact Nat.add_le_add (by rw [Int.abs_eq_natAbs] at h; omega) (Nat.mul_le_mul_left _ ih)

/-- What a row knows about its polynomial, for all places up to `X`. -/
structure RowOk (z : Plane) (X Y E : ℕ) (p : List ℤ) (r : Row) : Prop where
  K0 : 0 < r.K
  Kp : r.K ≤ p.length
  W0 : 0 < z.W
  M : r.M = 2^(z.W*r.K)
  half : r.half = 2^(z.W-1)*ones (2^z.W) r.K
  list : r.p = (p.map (residue r.M)).reverse
  small : ∀ c ≤ X, ∀ a ∈ (move c p).take r.K, |a| < ((2^(z.W-1) : ℕ) : ℤ)
  head : ∀ c ≤ X, ∀ x : ℕ, x ≤ Y → |Poly.eval ((move c p).take r.K) x - ((move c p).take r.K).headD 0| + r.e ≤ r.v
  tail : ∀ c ≤ X, ∀ x : ℕ, x ≤ Y → |Poly.eval (move c p) x - Poly.eval ((move c p).take r.K) x| + E ≤ r.e

theorem rowF_sound {K X Y E : ℕ} {f : Row → Bool} (H : z.rowF K X Y E p f = true) : ∃ r, f r = true ∧ RowOk z X Y E p r ∧ r.K = K := by
  unfold Plane.rowF at H
  simp only [forceNat_eq, moveI_eq, modF_eq, forceList_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨c1, c2⟩, c4⟩, c5⟩, H⟩ := H
  refine ⟨_, H, ⟨c2, c4, c5, rfl, rfl, rfl, fun c hc a ha => ?_, fun c hc x hx => ?_, fun c hc x hx => ?_⟩, rfl⟩
  · have m := List.forall₂_take K (move_abs hc p)
    obtain ⟨b, hb, le⟩ := exists_bound m ha
    have := c1 b hb
    push_cast; exact lt_of_le_of_lt le this
  · dsimp only
    have b := head_bound hx ((move c p).take K)
    have m := tail_bound (List.forall₂_take K (move_abs hc p))
    have := (Nat.cast_le (α := ℤ)).mpr (Nat.mul_le_mul_left Y (size_mono Y m))
    push_cast at b this ⊢; linarith
  · dsimp only
    have m := List.forall₂_drop K (move_abs hc p)
    have b := size_bound hx ((move c p).drop K)
    have s := size_mono Y m
    have e : Poly.eval (move c p) x - Poly.eval ((move c p).take K) x = (x:ℤ)^((move c p).take K).length*Poly.eval ((move c p).drop K) x := by
      rw [eval_split K (move c p) x]; ring
    have len : ((move c p).take K).length = K := by rw [List.length_take, move_length]; omega
    rw [e, len, abs_mul, abs_of_nonneg (by positivity)]
    have : (x:ℤ)^K * |Poly.eval ((move c p).drop K) x| ≤ (Y:ℤ)^K*(AsIf.Digamma.size Y ((move X (p.map fun a => (a.natAbs : ℤ))).drop K) : ℕ) := by
      have hx : (x:ℤ) ≤ Y := by exact_mod_cast hx
      exact mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg x) hx K) (b.trans (by exact_mod_cast s)) (abs_nonneg _) (by positivity)
    push_cast at this ⊢; linarith

/-- The moved polynomial from one product and its digits. -/
theorem digits_sound {X Y E c : ℕ} {r : Row} (ok : RowOk z X Y E p r) (hc : c ≤ X) {f : List ℕ → Bool}
    (H : hornerN r.M (2^z.W + c) r.p 0 (fun n => digitsF (2^z.W) r.K (n + r.half) f) = true) : ∃ u : List ℕ, f u = true ∧
      List.Forall₂ (fun (x : ℕ) (y : ℤ) => (x:ℤ) = y + ((2^(z.W-1) : ℕ):ℤ)) u ((move c p).take r.K) := by
  obtain ⟨n, H, e⟩ := hornerN_sound _ _ H
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = 2^(z.W-1) := ⟨_, rfl⟩
  have B : 2^z.W = 2*h := by rw [hh, ← pow_succ']; congr 1; have := ok.W0; omega
  have h0 : 0 < h := by rw [hh]; exact Nat.pow_pos (by decide)
  have MB : ((r.M : ℕ):ℤ) = ((2^z.W : ℕ):ℤ)^r.K := by rw [ok.M, pow_mul]; push_cast; rfl
  have small := ok.small c hc
  rw [← hh] at small
  have len : ((move c p).take r.K).length = r.K := by rw [List.length_take, move_length]; have := ok.Kp; omega
  -- The number is the value of the moved polynomial.
  have e : (n:ℤ) ≡ Poly.eval (move c p) ((2^z.W : ℕ):ℤ) [ZMOD ((2^z.W : ℕ):ℤ)^r.K] := by
    rw [← MB, eval_move]
    refine e.trans ?_
    rw [ok.list, List.map_reverse, List.reverse_reverse, List.map_map, eval_append]
    have M0 : 0 < r.M := by rw [ok.M]; exact Nat.pow_pos (by decide)
    have := eval_congr (M := (r.M:ℤ)) p ((Nat.cast : ℕ → ℤ) ∘ residue r.M) (fun a => by
      rw [Function.comp_apply, residue_cast M0]; exact Int.mod_modEq _ _) ((2^z.W + c : ℕ):ℤ)
    refine (modEq_of_eq ?_).trans (this.trans (modEq_of_eq ?_))
    · simp [Poly.eval]
    · push_cast; rfl
  have e : ((n + r.half : ℕ):ℤ) ≡ Poly.eval (((move c p).take r.K).map (· + (h:ℤ)) ++ []) ((2^z.W : ℕ):ℤ) [ZMOD ((2^z.W : ℕ):ℤ)^r.K] := by
    rw [List.append_nil, eval_shift, len, ok.half, ← hh]
    push_cast at e ⊢
    refine Int.ModEq.add ?_ Int.ModEq.rfl
    refine e.trans (Int.modEq_iff_dvd.mpr ⟨-Poly.eval ((move c p).drop r.K) (2^z.W), ?_⟩)
    rw [eval_split r.K (move c p), len]; ring
  rw [List.append_nil] at e
  obtain ⟨u, H, eu⟩ := digitsF_sound (Nat.pow_pos (by decide)) r.K H (by rw [List.length_map, len]) (fun a ha => by
    rw [List.take_of_length_le (by rw [List.length_map, len])] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := abs_lt.mp (small b hb)
    rw [B]; push_cast; constructor <;> linarith) e
  rw [List.take_of_length_le (by rw [List.length_map, len])] at eu
  refine ⟨u, H, ?_⟩
  rw [← hh]
  clear H
  generalize (move c p).take r.K = l at eu
  induction u generalizing l with
  | nil => cases l with
    | nil => exact .nil
    | cons a l => simp at eu
  | cons x u ih => cases l with
    | nil => simp at eu
    | cons a l =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at eu
      exact .cons eu.1 (ih _ eu.2)

theorem digits_part {X Y E c : ℕ} {r : Row} (ok : RowOk z X Y E p r) (Kd : r.K ≤ z.d) (hc : c ≤ X) {f : List ℕ → Bool}
    (H : hornerN r.M (2^z.W + c) r.p 0 (fun n => digitsF (2^z.W) r.K (n + r.half) f) = true) :
    ∃ h : List ℕ, f h = true ∧ Part z Y h (Int.subNatNat (h.headD 0) (2^(z.W-1))) r.v r.e ((move c p).take r.K) := by
  obtain ⟨u, H, f2⟩ := digits_sound ok hc H
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = 2^(z.W-1) := ⟨_, rfl⟩
  rw [← hh] at f2
  have len : ((move c p).take r.K).length = r.K := by rw [List.length_take, move_length]; have := ok.Kp; omega
  refine ⟨u, H, ⟨?_, by rw [len]; exact Kd, ?_⟩⟩
  · rw [same_iff, ← hh]
    exact f2.imp fun x y e => by rw [e]; exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  · have hd : Int.subNatNat (u.headD 0) (2^(z.W-1)) = ((move c p).take r.K).headD 0 := by
      rw [Int.subNatNat_eq_coe, ← hh]
      have := ok.K0
      generalize (move c p).take r.K = l at f2 len ⊢
      cases f2 with
      | nil => simp at len; omega
      | cons e _ => simp only [List.headD_cons]; rw [e]; ring
    rw [hd]
    exact ok.head c hc

theorem lessF_eq (h : ℕ) (l : List ℕ) (f : List ℤ → Bool) : lessF h l f = f (l.map fun a => Int.subNatNat a h) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [lessF, forceInt_eq, ih, List.map_cons]

theorem shifted_sound {X Y E c : ℕ} {r : Row} (ok : RowOk z X Y E p r) (hc : c ≤ X) {f : List ℤ → Bool} (H : z.shifted r c f = true) :
    f ((move c p).take r.K) = true := by
  unfold Plane.shifted at H
  simp only [forceNat_eq] at H
  obtain ⟨u, H, f2⟩ := digits_sound ok hc H
  rw [lessF_eq] at H
  suffices e : (u.map fun a => Int.subNatNat a (2^(z.W-1))) = (move c p).take r.K by rwa [e] at H
  clear H
  generalize (move c p).take r.K = l at f2 ⊢
  induction f2 with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, Int.subNatNat_eq_coe, h, add_sub_cancel_right]

theorem eval_add (m l : List ℤ) (x : ℤ) : Poly.eval (addL m l) x = Poly.eval m x + Poly.eval l x := by
  induction m generalizing l with
  | nil => simp [addL, Poly.eval]
  | cons a m ih =>
    rw [addL, Poly.eval, ih, Poly.eval]
    cases l with
    | nil => simp [Poly.eval]
    | cons b l => simp only [List.headD_cons, List.tail_cons, Poly.eval]; ring

theorem cut_bound {B x K : ℕ} (hx : x ≤ B) (l : List ℤ) :
    |Poly.eval l x - Poly.eval (l.take K) x| ≤ ((B^K*AsIf.Digamma.size B (l.drop K) : ℕ) : ℤ) := by
  by_cases c : K ≤ l.length
  · rw [eval_split K l x, add_sub_cancel_left, List.length_take, Nat.min_eq_left c, abs_mul, abs_of_nonneg (by positivity)]
    push_cast
    have hx' : (x:ℤ) ≤ B := by exact_mod_cast hx
    exact mul_le_mul (pow_le_pow_left₀ (Int.natCast_nonneg x) hx' K) (size_bound hx _) (abs_nonneg _) (by positivity)
  · rw [List.take_of_length_le (by omega), Int.sub_self, abs_zero]; exact Int.natCast_nonneg _

/-! ### Listed inputs -/

/-- `y` is between the midpoints around the word `w`. -/
def Lands (y : ℝ) (w : ℕ) : Prop := (0 < w % 2147483648 ∧ w % 2147483648 < 2139095040) ∧
  (w < 2147483648 → cut (w % 2147483648 - 1) < y ∧ y < cut (w % 2147483648)) ∧
  (2147483648 ≤ w → cut (w % 2147483648 - 1) < -y ∧ -y < cut (w % 2147483648))

theorem between {M E c : ℕ} {t : ℤ} {y : ℝ} (n : |y*2^M - t| ≤ E) (h1 : ((MathCore.mid (c-1)*2^M : ℕ):ℤ) < (t-E)*((2^150 : ℕ):ℤ))
    (h2 : (t+E)*((2^150 : ℕ):ℤ) < ((MathCore.mid c*2^M : ℕ):ℤ)) : cut (c-1) < y ∧ y < cut c := by
  have T : (0:ℝ) < 2^M := by positivity
  have h1 := (Int.cast_lt (R := ℝ)).mpr h1
  have h2 := (Int.cast_lt (R := ℝ)).mpr h2
  rw [Int.cast_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  rw [Int.cast_sub, Int.cast_natCast] at h1
  rw [Int.cast_add, Int.cast_natCast] at h2
  obtain ⟨n1, n2⟩ := abs_le.mp n
  have p : (0:ℝ) < 2^150 := by positivity
  have k1 : ((t:ℝ) - E)*2^150 ≤ y*2^M*2^150 := mul_le_mul_of_nonneg_right (by linarith) p.le
  have k2 : y*2^M*2^150 ≤ ((t:ℝ) + E)*2^150 := mul_le_mul_of_nonneg_right (by linarith) p.le
  unfold cut
  rw [div_lt_iff₀ p, lt_div_iff₀ p]
  constructor
  · refine lt_of_mul_lt_mul_right (a := (2:ℝ)^M) ?_ T.le; linarith
  · refine lt_of_mul_lt_mul_right (a := (2:ℝ)^M) ?_ T.le; linarith

theorem inside_sound {M E w : ℕ} {v : ℤ} {y : ℝ} (h : inside M v E w = true) (n : |y*2^M - v| ≤ E) : Lands y w := by
  unfold inside at h
  simp only [forceNat_eq, forceInt_eq, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨h1, h2⟩, fun s => ?_, fun s => ?_⟩
  · rw [show Nat.ble 2147483648 w = false from Bool.eq_false_iff.mpr fun c => by rw [Nat.ble_eq] at c; omega, Bool.cond_false] at h3 h4
    exact between n h3 h4
  · rw [Nat.ble_eq.mpr s, Bool.cond_true] at h3 h4
    exact between (t := -v) (by rw [Int.cast_neg, show -y*2^M - -(v:ℝ) = -(y*2^M - v) by ring, abs_neg]; exact n) h3 h4

theorem evalF_eq (l : List ℤ) (x : ℤ) (f : ℤ → Bool) : evalF l x f = f (Poly.eval l x) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [evalF, ih, forceInt_eq, Poly.eval]

theorem pick_sound {f : Col → Bool} {l : List Col} {k : ℕ} (h : pick f l k = true) : ∃ u ∈ l, f u = true := by
  induction l generalizing k with
  | nil => cases h
  | cons c l ih => cases k with
    | zero => exact ⟨c, List.mem_cons_self, h⟩
    | succ k => obtain ⟨u, m, h⟩ := ih h; exact ⟨u, List.mem_cons_of_mem _ m, h⟩

/-! ### A row of tiles -/

/-- The polynomials of a row are close to the two parts. -/
def Fits (z : Plane) (Ψ Γ : ℕ → ℝ) (E1 a s : ℕ) (p : List ℤ) (cs : List Col) : Prop := ∀ u ∈ cs, ∀ i < 2^a, ∀ j < 2^u.b,
  |Ψ (s+(i*2^z.g+(u.c+j)))*2^(z.P+z.J) - (Poly.eval p ((i*2^z.g+(u.c+j) : ℕ):ℤ) : ℤ)| ≤ E1 ∧
  |Γ (s+(i*2^z.g+(u.c+j)))*2^(z.P+z.J) - (Poly.eval u.q (j:ℤ) : ℤ)| ≤ u.e

theorem hits_sound {cs : List Col} {l : List (ℕ × ℕ × ℕ)} (S : Fits z Ψ Γ E1 a s p cs) (H : z.hits p E1 a s cs l = true) :
    ∀ h ∈ l, Lands (Γ h.1 + Ψ h.1) h.2.1 := by
  intro h hl
  unfold Plane.hits at H
  have H := List.all_eq_true.mp H h hl
  simp only [forceNat_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at H
  obtain ⟨⟨e, lt⟩, H⟩ := H
  obtain ⟨u, hu, H⟩ := pick_sound H
  simp only [forceInt_eq, evalF_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at H
  obtain ⟨⟨hj, jb⟩, H⟩ := H
  generalize h.1 - s = x at *
  generalize x % 2^z.g - u.c = j at *
  have G : 0 < 2^z.g := Nat.pow_pos (by decide)
  have xe : x = x/2^z.g*2^z.g + (u.c + j) := by rw [← hj, mul_comm]; exact (Nat.div_add_mod _ _).symm
  obtain ⟨S1, S2⟩ := S u hu (x/2^z.g) (by rw [Nat.div_lt_iff_lt_mul G]; exact lt) j jb
  rw [← xe] at S1 S2
  rw [e]
  refine inside_sound H ?_
  have t := abs_add_le (Ψ (s+x)*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)) (Γ (s+x)*2^(z.P+z.J) - (Poly.eval u.q (j:ℤ) : ℤ))
  rw [show Ψ (s+x)*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ) + (Γ (s+x)*2^(z.P+z.J) - (Poly.eval u.q (j:ℤ) : ℤ)) =
    (Γ (s+x) + Ψ (s+x))*2^(z.P+z.J) - ((Poly.eval p (x:ℤ) + Poly.eval u.q (j:ℤ) : ℤ):ℝ) by push_cast; ring] at t
  rw [Nat.cast_add]; linarith

/-- The bounds of the polynomial of a block. -/
structure ColOk (z : Plane) (X : ℕ) (u : Col) : Prop where
  part : Part z (2^u.b-1) u.r (u.q.headD 0) u.v u.e u.q
  stop : u.c + 2^u.b ≤ X

theorem row_sound {tabs : List Tab} (ok : ∀ T ∈ tabs, TabOk z T) (mg : Weighs z δ) {X Y : ℕ} {r : Row} (hr : RowOk z X Y E1 p r) (Kd : r.K ≤ z.d)
    {cs : List Col} (hc : ∀ u ∈ cs, ColOk z X u ∧ last (2^z.g) a u.b ≤ Y) {k : ℕ} {ex : List (ℕ × Tree)}
    (S : Fits z Ψ Γ E1 a s p cs)
    (H : z.row tabs skip a s p r cs k ex = true) :
    ∀ u ∈ cs, ∀ i < 2^a, ∀ j < 2^u.b, s+(i*2^z.g+(u.c+j)) ∉ skip → Good δ Ψ Γ (s+(i*2^z.g+(u.c+j))) := by
  induction cs generalizing k ex with
  | nil => intro u hu; cases hu
  | cons c cs ih =>
    unfold Plane.row at H
    simp only [forceNat_eq, moveI_eq, forceInts_eq, cond_eq_ite] at H
    obtain ⟨co, le⟩ := hc c List.mem_cons_self
    have St : State z Ψ Γ E1 c.e a c.b (s+c.c) (move c.c p) c.q := fun i hi j hj => by
      have := S c List.mem_cons_self i hi j hj
      rw [show s + (i*2^z.g+(c.c+j)) = s + c.c + (i*2^z.g+j) by ring] at this
      rw [eval_move]
      rwa [show ((i*2^z.g+(c.c+j) : ℕ):ℤ) = ((i*2^z.g+j : ℕ):ℤ) + (c.c:ℤ) by push_cast; ring] at this
    have cX : c.c ≤ X := Nat.le_of_add_right_le co.stop
    have St : State z Ψ Γ r.e c.e a c.b (s+c.c) ((move c.c p).take r.K) c.q := fun i hi j hj => by
      obtain ⟨S1, S2⟩ := St i hi j hj
      refine ⟨?_, S2⟩
      have t := hr.tail c.c cX _ ((place_le (N := 2^z.g) hi hj).trans le)
      have t : |((Poly.eval (move c.c p) ((i*2^z.g+j : ℕ):ℤ) : ℤ):ℝ) - (Poly.eval ((move c.c p).take r.K) ((i*2^z.g+j : ℕ):ℤ) : ℤ)| + E1 ≤ r.e := by
        exact_mod_cast t
      have w := abs_add_le (Ψ (s+c.c+(i*2^z.g+j))*2^(z.P+z.J) - (Poly.eval (move c.c p) ((i*2^z.g+j : ℕ):ℤ) : ℤ))
        (((Poly.eval (move c.c p) ((i*2^z.g+j : ℕ):ℤ) : ℤ):ℝ) - (Poly.eval ((move c.c p).take r.K) ((i*2^z.g+j : ℕ):ℤ) : ℤ))
      rw [sub_add_sub_cancel] at w
      linarith
    have main : (∀ i < 2^a, ∀ j < 2^c.b, s+c.c+(i*2^z.g+j) ∉ skip → Good δ Ψ Γ (s+c.c+(i*2^z.g+j))) ∧
        ∃ k ex, z.row tabs skip a s p r cs k ex = true := by
      split at H <;> rw [Bool.and_eq_true] at H
      · exact ⟨walk_sound ok mg _ H.1 St, _, _, H.2⟩
      · refine ⟨fun i hi j hj ns => ?_, _, _, H.2⟩
        obtain ⟨T, m, rfl, hb, h⟩ := findTab_sound H.1
        unfold Plane.whole at h
        simp only [forceNat_eq, forceInt_eq] at h
        obtain ⟨u, h, pu⟩ := digits_part hr Kd cX h
        rw [← hb] at hj le
        have part := co.part
        rw [← hb] at part
        obtain ⟨S1, S2⟩ := St i hi j (by rw [← hb]; exact hj)
        refine leaf_sound (ok T m) mg (lt_of_lt_of_le hr.K0 Kd) ⟨pu.same, pu.len, fun x hx => pu.head x (hx.trans le)⟩
          part h hi hj ns S1 S2
    obtain ⟨first, k', ex', H'⟩ := main
    intro u hu i hi j hj ns
    rcases List.mem_cons.mp hu with rfl | hu
    · have e : s + (i*2^z.g+(u.c+j)) = s + u.c + (i*2^z.g+j) := by ring
      rw [e] at ns ⊢
      exact first i hi j hj ns
    · exact ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)) (fun u hu => S u (List.mem_cons_of_mem _ hu)) H' u hu i hi j hj ns

end AsIfReal.Digamma
