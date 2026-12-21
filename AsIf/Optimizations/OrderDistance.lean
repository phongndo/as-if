import AsIf.Optimizations.CappedGrid
import AsIf.Float.Nearest

/-!
Two reduction trees on the same nonnegative interchange words differ
by at most one representable step per internal addition. The distance
counts +∞ as the successor of the largest finite word. No exponent
spread, tree height or small-error hypothesis is required.

The proof compares each tree to the exact sum in the grid's integer
units. A standard error estimate suffices for the smaller result.
For the larger one, first cap each grid step at the spacing of the
smaller result. This accounts for binade crossings in word distance.
-/

namespace AsIf.Optimizations.OrderDistance

open Grid CappedGrid IEEE754

variable {f : Format} {a b s t : Nat} {xs ys : List Nat}

/-- Handle an infinite input by continuing the grid one point past
the last finite number and saturating the sum at that point. -/
theorem add_eq (ha : a ≤ f.inf) (hb : b ≤ f.inf) :
    fadd f .rn 0 a b = round f 1 (value f.n a + value f.n b) := by
  have full (x : Nat) (hx : value f.n f.inf ≤ x) : round f 1 x = f.inf := by
    refine Nat.le_antisymm (round_correct f (by decide : 0 < 1) x).1 ?_
    have h := round_mono f (by decide : 0 < 1) (by decide : 0 < 1)
      (a := 1 * value f.n f.inf) (b := x) (by omega)
    rwa [round_exact f (by decide) (Nat.le_refl f.inf)] at h
  rcases Nat.eq_or_lt_of_le ha with rfl | ha
  · rw [full _ (by omega)]
    have h := Nat.lt_of_le_of_lt hb f.room
    simp [fadd, Fused.read, Nat.mod_eq_of_lt f.room, Nat.mod_eq_of_lt h,
      Nat.not_le.mpr f.room, Nat.not_le.mpr h, Nat.not_lt.mpr hb]
    split <;> simp [addExact, Fused.Exact.scale, writeMode, Format.pack]
  rcases Nat.eq_or_lt_of_le hb with rfl | hb
  · rw [full _ (by omega)]
    have h := Nat.lt_trans ha f.room
    simp [fadd, Fused.read, Nat.mod_eq_of_lt f.room, Nat.mod_eq_of_lt h,
      Nat.not_le.mpr f.room, Nat.not_le.mpr h, Nat.not_lt.mpr (Nat.le_of_lt ha),
      Nat.ne_of_lt ha, addExact, Fused.Exact.scale, writeMode, Format.pack]
  rw [fadd_nonneg_rn f 0 ha hb]
  have hp : 0 < 2 ^ f.q := Nat.pow_pos (by decide)
  apply Nat.le_antisymm
  · apply round_mono f hp (by decide)
    simp [Nat.mul_comm]
  · apply round_mono f (by decide) hp
    simp [Nat.mul_comm]

private theorem round_ge (ha : a ≤ f.inf) (hs : value f.n a ≤ s) :
    a ≤ round f 1 s := by
  have h := round_mono f (by decide : 0 < 1) (by decide : 0 < 1)
    (a := 1 * value f.n a) (b := s) (by omega)
  rwa [round_exact f (by decide) ha] at h

private theorem bracket (ha : a ≤ f.inf) (hb : b ≤ f.inf) :
    let k := fadd f .rn 0 a b
    k ≤ f.inf ∧ max a b ≤ k ∧
    (0 < k → value f.n (k - 1) + value f.n k ≤ 2 * (value f.n a + value f.n b)) ∧
    (k < f.inf → 2 * (value f.n a + value f.n b) ≤ 2 * value f.n k + spacing f.n k) := by
  rw [add_eq ha hb]
  let z := value f.n a + value f.n b
  let k := round f 1 z
  have ⟨hk, cut⟩ := round_correct f (by decide : 0 < 1) z
  refine ⟨hk, Nat.max_le.mpr ⟨round_ge ha (by omega),
    round_ge hb (by omega)⟩, ?_, ?_⟩
  · intro hp
    change 0 < k at hp
    change k ≤ f.inf at hk
    have lo := (cut (k - 1) (by omega)).mp (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at lo
    simp only [Above, Nat.one_mul] at lo
    change value f.n (k - 1) + value f.n k ≤ 2 * z
    omega
  · intro lt
    have hi : ¬ Above (1 * value f.n k) (1 * value f.n (k+1)) k z :=
      fun h => Nat.lt_irrefl k ((cut k lt).mpr h)
    simp only [Above, Nat.one_mul, step f.nt] at hi
    change 2 * z ≤ 2 * value f.n k + spacing f.n k
    omega

/-- Empty trees allow +0 initialization and zero padding without
increasing the number of nontrivial additions. -/
inductive Sum (f : Format) : List Nat → Nat → Prop
  | empty : Sum f [] 0
  | leaf {x} (h : x ≤ f.inf) : Sum f [x] x
  | join {l r a b} (left : Sum f l a) (right : Sum f r b) :
      Sum f (l ++ r) (fadd f .rn 0 a b)

private def mass (f : Format) (l : List Nat) := (l.map (value f.n)).sum

private structure Bounds (f : Format) (l : List Nat) (y : Nat) : Prop where
  finiteOrInf : y ≤ f.inf
  zero : l = [] → y = 0
  upper : ∀ u, 2 * cap f.n u y ≤ 2 * mass f l + (l.length - 1) * u
  lower : y < f.inf → 2 * mass f l ≤ 2 * value f.n y + (l.length - 1) * spacing f.n y

private theorem bounds (tree : Sum f xs s) : Bounds f xs s := by
  induction tree with
  | empty =>
    have hz := fun u => cap_le_value f.nt u 0
    simp [value] at hz
    constructor <;> simp [mass, hz]
  | @leaf x hx =>
    refine ⟨hx, by simp, fun u => ?_, fun _ => ?_⟩
    · simpa [mass] using Nat.mul_le_mul_left 2 (cap_le_value f.nt u x)
    · simp [mass]
  | @join l r x y _ _ L R =>
    have hx := L.finiteOrInf
    have hy := R.finiteOrInf
    by_cases el : l = []
    · rw [el, L.zero el, List.nil_append, add_eq (Nat.zero_le _) hy,
        show value f.n 0 = 0 by simp [value], Nat.zero_add, ← Nat.one_mul (value f.n y),
        round_exact f (by decide) hy]
      exact R
    by_cases er : r = []
    · rw [er, R.zero er, List.append_nil, add_eq hx (Nat.zero_le _),
        show value f.n 0 = 0 by simp [value], Nat.add_zero, ← Nat.one_mul (value f.n x),
        round_exact f (by decide) hx]
      exact L
    have len : (l ++ r).length - 1 = (l.length - 1) + (r.length - 1) + 1 := by
      rw [List.length_append]
      have := List.length_pos_iff.mpr el
      have := List.length_pos_iff.mpr er
      omega
    have ms : mass f (l ++ r) = mass f l + mass f r := by
      simp [mass, List.sum_append]
    obtain ⟨lim, ab, low, high⟩ := bracket hx hy
    refine ⟨lim, by simp [el], fun u => ?_, fun hk => ?_⟩
    · have hc := cap_add f.nt u ab low
      have hl := L.upper u
      have hr := R.upper u
      rw [ms, len, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    · have ⟨lx, ly⟩ := Nat.max_le.mp ab
      have hl := L.lower (Nat.lt_of_le_of_lt lx hk)
      have hr := R.lower (Nat.lt_of_le_of_lt ly hk)
      have lu := Nat.mul_le_mul_left (l.length - 1) (EFT.spacing_mono (n := f.n) lx)
      have ru := Nat.mul_le_mul_left (r.length - 1) (EFT.spacing_mono (n := f.n) ly)
      have h := high hk
      rw [ms, len, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

theorem Sum.bound (tree : Sum f xs s) : s ≤ f.inf :=
  (bounds tree).finiteOrInf

theorem serial (h : ∀ x ∈ xs, x ≤ f.inf) :
    Sum f xs (xs.foldl (fadd f .rn 0) 0) := by
  suffices ∀ (l : List Nat) (a : Nat), Sum f l a →
      Sum f (l ++ xs) (xs.foldl (fadd f .rn 0) a) from
    this [] 0 .empty
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro l a prev
    have hx := h x (by simp)
    have tail := ih (fun z hz => h z (by simp [hz])) (l ++ [x]) _
      (.join prev (.leaf hx))
    simpa using tail

/-- The words need only have the same exact total and length.
The usual application permutes the same summands. -/
theorem upper_distance (A : Sum f xs s) (B : Sum f ys t)
    (same : (xs.map (value f.n)).sum = (ys.map (value f.n)).sum)
    (len : xs.length = ys.length) : t ≤ s + (xs.length - 1) := by
  by_cases lt : s < t
  · have hs := Nat.lt_of_lt_of_le lt B.bound
    have h := (bounds B).upper (spacing f.n s)
    have g := (bounds A).lower hs
    change mass f xs = mass f ys at same
    rw [cap_linear f.nt (Nat.le_of_lt lt), ← same, ← len, Nat.mul_add] at h
    have mul : (t - s) * spacing f.n s ≤ (xs.length - 1) * spacing f.n s := by omega
    have := Nat.le_of_mul_le_mul_right mul (spacing_pos _ _)
    omega
  · omega

theorem distance (A : Sum f xs s) (B : Sum f ys t) (hp : xs.Perm ys) :
    s ≤ t + (xs.length - 1) ∧ t ≤ s + (xs.length - 1) := by
  have hm := (hp.map (value f.n)).sum_nat
  refine ⟨?_, upper_distance A B hm hp.length_eq⟩
  rw [hp.length_eq]
  exact upper_distance B A hm.symm hp.length_eq.symm

/-- Any sublist enjoys a bound involving only its own size and the
original whole-tree result. Dropping leaves cannot increase a
nonnegative reduction. -/
theorem Sum.submass (tree : Sum f xs s) (hs : s < f.inf)
    (sub : ys.Sublist xs) :
    2 * (ys.map (value f.n)).sum ≤ 2 * value f.n s + (ys.length - 1) * spacing f.n s := by
  induction tree generalizing ys with
  | empty =>
    have := sub.length_le
    simp at this
    simp [this]
  | @leaf x hx =>
    by_cases e : ys = []
    · simp [e]
    have h := List.length_pos_iff.mpr e
    have q := sub.length_le
    have eq := sub.eq_of_length (by simp at q ⊢; omega)
    simp [eq]
  | @join l r x y L R left right =>
    obtain ⟨p, q, rfl, pl, qr⟩ := List.sublist_append_iff.mp sub
    obtain ⟨_, ge, _, up⟩ := bracket L.bound R.bound
    obtain ⟨hx, hy⟩ := Nat.max_le.mp ge
    have lp := left (Nat.lt_of_le_of_lt hx hs) pl
    have rp := right (Nat.lt_of_le_of_lt hy hs) qr
    have ls := Nat.mul_le_mul_left (p.length-1) (EFT.spacing_mono (n := f.n) hx)
    have rs := Nat.mul_le_mul_left (q.length-1) (EFT.spacing_mono (n := f.n) hy)
    by_cases a : p = []
    · rw [a, List.nil_append]
      have := monotone f.nt hy
      omega
    by_cases b : q = []
    · rw [b, List.append_nil]
      have := monotone f.nt hx
      omega
    have len : p.length + q.length - 1 = p.length - 1 + (q.length-1) + 1 := by
      have := List.length_pos_iff.mpr a
      have := List.length_pos_iff.mpr b
      omega
    rw [List.map_append, List.sum_append, List.length_append, len, Nat.add_mul,
      Nat.add_mul, Nat.one_mul]
    have := up hs
    omega
end AsIf.Optimizations.OrderDistance
