import AsIf.Optimizations.SquareMean

/-!
When does an ordered binary64 sum of nonnegative binary32 words,
including one distinguished 1, narrow to 1 for every input order?
The other words share an upper bound. Only final value bits are observed.
-/

namespace AsIf.Optimizations.OnePlus

open Format Grid IEEE754
open X86.ISA.FloatOps (f32ToF64Nat)
open SquareMean (exact_widen)

set_option exponentiation.threshold 2048

/-- Binary64 encoding of 1. -/
abbrev base : Nat := 0x3ff0000000000000

/-- Spacing at 1, in units of the least positive binary64. -/
abbrev δ : Nat := 2^1022

/-- The upper midpoint at 1 in binary32, measured in binary64 steps. -/
abbrev limit : Nat := 2^28

def plus (a b : Nat) := fadd binary64 .rn 0 a b

def serial (s : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun a x => plus a (f32ToF64Nat x)) s

/-- The increment in binary64 word rank from a single addition at 1. -/
def increment (u : Nat) := plus base (f32ToF64Nat u) - base

/-- Exact value of one widened term, measured in binary64 subnormals. -/
def units (u : Nat) := value binary64.n (f32ToF64Nat u)

variable {s a b c d m k t u : Nat}

private theorem grid_eq (ha : a ≤ limit + 1) :
    value binary64.n (base + a) = value binary64.n base + a * δ := by
  have div : (base + a) / binary64.n = 1023 := by
    change (0x3ff0000000000000 + a) / 4503599627370496 = 1023
    unfold limit at ha
    omega
  have rem : (base + a) % binary64.n = a := by
    have e := Nat.div_add_mod (base+a) binary64.n
    rw [div] at e
    exact Nat.add_left_cancel (show base + (base+a)%binary64.n = base+a from e)
  unfold value spacing
  rw [div, rem, ite_eq_right (by decide), Nat.add_mul]
  rfl

private theorem eq_of_value {a b} (h : value binary64.n a = value binary64.n b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with h'|h'|h'
  · exact False.elim (Nat.ne_of_lt (increasing binary64.nt h') h)
  · exact h'
  · exact False.elim (Nat.ne_of_lt (increasing binary64.nt h') h.symm)

private theorem widen_one : f32ToF64Nat 0x3f800000 = base := by
  apply eq_of_value
  rw [(exact_widen (w := 0x3f800000) (by decide)).2]
  decide

private theorem plus_eq (ha : a ≤ binary64.inf) (hb : b ≤ binary64.inf) :
    plus a b = round binary64 1 (value binary64.n a + value binary64.n b) :=
  OrderDistance.add_eq ha hb

private theorem plus_bounds (ha : a ≤ binary64.inf) (hb : b ≤ binary64.inf) :
    a ≤ plus a b ∧ plus a b ≤ binary64.inf := by
  rw [plus_eq ha hb]
  have h := round_mono binary64 (by decide : 0 < 1) (by decide : 0 < 1)
    (a := 1 * value binary64.n a) (b := value binary64.n a + value binary64.n b) (by omega)
  rw [round_exact binary64 (by decide) ha] at h
  exact ⟨h, (round_correct binary64 (by decide) _).1⟩

private theorem plus_mono (hac : a ≤ c) (hbd : b ≤ d) (hc : c ≤ binary64.inf)
    (hd : d ≤ binary64.inf) : plus a b ≤ plus c d := by
  rw [plus_eq (Nat.le_trans hac hc) (Nat.le_trans hbd hd), plus_eq hc hd]
  apply round_mono binary64 (by decide) (by decide)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (monotone binary64.nt hac) (monotone binary64.nt hbd))

private theorem widened_mono (hab : a ≤ b) (hb : b < binary32.inf) :
    f32ToF64Nat a ≤ f32ToF64Nat b := by
  apply Nat.le_of_not_lt
  intro h
  have e := increasing binary64.nt h
  rw [(exact_widen hb).2, (exact_widen (Nat.lt_of_le_of_lt hab hb)).2] at e
  exact Nat.not_lt_of_le (Nat.mul_le_mul_right _ (monotone binary32.nt hab)) e

private theorem repeated (s m u : Nat) :
    serial s (List.replicate (m+1) u) =
      plus (serial s (List.replicate m u)) (f32ToF64Nat u) := by
  simp [serial, List.replicate_succ', List.foldl_append]

private theorem prefix_word (hu : u < binary32.inf) (hm : m ≤ 2^29) :
    ∃ r < binary64.inf, value binary64.n r = m * units u := by
  obtain ⟨M, E, hM, hE, e⟩ := HypotExact.f32_value_decomp hu
  have h : m * M < 2^53 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hm)
    (Nat.mul_lt_mul_of_pos_left hM (by decide : 0 < 2^29))
  have he : E + HypotExact.f32ToF64Shift ≤ 2045 := by
    have : HypotExact.f32ToF64Shift = 925 := rfl
    omega
  unfold units
  rw [(exact_widen hu).2, e, Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc]
  exact HypotExact.exact_binary64 h he

/-- Before 1 arrives, a prefix consisting solely of the largest allowed
term is exact. No assumption about smaller mixed prefixes is needed. -/
theorem prefix_exact (hu : u < binary32.inf) (hm : m ≤ 2^29) :
    let s := serial 0 (List.replicate m u)
    s < binary64.inf ∧ value binary64.n s = m * units u := by
  induction m with
  | zero => simp [serial, binary64.pos, value]
  | succ m ih =>
    obtain ⟨h, val⟩ := ih (by omega)
    obtain ⟨r, hr, he⟩ := prefix_word hu hm
    rw [repeated, plus_eq (Nat.le_of_lt h) (Nat.le_of_lt (exact_widen hu).1), val]
    rw [Nat.succ_mul] at he
    have er : m * units u + value binary64.n (f32ToF64Nat u) =
        1 * value binary64.n r := by rw [Nat.one_mul, he]; rfl
    rw [er, round_exact binary64 (by decide) (Nat.le_of_lt hr), Nat.succ_mul]
    exact ⟨hr, he⟩

private theorem serial_bounds {xs : List Nat} (hu : u < binary32.inf)
    (small : ∀ x ∈ xs, x ≤ u) (hs : s ≤ binary64.inf) :
    s ≤ serial s xs ∧ serial s xs ≤ binary64.inf := by
  induction xs generalizing s with
  | nil => exact ⟨Nat.le_refl _, hs⟩
  | cons x xs ih =>
    have hx := Nat.lt_of_le_of_lt (small x (by simp)) hu
    obtain ⟨low, top⟩ := plus_bounds hs (Nat.le_of_lt (exact_widen hx).1)
    obtain ⟨l,r⟩ := ih (fun y hy => small y (List.mem_cons_of_mem _ hy)) top
    exact ⟨Nat.le_trans low l,r⟩

private theorem worst {xs : List Nat} (hu : u < binary32.inf)
    (small : ∀ x ∈ xs, x ≤ u) (hab : a ≤ b) (hb : b ≤ binary64.inf) :
    serial a xs ≤ serial b (List.replicate xs.length u) := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ]
    have h := Nat.le_of_lt (exact_widen hu).1
    exact ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
      (plus_mono hab (widened_mono (small x (by simp)) hu) hb h) (plus_bounds hb h).2

private theorem room (ht : t ≤ limit) : base + t < binary64.inf := by
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left ht _) (by decide)

/-- Rounding in the unit binade, even at the upper midpoint of an even word. -/
private theorem cut (z : Nat) (ht : t ≤ limit) :
    round binary64 1 (value binary64.n base + z) ≤ base + t ↔
    2*z ≤ 2*(t*δ) + δ ∧ (2*z = 2*(t*δ) + δ → t % 2 = 0) := by
  rw [← Nat.not_lt, (round_correct binary64 (by decide : 0 < 1) _).2 _ (room ht)]
  rw [Nat.add_assoc base t 1, grid_eq (by omega : t ≤ limit + 1),
      grid_eq (by omega : t + 1 ≤ limit + 1)]
  simp only [Above, Nat.succ_mul]
  have : base % 2 = 0 := by decide
  omega

private theorem increment_cut (hu : u < binary32.inf) (ht : t ≤ limit) :
    increment u ≤ t ↔
    2*units u ≤ 2*(t*δ) + δ ∧ (2*units u = 2*(t*δ) + δ → t % 2 = 0) := by
  unfold increment units
  rw [Nat.sub_le_iff_le_add, Nat.add_comm t,
    plus_eq (by decide) (Nat.le_of_lt (exact_widen hu).1)]
  exact cut _ ht

private theorem lower_cut {D x : Nat} (ha : a ≤ limit)
    (ub : ∀ t ≤ limit, a ≤ t ↔
      2*x ≤ 2*(t*D) + D ∧ (2*x = 2*(t*D) + D → t%2 = 0)) :
    2*(a*D) ≤ 2*x + D ∧ (2*(a*D) = 2*x + D → a % 2 = 0) := by
  cases a with
  | zero => simp
  | succ i =>
    have h := mt (ub i (by omega)).mpr (by omega)
    rw [Nat.succ_mul i]
    omega

private theorem even_mul {v : Nat} (h : v % 2 = 0) (m : Nat) : (m*v) % 2 = 0 := by
  rw [Nat.mul_mod, h, Nat.mul_zero]

private theorem advance_low {D x : Nat} (hd : 0 < D)
    (lower : 2*(a*D) ≤ 2*x + D ∧ (2*(a*D) = 2*x + D → a%2 = 0))
    (upper : 2*(m*a*D + x) ≤ 2*(t*D) + D ∧
      (2*(m*a*D + x) = 2*(t*D) + D → t%2 = 0)) : (m+1)*a ≤ t := by
  apply Nat.le_of_not_lt
  intro h
  have he := Nat.mul_le_mul_right D (show t+1 ≤ (m+1)*a from h)
  rw [Nat.succ_mul t, Nat.succ_mul m, Nat.add_mul] at he
  have h' : t+1 = (m+1)*a := by
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [Nat.succ_mul t, Nat.succ_mul m, Nat.add_mul]
    omega
  have right := upper.2 (by omega)
  have left := even_mul (lower.2 (by omega)) (m+1)
  omega

private theorem first_low (hu : u < binary32.inf)
    (ok : serial base (List.replicate m u) ≤ base + limit) :
    base + m * increment u ≤ serial base (List.replicate m u) := by
  induction m with
  | zero => simp [serial]
  | succ m ih =>
    rw [repeated] at ok ⊢
    have top := Nat.le_of_lt (exact_widen hu).1
    have ⟨h1,h2⟩ := serial_bounds (xs := List.replicate m u) hu
      (by simp +contextual) (by decide : base ≤ binary64.inf)
    have ⟨p,_⟩ := plus_bounds h2 top
    have bounded := ih (Nat.le_trans p ok)
    have one := plus_mono h1 (Nat.le_refl _) h2 top
    have ha : increment u ≤ limit := by unfold increment; omega
    have cap : m * increment u ≤ limit := by omega
    let t := plus (serial base (List.replicate m u)) (f32ToF64Nat u) - base
    have ht : t ≤ limit := by unfold t; omega
    have ring := plus_mono bounded (Nat.le_refl _) h2 top
    have h : plus (base + m * increment u) (f32ToF64Nat u) ≤ base + t := by
      unfold t
      omega
    rw [plus_eq (Nat.le_of_lt (room cap)) top,
      grid_eq (by omega : m * increment u ≤ limit+1), Nat.add_assoc] at h
    have lower := lower_cut ha fun _ => increment_cut hu
    have le := advance_low (m := m) (by decide : 0 < δ) lower ((cut _ ht).mp h)
    unfold t at le
    omega

/-- Reserve one rounded increment per post-1 addition. If the term
rounds up this covers the exact prefix too. If it rounds down and a
suffix remains, the prefix stays strictly below its upper midpoint. -/
private theorem prefix_cut {D x r : Nat} (hd : 0 < D)
    (total : 2*((k+r)*x) ≤ 2*(limit*D) + D)
    (room : (k+r)*a ≤ limit) (eq : t + r*a = limit) :
    2*(k*x) ≤ 2*(t*D) + D ∧ (2*(k*x) = 2*(t*D) + D → t%2 = 0) := by
  rw [Nat.add_mul] at total room
  rcases Nat.eq_zero_or_pos r with e|hr
  · subst r
    simp only [Nat.zero_mul, Nat.add_zero] at eq total
    rw [eq]
    exact ⟨total, fun _ => by decide⟩
  have he := congrArg (· * D) eq
  rw [Nat.add_mul] at he
  rcases Nat.lt_or_ge (a*D) x with hi|lo
  · have h := Nat.mul_lt_mul_of_pos_left hi hr
    rw [← Nat.mul_assoc] at h
    omega
  · have h := Nat.mul_le_mul_left k lo
    rw [← Nat.mul_assoc] at h
    have cap := Nat.mul_le_mul_right D (by omega : k*a ≤ t)
    omega

private theorem serial_upper {r : Nat} (hu : u < binary32.inf) (eq : t + r*increment u = limit)
    (hs : s ≤ base + t) :
    serial s (List.replicate r u) ≤ base + limit := by
  induction r generalizing s t with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero] at eq
    subst t
    exact hs
  | succ r ih =>
    have htop := Nat.le_of_lt (exact_widen hu).1
    rw [Nat.succ_mul r] at eq
    have ha : increment u ≤ limit := by omega
    have ht : t ≤ limit := by omega
    have ht' : t + increment u ≤ limit := by omega
    rw [List.replicate_succ]
    refine ih (s := plus s (f32ToF64Nat u)) (t := t + increment u) (by omega) ?_
    refine Nat.le_trans (plus_mono hs (Nat.le_refl _) (Nat.le_of_lt (room ht)) htop) ?_
    rw [plus_eq (Nat.le_of_lt (room ht)) htop, grid_eq (by omega : t ≤ limit+1),
        Nat.add_assoc]
    apply (cut _ ht').mpr
    rw [Nat.add_mul]
    have h := (increment_cut hu ha).mp (Nat.le_refl _)
    change 2*(t*δ + units u) ≤ _ ∧ (2*(t*δ + units u) = _ → _)
    refine ⟨by omega, fun he => ?_⟩
    have even := even_mul (h.2 (by omega)) r
    have : limit%2 = 0 := by decide
    omega

private theorem upper (hu : u < binary32.inf) (hm : m ≤ 2^29)
    (room : m * increment u ≤ limit)
    (total : 2*(m*units u) ≤ 2*(limit*δ) + δ)
    {l r : List Nat} (len : l.length + r.length = m)
    (hl : ∀ x ∈ l, x ≤ u) (hr : ∀ x ∈ r, x ≤ u) :
    serial (plus (serial 0 l) base) r ≤ base + limit := by
  subst m
  let t := limit - r.length * increment u
  have ht : t ≤ limit := Nat.sub_le _ _
  have eq : t + r.length * increment u = limit := by
    rw [Nat.add_mul] at room
    exact Nat.sub_add_cancel (by omega)
  obtain ⟨hf, hval⟩ := prefix_exact hu (by omega : l.length ≤ 2^29)
  have hb : base ≤ binary64.inf := by decide
  have hp := plus_mono (worst hu hl (Nat.le_refl _) (Nat.zero_le _)) (Nat.le_refl _)
    (Nat.le_of_lt hf) hb
  have fits : plus (serial 0 (List.replicate l.length u)) base ≤ base + t := by
    rw [plus_eq (Nat.le_of_lt hf) hb, hval, Nat.add_comm]
    exact (cut _ ht).mpr (prefix_cut (by decide : 0 < δ) total room eq)
  have hi := Nat.le_of_lt (OnePlus.room ht)
  exact Nat.le_trans (worst hu hr hp (Nat.le_trans fits hi)) (serial_upper hu eq fits)

private theorem three :
    f64ToF32Mode .rn base = 0x3f800000 ∧
    f64ToF32Mode .rn (base + limit) = 0x3f800000 ∧
    f64ToF32Mode .rn (base + limit + 1) = 0x3f800001 := by
  have point (x y : Nat) (hp : 0 < x) (hf : x < binary64.inf)
      (hy : y < binary32.inf)
      (hlo : Above (2^925 * value binary32.n (y-1))
        (2^925 * value binary32.n y) (y-1) (value binary64.n x))
      (hhi : ¬Above (2^925 * value binary32.n y)
        (2^925 * value binary32.n (y+1)) y (value binary64.n x)) :
      f64ToF32Mode .rn x = y := by
    have hs := Nat.lt_trans hf binary64.room
    simp [f64ToF32Mode, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs,
      Nat.not_lt.mpr (Nat.le_of_lt hf), Nat.ne_of_lt hf, Nat.ne_of_gt hp,
      Format.pack, roundMag]
    exact round_eq_of_bracket binary32 (by decide) hy (Or.inr hlo) hhi
  unfold Grid.Above at point
  exact ⟨point _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
    point _ _ (by decide) (by decide) (by decide) (by decide) (by decide),
    point _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem narrow (ha : base ≤ a) (hb : a ≤ binary64.inf) :
    f64ToF32Mode .rn a = 0x3f800000 ↔ a ≤ base + limit := by
  have ⟨p,q,r⟩ := three
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro gt
    have e := (OrderedMean.narrow_order (show base + limit + 1 ≤ a from gt) hb).1
    omega
  · intro h
    have e := (OrderedMean.narrow_order ha hb).1
    have d := (OrderedMean.narrow_order h (by decide)).1
    omega

/-- The observable result of a single ordered sum, including the
distinguished 1 as a binary32 input between two arbitrary sublists. -/
def observed (l r : List Nat) :=
  f64ToF32Mode .rn (serial 0 (l ++ 0x3f800000 :: r))

private theorem observed_iff {l r : List Nat} (hu : u < binary32.inf)
    (hl : ∀ x ∈ l, x ≤ u) (hr : ∀ x ∈ r, x ≤ u) :
    observed l r = 0x3f800000 ↔ serial (plus (serial 0 l) base) r ≤ base + limit := by
  have hf := (serial_bounds hu hl (Nat.zero_le _)).2
  have hb : base ≤ binary64.inf := by decide
  have top := (plus_bounds hf hb).2
  have b : base ≤ plus (serial 0 l) base := by
    rw [plus_eq hf hb, Nat.add_comm, ← plus_eq hb hf]
    exact (plus_bounds hb hf).1
  obtain ⟨low, high⟩ := serial_bounds hu hr top
  unfold observed
  have e : serial 0 (l ++ 0x3f800000 :: r) = serial (plus (serial 0 l) base) r := by
    simp only [serial, List.foldl_append, List.foldl_cons, widen_one]
  rw [e]
  exact narrow (Nat.le_trans b low) high

/-- An order-independent guarantee. Nonnegative finite binary32 words
are ordered by unsigned rank and include +0 and every subnormal. -/
def guaranteed (m u : Nat) : Prop :=
  ∀ l r : List Nat, l.length + r.length = m →
    (∀ x ∈ l, x ≤ u) → (∀ x ∈ r, x ≤ u) → observed l r = 0x3f800000

/-- The two inequalities are necessary as well as sufficient.
Failure has an explicit witness with every small term equal to u and
1 at one of the two ends. No monotonicity hypothesis on expf is used. -/
theorem sharp (hu : u < binary32.inf) (hm : m ≤ 2^29) :
    guaranteed m u ↔
    m * increment u ≤ limit ∧ 2*(m*units u) ≤ 2*(limit*δ) + δ := by
  have empty : ∀ x ∈ ([] : List Nat), x ≤ u := by simp
  have rep : ∀ x ∈ List.replicate m u, x ≤ u := by simp +contextual
  constructor
  · intro h
    have first := (observed_iff hu empty rep).mp (h _ _ (by simp) empty rep)
    have last := (observed_iff hu rep empty).mp (h _ _ (by simp) rep empty)
    have start : plus 0 base = base := by
      rw [plus_eq (by decide) (by decide)]
      have e : value binary64.n 0 + value binary64.n base = 1 * value binary64.n base := by
        rw [Nat.one_mul, show value binary64.n 0 = 0 by decide, Nat.zero_add]
      rw [e, round_exact binary64 (by decide) (by decide)]
    change serial (plus 0 base) (List.replicate m u) ≤ _ at first
    rw [start] at first
    have low := first_low hu first
    change plus (serial 0 (List.replicate m u)) base ≤ _ at last
    obtain ⟨hf,val⟩ := prefix_exact hu hm
    rw [plus_eq (Nat.le_of_lt hf) (by decide), val, Nat.add_comm] at last
    exact ⟨by omega, ((cut _ (Nat.le_refl limit)).mp last).1⟩
  · rintro ⟨cap,total⟩ l r len hl hr
    exact (observed_iff hu hl hr).mpr (upper hu hm cap total len hl hr)

/-- Round a natural number to a binary64 word. -/
def count (m : Nat) := round binary64 1 (m * 2^binary64.q)

/-- Model the product formed by converting the length and bound to
binary64 and multiplying. -/
def product (m u : Nat) := fmul binary64 .rn 0 (count m) (f32ToF64Nat u)

private theorem product_exact (hu : u < binary32.inf) (hm : m ≤ 2^29) :
    value binary64.n (product m u) = m * units u := by
  obtain ⟨c,hc,ec⟩ := HypotExact.exact_binary64
    (Nat.lt_of_le_of_lt hm (by decide : 2^29 < 2^53)) (by decide : binary64.q ≤ 2045)
  have hcount : count m = c := by
    have e : m * 2^binary64.q = 1 * value binary64.n c := by rw [Nat.one_mul, ec]
    rw [count, e, round_exact binary64 (by decide) (Nat.le_of_lt hc)]
  obtain ⟨p,hp,ep⟩ := prefix_word hu hm
  have e : m * 2^binary64.q * value binary64.n (f32ToF64Nat u) =
      2^binary64.q * value binary64.n p := by
    rw [ep, Nat.mul_comm m (2^binary64.q), Nat.mul_assoc]
    rfl
  rw [product, hcount, fmul_nonneg_rn _ 0 hc (exact_widen hu).1, ec, e,
    round_exact binary64 (by decide) (Nat.le_of_lt hp)]
  exact ep

/-- Executable guard using a single binary64 product and an integer
product of the length and the encoding difference after adding 1.
The binary64 constant is 2⁻²⁴ + 2⁻⁵³. -/
theorem guard (hu : u < binary32.inf) (hm : m ≤ 2^29) :
    guaranteed m u ↔ m * increment u ≤ 2^28 ∧ product m u ≤ 0x3e70000000800000 := by
  have h : 2 * value binary64.n 0x3e70000000800000 = 2*(limit*δ) + δ := by decide
  rw [sharp hu hm, ← h, ← product_exact hu hm]
  apply and_congr_right
  intro _
  constructor
  · intro e
    apply Nat.le_of_not_lt
    intro gt
    have := increasing binary64.nt gt
    omega
  · intro e
    exact Nat.mul_le_mul_left _ (monotone binary64.nt e)

end AsIf.Optimizations.OnePlus
