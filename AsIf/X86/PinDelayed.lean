import AsIf.X86.PinBound

/-!
Deferring a common binary power through the NVFP4 × Q8_0 dot.

Grid units are 2⁻¹⁴⁹. We compare binary32 result words, including zero
sign, under RN-even with gradual underflow. Scales and lane groups have
the domain of NVMinimal. Start each FMA chain at +0. Combine chains
using any binary addition tree with at most 64 levels. Chain lengths
are unrestricted. The compensation at the root is a single multiply.
No assumptions about the product being exact across a fused update,
or about associativity, are needed.
-/

namespace AsIf.X86.PinDelayed
open Format Grid IEEE754 Optimizations.NVMinimal Optimizations.NVScale PinBound

set_option exponentiation.threshold 512

private abbrev F := binary32
private abbrev D := (2^binary32.q : Nat)

private theorem finite {z : Nat} (h : z ≤ value F.n F.last) :
    round F 1 z < F.inf := by
  have b := round_mono F (by decide : 0 < 1) (by decide : 0 < 1) (Nat.mul_le_mul_left 1 h)
  have p := round_exact F (by decide : 0 < 1) (by decide : F.last ≤ F.inf)
  rw [Nat.one_mul] at p
  rw [p] at b
  exact Nat.lt_of_le_of_lt b (by decide)

private theorem abs_pow (v : Int) (s : Nat) :
    (v * 2^s).natAbs = v.natAbs * 2^s := by
  rw [Int.natAbs_mul, Int.natAbs_pow]; rfl

theorem signed_scale (v : Int) (s : Nat)
    (fits : (v * 2^s).natAbs ≤ value F.n F.last) :
    rn (v * 2^s) = rn v * 2^s := by
  rw [abs_pow] at fits
  have pos : (0 : Int) < 2^s := Int.pow_pos (by decide)
  have sign : v * 2^s < 0 ↔ v < 0 := by
    simpa only [Int.zero_mul] using Int.mul_lt_mul_right (b := v) (c := 0) pos
  rw [rn_eq, rn_eq, abs_pow, rounded_mul_pow F (by decide) (finite fits)]
  simp only [sign, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  split
  · exact (Int.neg_mul ..).symm
  · rfl

/-- Positive binary32 2^s for s ≤ 127. -/
def factor (s : Nat) := (127+s) * F.n

private theorem factor_exact (s : Nat) (hs : s ≤ 127) :
    Encodes (factor s) (2^s * D) := by
  have index : factor s = 127 * F.n + s * F.n := Nat.add_mul ..
  rw [index]
  refine ⟨?_, Or.inr ?_, ?_⟩
  · change 127 * 8388608 + s * 8388608 < 2139095040
    omega
  · exact Nat.le_trans (by decide : F.n ≤ 127 * F.n) (Nat.le_add_right ..)
  · rw [OnlineSoftmax.value_add_mul_n F.nt (by decide : F.n ≤ 127 * F.n), Nat.mul_comm]
    rfl

/-- Two words represented by the respective exact inputs to their most
recent rounding. This witness also handles catastrophic cancellation. -/
def Related (s a b : Nat) : Prop :=
  ∃ v : Int, a = word (v * 2^s) ∧ b = word v ∧ (v * 2^s).natAbs ≤ value F.n F.last ∧
    (2 : Int)^(115-s) ∣ v

theorem Related.zero (s : Nat) : Related s 0 0 :=
  ⟨0, by rw [Int.zero_mul]; exact word_zero.symm, word_zero.symm, by rw [Int.zero_mul]; decide, Int.dvd_zero _⟩

private theorem smaller {v : Int} {s : Nat} (h : (v * 2^s).natAbs ≤ value F.n F.last) :
    v.natAbs ≤ value F.n F.last := by
  rw [abs_pow] at h
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) h

theorem Related.restore {s a b : Nat} (h : Related s a b) (hs : s ≤ 127) (nan : Nat) :
    fmul F .rn nan b (factor s) = a := by
  obtain ⟨v, rfl, rfl, fit, _⟩ := h
  have pos : (0 : Int) < 2^s := Int.pow_pos (by decide)
  have mul : rn v * (↑(2^s * D : Nat) : Int) = rn v * 2^s * ↑D := by
    simp [Int.mul_assoc]
  rw [fmul, read_word (smaller fit), (factor_exact s hs).read, Fused.Exact.mul, mul]
  rw [write_word]
  · rw [← signed_scale v s fit, word_rn]
  · intro zero
    have eq := (Int.mul_eq_zero.mp zero).resolve_right (Int.ne_of_gt pos)
    simp [Fused.negative, eq]
    exact Int.le_of_lt (Int.mul_pos pos (by decide))

def units (g : Group) (s : Nat) :=
  value 8 g.s.val * value binary16.n g.d.val * 2^(115-s)

private theorem full (g : Group) {s : Nat} (hs : s ≤ 115) :
    units g s * 2^s = productUnits g.s g.d := by
  rw [units, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hs, productUnits]

/-- Exact scale divided by 2^s, rounded to binary32. -/
def scale (g : Group) (s : Nat) := round F (2^s) (productUnits g.s g.d)

theorem scale_word (g : Group) {s : Nat} (hs : s ≤ 115) :
    scale g s = round F 1 (units g s) := by
  rw [scale, ← full g hs]
  apply Nat.le_antisymm
  · exact round_mono F (Nat.two_pow_pos _) (by decide : 0 < 1) (by simp [Nat.mul_comm])
  · exact round_mono F (by decide : 0 < 1) (Nat.two_pow_pos _) (by simp [Nat.mul_comm])

theorem scale_read (g : Group) {s : Nat} (hs : s ≤ 115) :
    Fused.read F (scale g s) = .finite (↑(units g s)) false := by
  have p := exact_product .rn .rn 0 g.s g.d
  have hi := p.finite
  have eq := p.exactValue
  rw [p.word, ← full g hs] at hi eq
  have back := rounded_mul_pow F (by decide) hi
  have val := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) (back.symm.trans eq)
  have b : round F 1 (units g s) < F.inf := Nat.lt_of_le_of_lt
    (round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
      (Nat.mul_le_mul_left 1 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)))) hi
  have small := Nat.lt_trans b F.room
  simp [scale_word g hs, Fused.read, Nat.mod_eq_of_lt small, Nat.not_le.mpr small,
    Nat.ne_of_lt b, Nat.not_lt.mpr (Nat.le_of_lt b), val]

/-- The executable scale path uses a left shift, two half conversions
and a multiplication. This particular shift therefore needs no division. -/
theorem scale_seven (g : Group) (mode : RMode) (nan : Nat) :
    scale g 7 = paired mode nan g.s g.d := by
  rw [scale_word _ (by decide : 7 ≤ 115), (paired_exact mode nan g.s g.d).word]
  rfl

def update (s nan acc : Nat) (g : Group) : Nat :=
  fma F .rn nan (word (g.raw * ↑D)) (scale g s) acc

private theorem lattice {v : Int} {e : Nat} (fit : v.natAbs ≤ value F.n F.last)
    (grid : (2 : Int)^e ∣ v) : (2 : Int)^e ∣ rn v := by
  have exactGrid := round_lattice F (e := e) (finite fit) (Int.natAbs_dvd_natAbs.mpr grid)
  rw [← Int.natAbs_dvd_natAbs, rn_eq]
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_pow] <;> exact exactGrid

theorem Related.update_eq {s a b : Nat} (h : Related s a b)
    (hs : s ≤ 115) (ha : Bounded a) (g : Group) (nan : Nat) :
    Related s (g.step nan a) (update s nan b g) := by
  obtain ⟨v, rfl, rfl, fit, grid⟩ := h
  have eq : (g.raw * ↑(units g s) + rn v) * 2^s =
      total g.terms + rn (v * 2^s) := by
    rw [Int.add_mul, Int.mul_assoc, signed_scale v s fit, g.sum, ← full g hs]
    simp
  refine ⟨g.raw * ↑(units g s) + rn v, ?_, ?_, ?_, ?_⟩
  · rw [eq, g.step_word nan fit]
  · exact g.step_factor nan (smaller fit) (scale_read g hs)
  · rw [eq]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.le_trans
      (Nat.add_le_add (Nat.le_of_lt g.grid.2) ha.decoded.2) (by decide))
  · apply Int.dvd_add _ (lattice (smaller fit) grid)
    apply Int.dvd_mul_of_dvd_right
    simp only [units, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
    exact Int.dvd_mul_left ..

private theorem chains (nan : Nat) (gs : List Group) {s a b : Nat}
    (hs : s ≤ 115) (h : Related s a b) (ha : Bounded a) :
    Related s (gs.foldl (fun w g => g.step nan w) a) (gs.foldl (update s nan) b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    exact ih (h.update_eq hs ha g nan) (ha.step nan g)

private theorem small_pow {k : Nat} (h : k ≤ 276) : 2^k ≤ value F.n F.last :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h) (by decide)

/-- Every endpoint used to bound a horizontal sum is itself a grid point. -/
private theorem rounded_below {k : Nat} (hk : k ≤ 276) {v : Int}
    (h : v.natAbs ≤ 2^k) : (rn v).natAbs ≤ 2^k := by
  have fit : 1 * 2^k ≤ value F.n F.last := by rw [Nat.one_mul]; exact small_pow hk
  obtain ⟨i, fin, eq⟩ := EFT.exists_code_of_mant F (by decide : 1 < 2*F.n) fit
  rw [Nat.one_mul] at eq
  have cut := round_exact F (by decide : 0 < 1) (Nat.le_of_lt fin)
  rw [Nat.one_mul, eq] at cut
  have le := round_mono F (by decide : 0 < 1) (by decide : 0 < 1) (Nat.mul_le_mul_left 1 h)
  rw [cut] at le
  have bound := Nat.le_trans (monotone F.nt le) (Nat.le_of_eq eq)
  rw [rn_eq]
  split <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using bound

private def Level (k s a b : Nat) : Prop :=
  Related s a b ∧ (EFT.signedVal F a).natAbs ≤ 2^k

private theorem Level.grow {j k s a b : Nat} (h : Level j s a b)
    (le : j ≤ k) : Level k s a b :=
  ⟨h.1, Nat.le_trans h.2 (Nat.pow_le_pow_right (by decide) le)⟩

private theorem Level.add {k s a b c d : Nat} (h : Level k s a b)
    (h' : Level k s c d) (nan : Nat) (hk : k+1 ≤ 276) :
    Level (k+1) s (fadd F .rn nan a c) (fadd F .rn nan b d) := by
  obtain ⟨⟨v, rfl, rfl, hv, gv⟩, bv⟩ := h
  obtain ⟨⟨w, rfl, rfl, hw, gw⟩, bw⟩ := h'
  have upper : (rn (v * 2^s) + rn (w * 2^s)).natAbs ≤ 2^(k+1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add bv bw)
  have eq : (rn v + rn w) * 2^s = rn (v * 2^s) + rn (w * 2^s) := by
    rw [signed_scale v s hv, signed_scale w s hw, Int.add_mul]
  rw [add_word nan hv hw, add_word nan (smaller hv) (smaller hw)]
  exact ⟨⟨_, congrArg word eq.symm, rfl, by rw [eq]; exact Nat.le_trans upper (small_pow hk),
    Int.dvd_add (lattice (smaller hv) gv) (lattice (smaller hw) gw)⟩,
    rounded_below hk upper⟩

/-- One list per accumulator, joined in the order of the horizontal adds. -/
inductive Dot where
  | lane (gs : List Group)
  | add (a b : Dot)

def Dot.depth : Dot → Nat
  | .lane _ => 0
  | .add a b => max a.depth b.depth + 1

/-- Only the per-group factor can vary. All paths use the same
integer, FMA accumulator order and horizontal reduction. -/
def Dot.execute (nan : Nat) (p : Group → Nat) : Dot → Nat
  | .lane gs => gs.foldl (fun acc g =>
      fma F .rn nan (word (g.raw * ↑D)) (p g) acc) 0
  | .add a b => fadd F .rn nan (a.execute nan p) (b.execute nan p)

def Dot.direct (nan : Nat) (r : Dot) : Nat :=
  r.execute nan fun g => product .rn .rn nan g.s g.d

def Dot.delayed (s nan : Nat) (r : Dot) : Nat :=
  r.execute nan fun g => scale g s

private theorem Dot.level (r : Dot) (nan : Nat) {s : Nat} (hs : s ≤ 115)
    (depth : r.depth ≤ 64) :
    Level (212 + r.depth) s (r.direct nan) (r.delayed s nan) := by
  induction r with
  | lane gs =>
    exact ⟨chains nan gs hs (Related.zero s) Bounded.zero, (bounded nan gs).decoded.2⟩
  | add a b left right =>
    rw [Dot.depth] at depth
    have ha := (left (by omega)).grow (k := 212 + max a.depth b.depth) (by omega)
    have hb := (right (by omega)).grow (k := 212 + max a.depth b.depth) (by omega)
    exact ha.add hb nan (by omega)

theorem Dot.restore (r : Dot) (nan : Nat) {s : Nat} (hs : s ≤ 115)
    (depth : r.depth ≤ 64) :
    fmul F .rn nan (r.delayed s nan) (factor s) = r.direct nan :=
  (r.level nan hs depth).1.restore (by omega) nan

/-- At 116 the smallest scale product lies exactly at the midpoint
between zero and the least subnormal. RN-even chooses zero. -/
theorem least_lost {s : Nat} (away : 115 < s) :
    scale leastGroup s = 0 := by
  rw [scale, show productUnits leastGroup.s leastGroup.d = 2^115 by decide]
  apply Nat.eq_zero_of_not_pos
  intro h
  have above := ((round_correct F (Nat.two_pow_pos s) (2^115)).2 0 F.pos).mp h
  change Above (2^s * 0) (2^s * 1) 0 (2^115) at above
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show 116 ≤ s from away)
  unfold Above at above
  omega

private theorem zero_update (g : Group) (nan : Nat) :
    fma F .rn nan (word (g.raw * ↑D)) 0 0 = 0 := by
  have step := g.step_factor nan (v := 0) (by decide) (u := 0) (p := 0) rfl
  have acc : rn 0 = 0 := by rw [rn, word_zero]; rfl
  rw [acc, Int.natCast_zero, Int.mul_zero, Int.add_zero, word_zero] at step
  exact step

theorem first_loss (nan : Nat) {s : Nat} (away : 115 < s) :
    (Dot.lane [leastGroup]).delayed s nan = 0 := by
  simp only [Dot.delayed, Dot.execute, List.foldl_cons, List.foldl_nil, least_lost away]
  exact zero_update leastGroup nan

/-- The largest uniform shift over these reductions is sharp. Restrict
the question to shifts with a finite positive binary32 exit multiplier. -/
theorem sharp {s : Nat} (hs : s ≤ 127) (nan : Nat) :
    (∀ r : Dot, r.depth ≤ 64 →
      fmul F .rn nan (r.delayed s nan) (factor s) = r.direct nan) ↔ s ≤ 115 := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro away
    have h := all (.lane [leastGroup]) (by decide)
    rw [first_loss nan away, (Related.zero s).restore hs nan] at h
    change 0 = run nan [leastGroup] at h
    rw [lower_endpoint] at h
    omega
  · intro ok r depth
    exact r.restore nan ok depth

/-- Binary32 bits for the two shifted-half kernels. The left shift,
widenings and multiplies are inside the executable definitions. -/
theorem Dot.restore_seven (r : Dot) (nan : Nat) (depth : r.depth ≤ 64) :
    fmul F .rn nan
      (r.execute nan fun g => paired .rn nan g.s g.d) 0x43000000 =
    r.direct nan := by
  have eq : (fun g : Group => paired .rn nan g.s g.d) = (fun g => scale g 7) :=
    funext fun g => (scale_seven g .rn nan).symm
  rw [eq]
  exact r.restore nan (by decide : 7 ≤ 115) depth

/-- Pre-scaling the activation by 128 works even without a depth bound. -/
theorem Dot.split (r : Dot) (nan : Nat) :
    (r.execute nan fun g =>
      fmul F .rn nan (Odd.widen Odd.half nan (shifted g.s))
        (fmul F .rn nan (Odd.widen Odd.half nan g.d.val) 0x43000000)) =
    r.direct nan :=
  congrArg (fun p => r.execute nan p) (funext fun g => compensate .rn .rn .rn nan g.s g.d)

/-! ## Avoiding binary32 subnormals

The half conversions must still preserve binary16 subnormals. The
following predicate concerns the widened computation. Quantifying over
all trees includes every accumulator prefix and every horizontal subtree.
-/

/-- Finite binary32, either +0 or normal. -/
def NormalOrZero (w : Nat) : Prop :=
  ∃ v : Int, Fused.read F w = .finite v (decide (v < 0)) ∧
    (v = 0 ∨ 2^23 ≤ v.natAbs)

private theorem normal_grid {v : Int} {s : Nat} (hs : s ≤ 92)
    (grid : (2 : Int)^(115-s) ∣ v) : v = 0 ∨ 2^23 ≤ v.natAbs := by
  by_cases h : v = 0
  · exact .inl h
  right
  have lo : 2^(115-s) ≤ v.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr grid)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lo

theorem Related.normal {s a b : Nat} (h : Related s a b) (hs : s ≤ 92) :
    NormalOrZero b := by
  obtain ⟨v, _, rfl, fit, grid⟩ := h
  exact ⟨rn v, read_word (smaller fit), normal_grid hs (lattice (smaller fit) grid)⟩

theorem scale_normal (g : Group) {s : Nat} (hs : s ≤ 92) : NormalOrZero (scale g s) := by
  refine ⟨↑(units g s), ?_, normal_grid hs ?_⟩
  · simpa only [Int.natCast_nonneg, decide_eq_false (Int.not_lt.mpr
      (Int.natCast_nonneg (units g s)))] using scale_read g (show s ≤ 115 by omega)
  · simp only [units, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
    exact Int.dvd_mul_left ..

theorem no_tiny_iff {s : Nat} (hs : s ≤ 127) (nan : Nat) :
    ((∀ g, NormalOrZero (scale g s)) ∧
     ∀ r : Dot, r.depth ≤ 64 → NormalOrZero (r.delayed s nan) ∧
       fmul F .rn nan (r.delayed s nan) (factor s) = r.direct nan) ↔ s ≤ 92 := by
  constructor
  · rintro ⟨scales, dots⟩
    have legal := (sharp hs nan).mp fun r h => (dots r h).2
    obtain ⟨v, read, range⟩ := scales leastGroup
    rw [scale_read leastGroup legal] at read
    have eq : units leastGroup s = 2^(115-s) := by
      rw [units, show value 8 leastGroup.s.val * value binary16.n leastGroup.d.val = 1
        by decide, Nat.one_mul]
    rw [eq] at read
    have ev : (↑(2^(115-s) : Nat) : Int) = v := (Fused.Exact.finite.inj read).1
    rw [← ev, Int.natAbs_natCast] at range
    have pos := Nat.two_pow_pos (115-s)
    apply Nat.le_of_not_gt
    intro away
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 115-s < 23 by omega)
    omega
  · intro ok
    exact ⟨fun g => scale_normal g ok, fun r depth =>
      ⟨(r.level nan (s := s) (by omega) depth).1.normal ok, r.restore nan (by omega) depth⟩⟩

end AsIf.X86.PinDelayed
