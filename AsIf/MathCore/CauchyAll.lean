import AsIf.MathCore.CauchyPoints
import AsIf.MathCore.CauchySweep1
import AsIf.MathCore.CauchySweep2
import AsIf.MathCore.CauchySweep3
import AsIf.MathCore.CauchySweep4

/-! Every input of `cauchy_pdff` in the main range is rounded correctly. -/

namespace AsIf.Cauchy
open MathCore EFT EFT.Lane Alg Grid Fused Packed Sweep

set_option exponentiation.threshold 1100

variable {b m : Nat} {x : W}

/-! ### The size of the exact result -/

theorem invPi_ge : 5*2^196 ≤ invPi := by decide +kernel

theorem exact_range (lo : 2^23 ≤ m) (hi : m < 2^24) : 2^196 ≤ exact b m ∧ exact b m < 3*2^197 := by
  have K0 := invPi_ge
  have K1 := invPi_lt
  have s := scale_le (b := b) lo
  have pos : 0 < 4^150 + m*m*4^b := by
    have : 0 < 4^150 := by decide
    omega
  have up : 4^150 + m*m*4^b ≤ 5*(4^150*2^(2*(b-127))) := by
    have mm := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
    rcases Nat.lt_or_ge 127 b with g | g
    · have p1 := Nat.pow_add 4 150 (b-127)
      have p2 := Nat.pow_add 4 23 b
      have p3 := Nat.pow_le_pow_right (show 0 < 4 by decide) (show 150 ≤ 23+b by omega)
      rw [Nat.pow_mul 2 2, show (2:Nat)^2 = 4 from rfl, ← p1, show 150+(b-127) = 23+b by omega, p2] at *
      have := Nat.mul_le_mul_right (4^b) mm
      generalize 4^150 = y at *
      omega
    · have p2 := Nat.pow_le_pow_right (show 0 < 4 by decide) (show 24+b ≤ 151 by omega)
      rw [Nat.pow_add] at p2
      have := Nat.mul_le_mul_right (4^b) mm
      rw [show b-127 = 0 by omega, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      have e : (4:Nat)^151 = 4*4^150 := by decide
      rw [e] at p2
      generalize 4^150 = y at *
      omega
  unfold exact
  constructor
  · rw [Nat.le_div_iff_mul_le pos]
    have := Nat.mul_le_mul_left (2^196) up
    have := Nat.mul_le_mul_right (4^150*2^(2*(b-127))) K0
    generalize 4^150*2^(2*(b-127)) = Y at *
    generalize 4^150 + m*m*4^b = Z at *
    generalize invPi*Y = L at *
    omega
  · have := Nat.div_le_div_right (c := 4^150 + m*m*4^b) (Nat.mul_le_mul_left invPi s)
    rw [Nat.mul_div_cancel _ pos] at this
    omega

theorem swept_anti {n : Nat} (h : m ≤ n) (pos : 0 < m) : swept b n ≤ swept b m := by
  unfold swept
  have := Nat.mul_le_mul h h
  have := Nat.mul_le_mul pos pos
  exact Nat.div_le_div_left (by omega) (by omega)

theorem swept_high (h : 150 < b) : swept b m = swept 151 m := by
  have e1 : Nat.ble b 150 = false := Bool.eq_false_iff.mpr fun t => by
    have := Nat.le_of_ble_eq_true t; omega
  have e2 : Nat.ble b 127 = false := Bool.eq_false_iff.mpr fun t => by
    have := Nat.le_of_ble_eq_true t; omega
  unfold swept numOf baseOf
  rw [e1, e2]
  rfl

/-! ### The runs -/

/-- The sizes of a run. For the two kinds of large inputs, `2^151` pays for the constant 1. -/
def Run.ok (u : Run) : Bool :=
  Nat.ble (26+3*u.k+u.h) 200 && Nat.ble (numOf u.b) (baseOf u.b + u.X*u.X) && Nat.ble (2^23) u.X &&
  Nat.ble u.X u.lo && Nat.ble u.hi (u.X + u.n*2^u.k) && Nat.ble (4*u.margin) (2^(200-u.h)) &&
  cond (Nat.ble u.b 151)
    (Nat.ble 26 u.h && Nat.ble u.h 28 && Nat.ble (2^24*2^(200-u.h)) (swept u.b (u.hi-1)) &&
      Nat.ble (swept u.b u.lo) (2^25*2^(200-u.h)) && Nat.ble (2^136) u.margin &&
      (Nat.ble u.b 150 || (Nat.ble (2^153) u.margin &&
        Nat.ble (22*(2^25*2^(200-u.h))) (2^48*(u.margin - 2^151)))))
    (Nat.beq (u.h + 2*(u.b-127)) 150 && Nat.ble (3*2^198) (2^48*(u.margin - 2^151)))

theorem runs_ok : runs.all Run.ok = true := by decide +kernel

/-- Runs that follow each other from `a` to `2^24`. -/
def chain : List Run → Nat → Bool
  | [], a => Nat.beq a (2^24)
  | u::l, a => Nat.beq u.lo a && chain l u.hi

theorem chain_spec {l : List Run} {a : Nat} (h : chain l a = true) (lo : a ≤ m) (hi : m < 2^24) :
    ∃ u ∈ l, u.lo ≤ m ∧ m < u.hi := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons u l ih =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < u.hi
    · exact ⟨u, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

theorem runs_cover : ((List.range' 114 38 ++ List.range' 189 13).all fun b =>
    chain (runs.filter fun u => Nat.beq u.b b) (2^23)) = true := by decide +kernel

theorem run_of (hb : (114 ≤ b ∧ b < 152) ∨ (189 ≤ b ∧ b < 202)) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    ∃ u ∈ runs, u.b = b ∧ u.lo ≤ m ∧ m < u.hi := by
  have c := List.all_eq_true.mp runs_cover b (by
    rw [List.mem_append, List.mem_range'_1, List.mem_range'_1]; omega)
  obtain ⟨u, mem, r⟩ := chain_spec c lo hi
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨u, mem, Nat.beq_eq.mp e, r⟩

def binades : List Nat := List.range' 114 38 ++ List.range' 189 13

theorem binades_clear : ∀ b ∈ binades, binadeClear b = true := by
  have c {b : Nat} {l : List Nat} (h : binadeClear b = true) (t : ∀ a ∈ l, binadeClear a = true) :
      ∀ a ∈ b::l, binadeClear a = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c clear114 <| c clear115 <| c clear116 <| c clear117 <| c clear118 <| c clear119 <| c clear120
    <| c clear121 <| c clear122 <| c clear123 <| c clear124 <| c clear125 <| c clear126 <| c
    clear127 <| c clear128 <| c clear129 <| c clear130 <| c clear131 <| c clear132 <| c clear133 <|
    c clear134 <| c clear135 <| c clear136 <| c clear137 <| c clear138 <| c clear139 <| c clear140
    <| c clear141 <| c clear142 <| c clear143 <| c clear144 <| c clear145 <| c clear146 <| c
    clear147 <| c clear148 <| c clear149 <| c clear150 <| c clear151 <| c clear189 <| c clear190 <|
    c clear191 <| c clear192 <| c clear193 <| c clear194 <| c clear195 <| c clear196 <| c clear197
    <| c clear198 <| c clear199 <| c clear200 <| c clear201 <| fun _ h => nomatch h

theorem Run.ok_spec {u : Run} (h : u.ok = true) : 26+3*u.k+u.h ≤ 200 ∧ numOf u.b ≤ baseOf u.b + u.X*u.X ∧
    2^23 ≤ u.X ∧ u.X ≤ u.lo ∧ u.hi ≤ u.X + u.n*2^u.k ∧ 4*u.margin ≤ 2^(200-u.h) ∧
    (u.b ≤ 151 → 26 ≤ u.h ∧ u.h ≤ 28 ∧ 2^24*2^(200-u.h) ≤ swept u.b (u.hi-1) ∧
      swept u.b u.lo ≤ 2^25*2^(200-u.h) ∧ 2^136 ≤ u.margin ∧ (u.b ≤ 150 ∨ (2^153 ≤ u.margin ∧
        22*(2^25*2^(200-u.h)) ≤ 2^48*(u.margin - 2^151)))) ∧
    (151 < u.b → u.h + 2*(u.b-127) = 150 ∧ 3*2^198 ≤ 2^48*(u.margin - 2^151)) := by
  unfold ok at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun le => ?_, fun lt => ?_⟩
  · rw [Nat.ble_eq_true_of_le le, Bool.cond_true] at h7
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h7
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h7
    exact ⟨a, b, c, d, e, f⟩
  · rw [show Nat.ble u.b 151 = false from Bool.eq_false_iff.mpr fun t => by
      have := Nat.le_of_ble_eq_true t; omega, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq,
      Nat.ble_eq] at h7
    exact h7

/-- The distance that a sweep proves for one significand. -/
theorem swept_far {u : Run} (hu : u ∈ runs) (lo : u.lo ≤ m) (hi : m < u.hi) (hl : m ∉ u.skip) :
    ∀ z : Int, z % 2 = 1 → u.margin ≤ ((swept u.b m : Int) - z*((2^(200-u.h) : Nat) : Int)).natAbs := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := Run.ok_spec (List.all_eq_true.mp runs_ok u hu)
  have mem : u.b ∈ binades := by
    have h : (runs.all fun u => binades.contains u.b) = true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h u hu)
  exact run_far (binade_run hu (binades_clear _ mem)) h1 h2 (by omega) (by omega) (by omega) hl

/-- Normal results of the first sweeps. -/
theorem base_first {u : Run} (hu : u ∈ runs) (ub : u.b ≤ 150) (lo : u.lo ≤ m) (hi : m < u.hi)
    (hl : m ∉ u.skip) : ∃ C, 2^136 ≤ C ∧ Base u.b m C := by
  have far := swept_far hu lo hi hl
  obtain ⟨-, -, h3, h4, -, h6, h7, -⟩ := Run.ok_spec (List.all_eq_true.mp runs_ok u hu)
  obtain ⟨a, b, c, d, e, -⟩ := h7 (by omega)
  have s1 := swept_anti (b := u.b) (show m ≤ u.hi-1 by omega) (by omega)
  have s2 := swept_anti (b := u.b) lo (by omega)
  refine ⟨u.margin, e, fun q hq => ?_⟩
  rw [exact_low ub]
  exact far_normal (a := u.h) (by omega) h6 (by omega) (by omega) far

/-- Normal results of the shared sweep, for every larger exponent. -/
theorem base_shared {u : Run} (hu : u ∈ runs) (ub : u.b = 151) (lo : u.lo ≤ m) (hi : m < u.hi)
    (hl : m ∉ u.skip) (hb : 150 < b) : ∃ C, 2^136 ≤ C ∧ Base b m C ∧ 22*exact b m ≤ 2^48*C := by
  have far := swept_far hu lo hi hl
  obtain ⟨-, -, h3, h4, -, h6, h7, -⟩ := Run.ok_spec (List.all_eq_true.mp runs_ok u hu)
  obtain ⟨a, b', c, d, -, e⟩ := h7 (by omega)
  have e := e.resolve_left (by omega)
  have s1 := swept_anti (b := u.b) (show m ≤ u.hi-1 by omega) (by omega)
  have s2 := swept_anti (b := u.b) lo (by omega)
  rw [ub] at far s1 s2 c d
  have x := exact_high (b := b) (m := m) hb (by omega)
  rw [swept_high hb] at x
  refine ⟨u.margin - 2^151, by omega, fun q hq => ?_, by omega⟩
  refine far_normal (a := u.h) (by omega) (by omega) (by omega) (by omega) fun z hz => ?_
  have := far z hz
  generalize z*((2^(200-u.h) : Nat) : Int) = Z at *
  omega

/-- Results below the normal range. -/
theorem low_swept {u : Run} (hu : u ∈ runs) (ub : 189 ≤ u.b) (lo : u.lo ≤ m) (hi : m < u.hi)
    (h24 : m < 2^24) (hl : m ∉ u.skip) :
    ∃ D, Far (2*(u.b-127)) D (exact u.b m) ∧ 2*exact u.b m ≤ 2^48*D := by
  have far := swept_far hu lo hi hl
  obtain ⟨-, -, h3, h4, -, h6, -, h7⟩ := Run.ok_spec (List.all_eq_true.mp runs_ok u hu)
  obtain ⟨a, e⟩ := h7 (by omega)
  have x := exact_high (b := u.b) (m := m) (by omega) (by omega)
  have r := (exact_range (b := u.b) (show 2^23 ≤ m by omega) h24).2
  have p : 2^174 ≤ 2^(2*(u.b-127)+50) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 200-u.h = 2*(u.b-127)+50 by omega] at far h6
  refine ⟨u.margin - 2^151, far_low (by omega) (by omega) ?_ fun z hz => ?_, by omega⟩
  · generalize 2^(2*(u.b-127)+50) = H at *
    omega
  · have := far z hz
    generalize z*((2^(2*(u.b-127)+50) : Nat) : Int) = Z at *
    omega

/-! ### All inputs -/

theorem Base.left {C : Nat} (h : Base b m C) (hb : b ≤ 188) (hC : 2^136 ≤ C) :
    Far (2*(b-127)) (2^136) (exact b m) := fun i hi => Nat.le_trans hC (h _ (by omega) i hi)

/-- **The sweeps and the listed inputs together**: every input with `2^-13 ≤ |x| < 2^75`. -/
theorem ordinary (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x65000000) :
    Right (exact (expOf x) (sigOf x)) 0 0 (2*(expOf x-127)) (as_if_cauchy_pdff_cr x) := by
  have b0 : 114 ≤ expOf x := by unfold expOf; omega
  have b1 : expOf x < 202 := by unfold expOf; omega
  have m0 : 2^23 ≤ sigOf x := by unfold sigOf; omega
  have m1 : sigOf x < 2^24 := by unfold sigOf; omega
  have r := exact_range (b := expOf x) m0 m1
  have big : exact (expOf x) (sigOf x) ≤ 2^199 := by omega
  have gapBase := base_of_gap r.1 big
  -- A distance at the scale of normal results.
  have base : (expOf x < 188 → ∃ C, 2^136 ≤ C ∧ Base (expOf x) (sigOf x) C) ∧
      (188 ≤ expOf x → Normal x) ∧
      (expOf x = 188 → ∃ D, Base (expOf x) (sigOf x) D ∧ 2*exact (expOf x) (sigOf x) ≤ 2^48*D) := by
    have step := fun h => (last_step (x := x) h hi r.1 big).1
    rcases Nat.lt_or_ge (expOf x) 151 with small | large
    · obtain ⟨u, hu, ub, l, h⟩ := run_of (.inl ⟨b0, by omega⟩) m0 m1
      refine ⟨fun _ => ?_, by omega, by omega⟩
      by_cases mem : sigOf x ∈ u.skip
      · have p := List.all_eq_true.mp points_low u hu
        rw [Bool.or_eq_true, Nat.blt_eq] at p
        have p := List.all_eq_true.mp (p.resolve_left (by omega)) _ mem
        rw [ub] at p
        exact ⟨_, Nat.le_of_ble_eq_true p, gapBase⟩
      · obtain ⟨C, c1, c2⟩ := base_first hu (by omega) l h mem
        exact ⟨C, c1, ub ▸ c2⟩
    · obtain ⟨u, hu, ub, l, h⟩ := run_of (b := 151) (.inl ⟨by decide, by decide⟩) m0 m1
      by_cases mem : sigOf x ∈ u.skip
      · have p := List.all_eq_true.mp points_shared u hu
        rw [ub] at p
        have p := List.all_eq_true.mp (((Bool.or_eq_true _ _).mp p).resolve_left (by decide)) _ mem
        rw [sharedOk, Bool.and_eq_true, Bool.and_eq_true] at p
        obtain ⟨⟨pA, pB'⟩, pB⟩ := p
        refine ⟨fun lt => ?_, fun ge => ?_, fun eq => ?_⟩
        · have := List.all_eq_true.mp pA (expOf x - 151) (List.mem_range.mpr (by omega))
          rw [show 151 + (expOf x - 151) = expOf x by omega] at this
          exact ⟨_, Nat.le_of_ble_eq_true this, gapBase⟩
        · have := List.all_eq_true.mp pB (expOf x - 188) (List.mem_range.mpr (by omega))
          rw [show 188 + (expOf x - 188) = expOf x by omega, pointB, Bool.or_eq_true, Nat.ble_eq] at this
          have e : 0x5e000000 ≤ x.toNat % 2^31 := by unfold expOf at ge; omega
          rcases this with c | n
          · exact step e _ (gapBase _ (by omega)) c
          · refine normal_of_ok ?_
            rwa [show BitVec.ofNat 32 (expOf x*2^23 + (sigOf x - 2^23)) = mag x from
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_ofNat, mag_toNat]; unfold expOf sigOf; omega)] at n
        · rw [← eq] at pB'
          exact ⟨_, gapBase, Nat.le_of_ble_eq_true pB'⟩
      · obtain ⟨C, c1, c2, c3⟩ := base_shared (b := expOf x) hu ub l h mem (by omega)
        exact ⟨fun _ => ⟨C, c1, c2⟩, fun ge => step (by unfold expOf at ge; omega) _ (c2 _ (by omega)) c3,
          fun _ => ⟨C, c2, by omega⟩⟩
  obtain ⟨n1, n2, n3⟩ := base
  rcases Nat.lt_or_ge (expOf x) 188 with small | large
  · obtain ⟨C, c1, c2⟩ := n1 small
    have far := c2.left (by omega) c1
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x50000000 with s | s
    · exact near_right lo s far
    · exact far_right s (by unfold expOf at small; omega) r.1 big far
  · have e : 0x5e000000 ≤ x.toNat % 2^31 := by unfold expOf at large; omega
    have last := (last_step (x := x) e hi r.1 big).2 (n2 large)
    rcases Nat.lt_or_ge 188 (expOf x) with s | s
    · obtain ⟨u, hu, ub, l, h⟩ := run_of (.inr ⟨by omega, b1⟩) m0 m1
      by_cases mem : sigOf x ∈ u.skip
      · have p := List.all_eq_true.mp points_coarse u hu
        rw [Bool.or_eq_true, Nat.blt_eq] at p
        have p := List.all_eq_true.mp (p.resolve_left (by omega)) _ mem
        rw [ub] at p
        exact last _ (low_of_gap big (by omega)) (Nat.le_of_ble_eq_true p)
      · obtain ⟨D, d1, d2⟩ := low_swept hu (by omega) l h m1 mem
        rw [ub] at d1 d2
        exact last _ d1 d2
    · obtain ⟨D, d1, d2⟩ := n3 (by omega)
      exact last _ (d1 _ (by omega)) d2

end AsIf.Cauchy
