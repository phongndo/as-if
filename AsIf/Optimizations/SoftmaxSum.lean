import AsIf.Optimizations.SoftmaxThreshold

/-!
The serial denominator is bounded independently of the length. Once a
binary32 accumulator reaches 2^24, even a summand of one rounds back to
2^24. The nonpositive shift below allows an infinite *result* of subtraction
while requiring both operands to be finite.
-/

namespace AsIf.SoftmaxArgmax

open MathCore EFT.Lane Grid

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {x y p : W} {xs : List W}

def Peak (xs : List W) (p : W) : Prop :=
  p ∈ xs ∧ ∀ x ∈ xs, finite x ∧ val x ≤ val p

theorem Peak.finite_peak (h : Peak xs p) : finite p := (h.2 p h.1).1

def gap (x p : W) := (fsub x p).toNat % F.sign

theorem subtract (hx : finite x) (hy : finite y) :
    ∃ s : Bool, (fsub x y).toNat = F.pack (Fused.negative (val x - val y) s)
      (round F 1 (val x - val y).natAbs) := by
  unfold fsub sub
  rw [add_val hx (finite_neg hy), neg_val, ← Int.sub_eq_add_neg, stored]
  exact ⟨_, rfl⟩

theorem gap_exact (hx : finite x) (hy : finite y) :
    gap x y = round F 1 (val x - val y).natAbs := by
  obtain ⟨s, eq⟩ := subtract hx hy
  unfold gap
  rw [eq]
  exact (Format.packed _
    (Nat.lt_of_le_of_lt (round_correct F (by decide : 0 < 1) _).1 F.room)).1

theorem nonpositive_sub (hx : finite x) (hp : finite p) (le : val x ≤ val p) :
    Nonpositive (fsub x p) := by
  obtain ⟨s, eq⟩ := subtract hx hp
  unfold Nonpositive
  rw [eq]
  have bound := (round_correct F (by decide : 0 < 1) (val x - val p).natAbs).1
  rw [F_inf] at bound
  rcases Int.lt_or_eq_of_le le with lt | same
  · have neg : Fused.negative (val x - val p) s = true := by
      simp [Fused.negative, show val x - val p < 0 by omega]
    rw [neg, Format.pack, ite_eq_left rfl, F_sign]
    omega
  · rw [same, Int.sub_self, show round F 1 (0 : Int).natAbs = 0 by decide +kernel]
    cases s <;> decide +kernel

def weight (p x : W) := as_if_expf_cr (fsub x p)

theorem weight_self (hp : finite p) : weight p p = one := by
  rw [weight, fsub, sub_self hp]
  exact exp_zero

theorem weights_le (law : AntitoneExp) (h : Peak xs p) {x : W} (hx : x ∈ xs) :
    (weight p x).toNat ≤ one.toNat :=
  (exp_cuts law (nonpositive_sub (h.2 x hx).1 h.finite_peak (h.2 x hx).2)).1

/-- Binary32 encoding of 2^24. -/
abbrev cap : Nat := 0x4b800000

theorem add_nonnegative (hx : x.toNat < F.inf) (hy : y.toNat < F.inf) :
    (fadd x y).toNat = round F 1 (value F.n x.toNat + value F.n y.toNat) := by
  have cx := of_code (c := x.toNat) (by rwa [F_inf] at hx)
  have cy := of_code (c := y.toNat) (by rwa [F_inf] at hy)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at cx cy
  have small := Nat.lt_trans hx F.room
  unfold fadd
  rw [add_val cx.1 cy.1, stored, cx.2.1, cy.2.1, ← Int.natCast_add, Int.natAbs_natCast]
  simp [Fused.negative, Nat.not_le.mpr small, Format.pack]
  omega

theorem add_positive (hx : x.toNat ≤ cap) (hy : y.toNat ≤ cap) :
    (fadd x y).toNat = round F 1 (value F.n x.toNat + value F.n y.toNat) :=
  add_nonnegative (Nat.lt_of_le_of_lt hx (by decide : cap < F.inf))
    (Nat.lt_of_le_of_lt hy (by decide : cap < F.inf))

private theorem add_lower {i a : Nat} (hi : i ≤ cap) (le : value F.n i ≤ a) :
    i ≤ round F 1 a := by
  have h := round_exact F (by decide : 0 < 1) (Nat.le_trans hi (by decide : cap ≤ F.inf))
  rw [Nat.one_mul] at h
  exact Nat.le_trans (Nat.le_of_eq h.symm) (round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ le))

theorem add_bounds (hx : x.toNat ≤ cap) (hy : y.toNat ≤ one.toNat) :
    x.toNat ≤ (fadd x y).toNat ∧ y.toNat ≤ (fadd x y).toNat ∧ (fadd x y).toNat ≤ cap := by
  have small := Nat.le_trans hy (by decide : one.toNat ≤ cap)
  rw [add_positive hx small]
  refine ⟨add_lower hx (Nat.le_add_right ..), add_lower small (Nat.le_add_left ..), ?_⟩
  have full : round F 1 (value F.n cap + value F.n one.toNat) = cap := by decide +kernel
  exact Nat.le_trans (round_mono F (by decide : 0 < 1) (by decide : 0 < 1)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (value_le.mpr hx) (value_le.mpr hy)))) (Nat.le_of_eq full)

theorem accumulated {ws : List W} (small : ∀ w ∈ ws, w.toNat ≤ one.toNat)
    (hx : x.toNat ≤ cap) :
    let d := ws.foldl fadd x
    x.toNat ≤ d.toNat ∧ d.toNat ≤ cap ∧ ∀ w ∈ ws, w.toNat ≤ d.toNat := by
  induction ws generalizing x with
  | nil => exact ⟨Nat.le_refl _, hx, by simp⟩
  | cons w ws ih =>
    obtain ⟨base, step, bound⟩ := add_bounds hx (small w (by simp))
    obtain ⟨lo, hi, rest⟩ := ih (fun a ha => small a (List.mem_cons_of_mem _ ha)) bound
    refine ⟨Nat.le_trans base lo, hi, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact Nat.le_trans step lo
    · exact rest a tail

def serial (xs : List W) (p : W) := (xs.map (weight p)).foldl fadd 0

theorem serial_bounds (law : AntitoneExp) (h : Peak xs p) :
    Denominator (serial xs p) ∧ (serial xs p).toNat ≤ cap := by
  have small : ∀ w ∈ xs.map (weight p), w.toNat ≤ one.toNat := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact weights_le law h hx
  obtain ⟨_, bound, all⟩ := accumulated small (by decide : (0 : W).toNat ≤ cap)
  have hp := all (weight p p) (List.mem_map_of_mem h.1)
  rw [weight_self h.finite_peak] at hp
  exact ⟨⟨hp, Nat.lt_of_le_of_lt bound (by decide : cap < F.inf)⟩, bound⟩

end AsIf.SoftmaxArgmax
