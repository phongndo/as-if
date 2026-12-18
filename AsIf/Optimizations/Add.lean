import AsIf.Optimizations.Sum

/-!
Lift the magnitude theorem through the signed word operations. All
choices of wide NaN are allowed. The final conversion chooses the NaN
of the direct narrow operation. Its concrete payload is checked separately.
-/

namespace AsIf.Sum
open Grid Fused

variable {f g : Format}

def add (f : Format) (nan x y : Nat) :=
  write f .nearest nan (((read f x).add .nearest (read f y)).scale f.q)

theorem write_scaled (f : Format) (nan : Nat) (v : Int) (z : Bool) :
    write f .nearest nan ((Exact.finite v z).scale f.q) =
      f.pack (negative v z) (round f 1 v.natAbs) := by
  simp only [Exact.scale, write, Odd.neg_scale, magnitude, Int.natAbs_mul, Int.natAbs_natCast]
  rw [Nat.mul_comm, rescale _ _ (Nat.pow_pos (by decide))]

theorem add_zero (f : Format) (nan : Nat) {x : Nat} (hx : x < 2*f.sign) :
    add f nan x 0 = if f.inf < x % f.sign then nan else if x = f.sign then 0 else x := by
  obtain ⟨s, m, hm, rfl⟩ := Format.words hx
  have zero : read f 0 = .finite 0 false := by
    have := f.pos
    have := f.room
    simp [Fused.read, value, show ¬f.sign ≤ 0 by omega, Nat.ne_of_lt f.pos]
  rw [add, zero, read_pack s hm, (Format.packed s hm).1]
  by_cases big : f.inf < m
  · rw [ite_eq_left big, ite_eq_left big]; rfl
  rw [ite_eq_right big, ite_eq_right big]
  by_cases inf : m = f.inf
  · subst m
    have := f.pos
    cases s <;> simp [Exact.add, Exact.scale, write, Format.pack, Nat.ne_of_lt f.room,
      Nat.ne_of_gt f.pos]
  rw [ite_eq_right inf, Exact.add, write_scaled]
  have exact' := round_exact f (by decide : 0 < 1) (Nat.le_of_not_gt big)
  rw [Nat.one_mul] at exact'
  have := f.room
  have := f.pos
  cases s
  · simp [negative, exact', Format.pack, Nat.ne_of_lt hm]
    omega
  · by_cases eq : m = 0
    · subst m
      have v : value f.n 0 = 0 := by simp [value]
      rw [v] at exact'
      simp [v, negative, exact', Format.pack]
    have pos := Division.positive f.nt (Nat.pos_of_ne_zero eq)
    simp [negative, exact', Format.pack, pos, eq]

private theorem input {a : Int} {x : Nat} {s : Bool} (h : read f x = .finite a s) :
    x % f.sign < f.inf ∧ a.natAbs = value f.n (x % f.sign) := by
  simp only [Fused.read] at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  refine ⟨by omega, ?_⟩
  split <;> simp

private theorem finite_pair (h : Extension f g) (nan n : Nat) {a b : Int} {x y : Nat}
    (hx : x < f.inf) (hy : y < f.inf) (ea : a.natAbs = value f.n x)
    (eb : b.natAbs = value f.n y) (z : Bool) :
    Odd.shrink h.toExtension nan (write g .nearest n
      (((Exact.finite (a+b) z).scale h.gap).scale g.q)) =
      write f .nearest nan ((Exact.finite (a+b) z).scale f.q) := by
  have limit : (a+b).natAbs ≤ 2*value f.n f.inf := by
    have := increasing f.nt hx
    have := increasing f.nt hy
    have := Int.natAbs_add_le a b
    omega
  rw [Exact.scale, write_scaled, Odd.neg_scale, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
  change Odd.shrink _ _ (g.pack _ (wide h (a+b).natAbs)) = _
  rw [Odd.shrink_pack _ _ _ (wide_finite h limit), round_add h hx hy ea eb, write_scaled]

theorem correct (h : Extension f g) {n₀ n₁ n₂ : Nat}
    (h₀ : g.inf < n₀ % g.sign) (h₁ : g.inf < n₁ % g.sign)
    (h₂ : g.inf < n₂ % g.sign) (nan x y : Nat) :
    Odd.shrink h.toExtension nan
      (add g n₂ (Odd.widen h.toExtension n₀ x) (Odd.widen h.toExtension n₁ y)) =
      add f nan x y := by
  have bad : Odd.shrink h.toExtension nan n₂ = nan := by simp [Odd.shrink, h₂]
  have inf (s : Bool) :
      Odd.shrink h.toExtension nan (g.pack s g.inf) = f.pack s f.inf := by
    simp [Odd.shrink, (Format.packed s g.room).1, (Format.packed s g.room).2]
  rw [add, Odd.read_widen _ h₀, Odd.read_widen _ h₁, Odd.add_scale, add]
  cases hx : read f x <;> cases hy : read f y <;> simp only [Exact.add]
  all_goals first
    | exact bad
    | exact inf _
    | split <;> first | exact bad | exact inf _
    | exact finite_pair h nan n₂ (input hx).1 (input hy).1 (input hx).2 (input hy).2 _

/-- The equality above holds even for an arbitrary final marker for
invalid results. With a marker that fits in the narrow format the
observed result is a word of that format. -/
theorem fits (h : Extension f g) {n₀ n₁ n₂ nan : Nat}
    (h₀ : g.inf < n₀ % g.sign) (h₁ : g.inf < n₁ % g.sign)
    (h₂ : g.inf < n₂ % g.sign) (hn : nan < 2*f.sign) (x y : Nat) :
    Odd.shrink h.toExtension nan
      (add g n₂ (Odd.widen h.toExtension n₀ x) (Odd.widen h.toExtension n₁ y)) <
      2*f.sign := by
  rw [correct h h₀ h₁ h₂, add]
  exact write_bound hn _ _

end AsIf.Sum
