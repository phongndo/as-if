import AsIfReal.ReductionProbes

/-!
# Probe budgets with fixed table bits

For the shared reducer, changing only bits 26 through 187 of the raw table
already forces three probes. For trig, changing only bits 58 through 254
already forces four. Both promises preserve the literal leading zero word.
Bit positions count from zero at the least significant end.
-/

namespace AsIfReal

open AsIf.Observation
open AsIf.BesselJ.Run (TT)

set_option exponentiation.threshold 600

namespace TrigClass

private theorem product_bits (n : ℕ) : n / 2^62 % 2^66 = n % 2^128 / 2^62 := by
  rw [← Nat.mod_mul_right_div_self, show (2^62 : ℕ)*2^66 = 2^128 by decide +kernel]

/-- Keep one more bit than the 66-bit answer. Two of these increments
have residues strictly less than half an answer bucket apart. -/
private theorem close_pair (g : ℕ → ℕ) :
    ∃ i j, i < j ∧ j ≤ 2^67 ∧ g i % 2^128 / 2^61 = g j % 2^128 / 2^61 := by
  let f (i : ℕ) := g i % 2^128 / 2^61
  have maps : Set.MapsTo f (Finset.range (2^67+1)) (Finset.range (2^67)) := by
    intro i _
    apply Finset.mem_range.mpr
    unfold f
    omega
  have more : (Finset.range (2^67)).card < (Finset.range (2^67+1)).card := by
    rw [Finset.card_range, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to more maps
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨i, j, h, Nat.le_of_lt_succ (Finset.mem_range.mp hj), eq⟩
  · exact ⟨j, i, h, Nat.le_of_lt_succ (Finset.mem_range.mp hi), eq.symm⟩

/-- Add whole periods to put the three products symmetrically around
one center. At least one neighbor must share its quotient. -/
private theorem half_bucket {a b x y z : ℕ}
    (close : a % 2^128 / 2^61 = b % 2^128 / 2^61)
    (left : x + b = y + a) (right : z + a = y + b) :
    x / 2^62 % 2^66 = y / 2^62 % 2^66 ∨ z / 2^62 % 2^66 = y / 2^62 % 2^66 := by
  have periodic (n k : ℕ) : (n + k*2^128) / 2^62 % 2^66 = n / 2^62 % 2^66 := by
    rw [product_bits, product_bits, Nat.add_mul_mod_self_right]
  let A := a / 2^128
  let B := b / 2^128
  have same :
      (x + (B+B)*2^128) / 2^62 = (y + (A+B)*2^128) / 2^62 ∨
      (z + (A+A)*2^128) / 2^62 = (y + (A+B)*2^128) / 2^62 := by
    dsimp only [A, B]
    omega
  rcases same with h | h
  · left
    rw [← periodic x (B+B), ← periodic y (A+B), h]
  · right
    rw [← periodic z (A+A), ← periodic y (A+B), h]

private theorem full_product (v : ℕ) (p : Probe) :
    read v p = p.m * (v / 2^p.k) / 2^62 % 2^66 := by
  unfold read WindowProbes.slice
  rw [product_bits, product_bits, Nat.mul_mod_mod]

/-- Whatever the additional probe, a multiple of 2^128 can be added or
subtracted without changing its answer or any answer at position zero. -/
private theorem one_more (p : Probe) :
    ∃ v, v / 2^197 = target / 2^197 ∧ ¬ (first ≤ v ∧ v ≤ last) ∧
      v % 2^128 = target % 2^128 ∧ read v p = read target p := by
  let g (i : ℕ) := p.m * (2^(128-p.k)*i)
  obtain ⟨a, b, lt, hi, close⟩ := close_pair g
  let d := 2^128 * (b-a)
  have size : 2^128 ≤ d ∧ d ≤ 2^195 := by unfold d; omega
  have room : target / 2^197 * 2^197 + 2^195 ≤ target ∧
      target + 2^195 < (target / 2^197 + 1) * 2^197 := by decide +kernel
  have small : d ≤ target := by omega
  have diff : g b = g a + g (b-a) := by
    unfold g
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_of_le lt.le]
  have shift (v : ℕ) :
      p.m * ((d+v) / 2^p.k) = g (b-a) + p.m * (v / 2^p.k) := by
    have factor : d = 2^p.k * (2^(128-p.k)*(b-a)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (show p.k ≤ 128 by
        have := p.pos
        omega)]
    unfold g
    rw [factor, Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add]
  have lower := shift (target-d)
  rw [Nat.add_sub_of_le small] at lower
  have upper := shift target
  have same : read (target-d) p = read target p ∨ read (d+target) p = read target p := by
    simp only [full_product]
    exact half_bucket close (by omega) (by omega)
  rcases same with h | h
  · refine ⟨target-d, by omega, by unfold first last; omega, ?_, h⟩
    have eq := congrArg (· % 2^128) (Nat.sub_add_cancel small)
    unfold d at eq
    rwa [Nat.add_mul_mod_self_left] at eq
  · refine ⟨d+target, by omega, by unfold first last; omega, ?_, h⟩
    unfold d
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]

theorem fixed_necessary {valid : ℕ → Prop}
    (free : ∀ v, v / 2^197 = target / 2^197 → valid v) (qs : List Probe)
    (cert : Forces (fun v => valid v ∧ Verification.agrees read qs v target) read (read target)) :
    4 ≤ qs.length := by
  classical
  have excluded (v : ℕ) (h : v / 2^197 = target / 2^197)
      (out : ¬ (first ≤ v ∧ v ≤ last)) : ∃ p ∈ qs, read v p ≠ read target p := by
    have top : target / 2^197 < 2^43 := by decide +kernel
    by_contra! all
    exact out ((equivalent (v := v) (by omega)).mp (cert v ⟨free _ h, all⟩))
  have low (p : Probe) (h : p.k = 0) {v : ℕ} (eq : v % 2^128 = target % 2^128) :
      read v p = read target p := by
    simp only [read, WindowProbes.slice, h, pow_zero, Nat.div_one, eq]
  obtain ⟨a, ha, la⟩ := excluded (first-1) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, hb, lb⟩ := excluded (last+1) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, hc, lc⟩ := excluded (target+2^128) (by decide +kernel) (by decide +kernel)
  obtain ⟨v, hv, out, endBits, same⟩ := one_more c
  obtain ⟨d, hd, ld⟩ := excluded v hv out
  have ka : a.k = 0 := by by_contra h; exact la (neighbors a h).1
  have kb : b.k = 0 := by by_contra h; exact lb (neighbors b h).2
  have kc : c.k ≠ 0 := fun h => lc (low c h (v := target+2^128) (by decide +kernel))
  have kd : d.k ≠ 0 := fun h => ld (low _ h endBits)
  have ab : a ≠ b := by rintro rfl; exact (adjacent a).elim la lb
  have ac : a ≠ c := by rintro rfl; omega
  have ad : a ≠ d := by rintro rfl; omega
  have bc : b ≠ c := by rintro rfl; omega
  have bd : b ≠ d := by rintro rfl; omega
  have cd : c ≠ d := by rintro rfl; exact ld same
  have sub : ({a,b,c,d} : Finset Probe) ⊆ qs.toFinset := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    apply List.mem_toFinset.mpr
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have count := le_trans (Finset.card_le_card sub) (List.toFinset_card_le qs)
  simpa [Finset.card_insert_of_notMem, ab, ac, ad, bc, bd, cd] using count

theorem fixed_minimum {valid : ℕ → Prop} (bound : ∀ v, valid v → v < 2^240)
    (free : ∀ v, v / 2^197 = target / 2^197 → valid v) (d : ℕ) :
    (∃ t, Verification.Checks read valid read target t ∧
      ∀ v, valid v → (Verification.path read t v).length ≤ d) ↔ 4 ≤ d := by
  rw [Verification.checks_iff read _ _ (free target rfl) (fun _ _ h => h)]
  constructor
  · rintro ⟨qs, length, cert⟩
    exact le_trans (fixed_necessary free qs cert) length
  · exact fun h => ⟨suite, h, fun v eq => (suite_iff (bound v eq.1)).mp eq.2⟩

theorem zero_word (d : ℕ) :
    (∃ t, Verification.Checks read (· < 2^230) read target t ∧
      ∀ v, v < 2^230 → (Verification.path read t v).length ≤ d) ↔ 4 ≤ d := by
  apply fixed_minimum
  · intro v h
    omega
  · intro v h
    have : target < 2^230 := by decide +kernel
    omega

end TrigClass

namespace WindowProbes

/-- The upper neighbor can be distinguished even at shift one. -/
theorem shift_one :
    let p : Probe := ⟨1, 160, 8388735, by decide, by decide⟩
    read (target+1) p ≠ read target p := by decide +kernel

private theorem above {k v : ℕ} (same : v / 2^k = target / 2^k)
    (p : Probe) (h : k ≤ p.shift) : read v p = read target p := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
  simp only [read, slice, hi, Nat.pow_add, ← Nat.div_div_eq_div_mul, same]

private theorem below (p : Probe) (h : p.shift ≤ 1) :
    read (target + 2^161) p = read target p := by
  have dvd := Nat.pow_dvd_pow 2 (show p.shift+p.width ≤ 161 by have := p.shape; omega)
  have same : (target + 2^161) % 2^(p.shift+p.width) = target % 2^(p.shift+p.width) := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.add_zero, Nat.mod_mod]
  have eq : slice (target + 2^161) p.shift p.width = slice target p.shift p.width := by
    unfold slice
    rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add, same, Nat.pow_add, Nat.mod_mul_right_div_self]
  unfold read
  rw [eq]

theorem fixed_necessary {valid : ℕ → Prop}
    (free : ∀ v, v / 2^162 = target / 2^162 → valid v) (qs : List Probe)
    (cert : Forces (fun v => valid v ∧ Verification.agrees read qs v target) id target) :
    3 ≤ qs.length := by
  classical
  have excluded (v : ℕ) (h : v / 2^162 = target / 2^162) (out : v ≠ target) :
      ∃ p ∈ qs, read v p ≠ read target p := by
    by_contra! all
    exact out (cert v ⟨free _ h, all⟩)
  obtain ⟨a, ha, la⟩ := excluded (target-1) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, hb, lb⟩ := excluded (target+1) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, hc, lc⟩ := excluded (target+2^161) (by decide +kernel) (by decide +kernel)
  -- The upper neighbor can be seen at shift one, unlike the lower.
  have ka : a.shift = 0 := by
    by_contra h
    exact la (above (k := 1) (v := target-1) (by decide +kernel) a (by omega))
  have kb : b.shift ≤ 1 := by
    by_contra h
    exact lb (above (k := 2) (v := target+1) (by decide +kernel) b (by omega))
  have kc : ¬ c.shift ≤ 1 := fun h => lc (below c h)
  have ab : a ≠ b := by rintro rfl; exact (adjacent a).elim la lb
  have ac : a ≠ c := by rintro rfl; omega
  have bc : b ≠ c := by rintro rfl; omega
  have sub : ({a,b,c} : Finset Probe) ⊆ qs.toFinset := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    apply List.mem_toFinset.mpr
    rcases hp with rfl | rfl | rfl <;> assumption
  have count := le_trans (Finset.card_le_card sub) (List.toFinset_card_le qs)
  simpa [Finset.card_insert_of_notMem, ab, ac, bc] using count

theorem fixed_minimum {valid : ℕ → Prop} (bound : ∀ v, valid v → v < 2^284)
    (free : ∀ v, v / 2^162 = target / 2^162 → valid v) (d : ℕ) :
    (∃ t, Verification.Checks read valid id target t ∧
      ∀ v, valid v → (Verification.path read t v).length ≤ d) ↔ 3 ≤ d := by
  rw [Verification.checks_iff read _ _ (free target rfl) (by
    intro v _ h
    change v = target at h
    rw [h])]
  constructor
  · rintro ⟨qs, length, cert⟩
    exact le_trans (fixed_necessary free qs cert) length
  · exact fun h => ⟨suite, h, fun v eq => sufficient (bound v eq.1) eq.2⟩

end WindowProbes

namespace ReductionProbes

open AsIf.Observation.Verification (Checks path)

/-- Fill a view while preserving the literal bits on both sides. -/
private theorem realize {valid : ℕ → Prop} {s w b v : ℕ}
    (free : ∀ t, t / 2^(s+b) = TT / 2^(s+b) → t % 2^s = TT % 2^s → valid t)
    (bound : v < 2^w) (top : v / 2^b = TT / 2^s / 2^b) :
    ∃ t, valid t ∧ t / 2^s % 2^w = v := by
  let t := 2^s * v + TT % 2^s
  have eq : t / 2^s = v := by
    unfold t
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.add_zero]
  refine ⟨t, free _ ?_ ?_, ?_⟩
  · rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul TT, eq, top]
  · unfold t
    rw [Nat.mul_add_mod, Nat.mod_mod]
  · rw [eq, Nat.mod_eq_of_lt bound]

theorem trig_fixed_minimum {valid : ℕ → Prop}
    (free : ∀ t, t / 2^255 = TT / 2^255 → t % 2^58 = TT % 2^58 → valid t) (d : ℕ) :
    (∃ t, Checks trig valid trig TT t ∧ ∀ u, valid u → (path trig t u).length ≤ d) ↔ 4 ≤ d := by
  let legal (v : ℕ) := ∃ t, valid t ∧ TrigClass.view t = v
  refine Iff.trans (ProbeTransfer.transfer trig TrigClass.read TrigClass.read valid legal
    TrigClass.view TT (free _ rfl rfl) (fun t ht => ⟨t, ht, rfl⟩) (fun _ h => h)
    (fun t _ => trig_agree t) (fun _ _ => Iff.rfl) d) ?_
  apply TrigClass.fixed_minimum (valid := legal)
  · rintro _ ⟨t, _, rfl⟩
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro v h
    have top : TrigClass.target / 2^197 = TT / 2^58 / 2^197 := by decide +kernel
    have small : TrigClass.target / 2^197 < 2^43 := by decide +kernel
    exact realize (s := 58) (w := 240) (b := 197) (v := v) free (by omega) (h.trans top)

theorem shared_fixed_minimum {valid : ℕ → Prop}
    (free : ∀ t, t / 2^188 = TT / 2^188 → t % 2^26 = TT % 2^26 → valid t) (d : ℕ) :
    (∃ t, Checks run valid run TT t ∧ ∀ u, valid u → (path run t u).length ≤ d) ↔ 3 ≤ d := by
  let legal (v : ℕ) := ∃ t, valid t ∧ WindowProbes.view t = v
  refine Iff.trans (ProbeTransfer.transfer run WindowProbes.read id valid legal
    WindowProbes.view TT (free _ rfl rfl) (fun t ht => ⟨t, ht, rfl⟩) (fun _ h => h)
    (fun t _ => agree t) ?_ d) ?_
  · rintro _ ⟨t, _, rfl⟩
    constructor
    · exact fun h => WindowProbes.sufficient (Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun p _ => congrFun h p)
    · intro h
      change WindowProbes.view t = WindowProbes.view TT at h
      rw [h]
  · apply WindowProbes.fixed_minimum (valid := legal)
    · rintro _ ⟨t, _, rfl⟩
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · intro v h
      have top : WindowProbes.target / 2^162 = TT / 2^26 / 2^162 := by decide +kernel
      have small : WindowProbes.target / 2^162 < 2^122 := by decide +kernel
      exact realize (s := 26) (w := 284) (b := 162) (v := v) free (by omega) (h.trans top)

/-- The high word of a canonical ten-word table is zero exactly below 2^288. -/
theorem trig_zero_word (d : ℕ) :
    (∃ t, Checks trig (· < 2^288) trig TT t ∧
      ∀ u, u < 2^288 → (path trig t u).length ≤ d) ↔ 4 ≤ d := by
  apply trig_fixed_minimum
  intro u h _
  have : TT < 2^288 := by decide +kernel
  omega

theorem shared_zero_word (d : ℕ) :
    (∃ t, Checks run (· < 2^288) run TT t ∧
      ∀ u, u < 2^288 → (path run t u).length ≤ d) ↔ 3 ≤ d := by
  apply shared_fixed_minimum
  intro u h _
  have : TT < 2^288 := by decide +kernel
  omega

end ReductionProbes

end AsIfReal
