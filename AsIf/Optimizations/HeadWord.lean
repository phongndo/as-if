import AsIf.Optimizations.HeadSelect
import AsIf.Float.Fused

/-!
Accepted BF16 words in the screened readout. A decoded integer represents
a multiple of 2⁻⁴⁸. The exchange format's least subnormal unit is 2⁻¹³³.
-/

namespace AsIf.Head
open Grid

def magnitude (limit m : Nat) : Option Nat :=
  let e := m / 128
  let sig := 128 + m % 128
  if m = 0 then some 0
  else if m > limit ∨ e < 79 then none
  else if e < 86 then
    if sig % 2^(86-e) = 0 then some (sig / 2^(86-e)) else none
  else some (sig * 2^(e-86))

def sign (w m : Nat) : Int := if 32768 ≤ w then -(m : Int) else m

def decode (limit w : Nat) : Option Int :=
  (magnitude limit (w%32768)).map (sign w)

theorem mag_correct {limit m z : Nat} (h : magnitude limit m = some z) :
    m ≤ limit ∧ value 128 m = z * 2^85 := by
  unfold magnitude at h
  dsimp only at h
  split at h
  · rename_i hz
    subst m
    cases h
    exact ⟨Nat.zero_le _, by decide⟩
  split at h
  · contradiction
  rename_i hvalid
  have hp : m / 128 ≠ 0 := by omega
  refine ⟨by omega,?_⟩
  simp only [value, spacing, ite_eq_right hp]
  split at h
  · split at h
    · rename_i hr
      cases h
      have factor := Nat.mod_add_div' (128 + m % 128) (2^(86-m/128))
      rw [hr] at factor
      have e : 85 = (86-m/128) + (m/128-1) := by omega
      rw [e, Nat.pow_add, ← Nat.mul_assoc]
      congr 1
      omega
    · contradiction
  · cases h
    rw [Nat.mul_assoc, ← Nat.pow_add, show m/128-86+85 = m/128-1 by omega]

def units (w : Nat) := sign w (value 128 (w%32768))

theorem decoded {limit w : Nat} {z : Int} (hl : limit ≤ 0x4300)
    (h : decode limit w = some z) :
    Fused.read .bfloat16 w = .finite (z * 2^85) (decide (32768 ≤ w)) ∧
    units w = z * 2^85 ∧ z.natAbs * 2^85 ≤ value 128 limit := by
  unfold decode at h
  cases he : magnitude limit (w%32768) with
  | none => rw [he] at h; contradiction
  | some m =>
    rw [he] at h
    cases h
    obtain ⟨hm,eq⟩ := mag_correct he
    have v : value 128 (w%32768) ≤ value 128 limit := by
      cases Nat.eq_or_lt_of_le hm with
      | inl heq => rw [heq]; exact Nat.le_refl _
      | inr lt => exact Nat.le_of_lt (increasing (by decide) lt)
    have good : w%32768 < 0x7f80 := by omega
    have raw : Fused.read .bfloat16 w =
        .finite (units w) (decide (32768 ≤ w)) := by
      have hf : w % Format.bfloat16.sign < Format.bfloat16.inf := good
      simp only [Fused.read, ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hf)),
        ite_eq_right (Nat.ne_of_lt hf), decide_eq_true_eq]
      rfl
    rw [raw]
    have u : units w = sign w m * 2^85 := by
      unfold units sign
      rw [eq,Int.natCast_mul, Int.natCast_pow]
      split <;> grind
    refine ⟨by rw [u],u,?_⟩
    rw [eq] at v
    unfold sign
    split <;> simp [v]

theorem weight_range {w : Nat} {z : Int} (h : decode 0x3f80 w = some z) :
    z.natAbs ≤ 2^48 := by
  have b := (decoded (by decide) h).2.2
  rw [show value 128 0x3f80 = 2^48 * 2^85 by decide] at b
  exact Nat.le_of_mul_le_mul_right b (by decide)

theorem query_range {w : Nat} {z : Int} (h : decode 0x4300 w = some z) :
    z.natAbs ≤ 2^55 := by
  have b := (decoded (by decide) h).2.2
  rw [show value 128 0x4300 = 2^55 * 2^85 by decide] at b
  exact Nat.le_of_mul_le_mul_right b (by decide)

/-- Rows and activations are raw words. Codes and scales are unconstrained. -/
def loaded (limit n : Nat) (raw : Nat → Nat) (v : Approx) :=
  ∀ i < n, raw i < 65536 ∧ decode limit (raw i) = some (v.exact i)

def unitDot (row input : Nat → Nat) (n : Nat) :=
  dot (fun i => units (row i)) (fun i => units (input i)) n

theorem scale_dot {n : Nat} {row input : Nat → Nat} {w x : Approx}
    (hw : loaded 0x3f80 n row w) (hx : loaded 0x4300 n input x) :
    unitDot row input n = dot w.exact x.exact n * 2^170 := by
  unfold unitDot
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    have a := (decoded (by decide) (hw n (by omega)).2).2.1
    have b := (decoded (by decide) (hx n (by omega)).2).2.1
    simp only [dot, a,b]
    rw [ih (fun i h => hw i (by omega)) (fun i h => hx i (by omega))]
    grind

/-- The winner is for the exact unrounded sum of products of the accepted
BF16 values. The common factor is 2⁻²⁶⁶ and scores of both zeros coincide. -/
theorem winner {w : Nat → Approx} {x : Approx} {n rows seed : Nat}
    {matrix : Nat → Nat → Nat} {input : Nat → Nat}
    (hw : ∀ i < rows, loaded 0x3f80 n (matrix i) (w i))
    (hx : loaded 0x4300 n input x) (hs : seed < rows) :
    Top (fun i => unitDot (matrix i) input n) rows (choose w x n rows seed) := by
  obtain ⟨inside,leads⟩ := correct w x n hs
  refine ⟨inside,fun i hi => ?_⟩
  have h := leads i hi
  unfold Leads wins scores at h
  unfold Leads wins
  dsimp only
  rw [scale_dot (hw i hi) hx, scale_dot (hw _ inside) hx]
  omega

end AsIf.Head
