import AsIf.Optimizations.BFOne.Information

/-!
What if the side information must be sent *before* the binary32 FMA?
Partition the nonzero BF16 magnitudes in bands of nine exponents. The
first band contains subnormals. Send the sign and band, or send zero
if the addend is zero or too large ever to be a hidden perturbation.
This is a bound on the number of messages. No timing is assumed.
-/

namespace AsIf.BFOne.Message

open Grid AsIf.Dyadic X86 Fused Observation

/-- Number the bands from zero. For a positive magnitude c, band g
has value in (2^(9g-1), 2^(9g+8)] in units of 2^(-133). -/
def band (c : Nat) := (c + 895) / 1152

def encode (c : Nat) : Fin 55 :=
  let g := band (c%32768)
  if h : c%32768 = 0 ∨ 27 ≤ g then ⟨0, by decide⟩
  else ⟨1 + 2*g + c/32768%2, by omega⟩

/-- Use the largest magnitude in the band in the existing repair. -/
def representative (k : Fin 55) : Nat :=
  if k.val = 0 then 0 else
    let j := k.val - 1
    128 * (9 * (j / 2) + 2) + 32768 * (j%2)

def decode (x : DWord) (k : Fin 55) := narrow (representative k) x.toNat

private theorem lower_band {c : Nat} (pos : c ≠ 0) :
    2^(9 * band c) < 2 * value 128 c := by
  by_cases zero : band c = 0
  · have lt := increasing (n := 128) (by decide) (Nat.pos_of_ne_zero pos)
    rw [show value 128 0 = 0 by rfl] at lt
    rw [zero, Nat.mul_zero, Nat.pow_zero]
    omega
  let e := 9 * band c - 7
  have ep : 0 < e := by unfold e; omega
  have gap : 128 * e < c := by unfold e band at *; omega
  have high := increasing (n := 128) (by decide) gap
  have value_eq : value 128 (128 * e) = 2^(9 * band c - 1) := by
    rw [fields, mant, shift, Nat.mul_div_cancel_left e (by decide),
        Nat.mul_mod_right, ite_eq_right (Nat.ne_of_gt ep), Nat.add_zero]
    rw [show 128 = 2^7 by rfl, ← Nat.pow_add]
    congr 1
    unfold e; omega
  rw [value_eq] at high
  have lt := Nat.mul_lt_mul_of_pos_left high (by decide : 0 < 2)
  rwa [← Nat.pow_succ', show (9 * band c - 1).succ = 9 * band c by omega] at lt

/-- When a nonzero addend is entirely hidden, the midpoint is at
least sixteen exponent bins above the *top* of its band. -/
private theorem gap {c i : Nat} (pos : c ≠ 0)
    (tiny : 2 * (value 128 c * 2^133) ≤ ulp i) :
    9 * band c + 18 ≤ i / 128 := by
  have lt := Nat.mul_lt_mul_of_pos_right (lower_band pos) (by decide : 0 < 2^133)
  rw [← Nat.pow_add, Nat.mul_assoc] at lt
  have step := Nat.lt_of_lt_of_le lt tiny
  unfold ulp shift at step
  have exp : 9 * band c + 133 < 117 + (i/128 - 1) := by
    apply Nat.lt_of_not_ge
    intro le
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) le) step
  omega

variable {c i : Nat}

private theorem tag (hc : c < 65536) :
    let r := representative (encode c)
    (r = 0 ∧ (c%32768 = 0 ∨ 27 ≤ band (c%32768))) ∨
    (c%32768 ≠ 0 ∧ r%32768 = 128 * (9 * band (c%32768) + 2) ∧
      (32768 ≤ r ↔ 32768 ≤ c)) := by
  unfold representative encode
  dsimp only
  split
  · left
    exact ⟨rfl, ‹_›⟩
  · right
    dsimp only
    rcases show c / 32768 = 0 ∨ c / 32768 = 1 by omega with e|e <;>
      simp [e] <;> omega

private theorem midpoint (hc : c < 65536) (hi : i < 0x7f80)
    (hidden : Far i (c%32768) → 2 * (value 128 (c%32768) * 2^133) ≤ ulp i)
    (s : Bool) :
    let r := representative (encode c)
    bump i (r%32768) (s == decide (32768 ≤ r)) =
      bump i (c%32768) (s == decide (32768 ≤ c)) := by
  have far : Far i (c%32768) → 9 * band (c%32768) + 18 ≤ i/128 :=
    fun h => gap h.1 (hidden h)
  dsimp only
  rcases tag hc with ⟨none, outside⟩ | ⟨nz, repr, sign⟩
  · have no : ¬ Far i (c%32768) := by intro f; have := far f; unfold Far at f; omega
    simp [none, bump, no, show ¬ Far i 0 by simp [Far]]
  · have same : Far i (representative (encode c)%32768) ↔ Far i (c%32768) := by
      rw [repr]
      constructor
      · unfold Far band; omega
      · intro f
        have := far f
        unfold Far
        omega
    simp [bump, sign, same]

/-- Exact band test on reachable finite midpoint words. -/
theorem far_iff {x y : Nat} (evidence : Info c x y) (hi : i < 0x7f80)
    (hit : code i = x%0x80000000) :
    Far i (c%32768) ↔ c%32768 ≠ 0 ∧ 9 * band (c%32768) + 18 ≤ i/128 := by
  refine ⟨fun h => ⟨h.1, gap h.1 ((evidence i hi hit).2 h)⟩, ?_⟩
  unfold Far band
  omega

theorem correct {n : DWord} (hn : Odd.wideNaN n) (a b c : Word) :
    decode (rn n a b c) (encode c.toNat) = reference n a b c := by
  refine (narrow_eq (c := c.toNat) ?_).trans (BFOne.correct hn a b c)
  intro i hi hit
  exact midpoint c.isLt hi (info hn a b c i hi hit).2 _

theorem sufficient {n : DWord} (hn : Odd.wideNaN n) :
    Sufficient (fun t => (wideResult n t, encode (side t).toNat)) (target n) :=
  sufficient_of_decoder (fun x => decode x.1 x.2)
    (fun _ => correct hn _ _ _)

end AsIf.BFOne.Message
