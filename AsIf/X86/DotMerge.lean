import AsIf.X86.Dot
import AsIf.Optimizations.Add

/-!
The final conversion and additions can stay in binary32. Match signaling
and quiet NaN priority, propagated signs and payloads, and the negative
indefinite result of adding opposite infinities. Retain the positive
zero add: two negative zero inputs would otherwise give a negative zero.
-/

namespace AsIf.X86.Dot
namespace Merge
open Fused

private abbrev f := Format.binary32
private abbrev g := Format.binary64
private abbrev h := Division.single.toExtension

private def fromNaN (a : Nat) :=
  g.pack (decide (0x80000000 ≤ a)) (0x7ff8000000000000 ||| ((a % 0x800000) * 2^29))

private def toNaN (a : Nat) :=
  f.pack (decide (0x8000000000000000 ≤ a)) (0x7fc00000 ||| ((a % 0x10000000000000) / 2^29))

private def high (a : Nat) := Odd.widen h (fromNaN a) a
private def low (a : Nat) := Odd.shrink h (toNaN a) a

private theorem bit (a : Nat) : a ||| 1 = 2*(a/2)+1 := by
  have div : (a ||| 1) / 2 = a/2 := by rw [Nat.or_div_two]; exact Nat.or_zero _
  have rem : (a ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (.inr rfl)
  omega

private theorem quiet (a p : Nat) :
    a ||| 2^p = 2^p * (2*(a/2^p/2)+1) + a%2^p := by
  have pos : 0 < 2^p := Nat.pow_pos (by decide)
  rw [← Nat.div_add_mod (a ||| 2^p) (2^p), Nat.or_div_two_pow, Nat.or_mod_two_pow,
    Nat.div_self pos, Nat.mod_self, Nat.or_zero, bit]

private theorem prefixed (a b p : Nat) (ha : a % 2^p = 0)
    (hb : b < 2*2^p) (ho : a/2^p ||| 1 = a/2^p) :
    a ||| b = a + b%2^p := by
  have top : a/2^p ||| b/2^p = a/2^p := by
    have : b / 2^p < 2 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hb
    generalize b / 2^p = v at this ⊢
    rcases (show v = 0 ∨ v = 1 by omega) with e|e
    · rw [e, Nat.or_zero]
    · rw [e, ho]
  rw [← Nat.div_add_mod (a ||| b) (2^p), Nat.or_div_two_pow, top, Nat.or_mod_two_pow,
    ha, Nat.zero_or]
  have := Nat.div_add_mod a (2^p)
  omega

private theorem from_eq (a : Nat) :
    fromNaN a = (if 0x80000000 ≤ a then 2^63 else 0) +
      (0x7ff8000000000000 + a%2^22 * 2^29) := by
  have bound : (a%0x800000)*2^29 < 2*2^51 := by omega
  rw [fromNaN, prefixed _ _ 51 (by decide) bound (by decide)]
  simp only [Format.pack, g, Format.binary64, decide_eq_true_eq]
  split <;> omega

private theorem to_eq (a : Nat) :
    toNaN a = (if 2^63 ≤ a then 2^31 else 0) +
      (0x7fc00000 + a%2^51/2^29) := by
  have bound : a%0x10000000000000/2^29 < 2*2^22 := by omega
  rw [toNaN, prefixed _ _ 22 (by decide) bound (by decide)]
  simp only [Format.pack, f, Format.binary32, decide_eq_true_eq]
  split <;> omega

private theorem from_valid (a : Nat) :
    g.inf < fromNaN a % g.sign ∧ fromNaN a < 2*g.sign := by
  rw [from_eq]
  change 0x7ff0000000000000 < _ % 2^63 ∧ _ < 2*2^63
  split <;> omega

private theorem from_quiet (a : Nat) : fromNaN a ||| (g.n/2) = fromNaN a := by
  change fromNaN a ||| 2^51 = _
  rw [quiet, from_eq]
  split <;> omega

private theorem quiet_valid {a : Nat} (ha : a < 2*f.sign) (na : f.inf < a % f.sign) :
    f.inf < (a ||| f.n/2) % f.sign ∧ fromNaN (a ||| f.n/2) = fromNaN a ∧
      toNaN (fromNaN a) = a ||| f.n/2 := by
  change a < 2*2^31 at ha
  change 0x7f800000 < a % 2^31 at na
  rw [show f.n / 2 = 2^22 from rfl, quiet, from_eq, to_eq, from_eq]
  change 0x7f800000 < _ % 2^31 ∧ _
  split <;> split <;> split <;> omega

private theorem high_nan {a : Nat} (na : f.inf < a % f.sign) : high a = fromNaN a := by
  simp [high, Odd.widen, na]

private theorem high_shape {a : Nat} (ha : a < 2*f.sign) :
    high a < 2*g.sign ∧ (g.inf < high a % g.sign ↔ f.inf < a % f.sign) ∧
    (high a = g.sign ↔ a = f.sign) := by
  by_cases na : f.inf < a % f.sign
  · rw [high_nan na]
    obtain ⟨v, b⟩ := from_valid a
    have n₁ : fromNaN a ≠ g.sign := by intro e; rw [e, Nat.mod_self] at v; omega
    have n₂ : a ≠ f.sign := by intro e; rw [e, Nat.mod_self] at na; omega
    simp [b, v, na, n₁, n₂]
  obtain ⟨s, m, hm, rfl⟩ := Format.words ha
  rw [(Format.packed s hm).1] at na ⊢
  have := g.room
  have := f.room
  have := g.pos
  have := f.pos
  by_cases inf : m = f.inf
  · subst m
    rw [high, Division.wide_inf, (Format.packed s g.room).1]
    cases s <;> decide +kernel
  obtain ⟨i, bound, v, e⟩ := Division.wide_pack Division.single (show m < f.inf by omega)
    s (fromNaN (f.pack s m))
  have zero : i = 0 ↔ m = 0 := by
    constructor
    · intro hi
      apply Decidable.byContradiction
      intro hn
      have := Nat.mul_pos (Nat.pow_pos (n := Division.single.gap) (by decide : 0 < 2))
        (Division.positive f.nt (Nat.pos_of_ne_zero hn))
      rw [← v, hi, show Grid.value g.n 0 = 0 by simp [Grid.value]] at this
      omega
    · intro hm
      apply Decidable.byContradiction
      intro hn
      have pos := Division.positive g.nt (Nat.pos_of_ne_zero hn)
      rw [v, hm, show Grid.value f.n 0 = 0 by simp [Grid.value], Nat.mul_zero] at pos
      omega
  rw [high, e, (Format.packed s (Nat.lt_trans bound g.room)).1]
  cases s <;> simp only [f, g, Format.pack, ↓reduceIte, Bool.false_eq_true] at * <;> omega

private theorem policy {a b : Nat} (ha : a < 2*f.sign) (hb : b < 2*f.sign) :
    let n := payload g (high a) (high b) (indefinite g)
    g.inf < n % g.sign ∧ n < 2*g.sign ∧ toNaN n = payload f a b (indefinite f) := by
  have ea := (high_shape ha).2.1
  have eb := (high_shape hb).2.1
  simp only [payload, ea, eb]
  by_cases na : f.inf < a % f.sign
  · rw [ite_eq_left na, ite_eq_left na, high_nan na, from_quiet]
    exact ⟨(from_valid a).1, (from_valid a).2, (quiet_valid ha na).2.2⟩
  rw [ite_eq_right na, ite_eq_right na]
  by_cases nb : f.inf < b % f.sign
  · rw [ite_eq_left nb, ite_eq_left nb, high_nan nb, from_quiet]
    exact ⟨(from_valid b).1, (from_valid b).2, (quiet_valid hb nb).2.2⟩
  rw [ite_eq_right nb, ite_eq_right nb]
  decide +kernel

private theorem zero_eq {a : Nat} (ha : a < 2*f.sign) :
    addRN g (high a) 0 = high (addRN f a 0) := by
  obtain ⟨bound, na, zero⟩ := high_shape ha
  change Sum.add g (payload g (high a) 0 (indefinite g)) (high a) 0 =
    high (Sum.add f (payload f a 0 (indefinite f)) a 0)
  rw [Sum.add_zero _ _ bound, Sum.add_zero _ _ ha]
  simp only [na, zero, payload]
  by_cases n : f.inf < a % f.sign
  · have ⟨fresh, eq, _⟩ := quiet_valid ha n
    simp only [ite_eq_left n, high_nan fresh, eq, high_nan n, from_quiet]
  simp only [ite_eq_right n]
  split
  · decide +kernel
  · rfl

private theorem narrow {a b : Nat} (ha : a < 2*f.sign) (hb : b < 2*f.sign) :
    low (addRN g (high a) (high b)) = addRN f a b := by
  let n := payload g (high a) (high b) (indefinite g)
  let w := addRN g (high a) (high b)
  have ⟨valid, _, eq⟩ := policy ha hb
  have via : low w = Sum.add f (toNaN w) a b :=
    Sum.correct Sum.single (from_valid a).1 (from_valid b).1 valid (toNaN w) a b
  change low w = Sum.add f (payload f a b (indefinite f)) a b
  rw [via, Sum.add, Sum.add]
  cases res : (Fused.read f a).add .nearest (Fused.read f b) with
  | finite _ _ | infinity _ => rfl
  | nan =>
    have scaled (x) : Fused.read g (high x) = (Fused.read f x).scale h.gap :=
      Odd.read_widen h (from_valid x).1 x
    have e : w = n := by
      change write g .nearest n
        (((Fused.read g (high a)).add .nearest (Fused.read g (high b))).scale g.q) = _
      rw [scaled, scaled, Odd.add_scale, res]; rfl
    change toNaN w = _
    rw [e]; exact eq

private theorem ext_val (x : DWord) : (ext x).toNat = high x.toNat := by
  change (BitVec.ofNat 64 (high x.toNat)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2^64) (high_shape (a := x.toNat) x.isLt).1]

private theorem bound_zero {a : Nat} (ha : a < 2*f.sign) : addRN f a 0 < 2*f.sign := by
  change Sum.add f (payload f a 0 (indefinite f)) a 0 < _
  rw [Sum.add_zero _ _ ha]
  split
  · rename_i n
    rw [payload, ite_eq_left n]
    exact Nat.or_lt_two_pow (n := 32) ha (by decide)
  split
  · decide
  · exact ha

private theorem ext_zero (x : DWord) : x86.addD (ext x) 0 = ext (x86.add x 0) := by
  change BitVec.ofNat 64 (addRN g (ext x).toNat 0) = ext (BitVec.ofNat 32 (addRN f x.toNat 0))
  rw [ext_val, zero_eq x.isLt, ← BitVec.toNat_inj, ext_val, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (b := 2^64) (high_shape (bound_zero x.isLt)).1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (b := 2^32) (bound_zero x.isLt)]

/-- All 2⁶⁴ input pairs, including the exact sign and payload of NaNs. -/
theorem add (x y : DWord) : trunc (x86.addD (ext x) (ext y)) = x86.add x y := by
  let w := addRN g (high x.toNat) (high y.toNat)
  have bound : w < 2^64 := write_bound (policy x.isLt y.isLt).2.1 _ _
  change BitVec.ofNat 32 (low (BitVec.ofNat 64 (addRN g (ext x).toNat (ext y).toNat)).toNat) =
    BitVec.ofNat 32 (addRN f x.toNat y.toNat)
  rw [ext_val, ext_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, narrow x.isLt y.isLt]

theorem correct (x y : DWord) : finish x86 x y = x86.add (x86.add x 0) y := by
  change trunc (x86.addD (x86.addD (ext x) 0) (ext y)) = _
  rw [ext_zero, add]

theorem need_zero :
    finish x86 0x80000000 0x80000000 = 0 ∧
    x86.add 0x80000000 0x80000000 = 0x80000000 := by decide +kernel

/-- Both negative zeros are reachable: every BF16 product is −2⁻¹²⁷.
The pair dot flushes each such product to a negative zero. -/
theorem reachable :
    let a : Vec := fun _ => 0x80808080
    let b : Vec := fun _ => 0x3f003f00
    reduce x86.add (chain x86 a b 0 1) = 0x80000000 ∧
    reduce x86.add (chain x86 a b 1 1) = 0x80000000 ∧
    row x86 a b 1 = 0 := by decide +kernel

end Merge
end AsIf.X86.Dot
