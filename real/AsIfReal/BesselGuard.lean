import AsIf.MathCore.BesselJReduce

/-!
The two correlated shift guards in the Bessel argument reduction.

`E` is the biased binary32 exponent. The reduction uses 160 bits of the
table and keeps 126 fractional bits of the product. The distance `G` of
that integer from the half determines whether the leading word is zero
and, if nonzero, how far it must be shifted.

We reuse the rational approximations in `AsIf.BesselJ.Run.gapTable`.
The same denominators that separate the product from the half also
separate it from both endpoints. A small determinant leaves at most ten
significands to check per exponent for the exact extrema.
-/

namespace AsIfReal.BesselGuard
open AsIf.BesselJ.Run AsIf.MathCore

set_option exponentiation.threshold 600

def least : Nat := 0x8d495639d4b557d66ee7367c
def greatest : Nat := 0x1ffffffee56d538c5695505322319307

/-- Fold the retained 126 bits about the half-quadrant. -/
def folded (A m : Nat) : Nat :=
  (((m * A % 2^158 / 2^32 : Nat) : Int) - 2^125).natAbs

/-- Distance `G` after dropping the low 32 product bits. -/
def distance (E m : Nat) : Nat := folded (bits E) m

private def radius : Nat := (2^125 - greatest) * 2^32

/-- A value outside the asserted range puts the untruncated product
near an integer or half-integer multiple of the period. -/
private theorem close {A m : Nat}
    (bad : ¬ (least ≤ folded A m ∧ folded A m ≤ greatest)) :
    ∃ z : Int, ((m : Int) * A - z * 2^157).natAbs ≤ radius := by
  unfold folded least greatest at bad
  unfold radius greatest
  rw [← Int.natCast_mul]
  generalize m * A = y at *
  by_cases lo : y % 2^158 < 2^156
  · exact ⟨2 * ((y / 2^158 : Nat) : Int), by omega⟩
  by_cases hi : 3 * 2^156 ≤ y % 2^158
  · exact ⟨2 * ((y / 2^158 : Nat) : Int) + 2, by omega⟩
  exact ⟨2 * ((y / 2^158 : Nat) : Int) + 1, by omega⟩

private def check (A m : Nat) : Bool :=
  decide (m < 2^23 ∨ 2^24 ≤ m ∨ least ≤ folded A m ∧ folded A m ≤ greatest)

private def checkPair (A q u : Nat) (k : Int) : Bool :=
  let c := (k * u % q).toNat
  check A (c / 2) && check A ((c + q) / 2)

private def certificate (A p q u : Nat) : Bool :=
  let error := ((q : Int) * A - p * 2^158).natAbs
  decide (2^24 ≤ q) && decide (p * u % q = 1) &&
    decide (q * radius + 2^24 * error < 3 * 2^157) &&
    (List.range 5).all fun i => checkPair A q u ((i : Int) - 2)

private theorem table : (List.range 125).all (fun i =>
    let (p,q,u) := gapTable.getD i (0,0,0)
    certificate (bits (i + 130) % 2^158) p q u) = true := by decide +kernel

private theorem sound {A p q u m : Nat} (ok : certificate A p q u = true)
    (m0 : 2^23 ≤ m) (m1 : m < 2^24) : least ≤ folded A m ∧ folded A m ≤ greatest := by
  unfold certificate at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨q0, inv⟩, small⟩, checks⟩ := ok
  apply Decidable.byContradiction
  intro bad
  obtain ⟨z, hz⟩ := close bad
  let t := (q : Int) * A - p * 2^158
  let k := 2 * (m : Int) * p - z * q
  -- The near product and the rational approximation bound the same determinant.
  have key : k * 2^157 = q * ((m : Int) * A - z * 2^157) - m * t := by
    unfold k t
    grind
  have bound : k.natAbs * 2^157 < 3 * 2^157 := by
    rw [← show ((2 : Int)^157).natAbs = 2^157 by decide +kernel, ← Int.natAbs_mul, key]
    calc
      _ ≤ _ := Int.natAbs_sub_le _ _
      _ ≤ q * radius + 2^24 * t.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hz) (Nat.mul_le_mul_right _ (Nat.le_of_lt m1))
      _ < _ := small
  have hk := Nat.lt_of_mul_lt_mul_right bound
  -- Since u inverts p modulo q, k determines 2m modulo q. We also have 2m < 2q.
  have residue : k * u % q = 2 * (m : Int) % q := by
    have inv' : (p : Int) * u % q = 1 := by
      have h := congrArg (Nat.cast (R := Int)) inv
      push_cast at h
      exact h
    rw [show k * u = 2 * (m : Int) * (p * (u : Int)) - z * u * q by unfold k; grind,
      Int.sub_mul_emod_self_right, Int.mul_emod, inv', Int.mul_one,
      Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  have test := List.all_eq_true.mp checks (k + 2).toNat (List.mem_range.mpr (by omega))
  rw [show ((k + 2).toNat : Int) - 2 = k by omega] at test
  unfold checkPair at test
  rw [residue] at test
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp test
  have good : check A m = true := by
    by_cases h : 2 * m < q
    · rwa [Int.emod_eq_of_lt (by omega) (by omega),
        show (2 * (m : Int)).toNat / 2 = m by omega] at a
    · rwa [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega),
        show ((2 * (m : Int) - q).toNat + q) / 2 = m by omega] at b
  unfold check at good
  exact bad (((of_decide_eq_true good).resolve_left (by omega)).resolve_left (by omega))

/-- Exact extrema of the truncated distance for every binary32
significand and exponent field accepted by the reduction. -/
theorem bounds {E m : Nat} (E0 : 130 ≤ E) (E1 : E < 255)
    (m0 : 2^23 ≤ m) (m1 : m < 2^24) :
    least ≤ distance E m ∧ distance E m ≤ greatest := by
  have h := List.all_eq_true.mp table (E - 130) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [show E - 130 + 130 = E by omega] at h
  have b := sound h m0 m1
  unfold distance folded
  unfold folded at b
  rwa [Nat.mul_mod_mod] at b

/-- Binary32 words 0x6ef9be45 and 0x6f79be45. -/
theorem attained :
    distance 221 0xf9be45 = least ∧ distance 222 0xf9be45 = greatest := by decide +kernel

/-! ### The operands of the translated shifts -/

def topWord (a b c : W) : W64 :=
  (BitVec.setWidth 64 a <<< 34) ||| (BitVec.setWidth 64 b <<< 2) |||
    BitVec.setWidth 64 (c >>> 30)

/-- The three shifts used to pack the two words fit even the signed
range. The strict upper bound on G matters for the first one. -/
theorem packing {a b c d : W} (hi : join4 a b c d ≤ greatest) :
    a.toNat * 2^34 < 2^63 ∧ b.toNat * 2^2 < 2^63 ∧
      (c &&& 0x3fffffff#32).toNat * 2^32 < 2^63 := by
  unfold join4 greatest at hi
  have hb := b.isLt
  rw [BitVec.toNat_and, show (0x3fffffff#32).toNat = 2^30 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The fallback for a zero word is unreachable. The leading-zero count
is positive, both counts are in range, and the left shift sets bit 63
without discarding a bit. Its mathematical product fits unsigned 64
bits but exceeds the signed maximum. -/
def Normalizes (a b c d : W) : Prop :=
  let t := topWord a b c
  let s := clzll t
  2^33 ≤ t.toNat ∧ t.toNat < 2^63 ∧
    (t == 0#64) = false ∧ BitVec.slt 0#32 s = true ∧
    1 ≤ s.toNat ∧ s.toNat ≤ 30 ∧ (62#32 - s).toNat = 62 - s.toNat ∧
    2^63 ≤ t.toNat * 2^s.toNat ∧ t.toNat * 2^s.toNat < 2^64 ∧
    (leading a b c d).2 = s

private theorem normalizes {a b c d : W} (small : a.toNat ≤ 2^29)
    (range : least ≤ join4 a b c d ∧ join4 a b c d ≤ greatest) : Normalizes a b c d := by
  let t := topWord a b c
  have eq : t.toNat = join4 a b c d / 2^62 := (top_spec d small).1
  unfold least greatest at range
  have lo : 2^33 ≤ t.toNat := by omega
  have hi : t.toNat < 2^63 := by omega
  have nz : t.toNat ≠ 0 := by omega
  have l := (Nat.le_log2 nz).mpr lo
  have h := (Nat.log2_lt nz).mpr hi
  have z : (t == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro he
    exact nz (he ▸ rfl)
  have pos : BitVec.slt 0#32 (clzll t) = true :=
    (by decide : ∀ s ≤ 30, 1 ≤ s → BitVec.slt 0#32 (BitVec.ofNat 32 s) = true)
      (63 - t.toNat.log2) (by omega) (by omega)
  have count : (clzll t).toNat = 63 - t.toNat.log2 := by
    rw [clzll, BitVec.toNat_ofNat]
    omega
  refine ⟨lo, hi, z, pos, by rw [count]; omega, by rw [count]; omega, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_sub, BitVec.toNat_ofNat, count]
    omega
  · calc
      2^63 = 2^t.toNat.log2 * 2^(clzll t).toNat := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le nz)
  · calc
      _ < 2^(t.toNat.log2 + 1) * 2^(clzll t).toNat :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
      _ = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
  · unfold leading
    dsimp only
    unfold t topWord at z pos
    rw [z, Bool.cond_false, pos, Bool.cond_true]
    rfl

def accumulator (x : W) : List W :=
  product (window ((((x >>> 23) &&& 255#32) - 127#32) - 23#32 + 30#32))
    ((x &&& 0x7fffff#32) ||| 0x800000#32)

/-- Keep the actual words passed to `leading`, before their shift. -/
def operands (x : W) : W × W × W × W × W :=
  let acc := accumulator x
  fold (at1 acc 1#32 &&& 0x3fffffff#32) (at1 acc 2#32) (at1 acc 3#32) (at1 acc 4#32)

theorem helper_eq (x : W) : asif_bessel_payne_hanek x =
    match operands x with
    | (a, neg, d, c, b) => match leading a b c d with
      | (t, s) => (((at1 (accumulator x) 1#32 >>> 30) &&& 3#32),
        turn (signed (scaled (parts t) s) neg)) := reduce_eq x

/-- Apply the bound to the words of the generated argument reduction.
The four callers can bypass it on table hits. -/
theorem reduction {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    let (a, _, d, c, b) := operands x
    join4 a b c d = distance (x.toNat / 2^23) (2^23 + x.toNat % 2^23) ∧
      least ≤ join4 a b c d ∧ join4 a b c d ≤ greatest ∧ Normalizes a b c d := by
  have mw := mant_word (x := x)
  have ml : ((x &&& 0x7fffff#32) ||| 0x800000#32).toNat < 2^24 := by rw [mw]; omega
  have P : bits (x.toNat / 2^23) < 2^160 := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨d0, d1, d2, d3, d4, d5, pe, _, d30, fe⟩ := product_spec P ml
  obtain ⟨a, b, c, d, n, fo, small, sg⟩ := fold_spec (f1 := d2) (f2 := d3) (f3 := d4) d30
  have wi := window_eq (x.toNat / 2^23 - 130) (by omega)
  rw [show x.toNat / 2^23 - 130 + 130 = x.toNat / 2^23 by omega] at wi
  unfold operands accumulator
  rw [index_word lo hi, wi, pe]
  change (let (a, _, d, c, b) := fold (d1 &&& 0x3fffffff#32) d2 d3 d4
          join4 a b c d = _ ∧ least ≤ join4 a b c d ∧ join4 a b c d ≤ greatest ∧ Normalizes a b c d)
  rw [fo]
  have eq : join4 a b c d = distance (x.toNat / 2^23) (2^23 + x.toNat % 2^23) := by
    rw [mw, Nat.mul_comm (bits _)] at fe
    unfold distance folded
    rw [← fe]
    change join4 a b c d =
      ((join4 (d1 &&& 0x3fffffff#32) d2 d3 d4 : Int) - 2^125).natAbs
    clear fo wi pe d30 fe
    omega
  have limits : least ≤ join4 a b c d ∧ join4 a b c d ≤ greatest := by
    rw [eq]
    exact bounds (by omega) (by omega) (by omega) (by omega)
  exact ⟨eq, limits.1, limits.2, normalizes small limits⟩

/-- The two extrema of G also attain both ends of the shift-count range. -/
theorem shift_extrema :
    let result := fun x =>
      let (a, _, d, c, b) := operands x
      (join4 a b c d, (leading a b c d).2)
    result 0x6ef9be45#32 = (least, 30#32) ∧
    result 0x6f79be45#32 = (greatest, 1#32) := by decide +kernel

/-! ### The preceding five shifts in the same invocation -/

def limb (idx i : W) : W :=
  let j := idx.sshiftRight 5 + i
  cond (BitVec.slt j 10#32) (at1 ASIF_TWO_OVER_PI_WORDS j) 0#32

def splice (idx i : W) : W :=
  let bs := idx &&& 31#32
  cond (bs == 0#32) (limb idx i)
    ((limb idx i <<< bs.toNat) ||| (limb idx (i + 1#32) >>> (32#32 - bs).toNat))

theorem window_splices (idx : W) :
    window idx = [splice idx 0, splice idx 1, splice idx 2, splice idx 3, splice idx 4] := rfl

set_option synthInstance.maxSize 512 in
/-- The shift in `splice` is skipped at four exponent fields. Whenever
reached, at least one limb has its sign bit set. Except at two further
exponents a different, nonnegative limb also overflows if signed. -/
theorem window_guards : ∀ E < 255, 130 ≤ E →
    let idx := BitVec.ofNat 32 (E - 120)
    let bs := idx &&& 31#32
    let w := fun i => (limb idx (BitVec.ofNat 32 i)).toNat
    bs.toNat < 32 ∧
    ((bs == 0#32) = true ↔ E ∈ [152, 184, 216, 248]) ∧
    (∃ i : Fin 5, 2^31 ≤ w i.val) ∧
    ((∃ i : Fin 5, w i.val < 2^31 ∧ 2^31 ≤ w i.val * 2^bs.toNat) ↔
      (bs == 0#32) = false ∧ E ≠ 217 ∧ E ≠ 249) := by
  dsimp only
  decide +kernel

end AsIfReal.BesselGuard
