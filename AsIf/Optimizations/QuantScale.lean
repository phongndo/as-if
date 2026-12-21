import AsIf.Float.EFT
import AsIf.Optimizations.QuantDot

/-!
The guarded contraction in `kernels/x86_64/q4_columns.h`.
Keep the first binary32 rounding of the scale product, including underflow.
Decoded input and output integers count units of the least subnormal, 2⁻¹⁴⁹.
The exact product before the first rounding uses squared units, 2⁻²⁹⁸.
-/

namespace AsIf.QuantScale
open Grid Format Fused IEEE754 QuantDot

/-- The packing check on one binary32 weight word. -/
def Weight (w : Nat) : Prop :=
  w < 2^32 ∧ w &&& 0xffff = 0 ∧ w &&& 0x7fffffff < 0x40000000

/-- The Q8 scale scan. Both zero signs pass. In the last branch
`x - 1` is only relevant on nonzero inputs. -/
def Activation (x : Nat) : Prop :=
  (x ≤ 0x77800000 ∧ x &&& 0x007fffff = 0) ∨ x = 0x80000000 ∨
    (x < 0x00800000 ∧ x &&& (x - 1) = 0)

private theorem weight_shape {w : Nat} (h : Weight w) :
    w % binary32.sign < binary32.inf ∧
    ∃ m ≤ 255, ∃ e ≤ 142, value binary32.n (w % binary32.sign) = m * 2^e := by
  obtain ⟨_, low, high⟩ := h
  rw [show 0xffff = 2^16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at low
  rw [show 0x7fffffff = 2^31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at high
  change w % binary32.sign < 0x40000000 at high
  let i := w % binary32.sign / 65536
  have hi : i < 16384 := by unfold i; omega
  have zero : w % binary32.sign % 65536 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ binary32.sign)]
    exact low
  refine ⟨Nat.lt_trans high (by decide), Dyadic.mant 128 i, ?_,
    Dyadic.shift 128 i + 16, ?_, ?_⟩
  · unfold Dyadic.mant
    split <;> omega
  · unfold Dyadic.shift
    omega
  · change value (65536 * 128) _ = _
    rw [refine_value, zero, Nat.zero_mul, Nat.add_zero, Dyadic.fields,
      Nat.mul_comm 65536, Nat.pow_add, ← Nat.mul_assoc]

private theorem activation_shape {x : Nat} (h : Activation x) :
    x % binary32.sign < binary32.inf ∧
    (value binary32.n (x % binary32.sign) = 0 ∨
      ∃ e ≤ 261, value binary32.n (x % binary32.sign) = 2^e) := by
  rcases h with ⟨hi, low⟩ | rfl | ⟨hi, bits⟩
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi (by decide : 0x77800000 < binary32.sign))]
    refine ⟨Nat.lt_of_le_of_lt hi (by decide), ?_⟩
    rw [show 0x007fffff = 2^23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at low
    change x % binary32.n = 0 at low
    rw [value, low, Nat.add_zero]
    split
    · exact Or.inl (Nat.zero_mul _)
    · refine Or.inr ⟨23 + (x / binary32.n - 1), ?_, ?_⟩
      · change 23 + (x / 8388608 - 1) ≤ 261
        omega
      · rw [Nat.pow_add]
        rfl
  · exact ⟨by decide, Or.inl rfl⟩
  · change x < binary32.n at hi
    have fin := Nat.lt_trans hi (by decide : binary32.n < binary32.inf)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans fin binary32.room)]
    have val : value binary32.n x = x := by
      simp [value, spacing, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    rw [val]
    refine ⟨fin, ?_⟩
    by_cases z : x = 0
    · exact Or.inl z
    obtain ⟨e, he⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo z).mp bits
    refine Or.inr ⟨e, ?_, he⟩
    rw [he] at hi
    have : e < 23 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi
    omega

/-- The largest possible coefficient and shift still lie below the
maximum finite binary32 number. Smaller shifts include all subnormals. -/
private theorem represent {m e : Nat} (hm : m ≤ 255 * 32768) (he : e ≤ 254) :
    ∃ k < binary32.inf, value binary32.n k = m * 2^e :=
  EFT.exists_code_of_mant binary32 (Nat.lt_of_le_of_lt hm (by decide))
    (Nat.le_trans (Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) he)) (by decide))

/-- In squared grid units the maximum exponent is 142 + 261 = 403.
Removing the 149 extra scale bits either leaves an exact dyadic or
requires rounding within the subnormal range. -/
private theorem round_scale {m p : Nat} (hm : m ≤ 255) (hp : p ≤ 403) :
    let k := round binary32 (2^149) (m * 2^p)
    k < binary32.inf ∧ ∃ a ≤ 255, ∃ e ≤ 254, value binary32.n k = a * 2^e := by
  dsimp only
  by_cases enough : 149 ≤ p
  · obtain ⟨k, hk, eq⟩ := represent (m := m) (e := p-149) (by omega) (by omega)
    have scaled : m * 2^p = 2^149 * value binary32.n k := by
      rw [eq, Nat.mul_comm (2^149), Nat.mul_assoc, ← Nat.pow_add,
        Nat.sub_add_cancel enough]
    rw [scaled, round_exact binary32 (Nat.two_pow_pos _) (Nat.le_of_lt hk)]
    exact ⟨hk, m, hm, p-149, by omega, eq⟩
  · -- At most 255 subnormal units before rounding, hence also afterwards.
    let k := round binary32 (2^149) (m * 2^p)
    have small : k ≤ 255 := by
      have le : m * 2^p ≤ 2^149 * value binary32.n 255 := by
        rw [Nat.mul_comm (2^149)]
        exact Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) (by omega))
      have b := round_mono binary32 (Nat.two_pow_pos 149) (Nat.two_pow_pos 149)
        (Nat.mul_le_mul_left _ le)
      rwa [round_exact binary32 (Nat.two_pow_pos _) (by decide : 255 ≤ binary32.inf)] at b
    have lo := Nat.lt_of_le_of_lt small (by decide : 255 < binary32.n)
    refine ⟨Nat.lt_of_le_of_lt small (by decide), k, small, 0, by decide, ?_⟩
    change value binary32.n k = _
    simp [value, spacing, Nat.div_eq_of_lt lo, Nat.mod_eq_of_lt lo]

private theorem read_magnitude {w : Nat} (h : w % binary32.sign < binary32.inf) :
    ∃ a z, read binary32 w = .finite a z ∧
      a.natAbs = value binary32.n (w % binary32.sign) := by
  simp only [Fused.read, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_lt h, ↓reduceIte]
  refine ⟨_, _, rfl, ?_⟩
  split <;> simp

/-- A scale measured in 2⁻¹⁴⁹ units, with at most eight significand bits
and enough exponent headroom for a signed group-32 dot. -/
def ShortScale (v : Int) : Prop :=
  ∃ m ≤ 255, ∃ e ≤ 254, v.natAbs = m * 2^e

/-- The binary32 multiplication of the two checked words produces a
finite short scale, even if this first rounding loses bits or yields zero. -/
theorem rounded_scale (nan : Nat) {w x : Nat} (hw : Weight w) (hx : Activation x) :
    ∃ v z, read binary32 (fmul binary32 .rn nan w x) = .finite v z ∧ ShortScale v := by
  obtain ⟨fw, m, hm, i, hi, vw⟩ := weight_shape hw
  obtain ⟨fx, vx⟩ := activation_shape hx
  obtain ⟨a, za, ra, ha⟩ := read_magnitude fw
  obtain ⟨b, zb, rb, hb⟩ := read_magnitude fx
  have raw : ∃ c ≤ 255, ∃ p ≤ 403, (a*b).natAbs = c * 2^p := by
    rw [Int.natAbs_mul, ha, hb, vw]
    rcases vx with zero | ⟨j, hj, pow⟩
    · exact ⟨0, by decide, 0, by decide, by rw [zero, Nat.mul_zero, Nat.zero_mul]⟩
    · exact ⟨m, hm, i+j, by omega, by rw [pow, Nat.mul_assoc, Nat.pow_add]⟩
  obtain ⟨c, hc, p, hp, eq⟩ := raw
  obtain ⟨fin, t, ht, e, he, val⟩ := round_scale hc hp
  simp only [fmul, ra, rb, Exact.mul, writeMode, roundMag_rn, eq]
  have mag := (packed (f := binary32)
    (negative (a*b) (negative a za ^^ negative b zb)) (Nat.lt_trans fin binary32.room)).1
  obtain ⟨v, z, r, hv⟩ := read_magnitude (Nat.lt_of_le_of_lt (Nat.le_of_eq mag) fin)
  exact ⟨v, z, r, t, ht, e, he, by rw [hv, mag]; exact val⟩

/-- Multiplication by the integer dot stays on the finite grid.
The bound includes the all-`(-8) * (-128)` block. -/
theorem product_exact {v d : Int} (hv : ShortScale v) (hd : d.natAbs ≤ 32768) :
    ∃ k < binary32.inf, value binary32.n k = (v*d).natAbs := by
  obtain ⟨m, hm, e, he, eq⟩ := hv
  rw [Int.natAbs_mul, eq, Nat.mul_right_comm]
  exact represent (Nat.mul_le_mul hm hd) he

private theorem sign_scaled (v : Int) (z : Bool) :
    negative (v * ↑(2^binary32.q : Nat)) z = negative v z := by
  have pos : (0 : Int) < ↑(2^binary32.q : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have neg := Int.mul_lt_mul_right (b := v) (c := 0) pos
  rw [Int.zero_mul] at neg
  simp only [negative, neg, Int.mul_eq_zero, Int.ne_of_gt pos, or_false]

private theorem read_signed {k : Nat} (hk : k < binary32.inf) {v : Int}
    (hv : value binary32.n k = v.natAbs) (z : Bool) :
    read binary32 (binary32.pack (negative v z) k) = .finite v (negative v z) := by
  rw [read_pack _ (Nat.lt_trans hk binary32.room), ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt hk)),
    ite_eq_right (Nat.ne_of_lt hk), hv]
  congr 1
  split <;> simp [negative] at * <;> omega

/-- Convert the low 32 bits as a signed integer, as in VCVTDQ2PS. -/
def dotWord (d : Int) : Nat :=
  sInt32ToF binary32 .rn (BitVec.ofInt 32 d).toNat

theorem read_dotWord {d : Int} (hd : d.natAbs ≤ 32768) :
    read binary32 (dotWord d) =
      .finite (d * ↑(2^binary32.q : Nat)) (decide (d < 0)) := by
  by_cases z : d = 0
  · subst d
    rfl
  obtain ⟨k, hk, eq⟩ := nat_le_2_24_exact_binary32 d.natAbs (by omega)
  have rounded : round binary32 1 (d.natAbs * 2^binary32.q) = k := by
    simpa only [Nat.one_mul, eq] using round_exact binary32
      (by decide : 0 < 1) (Nat.le_of_lt hk)
  have pack_eq : dotWord d = binary32.pack (decide (d < 0)) k := by
    simp only [dotWord, sInt32ToF, BitVec.toNat_ofInt, roundMag_rn]
    generalize hu : (d % ↑(2^32 : Nat)).toNat % 2^32 = u
    rw [ite_eq_right (show u ≠ 0 by omega)]
    by_cases neg : d < 0
    · rw [ite_eq_right (show ¬u < 2^31 by omega),
        show 2^32 - u = d.natAbs by omega, rounded, decide_eq_true neg]
    · rw [ite_eq_left (show u < 2^31 by omega),
        show u = d.natAbs by omega, rounded, decide_eq_false neg]
  have hv : value binary32.n k = (d * ↑(2^binary32.q : Nat)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, eq]
  have result := read_signed hk hv false
  rw [sign_scaled] at result
  simpa only [pack_eq, negative, Bool.and_false, Bool.or_false] using result

private theorem read_scaled (nan : Nat) {k : Nat} (hk : k < binary32.inf) {v : Int}
    (hv : value binary32.n k = v.natAbs) (z : Bool) :
    read binary32 (writeMode binary32 .rn nan (.finite (v * ↑(2^binary32.q : Nat)) z)) =
      .finite v (negative v z) := by
  simp only [writeMode, roundMag_rn, Int.natAbs_mul, Int.natAbs_natCast, sign_scaled,
    ← hv, Nat.mul_comm (value binary32.n k),
    round_exact binary32 (Nat.two_pow_pos _) (Nat.le_of_lt hk)]
  exact read_signed hk hv z

private theorem dot_sign (d : Int) :
    negative d (decide (d < 0)) = decide (d < 0) := by
  by_cases zero : d = 0 <;> simp [negative, zero]

/-- The separately rounded product decodes to the exact signed integer
product in grid units. Keep the product sign explicitly at zero. -/
theorem mul_dot (nan : Nat) {s : Nat} {v d : Int} {z : Bool}
    (hs : read binary32 s = .finite v z) (hv : ShortScale v) (hd : d.natAbs ≤ 32768) :
    read binary32 (fmul binary32 .rn nan s (dotWord d)) =
      .finite (v*d) (negative (v*d) (negative v z ^^ decide (d < 0))) := by
  obtain ⟨k, hk, eq⟩ := product_exact hv hd
  rw [fmul, hs, read_dotWord hd, Exact.mul, ← Int.mul_assoc, sign_scaled]
  rw [dot_sign]
  exact read_scaled nan hk eq _

private theorem add_scaled (a : Exact) (v : Int) (z : Bool) :
    addExact .rn (.finite (v * ↑(2^binary32.q : Nat)) z) (a.scale binary32.q) =
      (addExact .rn a (.finite v (negative v z))).scale binary32.q := by
  have nz : negative v (negative v z) = negative v z := by
    by_cases zero : v = 0 <;> simp [negative, zero]
  cases a with
  | nan | infinity => rfl
  | finite b zb =>
    simp only [addExact, Exact.scale, sign_scaled, nz, Int.add_mul,
      ite_eq_right (by decide : RMode.rn ≠ RMode.rd)]
    rw [Int.add_comm, Bool.and_comm]

/-- Contract only the second multiply with the accumulator addition.
The result is a word equality for every accumulator, including infinities
and signed zeros. NaNs use the same chosen word in both IEEE754 operations.
Rounding is nearest-even with gradual underflow. Flags are outside the model. -/
theorem guarded_fma (nan acc : Nat) {w x : Nat} {d : Int}
    (hw : Weight w) (hx : Activation x) (hd : d.natAbs ≤ 32768) :
    let s := fmul binary32 .rn nan w x
    IEEE754.fma binary32 .rn nan s (dotWord d) acc =
      fadd binary32 .rn nan acc (fmul binary32 .rn nan s (dotWord d)) := by
  obtain ⟨v, z, hs, hv⟩ := rounded_scale nan hw hx
  dsimp only
  rw [fadd, mul_dot nan hs hv hd]
  simp only [IEEE754.fma, Bool.false_eq_true, ↓reduceIte, hs, read_dotWord hd,
    Exact.mul, ← Int.mul_assoc, sign_scaled]
  rw [dot_sign, add_scaled]

def WeightBlock (w : QBlock) : Prop :=
  Weight w.scale ∧ w.quants.length = 32 ∧ ∀ q ∈ w.quants, -8 ≤ q ∧ q ≤ 7

def ActivationBlock (x : QBlock) : Prop :=
  Activation x.scale ∧ x.quants.length = 32 ∧ ∀ q ∈ x.quants, -128 ≤ q ∧ q ≤ 127

def fusedStep (nan acc : Nat) (pair : QBlock × QBlock) : Nat :=
  let s := fmul binary32 .rn nan pair.1.scale pair.2.scale
  let d := intDot pair.1.quants pair.2.quants
  IEEE754.fma binary32 .rn nan s (dotWord d) acc

theorem guarded_block (nan acc : Nat) {w x : QBlock}
    (hw : WeightBlock w) (hx : ActivationBlock x) :
    fusedStep nan acc (w, x) = tiledStepCell nan dotWord acc w x := by
  obtain ⟨sw, lw, qw⟩ := hw
  obtain ⟨sx, lx, qx⟩ := hx
  have bound := int4_int8_block32_bound w.quants x.quants lw lx
    (fun q h => by have := qw q h; omega) (fun q h => by have := qx q h; omega)
  exact guarded_fma nan acc (d := intDot w.quants x.quants) sw sx (by omega)

/-- One score word in the same zipped block order as `q4q8DotRow`.
The arithmetic input is the mathematical integer dot for each block.
Packing, SIMD scheduling and the cached Q8 byte sum are outside this theorem. -/
theorem guarded_row (nan : Nat) {ws xs : List QBlock}
    (hw : ∀ w ∈ ws, WeightBlock w) (hx : ∀ x ∈ xs, ActivationBlock x) :
    (ws.zip xs).foldl (fusedStep nan) 0 = q4q8DotRow nan dotWord ws xs := by
  suffices ∀ acc, (ws.zip xs).foldl (fusedStep nan) acc =
      (ws.zip xs).foldl (fun a p => tiledStepCell nan dotWord a p.1 p.2) acc from this 0
  induction ws generalizing xs with
  | nil => intros; simp
  | cons w ws ih =>
    cases xs with
    | nil => intros; simp
    | cons x xs =>
      intro acc
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [guarded_block nan acc (hw w List.mem_cons_self) (hx x List.mem_cons_self)]
      exact ih (fun b hb => hw b (List.mem_cons_of_mem w hb))
        (fun b hb => hx b (List.mem_cons_of_mem x hb)) _

/-- The precision witness in `tests/kernels/q4_columns.c`. Putting
`1 + 2⁻¹⁰` in either scale fails one check. Fusion changes the low score bits. -/
theorem precision_witness :
    let nan := 0x7fc00000
    let t := 0x3f802000
    let one := 0x3f800000
    let s := fmul binary32 .rn nan t one
    let d := dotWord 32385
    let acc := 0xc6fd0200
    ¬Weight t ∧ Activation one ∧ Weight one ∧ ¬Activation t ∧
    s = fmul binary32 .rn nan one t ∧
    IEEE754.fma binary32 .rn nan s d acc = 0x41fd0200 ∧
    fadd binary32 .rn nan acc (fmul binary32 .rn nan s d) = 0x41fd0000 := by
  unfold Weight Activation
  decide +kernel

/-- The overflow witness in the same test. Allowing either weight 2
or activation 2¹¹³ makes the separately rounded product infinite.
Fusing instead lets the negative accumulator cancel half the product. -/
theorem overflow_witness :
    let nan := 0x7fc00000
    let w := 0x40000000
    let x := 0x77800000
    let s := fmul binary32 .rn nan w x
    let d := dotWord 32768
    let acc := 0xff000000
    ¬Weight w ∧ Activation x ∧ Weight 0x3f800000 ∧ ¬Activation 0x78000000 ∧
    s = fmul binary32 .rn nan 0x3f800000 0x78000000 ∧
    IEEE754.fma binary32 .rn nan s d acc = 0x7f000000 ∧
    fadd binary32 .rn nan acc (fmul binary32 .rn nan s d) = 0x7f800000 := by
  unfold Weight Activation
  decide +kernel

/-- Even a checked pair cannot be reassociated. The first product
`2⁻¹³³ * 2⁻¹⁷` is a tie that rounds to zero before scaling by 32768. -/
theorem underflow_witness :
    let nan := 0x7fc00000
    let w := 0x00010000
    let x := 0x37000000
    let d := dotWord 32768
    Weight w ∧ Activation x ∧
    fmul binary32 .rn nan (fmul binary32 .rn nan w x) d = 0 ∧
    fmul binary32 .rn nan w (fmul binary32 .rn nan x d) = 0x4000 := by
  unfold Weight Activation
  decide +kernel

end AsIf.QuantScale
