import AsIf.Float.IEEE754
import AsIf.Optimizations.OnlineSoftmax

/-!
Integer dot products of 4-bit weights and 8-bit activations, their exact
conversion to binary32, and a list model of the quantized matrix product. The
integer laws are over unbounded `Int`. `int4_int8_block32_bound` shows that a
block of 32 fits in 32 bits and converts exactly. The batch and panel theorems
at the end are `List.map` and `rfl` facts about the model. Kernels have their
own theorems in the ISA directories.
-/

namespace AsIf.QuantDot

open AsIf AsIf.Grid AsIf.Format AsIf.IEEE754 AsIf.OnlineSoftmax

/-- Sum of products, up to the shorter length. -/
def intDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + intDot as bs

/-- Sum of a list. -/
def intSum : List Int → Int
  | [] => 0
  | x :: xs => x + intSum xs

/-- Adding 8 to each weight adds 8 times the activation sum. -/
theorem vnni_unsigned_bias_identity (qw qx : List Int) (hlen : qw.length = qx.length) :
    intDot (qw.map (· + 8)) qx - 8 * intSum qx = intDot qw qx := by
  induction qw generalizing qx with
  | nil =>
    cases qx with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases qx with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrec := ih xs hlen
      simp only [List.map_cons, intDot, intSum]
      have hmul : (w + 8) * x = w * x + 8 * x := Int.add_mul w 8 x
      have hdist : 8 * (x + intSum xs) = 8 * x + 8 * intSum xs := Int.mul_add 8 x (intSum xs)
      omega

/-- The magnitude is at most 1024 per element. -/
theorem int4_int8_dot_bound (qw qx : List Int) (hlen : qw.length = qx.length)
    (hw : ∀ w ∈ qw, -8 ≤ w ∧ w ≤ 8)
    (hx : ∀ x ∈ qx, -128 ≤ x ∧ x ≤ 128) :
    -(1024 * (qw.length : Int)) ≤ intDot qw qx ∧ intDot qw qx ≤ 1024 * (qw.length : Int) := by
  induction qw generalizing qx with
  | nil =>
    cases qx with
    | nil => simp [intDot]
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases qx with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrec := ih xs hlen
        (fun u hu => hw u (List.mem_cons_of_mem w hu))
        (fun u hu => hx u (List.mem_cons_of_mem x hu))
      have ⟨hwl, hwu⟩ := hw w List.mem_cons_self
      have ⟨hxl, hxu⟩ := hx x List.mem_cons_self
      have hprod : -1024 ≤ w * x ∧ w * x ≤ 1024 := by
        have habs : w.natAbs ≤ 8 ∧ x.natAbs ≤ 128 := by omega
        have hpm : (w * x).natAbs ≤ 1024 := by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul habs.1 habs.2
        omega
      simp only [intDot, List.length_cons]
      omega

/-- The magnitude for 32 elements is at most 32768. -/
theorem int4_int8_block32_bound (qw qx : List Int)
    (hlw : qw.length = 32) (hlx : qx.length = 32)
    (hw : ∀ w ∈ qw, -8 ≤ w ∧ w ≤ 8)
    (hx : ∀ x ∈ qx, -128 ≤ x ∧ x ≤ 128) :
    -32768 ≤ intDot qw qx ∧ intDot qw qx ≤ 32768 := by
  have hb := int4_int8_dot_bound qw qx (by omega) hw hx
  rw [hlw] at hb
  exact hb

/-- The product splits at any position. -/
theorem intDot_append (w₁ w₂ x₁ x₂ : List Int) (h1 : w₁.length = x₁.length) :
    intDot (w₁ ++ w₂) (x₁ ++ x₂) = intDot w₁ x₁ + intDot w₂ x₂ := by
  induction w₁ generalizing x₁ with
  | nil =>
    cases x₁ with
    | nil => simp [intDot]
    | cons _ _ => simp at h1
  | cons w ws ih =>
    cases x₁ with
    | nil => simp at h1
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
      simp only [List.cons_append, intDot, ih xs h1]
      omega

/-- Every natural number up to `2^24` is a binary32 value. -/
theorem nat_le_2_24_exact_binary32 (m : Nat) (hm : m ≤ 2 ^ 24) :
    ∃ k < Format.binary32.inf, Grid.value Format.binary32.n k = m * 2 ^ Format.binary32.q := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact ⟨0, Format.binary32.pos, by simp [Grid.value, Grid.spacing]⟩
  · -- Write `m` in binary normal form `m = (2^23 + frac) / 2^shift`:
    -- Find `e = Nat.log2 m` so `2^e ≤ m < 2^(e+1)` and `e ≤ 24`.
    let e := Nat.log2 m
    have he_le : 2 ^ e ≤ m := Nat.log2_self_le (Nat.ne_of_gt hpos)
    have hlt_e1 : m < 2 ^ (e + 1) := Nat.lt_log2_self
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt24
    · -- `m = 2^24`: exact encoding is `0x4b800000` (`exp = 151`, `frac = 0`).
      refine ⟨0x4b800000, by decide, ?_⟩
      simp [Format.binary32, Grid.value, Grid.spacing]
    · have he_lt24 : e < 24 := by
        rcases Nat.lt_or_ge e 24 with hlt | hge
        · exact hlt
        · have : 2 ^ 24 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
          omega
      -- Normal binary32 index: `k = (127 + e) * 2^23 + (m * 2^(23 - e) - 2^23)`.
      let shift := 23 - e
      let mant := m * 2 ^ shift
      have hmant_lo : 2 ^ 23 ≤ mant := by
        have h1 : 2 ^ e * 2 ^ shift ≤ m * 2 ^ shift := Nat.mul_le_mul_right _ he_le
        rw [← Nat.pow_add, show e + shift = 23 by omega] at h1
        exact h1
      have hmant_hi : mant < 2 ^ 24 := by
        have h1 : m * 2 ^ shift < 2 ^ (e + 1) * 2 ^ shift :=
          Nat.mul_lt_mul_of_pos_right hlt_e1 (Nat.pow_pos (by decide))
        rw [← Nat.pow_add, show e + 1 + shift = 24 by omega] at h1
        exact h1
      let frac := mant - 2 ^ 23
      let expField := 127 + e
      let k := expField * Format.binary32.n + frac
      have hn : Format.binary32.n = 2 ^ 23 := rfl
      have hq : Format.binary32.q = 149 := rfl
      have hfrac_lt : frac < Format.binary32.n := by omega
      have hk_lt : k < Format.binary32.inf := by
        have hinf : Format.binary32.inf = 255 * 2 ^ 23 := by decide
        dsimp only [k, expField]
        rw [hn, hinf]
        omega
      refine ⟨k, hk_lt, ?_⟩
      have hk_div : k / Format.binary32.n = expField := by
        dsimp only [k]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hfrac_lt, Nat.zero_add]
      have hk_mod : k % Format.binary32.n = frac := by
        dsimp only [k]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfrac_lt]
      unfold Grid.value Grid.spacing
      rw [hk_div, hk_mod]
      have hexp_ne0 : expField ≠ 0 := by omega
      simp only [hexp_ne0, ↓reduceIte]
      have hmant_eq : Format.binary32.n + frac = mant := by omega
      rw [hmant_eq, hq]
      dsimp only [mant, expField, shift]
      rw [Nat.mul_assoc, ← Nat.pow_add, show 23 - e + (127 + e - 1) = 149 by omega]

/-- Scaling a factor by `2^(-s)` scales the rounded product by `2^(-s)` while
both stay normal. -/
theorem mxfp4_e8m0_mul_factor_exact (f : Format) (heven : f.n % 2 = 0) (mode : RMode) (nan : Nat)
    {q x s : Nat}
    (hq_norm : f.n + s * f.n ≤ q % f.sign) (hq_fin : q % f.sign < f.inf)
    (hx_fin : x % f.sign < f.inf)
    (hp_norm : f.n + s * f.n ≤ IEEE754.fmul f mode nan q x % f.sign)
    (hp_fin : IEEE754.fmul f mode nan q x % f.sign < f.last) :
    IEEE754.fmul f mode nan (scaleDown f q s) x =
      scaleDown f (IEEE754.fmul f mode nan q x) s :=
  (fmul_scaleDown_distrib f heven mode nan hq_norm hq_fin hx_fin hp_norm hp_fin).symm

/-- A binary32 scale and its integers. -/
structure QBlock where
  scale : Nat -- binary32 bit pattern of block scale
  quants : List Int

def q4q8BlockContrib (nan : Nat) (intToF32 : Int → Nat) (wb xb : QBlock) : Nat :=
  let d := intDot wb.quants xb.quants
  let prodScale := IEEE754.fmul .binary32 .rn nan wb.scale xb.scale
  IEEE754.fmul .binary32 .rn nan prodScale (intToF32 d)

def q4q8DotRow (nan : Nat) (intToF32 : Int → Nat)
    (wRow xRow : List QBlock) : Nat :=
  (wRow.zip xRow).foldl
    (fun acc p => IEEE754.fadd .binary32 .rn nan acc (q4q8BlockContrib nan intToF32 p.1 p.2))
    0

def q4q8LinearBatch (nan : Nat) (intToF32 : Int → Nat)
    (W : List (List QBlock)) (X : List (List QBlock)) : List (List Nat) :=
  X.map fun xRow => W.map fun wRow => q4q8DotRow nan intToF32 wRow xRow

/-- Entry `b` of the batch is the result for entry `b`. This is indexing into
`List.map`. -/
theorem q4_q8_gemm_batch_invariant (nan : Nat) (intToF32 : Int → Nat)
    (W : List (List QBlock)) (X : List (List QBlock)) (b : Nat) (hb : b < X.length) :
    (q4q8LinearBatch nan intToF32 W X)[b]'(by simp [q4q8LinearBatch, hb]) =
      W.map fun wRow => q4q8DotRow nan intToF32 wRow (X[b]'hb) := by
  simp [q4q8LinearBatch]

/-- Pairing four integers as `(a0 + a2) + (a1 + a3)` keeps their sum. -/
theorem vnni_transpose4x4_sum (a0 a1 a2 a3 : Int) :
    (a0 + a2) + (a1 + a3) = a0 + a1 + a2 + a3 := by
  omega

/-- Row that lane `i` holds after the transpose. -/
def perm16 (i : Nat) : Nat := (i % 4) * 4 + i / 4

theorem perm16_lt {i : Nat} (hi : i < 16) : perm16 i < 16 := by
  unfold perm16; omega

/-- Applying the permutation twice restores every row. -/
theorem perm16_involutive {i : Nat} (hi : i < 16) : perm16 (perm16 i) = i := by
  unfold perm16; omega

/-- Add one block to one accumulator. -/
def tiledStepCell (nan : Nat) (intToF32 : Int → Nat)
    (acc : Nat) (wb xb : QBlock) : Nat :=
  IEEE754.fadd .binary32 .rn nan acc (q4q8BlockContrib nan intToF32 wb xb)

/-- Each cell of the panel is the row product, by definition. The model has no
interleaving of cells. -/
theorem q4q8_tiled_panel_eq_rowwise (nan : Nat) (intToF32 : Int → Nat)
    (cells : List (List QBlock × List QBlock)) :
    cells.map (fun c => (c.1.zip c.2).foldl (fun a p => tiledStepCell nan intToF32 a p.1 p.2) 0) =
      cells.map (fun c => q4q8DotRow nan intToF32 c.1 c.2) := by
  rfl

/-- Mapping over two stacked matrices is the append of the two maps. -/
theorem q4q8_multi_matrix_eq_concat (nan : Nat) (intToF32 : Int → Nat)
    (W₁ W₂ : List (List QBlock)) (xRow : List QBlock) :
    (W₁ ++ W₂).map (fun wRow => q4q8DotRow nan intToF32 wRow xRow) =
      W₁.map (fun wRow => q4q8DotRow nan intToF32 wRow xRow) ++
      W₂.map (fun wRow => q4q8DotRow nan intToF32 wRow xRow) :=
  List.map_append

end AsIf.QuantDot
