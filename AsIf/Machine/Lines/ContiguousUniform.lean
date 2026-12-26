import AsIf.Machine.Lines.ContiguousCopy
import AsIf.Machine.Lines.UniformGroups

/-!
Compute the double output buffer. `run` uses the exact value model of the group helper
and the scalar recurrence for the tail. `finish` accepts an arbitrary initial group
result, so a machine postcondition can be used without assuming equality of NaN words.
-/

namespace AsIf.Machine.Lines.Contiguous

open AsIf.Math64 (W64)
open AsIf.Optimizations.LineBatch

/-- View a buffer from `NI_GET_LINE(*buffer, row)`, before any padding adjustment. -/
def block {α : Type} (width n t : Nat) (b : Buffer α) : Buffer α :=
  fun e => b ((row n t * width : Nat) + e)

theorem block_slot {α : Type} (width n t i k : Nat) (b : Buffer α) :
    lane (lanes n t) (block width n t b) k i = b (slot width n t i k) := by
  simp only [lane, block, slot, Int.natCast_add, Int.natCast_mul]

theorem row_tail (n r : Nat) : row n (n / 16 + r) = 16 * (n / 16) + r := by
  unfold row; omega

namespace Shape

variable {d : Shape} {size next n t k i : Nat} {v : Buffer W64} {image : Nat → W64}

abbrev pitch (d : Shape) (size : Nat) := d.length + size / 2 + size / 2

theorem Eligible.pitch_eq (h : d.Eligible size) : d.pitch size = d.length + size - 1 := by
  have := h.pads
  unfold pitch; omega

/-- On slide `r`, `l2` reads the incoming row and then advances by one stride. Its
final value is exactly the end of the block. The scalar tail has stride one. -/
theorem Eligible.incoming (h : d.Eligible size) (ht : t < steps n) (hk : k < lanes n t)
    {r : Nat} (hr : r < d.length - 1) :
    let w := d.pitch size
    let stride := lanes n t
    let l2 := row n t * w + (size + r) * stride
    l2 + k < n * w ∧ l2 + stride ≤ n * w ∧
      (r + 1 = d.length - 1 → l2 + stride = (row n t + stride) * w) := by
  have bound := Nat.mul_le_mul_right (d.pitch size) (row_fit ht)
  have endRow : (row n t + lanes n t) * d.pitch size =
      row n t * d.pitch size + d.pitch size * lanes n t := by
    rw [Nat.add_mul, Nat.mul_comm (lanes n t)]
  have advance := Nat.mul_le_mul_right (lanes n t)
    (show size + r + 1 ≤ d.pitch size by rw [h.pitch_eq]; omega)
  rw [Nat.succ_mul] at advance
  refine ⟨by omega, by omega, fun last => ?_⟩
  have final : d.pitch size * lanes n t = (size + r) * lanes n t + lanes n t := by
    rw [← Nat.succ_mul, show (size + r).succ = d.pitch size by rw [h.pitch_eq]; omega]
  omega

/-- Contents needed at filter entry. Only the used part of the input buffer matters. -/
def Loaded (d : Shape) (size next n : Nat) (image : Nat → W64) (v : Buffer W64) : Prop :=
  ∀ t < steps n, ∀ k < lanes n t, ∀ j < d.pitch size,
    v (slot (d.pitch size) n t j k) = d.inputLine (size / 2) (next + row n t + k) image j

theorem loaded_pack (h : d.Eligible size) (next n : Nat) (image : Nat → W64) (m : Buffer W64) :
    d.Loaded size next n image (d.pack (size / 2) next n image m) :=
  fun _ ht _ hk _ hj => pack_at (Nat.le_of_lt h.pads.2.2) next image m ht hj hk

theorem Loaded.congr (p : d.Loaded size next n image v) {v' : Buffer W64}
    (same : ∀ a : Nat, a < n * d.pitch size → v' a = v a) : d.Loaded size next n image v' := by
  intro t ht k hk j hj
  rw [same _ (slot_lt ht hj hk (Nat.le_refl _)), p t ht k hk j hj]

/-- One scalar rolling sum, including the original order of addition and subtraction. -/
def result (d : Shape) (A : Steps W64) (size j : Nat) (image : Nat → W64) : Buffer W64 :=
  uniformLine A size d.length (d.inputLine (size / 2) j image) (fun _ => A.zero)

private theorem Loaded.read (p : d.Loaded size next n image v) (h : d.Eligible size)
    (A : Steps W64) (ht : t < steps n) (hk : k < lanes n t) (hi : i < d.length)
    (read out : Buffer W64)
    (get : ∀ j < d.pitch size, read j = v (slot (d.pitch size) n t j k)) :
    uniformLine A size d.length read out i =
      d.result A size (next + row n t + k) image i := by
  refine uniformLine_congr A d.length_pos _ _ (fun j lo up => ?_) (by omega) (by omega)
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le lo
  have hj : j < d.pitch size := by rw [h.pitch_eq]; omega
  exact (get j hj).trans (p t ht k hk j hj)

theorem Loaded.group (p : d.Loaded size next n image v) (h : d.Eligible size)
    (A : Steps W64) (out : Buffer W64) (hg : t < n / 16) (hk : k < lanes n t) (hi : i < d.length) :
    uniformLine A size d.length
      (fun j => v ((16 * (t * d.pitch size) : Nat) + (j * 16 + k))) out i =
      d.result A size (next + row n t + k) image i := by
  refine p.read h A (by unfold steps; omega) hk hi _ _ (fun j _ => ?_)
  rw [slot_group hg]
  exact congrArg v (by omega)

/-! ## The scalar loop after the helper -/

/-- Start at row `16 * (n / 16) + r` and write exactly one line. The incoming
and outgoing pointers of the recurrence are both relative to the start of that row. -/
private def scalar (d : Shape) (A : Steps W64) (size n t : Nat) (v out : Buffer W64) :
    Buffer W64 := fun e =>
  uniformLine A size d.length (block (d.pitch size) n t v) (block d.length n t out)
    (e - (row n t * d.length : Nat))

def finish (d : Shape) (A : Steps W64) (size n : Nat) (v out : Buffer W64) : Buffer W64 :=
  loop (fun r => d.scalar A size n (n / 16 + r) v) (n % 16) out

private theorem scalar_other (A : Steps W64) (size : Nat) (v out : Buffer W64)
    (hi : i < d.length) (hk : k < lanes n t) {u : Nat} (ne : u ≠ t) :
    d.scalar A size n u v out (slot d.length n t i k) = out (slot d.length n t i k) := by
  have apart : slot d.length n t i k < row n u * d.length ∨
      row n u * d.length + d.length ≤ slot d.length n t i k := by
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have h : row n u + 1 ≤ row n t := by
        have := lanes_width n u; have := row_before n lt; omega
      have := Nat.mul_le_mul_right d.length h
      rw [Nat.succ_mul] at this
      have := (slot_bounds hi hk).1
      omega
    · exact .inl (slot_before gt hi hk)
  rw [scalar, line_other _ _ _ d.length_pos (by omega), block]
  exact congrArg out (by omega)

/-- The tail leaves all groups untouched, even if the helper selected other NaN payloads. -/
theorem finish_group (A : Steps W64) (size : Nat) (v out : Buffer W64)
    (hg : t < n / 16) (hk : k < lanes n t) (hi : i < d.length) :
    d.finish A size n v out (slot d.length n t i k) = out (slot d.length n t i k) :=
  loop_miss (fun b : Buffer W64 => b (slot d.length n t i k))
    (fun _ _ _ => scalar_other _ _ _ _ hi hk (by omega)) out

theorem Loaded.finish_tail (p : d.Loaded size next n image v) (h : d.Eligible size)
    (A : Steps W64) (out : Buffer W64) (tail : n / 16 ≤ t) (ht : t < steps n)
    (hk : k < lanes n t) (hi : i < d.length) :
    d.finish A size n v out (slot d.length n t i k) =
      d.result A size (next + row n t + k) image i := by
  have hr : t - n / 16 < n % 16 := by unfold steps at ht; omega
  refine loop_hit (fun b : Buffer W64 => b (slot d.length n t i k))
    (g := fun _ => d.result A size (next + row n t + k) image i) hr (fun b => ?_)
    (fun r _ ne _ => scalar_other _ _ _ _ hi hk (by omega)) out
  have zero : k = 0 := by rw [lanes_eq, ite_eq_right (by omega)] at hk; omega
  subst k
  rw [show n / 16 + (t - n / 16) = t by omega, scalar, slot_tail tail,
    show ((row n t * d.length + i : Nat) : Int) - (row n t * d.length : Nat) = i by omega]
  refine p.read h A ht hk hi _ _ (fun j _ => ?_)
  rw [slot_tail tail, block, Int.natCast_add]

/-! ## The complete buffer in the mathematical model -/

def run (d : Shape) (A : Steps W64) (size n : Nat) (v out : Buffer W64) : Buffer W64 :=
  d.finish A size n v
    (UniformGroups.groups A size d.length (d.pitch size) d.length (n / 16) v out)

theorem Loaded.run_at (p : d.Loaded size next n image v) (h : d.Eligible size)
    (A : Steps W64) (out : Buffer W64) (ht : t < steps n) (hk : k < lanes n t)
    (hi : i < d.length) :
    d.run A size n v out (slot d.length n t i k) =
      d.result A size (next + row n t + k) image i := by
  rw [run]
  by_cases hg : t < n / 16
  · have hk' := hk
    rw [lanes_eq, ite_eq_left hg] at hk'
    rw [finish_group _ _ _ _ hg hk hi, slot_group hg,
      UniformGroups.groups_line A _ _ d.length_pos (Nat.le_refl _) hk' hi _ hg]
    exact p.group h A out hg hk hi
  · exact p.finish_tail h A _ (by omega) ht hk hi

end Shape
end AsIf.Machine.Lines.Contiguous
