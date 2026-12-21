import AsIf.Float.Reciprocal32
import AsIf.Float.RestoringRoot
import AsIf.Optimizations.RMSNorm

/-!
The normalization scalar as computed by the integer algorithms. The
reciprocal of the row width is derived from its cardinality, not supplied
as a hypothesis. Keep the two final roundings distinct from rounding
the mathematical reciprocal square root once.
-/
namespace AsIf.IEEE754
open Grid Format Fused

theorem writeMode_bound {f : Format} {nan : Nat} (hn : nan < 2*f.sign)
    (mode : RMode) (a : Exact) :
    writeMode f mode nan a < 2*f.sign := by
  have := f.room
  cases a with
  | nan => exact hn
  | infinity s => simp only [writeMode, pack]; split <;> omega
  | finite v z =>
    have := roundMag_bound f mode (negative v z)
      (by exact Nat.pow_pos (n := f.q) (by decide : 0 < 2)) v.natAbs
    simp only [writeMode, pack]; split <;> omega

theorem fsqrt_rn_bound {f : Format} {nan a : Nat} (hn : nan < 2*f.sign)
    (ha : a < 2*f.sign) : fsqrt f .rn nan a < 2*f.sign := by
  have := f.room
  simp only [fsqrt]
  split
  · exact hn
  split
  · exact ha
  split
  · exact hn
  split
  · omega
  have lim := f.endpoint
  have x : a%f.sign ≤ f.last := by omega
  have bound := (root_correct f.precision x (by rw [lim]; exact f.one)).1
  omega

end AsIf.IEEE754

namespace AsIf.Unary32
open Grid IEEE754
local notation "H" => (0x800000 : Nat)
local notation "F" => Format.binary32
set_option exponentiation.threshold 512

/-- Binary32 representation of an integer in [1, 2²⁴]. -/
def widthCode (d : Nat) : Nat :=
  if d = 2^24 then 0x4b800000
  else (d.log2+126)*H + d*2^(23-d.log2)

theorem width_exact {d : Nat} (pos : 0 < d) (lim : d ≤ 2^24) :
    0 < widthCode d ∧ widthCode d < inf ∧ value H (widthCode d) = d * 2^149 := by
  by_cases top : d = 2^24
  · subst d; decide
  have le : d.log2 ≤ 23 := Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr (by omega))
  have lo := Nat.mul_le_mul_right (2^(23-d.log2)) (Nat.log2_self_le (by omega : d ≠ 0))
  have hi := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := d))
    (Nat.pow_pos (n := 23-d.log2) (by decide : 0 < 2))
  rw [← Nat.pow_add, show d.log2+(23-d.log2) = 23 by omega] at lo
  rw [← Nat.pow_add, show d.log2+1+(23-d.log2) = 24 by omega] at hi
  rw [widthCode, ite_eq_right top]
  refine ⟨by omega, by unfold inf; omega, ?_⟩
  rw [(cell (j := d.log2+126) (Or.inr lo) hi).1,
    Nat.mul_assoc, ← Nat.pow_add, show 23-d.log2+(d.log2+126) = 149 by omega]

/-- The positive reciprocal of the encoded width equals the binary32
nearest-even rounding of the mathematical rational 1/d. -/
theorem width_recip {d : Nat} (pos : 0 < d) (lim : d ≤ 2^24) :
    recipBits (widthCode d) = round F d (2^149) := by
  obtain ⟨nz, finite, val⟩ := width_exact pos lim
  have small : widthCode d < sign := Nat.lt_trans finite (by decide)
  have embed := recip_correct (BitVec.ofNat 32 (widthCode d))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show widthCode d < 2^32 by
    unfold sign at small; omega)] at embed
  rw [embed, fdiv_nonneg_rn _ _ (by decide) finite (by decide) nz]
  change round F (value H (widthCode d)) (value H one * 2^149) = _
  rw [val, show value H one = 2^149 by decide]
  have scale : (d * 2^149) * 2^149 = d * (2^149 * 2^149) := Nat.mul_assoc ..
  have hd : 0 < d * 2^149 := Nat.mul_pos pos (Nat.pow_pos (by decide))
  exact Nat.le_antisymm (round_mono F hd pos (Nat.le_of_eq scale.symm))
    (round_mono F pos hd (Nat.le_of_eq scale))

theorem split_root {a : Nat} (ha : a < 2^32) :
    recipBits (sqrtBits a) =
      fdiv F .rn nan one (fsqrt F .rn nan a) := by
  have h := sqrt_correct (BitVec.ofNat 32 a)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h
  have hb : fsqrt F .rn nan a < 2^32 :=
    fsqrt_rn_bound (by decide) ha
  have g := recip_correct (BitVec.ofNat 32 (fsqrt F .rn nan a))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at g
  rw [h, g]

end AsIf.Unary32

namespace AsIf.RMSNorm
open Grid IEEE754 Unary32
local notation "F" => Format.binary32

/-- Total and epsilon are binary32 words. The model evaluates the fused
mean, then the two integer unary kernels, each rounded separately. -/
def radixScalar (d eps total : Nat) : Nat :=
  recipBits (sqrtBits (fma F .rn nan total (recipBits (widthCode d)) eps))

theorem radixScalar_correct {d : Nat} (pos : 0 < d) (lim : d ≤ 2^24)
    (eps : Nat) (acc : Fin 32 → Nat) :
    radixScalar d eps (treeReduce32 F nan acc) =
      invRmsScalar F nan one (round F d (2^149)) eps acc := by
  unfold radixScalar invRmsScalar
  rw [width_recip pos lim, split_root]
  exact writeMode_bound (f := F) (nan := nan) (by decide) _ _

abbrev Block := Fin 32 → Nat
abbrev Chunk := List (Block × Block)

/-- A partial stream carries the number of elements consumed and the 32
unreduced lanes. Blocks of weights accompany the input in the second pass. -/
def scan (chunks : List Chunk) (start : Nat × Block) : Nat × Block :=
  chunks.foldl (fun st chunk =>
    (st.1 + 32*chunk.length, sumSq32 F nan st.2 (chunk.map Prod.fst))) start

theorem scan_correct (chunks : List Chunk) (start : Nat × Block) :
    scan chunks start = (start.1 + 32*chunks.flatten.length,
      sumSq32 F nan start.2 (chunks.flatten.map Prod.fst)) := by
  induction chunks generalizing start with
  | nil => simp [scan, sumSq32]
  | cons h t ih =>
    change scan t (start.1 + 32*h.length,
      sumSq32 F nan start.2 (h.map Prod.fst)) = _
    rw [ih, List.flatten_cons, List.map_append, sumSq32_append, List.length_append,
      Nat.mul_add, ← Nat.add_assoc]

def chunkScale (inv : Nat) (chunk : Chunk) : List Block :=
  chunk.map fun p => scaleStep32 F nan inv p.1 p.2

def twoPass (chunks : List Chunk) (eps : Nat) : List Block :=
  let st := scan chunks (0, fun _ => 0)
  let total := treeReduce32 F nan st.2
  let inv := radixScalar st.1 eps total
  (chunks.map (chunkScale inv)).flatten

/-- For any ordered partition into complete block pairs, the 32 lanes can
stream over all the chunks. Derive the denominator from the running count.
Use one final tree reduction and one scalar for all chunks in pass two. -/
theorem twoPass_correct (chunks : List Chunk) (eps : Nat)
    (ne : chunks.flatten ≠ []) (lim : 32*chunks.flatten.length ≤ 2^24) :
    twoPass chunks eps =
      rmsNorm32Row F nan one (round F (32*chunks.flatten.length) (2^149)) eps
        (chunks.flatten.map Prod.fst) (chunks.flatten.map Prod.snd) := by
  have pos : 0 < 32*chunks.flatten.length :=
    Nat.mul_pos (by decide) (List.length_pos_iff.mpr ne)
  have zip := List.zip_unzip chunks.flatten
  rw [List.unzip_eq_map] at zip
  dsimp only [twoPass, rmsNorm32Row]
  rw [scan_correct]
  dsimp only
  rw [Nat.zero_add, radixScalar_correct pos lim, zip]
  simp only [List.map_flatten]
  rfl

end AsIf.RMSNorm
