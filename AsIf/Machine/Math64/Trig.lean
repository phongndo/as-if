import AsIf.Machine.Arith
import AsIf.Machine.Convert
import AsIf.Machine.Float
import AsIf.Machine.InRom
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Shared
import AsIf.Machine.Places
import AsIf.Math64.Source.Cos
import AsIf.Math64.Source.Cospi
import AsIf.Math64.Source.Sin
import AsIf.Math64.Source.Sinpi

/-!
The contracts of the sine and the cosine, for any registers, and what their proofs on both machines
share.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_sine_core(x, y, j)`. -/
def sine_core (c : Call) : Callee where
  call := c
  f
    | 0, [x, y, j] => (asif_m64_sine_core x y (lo j)).hi
    | 1, [x, y, j] => (asif_m64_sine_core x y (lo j)).lo
    | _, _ => 0#64

/-- `asif_m64_sine_hard(p, k)` for a finite pair and an exponent far from the ends of `int`. -/
def sine_hard (c : Call) : Callee where
  call := c
  pre
    | [h, l, k] => Float64.finite h ∧ Float64.finite l ∧
        -2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30
    | _ => False
  f
    | 0, [h, l, k] => (asif_m64_sine_hard ⟨h, l⟩ (lo k)).c
    | 1, [h, l, k] => up (asif_m64_sine_hard ⟨h, l⟩ (lo k)).sure
    | _, _ => 0#64

/-- `asif_m64_sine_round(p)` for a finite pair. -/
def sine_round (c : Call) : Callee where
  call := c
  pre
    | [h, l] => Float64.finite h ∧ Float64.finite l
    | _ => False
  f
    | 0, [h, l] => (asif_m64_sine_round ⟨h, l⟩).c
    | 1, [h, l] => up (asif_m64_sine_round ⟨h, l⟩).sure
    | _, _ => 0#64

/-- `asif_m64_quarter_turns(cosine, u)` for a finite `u` from `2^-74` up. For a smaller one the
program would read before the table. The machine gives `j` and `q` in one word. -/
def quarter_turns (c : Call) : Callee where
  call := c
  pre
    | [_, u] => 0x3b50000000000000 ≤ u.toNat ∧ u.toNat < 0x7ff0000000000000
    | _ => False
  f
    | 0, [s, u] => (asif_m64_quarter_turns (lo s) u).r.hi
    | 1, [s, u] => (asif_m64_quarter_turns (lo s) u).r.lo
    | 2, [s, u] =>
      up (asif_m64_quarter_turns (lo s) u).j ||| up (asif_m64_quarter_turns (lo s) u).q <<< 32
    | _, _ => 0#64

/-- `asif_m64_trig_near(cosine, u, c)`. -/
noncomputable def trig_near (c : Call) : Callee where
  call := c
  pre
    | [s, u, g] => Ends fun n => asif_m64_trig_near n (lo s) u g
    | _ => False
  f
    | 0, [s, u, g] => limit fun n => asif_m64_trig_near n (lo s) u g
    | _, _ => 0#64

/-- `asif_m64_sinpi_near(cosine, g, c)`. -/
noncomputable def sinpi_near (c : Call) : Callee where
  call := c
  pre
    | [s, g, z] => Ends fun n => asif_m64_sinpi_near n (lo s) g z
    | _ => False
  f
    | 0, [s, g, z] => limit fun n => asif_m64_sinpi_near n (lo s) g z
    | _, _ => 0#64

/-- `asif_m64_sinpi_tiny(g)` for `0 <= g <= 1/2`. -/
def sinpi_tiny (c : Call) : Callee where
  call := c
  pre
    | [g] => g.toNat ≤ 0x3fe0000000000000
    | _ => False
  f
    | 0, [g] => (asif_m64_sinpi_tiny g).c
    | 1, [g] => up (asif_m64_sinpi_tiny g).sure
    | _, _ => 0#64

/-- `asif_m64_sinpi_guess(cosine, g)` for `0 <= g <= 1/2`. -/
def sinpi_guess (c : Call) : Callee where
  call := c
  pre
    | [_, g] => g.toNat ≤ 0x3fe0000000000000
    | _ => False
  f
    | 0, [s, g] => (asif_m64_sinpi_guess (lo s) g).c
    | 1, [s, g] => up (asif_m64_sinpi_guess (lo s) g).sure
    | _, _ => 0#64

namespace Trig

/-! ### The table of the sine -/

/-- What holds for the numbers below `n` holds for a word below `n`. -/
theorem row_below {n : Nat} {P : W → Prop} (h : ∀ i < n, P (BitVec.ofNat 32 i)) {j : W}
    (l : j.toNat < n) : P j := by
  have := h j.toNat l
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The row that `sine_core` takes for `j`. -/
def sineRow (j : W) : W := cond (BitVec.ult 256#32 j) 256#32 j

/-- The same row, as both compilers choose it. -/
theorem sineRow_eq (j : W) : cond (BitVec.ult j 256#32) j 256#32 = sineRow j := by
  unfold sineRow BitVec.ult
  rw [show (256#32).toNat = 256 from rfl]
  by_cases h : j.toNat < 256
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h]
    by_cases g : 256 < j.toNat
    · rw [decide_eq_true g]; rfl
    · rw [decide_eq_false g]
      show 256#32 = j
      exact BitVec.eq_of_toNat_eq (by rw [show (256#32).toNat = 256 from rfl]; omega)

theorem sineRow_lt (j : W) : (sineRow j).toNat < 257 := by
  unfold sineRow BitVec.ult
  rw [show (256#32).toNat = 256 from rfl]
  by_cases g : 256 < j.toNat
  · rw [decide_eq_true g]; exact (by decide : 256 < 257)
  · rw [decide_eq_false g]
    show j.toNat < 257
    omega

/-! ### More steps do not change a result -/

/-- For a definition with one step after the slow path `h`. -/
macro "mono_after " h:term : tactic => `(tactic| (
  intro n m r e le
  dsimp only at e ⊢
  split at e
  · cases e
  · rename_i a
    have k := $h a le
    dsimp only at k
    rw [k]
    exact e))

/-- An answer without the slow path. -/
theorem early_mono {α : Type} {g : Nat → Option α} (b : Bool) (r : α) (h : Mono g) :
    Mono fun n => cond b (some r) (g n) := by
  cases b
  · exact h
  · exact Mono.some r

end Trig

theorem trig_near_mono (cosine : W) (u c : W64) :
    Mono fun n => asif_m64_trig_near n cosine u c := by
  unfold asif_m64_trig_near
  mono_after (trig_above_mono _ _ _ _ _ _)

theorem sinpi_near_mono (cosine : W) (g c : W64) :
    Mono fun n => asif_m64_sinpi_near n cosine g c := by
  unfold asif_m64_sinpi_near
  mono_after (sinpi_above_mono _ _ _ _ _)

theorem sin_mono (x : W64) : Mono (as_if_sin_cr · x) := by
  refine Trig.early_mono _ _ (Trig.early_mono _ _ (Trig.early_mono _ _ ?_))
  mono_after (trig_near_mono _ _ _)

theorem cos_mono (x : W64) : Mono (as_if_cos_cr · x) := by
  refine Trig.early_mono _ _ (Trig.early_mono _ _ (Trig.early_mono _ _ ?_))
  mono_after (trig_near_mono _ _ _)

theorem sinpi_mono (x : W64) : Mono (as_if_sinpi_cr · x) := by
  refine Trig.early_mono _ _ (Trig.early_mono _ _ (Trig.early_mono _ _ ?_))
  mono_after (sinpi_near_mono _ _ _)

theorem cospi_mono (x : W64) : Mono (as_if_cospi_cr · x) := by
  refine Trig.early_mono _ _ (Trig.early_mono _ _ (Trig.early_mono _ _ ?_))
  mono_after (sinpi_near_mono _ _ _)

end AsIf.Machine.Math64
