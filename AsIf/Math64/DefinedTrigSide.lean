import AsIf.Math64.DefinedLimbs
import AsIf.Math64.Defined.TrigSide

/-!
C defines every operation of `kernels/math64/trig_side.h`, for all mantissas, shifts and signs. The
number of limbs starts below `2^27` and doubles, and `asif_m64_more` stops the program before a size
can overflow.
-/

namespace AsIf.Math64.Defined

variable {n : Nat} {r a b s t w q v p : List W64}

/-! ## Lengths -/

@[simp] theorem part_length (r a : List W64) (low n : Nat) :
    (asif_m64_part r a low n).length = r.length := by simp [asif_m64_part]

@[simp] theorem whole_length (r : List W64) (c : W64) (n : Nat) :
    (asif_m64_whole r c n).length = r.length := by simp [asif_m64_whole]

@[simp] theorem dyadic_length (r : List W64) (c : W64) (k : W) (n : Nat) :
    (asif_m64_dyadic r c k n).length = r.length := by simp [asif_m64_dyadic]

@[simp] theorem fixed_mul_length (r w a b : List W64) (n : Nat) :
    (asif_m64_fixed_mul r w a b n).1.length = r.length := by simp [asif_m64_fixed_mul]

@[simp] theorem fixed_mul_length_2 (r w a b : List W64) (n : Nat) :
    (asif_m64_fixed_mul r w a b n).2.length = w.length := by simp [asif_m64_fixed_mul]

@[simp] theorem arctan_length (s : List W64) (q2 : W64) (terms n : Nat) :
    (asif_m64_arctan s q2 terms n).length = s.length := by simp [asif_m64_arctan]

@[simp] theorem pi_length (p : List W64) (n : Nat) :
    (asif_m64_pi p n).length = p.length := by simp [asif_m64_pi]

@[simp] theorem tail_length (w q : List W64) (e n : Nat) :
    (asif_m64_tail w q e n).length = w.length := by simp [asif_m64_tail]

@[simp] theorem cos_rest_length (r t : List W64) (n : Nat) :
    (asif_m64_cos_rest r t n).length = r.length := by simp [asif_m64_cos_rest]

@[simp] theorem sin_rest_length (r t : List W64) (n : Nat) :
    (asif_m64_sin_rest r t n).length = r.length := by simp [asif_m64_sin_rest]

@[simp] theorem quarter_length (t : List W64) (m : W64) (up down : W) (n : Nat) :
    (asif_m64_quarter t m up down n).2.length = t.length := by simp [asif_m64_quarter]

/-! ## Conditions -/

theorem part_defined {low : Nat} (hr : n ≤ r.length) (ha : low + n ≤ a.length)
    (hl : low + n < 2^64) : asif_m64_part_defined r a low n = true := by
  refine loopD_true (fun t : List W64 => t.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  defined

theorem whole_defined (c : W64) (hr : n ≤ r.length) (h1 : 1 ≤ n) :
    asif_m64_whole_defined r c n = true := by
  unfold asif_m64_whole_defined
  defined
  refine loopD_true (fun t : List W64 => t.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine part_defined ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine whole_defined _ ?_ ?_)

theorem dyadic_defined (c : W64) (k : W) (hr : n ≤ r.length) (h1 : 1 ≤ n) (hn : n < 2^63) :
    asif_m64_dyadic_defined r c k n = true := by
  unfold asif_m64_dyadic_defined
  defined

theorem fixed_mul_defined (hr : n ≤ r.length) (hw : 2 * n ≤ w.length) (ha : n ≤ a.length)
    (hb : n ≤ b.length) (h1 : 1 ≤ n) (hn : n < 2^63) :
    asif_m64_fixed_mul_defined r w a b n = true := by
  unfold asif_m64_fixed_mul_defined
  defined

theorem order_defined (ha : n ≤ a.length) (hb : n ≤ b.length) :
    asif_m64_order_defined a b n = true := by
  unfold asif_m64_order_defined
  defined
  refine loopD_true (fun _ => True) trivial fun k hk _ _ => ⟨?_, trivial⟩
  defined

theorem arctan_defined {q2 : W64} {terms : Nat} (hs : s.length = n) (h1 : 1 ≤ n) (hq : q2 ≠ 0#64)
    (ht : terms < 2^62) : asif_m64_arctan_defined s q2 terms n = true := by
  unfold asif_m64_arctan_defined
  defined
  refine loopD_true (fun t : List W64 × List W64 => t.1.length = n ∧ t.2.length = n) (by simp [hs])
    ?_
  rintro k hk t ⟨h, h'⟩
  constructor <;> defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine dyadic_defined _ _ ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) =>
    `(tactic| with_reducible refine fixed_mul_defined ?_ ?_ ?_ ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine order_defined ?_ ?_)
macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine arctan_defined ?_ ?_ ?_ ?_)

theorem pi_defined (hp : p.length = n) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_pi_defined p n = true := by
  unfold asif_m64_pi_defined
  defined

theorem tail_defined {e : Nat} (hw : w.length = n) (hq : q.length = n) (he : e < 2^60)
    (h1 : 1 ≤ n) (hn : n < 2^57) : asif_m64_tail_defined w q e n = true := by
  unfold asif_m64_tail_defined
  defined
  refine loopD_true (fun t : List W64 × List W64 × List W64 => t.1.length = n ∧
    t.2.1.length = 2 * n ∧ t.2.2.length = n) (by simp [hw]) ?_
  rintro k hk t ⟨h, h', h''⟩
  constructor <;> defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine pi_defined ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine tail_defined ?_ ?_ ?_ ?_ ?_)

theorem cos_rest_defined (hr : r.length = n) (ht : t.length = n) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_cos_rest_defined r t n = true := by
  unfold asif_m64_cos_rest_defined
  defined

theorem sin_rest_defined (hr : r.length = n) (ht : t.length = n) (h1 : 1 ≤ n) (hn : n < 2^57) :
    asif_m64_sin_rest_defined r t n = true := by
  unfold asif_m64_sin_rest_defined
  defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine cos_rest_defined ?_ ?_ ?_ ?_)
macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine sin_rest_defined ?_ ?_ ?_ ?_)

theorem angle_side_defined (cosine : W) (ym : W64) (yk : W) (ht : t.length = n) (h1 : 1 ≤ n)
    (hn : n < 2^57) : asif_m64_angle_side_defined cosine t ym yk n = true := by
  unfold asif_m64_angle_side_defined
  defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine angle_side_defined _ _ _ ?_ ?_ ?_)

theorem sinpi_side_defined (cosine : W) (m : W64) (k : W) (ym : W64) (yk : W) (h1 : 1 ≤ n)
    (hn : n < 2^57) : asif_m64_sinpi_side_defined cosine m k ym yk n = true := by
  unfold asif_m64_sinpi_side_defined
  defined

theorem quarter_defined (m : W64) (up down : W) (ht : t.length = n) (h1 : 1 ≤ n)
    (hn : n < 2^56) : asif_m64_quarter_defined t m up down n = true := by
  unfold asif_m64_quarter_defined
  have guard : (udiv up 64#32).toNat < 2^32 := (udiv up 64#32).isLt
  generalize (udiv up 64#32).toNat = u at *
  defined
  refine loopD_true (fun t : List W64 × List W64 × W => t.1.length = n + (u + 1) ∧
    t.2.1.length = n + (u + 1)) (by simp) ?_
  rintro k hk t ⟨h, h'⟩
  constructor <;> defined

macro_rules
  | `(tactic| defined_call) => `(tactic| with_reducible refine quarter_defined _ _ _ ?_ ?_ ?_)

theorem trig_side_defined (cosine : W) (m : W64) (up down : W) (ym : W64) (yk : W) (h1 : 1 ≤ n)
    (hn : n < 2^56) : asif_m64_trig_side_defined cosine m up down ym yk n = true := by
  unfold asif_m64_trig_side_defined
  defined

theorem atan2_side_defined (b : W64) (kb : W) (a : W64) (ka left : W) (ym : W64) (yk : W)
    (h1 : 1 ≤ n) (hn : n < 2^56) :
    asif_m64_atan2_side_defined b kb a ka left ym yk n = true := by
  unfold asif_m64_atan2_side_defined
  defined

/-! ## The searches -/

/-- A search that starts at `yk/64 + 5` limbs and doubles them, for a step that is defined for fewer
than `2^55` limbs. -/
theorem doubling_defined {body : Nat → Option (Option W)} {d : Nat → Bool} (fuel : Nat) (yk : W)
    (h : ∀ n, 1 ≤ n → n < 2^56 → d n = true) :
    (inSize ((udiv yk 64#32).toNat + 5) && searchD body d (fun go (n : Nat) =>
      cond (stops n) true (let n := 2 * n; go n)) fuel ((udiv yk 64#32).toNat + 5)) = true := by
  have start : (udiv yk 64#32).toNat < 2^32 := (udiv yk 64#32).isLt
  generalize (udiv yk 64#32).toNat = u at *
  rw [Bool.and_eq_true]
  refine ⟨size (by omega), searchD_true (fun n => 1 ≤ n ∧ n < 2^55) (by omega)
    (fun n b => h n b.1 (by omega)) ?_⟩
  intro go next n hn
  dsimp only
  cases e : stops n
  · have : ¬ 2^54 ≤ n := fun h => by rw [stops_iff.mpr h] at e; cases e
    exact next _ (by omega)
  · rfl

/-- **`asif_m64_sinpi_above` executes no undefined operation**, for all arguments. -/
theorem sinpi_above_defined (fuel : Nat) (cosine : W) (m : W64) (k : W) (ym : W64) (yk : W) :
    asif_m64_sinpi_above_defined fuel cosine m k ym yk = true :=
  doubling_defined fuel yk fun _ h1 hn => sinpi_side_defined cosine m k ym yk h1 (by omega)

/-- **`asif_m64_trig_above` executes no undefined operation**, for all arguments. -/
theorem trig_above_defined (fuel : Nat) (cosine : W) (m : W64) (up down : W) (ym : W64) (yk : W) :
    asif_m64_trig_above_defined fuel cosine m up down ym yk = true :=
  doubling_defined fuel yk fun _ h1 hn => trig_side_defined cosine m up down ym yk h1 hn

/-- **`asif_m64_atan2_above` executes no undefined operation**, for all arguments. -/
theorem atan2_above_defined (fuel : Nat) (b : W64) (kb : W) (a : W64) (ka left : W) (ym : W64)
    (yk : W) : asif_m64_atan2_above_defined fuel b kb a ka left ym yk = true :=
  doubling_defined fuel yk fun _ h1 hn => atan2_side_defined b kb a ka left ym yk h1 hn

end AsIf.Math64.Defined
