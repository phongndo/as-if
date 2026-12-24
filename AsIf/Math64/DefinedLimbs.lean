import AsIf.Math64.Limbs
import AsIf.Math64.Defined.Limbs

/-!
C defines every operation of `kernels/math64/limbs.h` for arrays that are long enough. Each
function keeps the length of the array that it writes, for any arguments. So the conditions of a
function that works with limbs follow from the lengths at its start.
-/

namespace AsIf.Math64.Defined

variable {n : Nat} {r a b : List W64}

theorem blt {i m : Nat} (h : i < m) : Nat.blt i m = true := Nat.blt_eq.mpr h
theorem ble {i m : Nat} (h : i ≤ m) : Nat.ble i m = true := Nat.ble_eq.mpr h
theorem size {m : Nat} (h : m < 2^64) : inSize m = true := inSize_iff.mpr h

/-! ## Lengths

`simp` finds the length of an array after a loop when each step keeps it. The array is the whole
state of the loop, or one of its components. -/

theorem loop_eq {σ : Type} {f : Nat → σ → σ} {s : σ} (l : σ → Nat) (h : ∀ k t, l (f k t) = l t) :
    l (loop f n s) = l s := loop_keep (fun t => l t = l s) rfl fun k _ t e => (h k t).trans e

section
variable {α β γ : Type}

@[simp] theorem loop_length {f : Nat → List α → List α} {s : List α}
    (h : ∀ k t, (f k t).length = t.length) : (loop f n s).length = s.length := loop_eq _ h

@[simp] theorem loop_length_1 {f : Nat → List α × β → List α × β} {s : List α × β}
    (h : ∀ k t, (f k t).1.length = t.1.length) : (loop f n s).1.length = s.1.length :=
  loop_eq (fun t : List α × β => t.1.length) h

@[simp] theorem loop_length_2 {f : Nat → α × List β → α × List β} {s : α × List β}
    (h : ∀ k t, (f k t).2.length = t.2.length) : (loop f n s).2.length = s.2.length :=
  loop_eq (fun t : α × List β => t.2.length) h

@[simp] theorem loop_length_21 {f : Nat → α × List β × γ → α × List β × γ} {s : α × List β × γ}
    (h : ∀ k t, (f k t).2.1.length = t.2.1.length) : (loop f n s).2.1.length = s.2.1.length :=
  loop_eq (fun t : α × List β × γ => t.2.1.length) h

@[simp] theorem loop_length_22 {f : Nat → α × β × List γ → α × β × List γ} {s : α × β × List γ}
    (h : ∀ k t, (f k t).2.2.length = t.2.2.length) : (loop f n s).2.2.length = s.2.2.length :=
  loop_eq (fun t : α × β × List γ => t.2.2.length) h
end

@[simp] theorem cond_length {α : Type} (c : Bool) (a b : List α) :
    (cond c a b).length = cond c a.length b.length := by cases c <;> rfl

@[simp] theorem ite_length {α : Type} {c : Prop} [Decidable c] (a b : List α) :
    (if c then a else b).length = if c then a.length else b.length := by split <;> rfl

@[simp] theorem setNth_length (r : List W64) (i : Nat) (x : W64) :
    (setNth r i x).length = r.length := by simp [setNth]

@[simp] theorem set_length {m : Nat} (r : List W64) (i : BitVec m) (x : W64) :
    (set r i x).length = r.length := by simp [set]

@[simp] theorem copy_length (r a : List W64) (n : Nat) :
    (asif_m64_copy r a n).length = r.length := by simp [asif_m64_copy]

@[simp] theorem mul_limb_length (r : List W64) (n : Nat) (c : W64) :
    (asif_m64_mul_limb r n c).2.length = r.length := by simp [asif_m64_mul_limb]

@[simp] theorem div_limb_length (r : List W64) (n : Nat) (d : W64) :
    (asif_m64_div_limb r n d).2.length = r.length := by simp [asif_m64_div_limb]

@[simp] theorem add_length (r a : List W64) (n : Nat) :
    (asif_m64_add r a n).2.length = r.length := by simp [asif_m64_add]

@[simp] theorem sub_length (r a : List W64) (n : Nat) :
    (asif_m64_sub r a n).2.length = r.length := by simp [asif_m64_sub]

@[simp] theorem shr_length (r : List W64) (n : Nat) (s : W) :
    (asif_m64_shr r n s).length = r.length := by simp [asif_m64_shr]

@[simp] theorem mul_length (r a b : List W64) (n : Nat) :
    (asif_m64_mul r a b n).length = r.length := by simp [asif_m64_mul]

@[simp] theorem divSize_length (d : Nat) (h : n ≤ r.length) :
    (divSize r n d).length = r.length := by
  simp [divSize]
  omega

/-! ## Conditions -/

theorem copy_defined (hr : n ≤ r.length) (ha : n ≤ a.length) :
    asif_m64_copy_defined r a n = true := by
  refine loopD_true (fun t : List W64 => t.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  simp only [blt (h ▸ (by omega) : k < t.length), blt (by omega : k < a.length), Bool.and_true]

theorem mul_limb_defined (c : W64) (hr : n ≤ r.length) :
    asif_m64_mul_limb_defined r n c = true := by
  refine loopD_true (fun t : List W64 × W64 => t.1.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  simp only [blt (h ▸ (by omega) : k < t.1.length), Bool.and_true]

/-- For a divisor other than 0. -/
theorem div_limb_defined {d : W64} (hr : n ≤ r.length) (hd : d ≠ 0#64) :
    asif_m64_div_limb_defined r n d = true := by
  have hd : (BitVec.setWidth 128 d != 0#128) = true := by
    rw [bne_iff_ne]
    intro e
    apply hd
    have e := congrArg BitVec.toNat e
    have := d.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at e
    exact BitVec.eq_of_toNat_eq e
  refine loopD_true (fun t : List W64 × W64 => t.1.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  simp only [blt (h ▸ (by omega) : n - 1 - k < t.1.length), ble (by omega : 1 ≤ n),
    ble (by omega : k ≤ n - 1), hd, Bool.and_true]

/-- For `asif_m64_div_size` and a size other than 0. -/
theorem div_size_defined {d : Nat} (hr : n ≤ r.length) (h0 : 0 < d) (hd : d < 2^64) :
    asif_m64_div_limb_defined r n (BitVec.ofNat 64 d) = true := by
  refine div_limb_defined hr fun e => ?_
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at e
  exact absurd e (by simpa using Nat.ne_of_gt h0)

theorem add_defined (hr : n ≤ r.length) (ha : n ≤ a.length) :
    asif_m64_add_defined r a n = true := by
  refine loopD_true (fun t : List W64 × W64 => t.1.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  simp only [blt (h ▸ (by omega) : k < t.1.length), blt (by omega : k < a.length), Bool.and_true]

theorem sub_defined (hr : n ≤ r.length) (ha : n ≤ a.length) :
    asif_m64_sub_defined r a n = true := by
  refine loopD_true (fun t : List W64 × W64 => t.1.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  simp only [blt (h ▸ (by omega) : k < t.1.length), blt (by omega : k < a.length), Bool.and_true]

/-- For every number of bits. -/
theorem shr_defined (s : W) (hr : n ≤ r.length) (hn : n < 2^63) :
    asif_m64_shr_defined r n s = true := by
  unfold asif_m64_shr_defined
  dsimp only
  have qv : (udiv s 64#32).toNat = s.toNat / 64 := by rw [udiv, BitVec.toNat_udiv]; rfl
  have bv : (urem s 64#32).toNat = s.toNat % 64 := by rw [urem, BitVec.toNat_umod]; rfl
  have lt := s.isLt
  generalize (udiv s 64#32).toNat = q at *
  generalize urem s 64#32 = c at *
  refine loopD_true (fun t : List W64 => t.length = r.length) rfl
    fun k hk t h => ⟨?_, by simpa using h⟩
  have at_index : ∀ i, cond (Nat.blt i n) (Nat.blt i t.length) true = true := by
    intro i
    cases e : Nat.blt i n
    · rfl
    · exact blt (by have := Nat.blt_eq.mp e; omega)
  have shifts :
      cond (c == 0#32) true (Nat.blt c.toNat 64 && Nat.blt (64#32 - c).toNat 64) = true := by
    cases e : c == 0#32
    · have ne : c.toNat ≠ 0 := fun h => by
        rw [show c = 0#32 from BitVec.eq_of_toNat_eq h] at e
        cases e
      have sv : (64#32 - c).toNat = 64 - c.toNat := by
        rw [BitVec.toNat_sub, show (64#32).toNat = 64 from rfl]
        omega
      rw [sv]
      simp only [blt (by omega : c.toNat < 64), blt (by omega : 64 - c.toNat < 64), Bool.and_true,
        Bool.cond_false]
    · rfl
  simp only [size (by omega : k + q < 2^64), size (by omega : k + q + 1 < 2^64), Bool.true_and,
    at_index, shifts, blt (h ▸ (by omega) : k < t.length)]

theorem mul_defined (hr : 2 * n ≤ r.length) (ha : n ≤ a.length) (hb : n ≤ b.length)
    (hn : 2 * n < 2^64) : asif_m64_mul_defined r a b n = true := by
  unfold asif_m64_mul_defined
  simp only [Bool.and_eq_true, and_assoc]
  refine ⟨size hn, loopD_true (fun t : List W64 => t.length = r.length) rfl
    fun k hk t h => ⟨blt (by omega), by simpa using h⟩, ?_⟩
  refine loopD_true (fun t : List W64 => t.length = r.length) (by simp)
    fun k hk t h => ⟨?_, by simpa using h⟩
  simp only [Bool.and_eq_true]
  refine ⟨loopD_true (fun t : List W64 × W64 => t.1.length = r.length) h
    fun j hj t h => ⟨?_, by simpa using h⟩, size (by omega), blt (by simp; omega)⟩
  simp only [blt (by omega : k < a.length), blt (by omega : j < b.length),
    size (by omega : k + j < 2^64), blt (h ▸ (by omega) : k + j < t.1.length), Bool.and_true]

/-! ## Tactics

`defined` proves the conditions of a function that calls others: it splits the goal, finds lengths
with `simp` and compares sizes with `omega`. For the condition of a call it takes the lemma about
that function, whose hypotheses it proves in the same way. What it cannot prove, such as a loop,
remains. A module that proves the conditions of new functions names its lemmas with `macro_rules`,
as below. -/

/-- Apply the lemma about the called function, and leave its hypotheses. -/
syntax "defined_call" : tactic
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine copy_defined ?_ ?_)
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine mul_limb_defined _ ?_)
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine div_limb_defined ?_ ?_)
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine div_size_defined ?_ ?_ ?_)
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine add_defined ?_ ?_)
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine sub_defined ?_ ?_)
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine shr_defined _ ?_ ?_)
macro_rules | `(tactic| defined_call) => `(tactic| with_reducible refine mul_defined ?_ ?_ ?_ ?_)

/-- A comparison of lengths and sizes. -/
macro "defined_size" : tactic =>
  `(tactic| first | assumption | omega | (simp [*]; done) | (simp [*]; omega))

/-- Prove what follows from lengths, sizes and the lemmas about the called functions. -/
macro "defined" : tactic => `(tactic|
  (try simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
     inSize_iff]
   repeat' with_reducible apply And.intro
   all_goals try first | defined_size | (defined_call <;> defined_size)))

end AsIf.Math64.Defined
