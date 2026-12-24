import AsIf.MathCore.Source
import AsIf.Machine.Math32.Float

/-!
The two loops of `asif_e1e_gt_df`, for its machine code on both CPUs. The function evaluates a
continued fraction from level `n` up to level 17 with floats, and from there to level 1 with pairs.
`Tail x k c` says that the first loop is at level `k` with the value `c`, and `Main x k cf` says it
of the second loop.
-/

namespace AsIf.Machine.Math32.E1e

open AsIf.MathCore

/-- The number of levels. -/
def count (x : W) : W :=
  cond (fle 0x41800000#32 x) 10#32 <| cond (fle 0x40c00000#32 x) 18#32 <|
    cond (fle 0x40200000#32 x) 32#32 52#32

def tail (x k c : W) : W :=
  fdiv (fmul (ofInt k) (ofInt k)) (fsub (fadd x (ofInt (2#32 * k + 1#32))) c)

def step (x k : W) (cf : DF) : DF :=
  asif_df_div ⟨ofInt (k * k), 0#32⟩
    (asif_df_add (asif_df_2sum x (ofInt (2#32 * k + 1#32))) ⟨fneg cf.hi, fneg cf.lo⟩)

def last (x : W) (cf : DF) : DF :=
  asif_df_div ⟨0x3f800000#32, 0#32⟩
    (asif_df_add (asif_df_2sum x 0x3f800000#32) ⟨fneg cf.hi, fneg cf.lo⟩)

def tails (x n : W) (i : Nat) : W := loop (fun k c => tail x (n - BitVec.ofNat 32 k) c) i 0#32
def steps' (x t c : W) (i : Nat) : DF :=
  loop (fun k cf => step x (t - BitVec.ofNat 32 k) cf) i ⟨c, 0#32⟩

theorem source {x n t : W} (hn : count x = n) (ht : cond (BitVec.slt n 16#32) n 16#32 = t) :
    asif_e1e_gt_df x = last x (steps' x t (tails x n (stepsTo 17#32 n)) (stepsTo 1#32 t)) := by
  subst hn ht; rfl

def Tail (x k c : W) : Prop :=
  ∃ n i : Nat, (n = 18 ∨ n = 32 ∨ n = 52) ∧ count x = BitVec.ofNat 32 n ∧ i + k.toNat = n ∧
    17 ≤ k.toNat ∧ c = tails x (BitVec.ofNat 32 n) i

def Main (x k : W) (cf : DF) : Prop :=
  ∃ n t : W, ∃ i : Nat, count x = n ∧ cond (BitVec.slt n 16#32) n 16#32 = t ∧
    (t = 10#32 ∨ t = 16#32) ∧ i + k.toNat = t.toNat ∧ 1 ≤ k.toNat ∧
    cf = steps' x t (tails x n (stepsTo 17#32 n)) i

theorem level {n i : Nat} {k : W} (h : i + k.toNat = n) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 i = k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem pred {k : W} (h : 1 ≤ k.toNat) : (k - 1#32).toNat = k.toNat - 1 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := k.isLt
  omega

variable {x k c : W} {cf : DF}

theorem Tail.start {n : W} (e : count x = n) (h : n = 18#32 ∨ n = 32#32 ∨ n = 52#32) :
    Tail x n 0#32 := by
  rcases h with rfl | rfl | rfl
  · exact ⟨18, 0, .inl rfl, e, rfl, by decide, rfl⟩
  · exact ⟨32, 0, .inr (.inl rfl), e, rfl, by decide, rfl⟩
  · exact ⟨52, 0, .inr (.inr rfl), e, rfl, by decide, rfl⟩

theorem Tail.le (h : Tail x k c) : 17 ≤ k.toNat ∧ k.toNat ≤ 52 := by
  obtain ⟨n, i, hn, _, e, l, _⟩ := h
  omega

theorem Tail.next (h : Tail x k c) (g : 18 ≤ k.toNat) : Tail x (k - 1#32) (tail x k c) := by
  obtain ⟨n, i, hn, hc, e, l, rfl⟩ := h
  refine ⟨n, i+1, hn, hc, ?_, ?_, ?_⟩
  · rw [pred (by omega)]; omega
  · rw [pred (by omega)]; omega
  · show _ = tail x (BitVec.ofNat 32 n - BitVec.ofNat 32 i) _
    rw [level e]
    rfl

theorem Tail.done (h : Tail x k c) (g : k.toNat < 18) : Main x 16#32 ⟨tail x k c, 0#32⟩ := by
  obtain ⟨n, i, hn, hc, e, l, rfl⟩ := h
  refine ⟨_, 16#32, 0, hc, ?_, .inr rfl, rfl, by decide, ?_⟩
  · rcases hn with rfl | rfl | rfl <;> decide
  · have s : stepsTo 17#32 (BitVec.ofNat 32 n) = i+1 := by
      rcases hn with rfl | rfl | rfl
      · exact (show stepsTo 17#32 (BitVec.ofNat 32 18) = 2 by decide).trans (by omega)
      · exact (show stepsTo 17#32 (BitVec.ofNat 32 32) = 16 by decide).trans (by omega)
      · exact (show stepsTo 17#32 (BitVec.ofNat 32 52) = 36 by decide).trans (by omega)
    rw [s]
    show _ = DF.mk (tail x (BitVec.ofNat 32 n - BitVec.ofNat 32 i) _) _
    rw [level e]
    rfl

theorem Main.start (h : fle 0x41800000#32 x = true) : Main x 10#32 ⟨0#32, 0#32⟩ :=
  ⟨10#32, 10#32, 0, by rw [count, h]; rfl, by decide, .inl rfl, rfl, by decide,
    by rw [show stepsTo 17#32 10#32 = 0 by decide]; rfl⟩

theorem Main.le (h : Main x k cf) : 1 ≤ k.toNat ∧ k.toNat ≤ 16 := by
  obtain ⟨n, t, i, _, _, ht, e, l, _⟩ := h
  have : t.toNat ≤ 16 := by rcases ht with rfl | rfl <;> decide
  omega

theorem Main.next (h : Main x k cf) (g : 2 ≤ k.toNat) : Main x (k - 1#32) (step x k cf) := by
  obtain ⟨n, t, i, hn, ht, tt, e, l, rfl⟩ := h
  refine ⟨n, t, i+1, hn, ht, tt, ?_, ?_, ?_⟩
  · rw [pred l]; omega
  · rw [pred l]; omega
  · show _ = step x (t - BitVec.ofNat 32 i) _
    have := level e
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [this]
    rfl

theorem Main.done (h : Main x k cf) (g : k.toNat < 2) :
    asif_e1e_gt_df x = last x (step x k cf) := by
  obtain ⟨n, t, i, hn, ht, tt, e, l, rfl⟩ := h
  have s : stepsTo 1#32 t = i+1 := by
    rcases tt with rfl | rfl
    · exact (show stepsTo 1#32 10#32 = 10 by decide).trans
        (by have : (10#32 : W).toNat = 10 := rfl; omega)
    · exact (show stepsTo 1#32 16#32 = 16 by decide).trans
        (by have : (16#32 : W).toNat = 16 := rfl; omega)
  rw [source hn ht, s]
  show last x (step x (t - BitVec.ofNat 32 i) _) = _
  have := level e
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [this]
  rfl

/-! The numbers in the registers -/

theorem twice (k : W) : k <<< 1 + 1#32 = 2#32 * k + 1#32 := by
  congr 1

theorem twice_pred (k : W) : 2#32 * k + 1#32 - 2#32 = 2#32 * (k - 1#32) + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem two_yes {k : W} (h : (k == 0#32 || k == 1#32) = true) : k.toNat < 2 := by
  rcases Bool.or_eq_true .. |>.mp h with h | h <;> rw [eq_of_beq h] <;> decide

theorem two_no {k : W} (h : (k == 0#32 || k == 1#32) = false) : 2 ≤ k.toNat := by
  obtain ⟨h0, h1⟩ := Bool.or_eq_false_iff.mp h
  have h0 := BitVec.toNat_ne.mp (ne_of_beq_false h0)
  have h1 := BitVec.toNat_ne.mp (ne_of_beq_false h1)
  simp only [BitVec.toNat_ofNat] at h0 h1
  omega

theorem two_yes' {k : W} (h : (!k == 0#32 && !k == 1#32) = false) : k.toNat < 2 :=
  two_yes (by rw [← Bool.not_or] at h; exact Bool.not_eq_false' .. |>.mp h)

theorem two_no' {k : W} (h : (!k == 0#32 && !k == 1#32) = true) : 2 ≤ k.toNat :=
  two_no (by rw [← Bool.not_or] at h; exact Bool.not_eq_true' .. |>.mp h)

/-- The sum with its error as the code writes it. -/
theorem sum_eq (x p : W) : DF.mk (fadd x p) (fadd (fsub p (fsub (fadd x p) x))
    (fsub x (fsub (fadd x p) (fsub (fadd x p) x)))) = asif_df_2sum x p := by
  rw [fadd_comm (a := fsub p _)]; rfl

/-- A number below `2^31` is the same as a signed and as an unsigned word. -/
theorem ofUInt_small {i : W} (h : i.toNat < 2^31) : ofUInt i = ofInt i := by
  unfold ofUInt ofInt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]

theorem unsigned {k : W} (h : k.toNat ≤ 52) : ofUInt k = ofInt k ∧
    ofUInt (2#32 * k + 1#32) = ofInt (2#32 * k + 1#32) ∧ ofUInt (k * k) = ofInt (k * k) := by
  refine ⟨ofUInt_small (by omega), ofUInt_small ?_, ofUInt_small ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  · have := Nat.mul_le_mul h h
    rw [BitVec.toNat_mul]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end AsIf.Machine.Math32.E1e
