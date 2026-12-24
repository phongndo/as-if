import AsIf.TPU.HLO.Sem
import AsIf.Math64.C

/-!
The rules that `Lift.lean` puts together.

The first part has one rule for each kind of line of a text: from the results of the rest of the text
to those of the text. The second part writes 128-bit words as pairs, options as a flag and a value,
and the operations of C as those of the text.
-/

namespace AsIf.TPU.HLO

open AsIf.Math64

/-! ## Lines of a text -/

section
variable {E : Free} {I : Calls} {a : List Val} {vs st : List (Nat × List Val)}

theorem run_ret {l : List Ref} {t : List Ty} {v : List Val} (h : Env.all ⟨a, vs, st⟩ l = some v)
    (ht : typed v t = true) : (Block.ret l t).run E I ⟨a, vs, st⟩ = some v := by
  simp only [Block.run, h, ht, Bool.cond_true]

theorem run_op {n : Nat} {o : Op} {k : Block} {v : Val} {R : Option (List Val)}
    (h : o.eval E ⟨a, vs, st⟩ = some v) (r : k.run E I ⟨a, (n, [v]) :: vs, st⟩ = R) :
    (Block.op n o k).run E I ⟨a, vs, st⟩ = R := by
  simp only [Block.run, h]
  exact r

theorem run_call {n m g : Nat} {l : List Ref} {t u : List Ty} {k : Block} {x v : List Val}
    {R : Option (List Val)} (h : Env.all ⟨a, vs, st⟩ l = some x) (ht : typed x t = true)
    (c : I g x = some v) (hu : (typed v u && Nat.beq v.length m) = true)
    (r : k.run E I ⟨a, (n, v) :: vs, st⟩ = R) :
    (Block.call n m g l t u k).run E I ⟨a, vs, st⟩ = R := by
  simp only [Block.run, h, ht, c, hu, Bool.cond_true]
  exact r

theorem run_loop {n m : Nat} {l : List Ref} {t : List Ty} {c s k : Block} {x v : List Val}
    {R : Option (List Val)} (h : Env.all ⟨a, vs, st⟩ l = some x)
    (ht : (typed x t && Nat.beq x.length m) = true)
    (i : iterate (fun v => c.run E I ⟨a, vs, (n, v) :: st⟩) (fun v => s.run E I ⟨a, vs, (n, v) :: st⟩)
      fuel x = some v) (hv : typed v t = true) (r : k.run E I ⟨a, (n, v) :: vs, st⟩ = R) :
    (Block.loop n m l t c s k).run E I ⟨a, vs, st⟩ = R := by
  simp only [Block.run, h, ht, Bool.cond_true]
  unfold Env.enter Env.set
  dsimp only
  rw [i]
  simp only [hv, Bool.cond_true]
  exact r

theorem func_run {f : Func} {v : List Val} (ha : typed a f.args = true)
    (h : f.body.run E I ⟨a, [], []⟩ = some v) (hv : typed v f.res = true) :
    f.run E I a = some v := by
  simp only [Func.run, ha, h, hv, Bool.cond_true]

end

/-! ## The functions of a module -/

theorem meaning_first {E : Free} {c : Func} {l : List Func} {n : Nat} {a : List Val}
    {r : Option (List Val)} (h : Nat.beq n c.name = true) (p : c.run E (meaning E l) a = r) :
    meaning E (c :: l) n a = r := by
  rw [meaning, h, Bool.cond_true, p]

/-- The first `d` functions have other names. -/
theorem meaning_later {E : Free} {n : Nat} {a : List Val} {r : Option (List Val)} :
    ∀ (d : Nat) (l : List Func) (_ : ((l.take d).all fun c => !Nat.beq n c.name) = true)
      (_ : meaning E (l.drop d) n a = r), meaning E l n a = r
  | 0, _, _, p => p
  | _+1, [], _, p => p
  | d+1, c :: l, h, p => by
    rw [List.take_succ_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [meaning, h.1, Bool.cond_false]
    exact meaning_later d l h.2 p

theorem read_first {t : List Nat} {c : Func} {ts : List (List Nat)} {l : List Func}
    {r : Option (List Func)} (h : function t = some c) (p : readAll ts (c :: l) = r) :
    readAll (t :: ts) l = r := by
  rw [readAll, h]
  exact p

theorem run_module {E : Free} {M : Module} {l : List Func} {n : Nat} {a : List Val}
    {r : Option (List Val)} (h : headKnown M.head = true) (p : readAll M.functions [] = some l)
    (q : meaning E l n a = r) : run E M n a = r := by
  rw [run, h, Bool.cond_true, p]
  exact q

/-! ## Loops with a counter -/

theorem iterate_from {go step : List Val → Option (List Val)} {σ : Type} {W : Nat → σ → List Val}
    {f : Nat → σ → σ} {N : Nat} (hN : N < 2^31)
    (hgo : ∀ k s, k ≤ N → go (W k s) = some [.test (BitVec.slt (BitVec.ofNat 32 k) (BitVec.ofNat 32 N))])
    (hstep : ∀ k s, k < N → step (W k s) = some (W (k+1) (f k s))) (s : σ) (m : Nat) :
    ∀ j k, j + k = N → iterate go step (j + 1 + m) (W k (loop f k s)) = some (W N (loop f N s)) := by
  have lt (k : Nat) (h : k ≤ N) :
      BitVec.slt (BitVec.ofNat 32 k) (BitVec.ofNat 32 N) = decide (k < N) := by
    have e (x : Nat) (h : x < 2^31) : (BitVec.ofNat 32 x).toInt = x := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    rw [BitVec.slt, e k (by omega), e N hN]
    simp
  intro j
  induction j with
  | zero =>
    intro k h
    obtain rfl : k = N := by omega
    rw [show 0 + 1 + m = m + 1 by omega, iterate, hgo k _ (Nat.le_refl _), lt k (Nat.le_refl _),
      decide_eq_false (Nat.lt_irrefl k)]
  | succ j ih =>
    intro k h
    rw [show j + 1 + 1 + m = (j + 1 + m) + 1 by omega, iterate, hgo k _ (by omega), lt k (by omega),
      decide_eq_true (by omega)]
    dsimp only
    rw [hstep k _ (by omega)]
    exact ih (k+1) (by omega)

theorem iterate_fuel {go step : List Val → Option (List Val)} {σ : Type} {W : Nat → σ → List Val}
    {f : Nat → σ → σ} {N : Nat} (hN : N < 2^31)
    (hgo : ∀ k s, k ≤ N → go (W k s) = some [.test (BitVec.slt (BitVec.ofNat 32 k) (BitVec.ofNat 32 N))])
    (hstep : ∀ k s, k < N → step (W k s) = some (W (k+1) (f k s))) (s : σ) :
    iterate go step fuel (W 0 s) = some (W N (loop f N s)) := by
  have := iterate_from hN hgo hstep s (fuel - (N + 1)) N 0 rfl
  rw [show N + 1 + (fuel - (N + 1)) = fuel by unfold fuel; omega] at this
  exact this

/-- `N` steps of a loop whose state is a counter and the words `W s`. -/
theorem count_loop {go step : List Val → Option (List Val)} {σ : Type} {W : σ → List Val}
    {f : Nat → σ → σ} {N : Nat} (hN : Nat.blt N (2^31) = true)
    (hgo : ∀ x s, go (.count x :: W s) = some [.test (BitVec.slt x (BitVec.ofNat 32 N))])
    (hstep : ∀ k s, step (.count (BitVec.ofNat 32 k) :: W s) =
      some (.count (BitVec.ofNat 32 k + 1#32) :: W (f k s))) (s : σ) :
    iterate go step fuel (.count 0#32 :: W s) =
      some (.count (BitVec.ofNat 32 N) :: W (loop f N s)) :=
  iterate_fuel (W := fun k s => .count (BitVec.ofNat 32 k) :: W s) (Nat.blt_eq.mp hN)
    (fun _ s _ => hgo _ s) (fun k s _ => by rw [hstep, ← BitVec.ofNat_add]) s

/-- The same with a second counter, one for each lane. -/
theorem lane_loop {go step : List Val → Option (List Val)} {σ : Type} {W : σ → List Val}
    {f : Nat → σ → σ} {N : Nat} (hN : Nat.blt N (2^31) = true)
    (hgo : ∀ x y s, go (.count x :: .w y :: W s) = some [.test (BitVec.slt x (BitVec.ofNat 32 N))])
    (hstep : ∀ k s, step (.count (BitVec.ofNat 32 k) :: .w (BitVec.ofNat 32 k) :: W s) =
      some (.count (BitVec.ofNat 32 k + 1#32) :: .w (BitVec.ofNat 32 k + 1#32) :: W (f k s)))
    (s : σ) :
    iterate go step fuel (.count 0#32 :: .w 0#32 :: W s) =
      some (.count (BitVec.ofNat 32 N) :: .w (BitVec.ofNat 32 N) :: W (loop f N s)) :=
  iterate_fuel (W := fun k s => .count (BitVec.ofNat 32 k) :: .w (BitVec.ofNat 32 k) :: W s)
    (Nat.blt_eq.mp hN) (fun _ s _ => hgo _ _ s) (fun k s _ => by rw [hstep, ← BitVec.ofNat_add]) s

/-! ## What the text excludes -/

/-- A division by a divisor that was replaced if it is 0. -/
theorem guarded {n : Nat} {α : Type} (y : BitVec n) (h : (1#n == 0#n) = false) (q r : α) :
    cond (cond (y == 0#n) 1#n y == 0#n) q r = r := by
  cases e : y == 0#n
  · rw [Bool.cond_false, e, Bool.cond_false]
  · rw [Bool.cond_true, h, Bool.cond_false]

/-- An element of a table of `n`-bit numbers, or 0. -/
def tab (n : Nat) (l : List Nat) (i : Nat) : BitVec n := BitVec.ofNat n (l.getD i 0)

/-- An index is compared with the length of the table, and 0 is taken outside. -/
theorem element_inside {n : Nat} {E : Free} {l : List Nat} {i m : Nat} {c : Bool}
    (hl : Nat.beq l.length m = true) (hc : c = decide (i < m)) :
    cond c (element E n l i) 0#n = tab n l i := by
  obtain rfl := Nat.eq_of_beq_eq_true hl
  rw [hc]
  unfold element tab
  by_cases h : i < l.length
  · rw [decide_eq_true h, Bool.cond_true, List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]
    rfl
  · rw [decide_eq_false h, Bool.cond_false, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.not_lt.mp h)]
    rfl

theorem inside_word {w : Nat} {l : List Nat} {n : Nat} {E : Free} {i : BitVec w} {m : Nat}
    (hl : (Nat.beq l.length m && Nat.blt m (2^w)) = true) :
    cond (BitVec.ult i (BitVec.ofNat w m)) (element E n l i.toNat) 0#n = tab n l i.toNat := by
  rw [Bool.and_eq_true, Nat.blt_eq] at hl
  refine element_inside hl.1 ?_
  rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl.2]

/-! ## 128-bit words as pairs, high word first -/

/-- The 128-bit word of two halves. -/
def pair (h l : BitVec 64) : BitVec 128 := h ++ l

theorem pair_toNat (h l : BitVec 64) : (pair h l).toNat = h.toNat * 2^64 + l.toNat := by
  unfold pair
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt l.isLt h.toNat).symm

theorem pair_bit (h l : BitVec 64) (i : Nat) :
    (pair h l).getLsbD i = cond (decide (i < 64)) (l.getLsbD i) (h.getLsbD (i - 64)) := by
  unfold pair
  rw [BitVec.getLsbD_append]
  by_cases c : i < 64 <;> simp [c]

theorem pair_const (n : Nat) :
    BitVec.ofNat 128 n = pair (BitVec.ofNat 64 (n / 2^64)) (BitVec.ofNat 64 n) := by
  apply BitVec.eq_of_toNat_eq
  rw [pair_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem wide_pair (x : BitVec 64) : BitVec.setWidth 128 x = pair 0#64 x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [pair_toNat, BitVec.toNat_setWidth, show (0#64).toNat = 0 from rfl]
  omega

theorem wide_pair32 (x : BitVec 32) :
    BitVec.setWidth 128 x = pair 0#64 (BitVec.setWidth 64 x) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [pair_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, show (0#64).toNat = 0 from rfl]
  omega

theorem low_pair (h l : BitVec 64) : BitVec.setWidth 64 (pair h l) = l := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt
  rw [BitVec.toNat_setWidth, pair_toNat]
  omega

theorem low_pair32 (h l : BitVec 64) : BitVec.setWidth 32 (pair h l) = BitVec.setWidth 32 l := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, pair_toNat]
  omega

theorem pair_inj {h l h' l' : BitVec 64} : pair h l = pair h' l' ↔ h = h' ∧ l = l' := by
  constructor
  · intro e
    have e := congrArg BitVec.toNat e
    rw [pair_toNat, pair_toNat] at e
    have := l.isLt
    have := l'.isLt
    exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem pair_and (h l h' l' : BitVec 64) :
    pair h l &&& pair h' l' = pair (h &&& h') (l &&& l') := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, pair_bit]
  cases decide (i < 64) <;> rfl

theorem pair_or (h l h' l' : BitVec 64) :
    pair h l ||| pair h' l' = pair (h ||| h') (l ||| l') := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, pair_bit]
  cases decide (i < 64) <;> rfl

theorem pair_xor (h l h' l' : BitVec 64) :
    pair h l ^^^ pair h' l' = pair (h ^^^ h') (l ^^^ l') := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, pair_bit]
  cases decide (i < 64) <;> rfl

theorem pair_beq (h l h' l' : BitVec 64) :
    (pair h l == pair h' l') = (h == h' && l == l') := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, pair_inj]

theorem pair_bne (h l h' l' : BitVec 64) :
    (pair h l != pair h' l') = !(h == h' && l == l') := by
  rw [bne, pair_beq]

theorem pair_cond (c : Bool) (h l h' l' : BitVec 64) :
    cond c (pair h l) (pair h' l') = pair (cond c h h') (cond c l l') := by cases c <;> rfl

theorem pair_ule (x y : BitVec 128) : BitVec.ule x y = !BitVec.ult y x := by
  rw [BitVec.ule_eq_decide, BitVec.ult_eq_decide, ← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt.symm

/-- Shifts by a number below 64, by 64 and by more. -/
theorem pair_shl (h l : BitVec 64) {n : Nat} (n0 : Nat.blt 0 n = true) (n1 : Nat.blt n 64 = true) :
    pair h l <<< n = pair (h <<< n ||| l >>> (64 - n)) (l <<< n) := by
  rw [Nat.blt_eq] at n0 n1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, pair_bit]
  by_cases a : i < n
  · simp [a, show i < 64 by omega]
  by_cases b : i < 64
  · simp [a, b, hi, show i - n < 64 by omega]
  · by_cases c : i - n < 64
    · simp [a, b, c, hi, show i - 64 < 64 by omega, show i - 64 < n by omega,
        show 64 - n + (i - 64) = i - n by omega]
    · simp [a, b, c, hi, show i - 64 < 64 by omega, show ¬ i - 64 < n by omega,
        show i - 64 - n = i - n - 64 by omega, BitVec.getLsbD_of_ge l (64 - n + (i - 64)) (by omega)]

theorem pair_shl64 (h l : BitVec 64) : pair h l <<< 64 = pair l 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt
  rw [BitVec.toNat_shiftLeft, pair_toNat, pair_toNat, Nat.shiftLeft_eq,
    show (0#64).toNat = 0 from rfl]
  omega

theorem pair_shl_far (h l : BitVec 64) {n : Nat} (n1 : Nat.blt 64 n = true) :
    pair h l <<< n = pair (l <<< (n - 64)) 0#64 := by
  rw [Nat.blt_eq] at n1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, pair_bit]
  by_cases a : i < n
  · by_cases b : i < 64
    · simp [a, b]
    · simp [a, b, show i - 64 < n - 64 by omega]
  · simp [a, hi, show ¬ i < 64 by omega, show i - 64 < 64 by omega,
      show ¬ i - 64 < n - 64 by omega, show i - n < 64 by omega,
      show i - 64 - (n - 64) = i - n by omega]

theorem pair_shr (h l : BitVec 64) {n : Nat} (n0 : Nat.blt 0 n = true) (n1 : Nat.blt n 64 = true) :
    pair h l >>> n = pair (h >>> n) (l >>> n ||| h <<< (64 - n)) := by
  rw [Nat.blt_eq] at n0 n1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, pair_bit]
  by_cases a : n + i < 64
  · simp [a, show i < 64 by omega, show i < 64 - n by omega]
  by_cases b : i < 64
  · simp [a, b, show ¬ i < 64 - n by omega, BitVec.getLsbD_of_ge l (n + i) (by omega),
      show n + i - 64 = i - (64 - n) by omega]
  · simp [a, b, show n + i - 64 = n + (i - 64) by omega]

theorem pair_shr64 (h l : BitVec 64) : pair h l >>> 64 = pair 0#64 h := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt
  rw [BitVec.toNat_ushiftRight, pair_toNat, pair_toNat, Nat.shiftRight_eq_div_pow,
    show (0#64).toNat = 0 from rfl]
  omega

theorem pair_shr_far (h l : BitVec 64) {n : Nat} (n1 : Nat.blt 64 n = true) :
    pair h l >>> n = pair 0#64 (h >>> (n - 64)) := by
  rw [Nat.blt_eq] at n1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, pair_bit]
  by_cases b : i < 64
  · simp [b, show ¬ n + i < 64 by omega, show n + i - 64 = n - 64 + i by omega]
  · simp [b, show ¬ n + i < 64 by omega, BitVec.getLsbD_of_ge h (n + i - 64) (by omega)]

theorem pair_shift0 (x : BitVec 128) : x <<< 0 = x ∧ x >>> 0 = x := by simp

/-! ## Options as a flag and a value -/

/-- The option with the flag `b` and the value `v`, which counts only if `b` is set. -/
def opt {α : Type} (b : Bool) (v : α) : Option α := cond b (some v) none

theorem some_opt {α : Type} (v : α) : some v = opt true v := rfl

theorem opt_cond {α : Type} (c a b : Bool) (v w : α) :
    cond c (opt a v) (opt b w) = opt (cond c a b) (cond c v w) := by cases c <;> rfl

theorem opt_none {α : Type} (c a : Bool) (v : α) :
    cond c (opt a v) none = opt (cond c a false) v := by cases c <;> rfl

theorem none_opt {α : Type} (c b : Bool) (v : α) :
    cond c none (opt b v) = opt (cond c false b) v := by cases c <;> rfl

theorem opt_elim {α : Type} {β : Sort _} (b : Bool) (v : α) (n : β) (s : α → β) :
    Option.casesOn (motive := fun _ => β) (opt b v) n s = cond b (s v) n := by cases b <;> rfl

/-! ## Operations of C -/

theorem toNat_wide (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  have := x.isLt
  rw [BitVec.toNat_setWidth]
  omega

private theorem or_one_log2 (n : Nat) : (n ||| 1).log2 = n.log2 := by
  by_cases h : n = 0
  · subst h; decide
  · have o : n ||| 1 ≠ 0 := by
      have := Nat.right_le_or (n := n) (m := 1)
      omega
    have ne := Nat.log2_self_le h
    have lt := Nat.lt_log2_self (n := n)
    have hd : (n ||| 1) / 2 = n / 2 := by rw [Nat.or_div_two]; simp
    apply (Nat.log2_eq_iff o).mpr
    have le := Nat.left_le_or (n := n) (m := 1)
    refine ⟨by omega, ?_⟩
    have : 2^(n.log2 + 1) = 2 * 2^n.log2 := Nat.pow_succ'
    omega

theorem zeros_or {n : Nat} (x : BitVec n) (h : (1#n).toNat = 1) :
    zeros (x ||| 1#n) = BitVec.ofNat n (n - 1 - x.toNat.log2) := by
  have ne : (x ||| 1#n == 0#n) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_or, h, BitVec.toNat_ofNat, Nat.zero_mod] at e
    have := Nat.right_le_or (n := x.toNat) (m := 1)
    omega
  unfold zeros
  rw [ne, Bool.cond_false, BitVec.toNat_or, h, or_one_log2]

theorem clz_zeros (x : BitVec 32) : MathCore.clz x = zeros (x ||| 1#32) :=
  (zeros_or x rfl).symm

theorem clzll_zeros (x : BitVec 64) : clzll x = BitVec.setWidth 32 (zeros (x ||| 1#64)) := by
  rw [zeros_or x rfl]
  unfold clzll
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem udiv_cond {w : Nat} (x y : BitVec w) :
    udiv x y = cond (y == 0#w) 0#w (x / cond (y == 0#w) 1#w y) := by
  unfold udiv
  cases h : y == 0#w
  · rfl
  · rw [beq_iff_eq] at h
    rw [h]
    simp

theorem urem_cond {w : Nat} (x y : BitVec w) :
    urem x y = cond (y == 0#w) x (x % cond (y == 0#w) 1#w y) := by
  unfold urem
  cases h : y == 0#w
  · rfl
  · rw [beq_iff_eq] at h
    rw [h]
    simp

theorem dneg_xor (x : BitVec 64) : dneg x = x ^^^ 0x8000000000000000#64 := rfl
theorem dabs_and (x : BitVec 64) : dabs x = x &&& 0x7fffffffffffffff#64 := rfl
theorem fneg_xor (x : BitVec 32) : fneg x = x ^^^ 0x80000000#32 := rfl
theorem fabsf_and (x : BitVec 32) : fabsf x = x &&& 0x7fffffff#32 := rfl
theorem bit_cond (b : Bool) : bit b = cond b 1#32 0#32 := rfl

/-- An element of a table that is written as numbers. -/
theorem get_tab {n m : Nat} {t : List (BitVec n)} {l : List Nat} (i : BitVec m)
    (h : t = l.map (BitVec.ofNat n))   : Math64.get t i = tab n l i.toNat := by
  subst h
  unfold Math64.get tab
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i.toNat]? <;> rfl

theorem cond_same {α : Type} (c : Bool) (a : α) : cond c a a = a := by cases c <;> rfl

theorem cond_app {α β : Type} (c : Bool) (f g : α → β) (a b : α) :
    cond c (f a) (g b) = (cond c f g) (cond c a b) := by cases c <;> rfl

/-- The divisor that is used is not 0. -/
theorem guard_false {w : Nat} (y z : BitVec w) (h : (z == 0#w) = false) :
    (cond (y == 0#w) z y == 0#w) = false := by
  cases e : y == 0#w
  · rw [Bool.cond_false, e]
  · rw [Bool.cond_true, h]

theorem neg_sub {w : Nat} (x : BitVec w) : -x = 0#w - x := BitVec.zero_sub x |>.symm

theorem ofNat_toNat' {w v : Nat} (x : BitVec v) : BitVec.ofNat w x.toNat = BitVec.setWidth w x :=
  BitVec.ofNat_toNat w x

theorem setWidth_same {w : Nat} (x : BitVec w) : BitVec.setWidth w x = x := BitVec.setWidth_eq x

theorem not_pair (h l : BitVec 64) : ~~~(pair h l) = pair (~~~h) (~~~l) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, pair_bit]
  by_cases c : i < 64 <;> simp [c, hi]
  omega

/-! ## Loops with another state -/

/-- A loop does the same on an encoding `d` of its state. -/
theorem loop_decode {σ τ : Type} (d : τ → σ) {F : Nat → σ → σ} {G : Nat → τ → τ} (n : Nat)
    (h : ∀ k, k < n → ∀ t, F k (d t) = d (G k t)) (t : τ) : loop F n (d t) = d (loop G n t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop, loop, ih (fun k l => h k (Nat.lt_succ_of_lt l)), h n (Nat.lt_succ_self n)]

end AsIf.TPU.HLO
