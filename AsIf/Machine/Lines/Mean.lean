import AsIf.AArch64.LeafSpec
import AsIf.Machine.Lines.Square
import AsIf.Machine.Math32.Float
import AsIf.Machine.Math64.Exact
import AsIf.Optimizations.Striped

/-!
The mean of the squares of a row of `n` binary32 numbers, as `kernels/square_mean.h` computes it
from the sum in 32 lanes.

`mean h p n` is the number of the serial loop: the sum of the squares one after the other in
binary64, divided by `n` and rounded to binary32. `guard_mean` says that the test of
`as_if_mean_guard` accepts the sum in lanes only if it gives this number. It holds for all words in
the row, also for infinities and NaNs: with a NaN in the row the sum in lanes is a NaN, and the test
refuses it.
-/

namespace AsIf.Machine.Lines.Square

open AsIf.Math64 AsIf.Optimizations AsIf.Leaf AsIf.Machine Sym
open Format Fused Grid
open OrderDistance (Sum)
open AsIf.Machine.Math64.Exact (dadd_left_nan dadd_right_nan)

set_option exponentiation.threshold 2200

/-! ## Numbers that are not negative -/

/-- `+∞`, or a finite number that is not negative. -/
def Pos (e : Exact) : Prop := e = .infinity false ∨ ∃ v : Nat, e = .finite (↑v) false

theorem plus_sign (v : Nat) : negative (↑v) false = false := by simp [negative]

theorem Pos.add {a b : Exact} (ha : Pos a) (hb : Pos b) : Pos (a.add .nearest b) := by
  rcases ha with rfl | ⟨v, rfl⟩ <;> rcases hb with rfl | ⟨w, rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · refine .inr ⟨v + w, ?_⟩
    simp only [Exact.add, plus_sign, Bool.and_self, reduceCtorEq, ↓reduceIte, Int.natCast_add]

theorem Pos.scale {a : Exact} (ha : Pos a) (q : Nat) : Pos (a.scale q) := by
  rcases ha with rfl | ⟨v, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨v * 2^q, by simp only [Exact.scale, Int.natCast_mul]⟩

theorem read_pos {f : Format} {x : Nat} (h : x ≤ f.inf) : Pos (read f x) := by
  have l := Nat.lt_of_le_of_lt h f.room
  unfold Fused.read
  dsimp only
  rw [Nat.mod_eq_of_lt l, decide_eq_false (Nat.not_le.2 l), ite_eq_right (Nat.not_lt.2 h)]
  split
  · exact .inl rfl
  · exact .inr ⟨value f.n x, by simp only [Bool.false_eq_true, ↓reduceIte]⟩

theorem square_pos {f : Format} {x : Nat} (h : x % f.sign ≤ f.inf) :
    Pos ((read f x).mul (read f x)) := by
  unfold Fused.read
  dsimp only
  rw [ite_eq_right (Nat.not_lt.2 h)]
  split
  · exact .inl (by simp only [Exact.mul, Bool.xor_self])
  · refine .inr ⟨value f.n (x % f.sign) * value f.n (x % f.sign), ?_⟩
    simp only [Exact.mul, Bool.xor_self]
    split <;> simp only [Int.neg_mul_neg, Int.natCast_mul]

/-- The word of such a number. -/
theorem write_pos {f : Format} {w : Nat} (hw : f.inf < 2^w) {e : Exact} (h : Pos e) (n : Nat) :
    (BitVec.ofNat w (write f .nearest n e)).toNat = write f .nearest 0 e ∧
      write f .nearest 0 e ≤ f.inf := by
  have b : write f .nearest n e = write f .nearest 0 e ∧ write f .nearest 0 e ≤ f.inf := by
    rcases h with rfl | ⟨v, rfl⟩
    · exact ⟨rfl, Nat.le_refl _⟩
    · refine ⟨rfl, ?_⟩
      simp only [write, plus_sign, Format.pack, Bool.false_eq_true, ↓reduceIte]
      exact magnitude_bound ..
  rw [BitVec.toNat_ofNat, b.1]
  exact ⟨Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt b.2 hw), b.2⟩

theorem inf_room : binary64.inf < 2^64 := by decide +kernel
theorem inf_room32 : binary32.inf < 2^32 := by decide +kernel

/-! ## The operations on words -/

theorem same_add (a b : Exact) : IEEE754.addExact .rn a b = a.add .nearest b := by
  cases a <;> cases b <;> rfl

theorem same_write (f : Format) (n : Nat) (e : Exact) :
    IEEE754.writeMode f .rn n e = write f .nearest n e := by cases e <;> rfl

/-- The sum of two words that are not negative, in the terms of `OrderDistance`. -/
theorem dadd_word {a b : W64} (ha : a.toNat ≤ binary64.inf) (hb : b.toNat ≤ binary64.inf) :
    (dadd a b).toNat = IEEE754.fadd binary64 .rn 0 a.toNat b.toNat := by
  rw [dadd_eq, IEEE754.fadd, same_add, same_write]
  exact (write_pos inf_room (((read_pos ha).add (read_pos hb)).scale _) _).1

theorem f2d_of_nan {a : MathCore.W} (h : isNaN32 a = true) : f2d a = 0x7ff8000000000000#64 := by
  have r : read binary32 a.toNat = .nan := see32_nan h
  unfold f2d
  rw [r]

/-- A square is a NaN, or it is not negative. -/
theorem term_ok (x : W64) : isNaN64 (term x) = true ∨ (term x).toNat ≤ binary64.inf := by
  have e : term x = f2d (MathCore.fmul (lo x) (lo x)) := by
    show f2d (lo (up (MathCore.fmul (lo x) (lo x)))) = _
    rw [lo_up]
  rw [e]
  cases n : isNaN32 (MathCore.fmul (lo x) (lo x)) with
  | true => rw [f2d_of_nan n]; exact .inl (by decide)
  | false =>
    refine .inr ?_
    have w : ¬ 0x7f800000 < (lo x).toNat % 2^31 := of_decide_eq_false (fmul_number _ _ n).1
    have p : Pos ((read binary32 (lo x).toNat).mul (read binary32 (lo x).toNat)) :=
      square_pos (Nat.not_lt.1 w)
    have q := write_pos inf_room32 p 0x7fc00000
    have r : (MathCore.fmul (lo x) (lo x)).toNat ≤ binary32.inf := Nat.le_trans
      (Nat.le_of_eq q.1) q.2
    have s := read_pos r
    unfold f2d
    split
    · rename_i g
      rw [g] at s
      rcases s with s | ⟨_, s⟩ <;> cases s
    · have t := write_pos inf_room ((s.scale (1074 - 149)).scale 1074) 0x7ff8000000000000
      exact Nat.le_trans (Nat.le_of_eq t.1) t.2

/-! ## Sums of a list of words -/

/-- `t` adds the words of `xs` in some order, or both have a NaN. -/
def Adds (xs : List W64) (t : W64) : Prop :=
  ((∃ x ∈ xs, isNaN64 x = true) ∧ isNaN64 t = true) ∨
    ((∀ x ∈ xs, x.toNat ≤ binary64.inf) ∧ Sum binary64 (xs.map BitVec.toNat) t.toNat)

theorem Adds.join {l r : List W64} {a b : W64} (p : Adds l a) (q : Adds r b) :
    Adds (l ++ r) (dadd a b) := by
  rcases p with ⟨⟨x, m, n⟩, na⟩ | ⟨ol, sa⟩
  · exact .inl ⟨⟨x, List.mem_append_left _ m, n⟩, by rw [dadd_left_nan b na]; decide⟩
  rcases q with ⟨⟨x, m, n⟩, nb⟩ | ⟨or, sb⟩
  · exact .inl ⟨⟨x, List.mem_append_right _ m, n⟩, by rw [dadd_right_nan a nb]; decide⟩
  refine .inr ⟨fun x m => (List.mem_append.1 m).elim (ol x) (or x), ?_⟩
  rw [List.map_append, dadd_word sa.bound sb.bound]
  exact .join sa sb

/-- The reduction in lanes, on words. -/
def adding : Striped.Reduction W64 where
  zero := 0#64
  add := dadd
  valid x := isNaN64 x = true ∨ x.toNat ≤ binary64.inf
  result := Adds
  empty := .inr ⟨nofun, .empty⟩
  leaf := fun {x} h => h.imp (fun n => ⟨⟨x, List.mem_singleton.2 rfl, n⟩, n⟩)
    fun l => ⟨fun y m => by cases List.mem_singleton.1 m; exact l, .leaf l⟩
  join := Adds.join

/-- The squares of the `n` floats from the place `b` on. -/
def squares (h : Heap) (p b n : Nat) : List W64 :=
  (List.range n).map fun i => term (float h p (b + i))

variable {h : Heap} {p : Nat}

theorem squares_ok {b n : Nat} : ∀ x ∈ squares h p b n, adding.valid x := fun x m => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 m
  exact term_ok _

theorem squares_length {b n : Nat} : (squares h p b n).length = n := by
  rw [squares, List.length_map, List.length_range]

theorem squares_succ {b n : Nat} :
    squares h p b (n+1) = squares h p b n ++ [term (float h p (b+n))] := by
  rw [squares, List.range_succ, List.map_append]; rfl

theorem squares_take {b n k : Nat} (l : k ≤ n) :
    (squares h p b n).take k = squares h p b k := by
  rw [squares, ← List.map_take, List.take_range, Nat.min_eq_left l]; rfl

theorem squares_drop {b n k : Nat} :
    (squares h p b n).drop k = squares h p (b+k) (n-k) := by
  apply List.ext_getElem
  · rw [List.length_drop, squares_length, squares_length]
  · intro i _ _
    simp only [squares, List.getElem_drop, List.getElem_map, List.getElem_range, Nat.add_assoc]

theorem sum_fold {b : Nat} (s : W64) : ∀ n, sum h p s b n = (squares h p b n).foldl dadd s
  | 0 => rfl
  | n+1 => by
    rw [squares_succ, List.foldl_append, ← sum_fold s n]; rfl

/-- The serial sum. -/
theorem sum_adds {b : Nat} : ∀ n, Adds (squares h p b n) (sum h p 0#64 b n)
  | 0 => adding.empty
  | n+1 => by
    rw [squares_succ]
    exact (sum_adds n).join (adding.leaf (term_ok _))

/-! ## The sum in lanes -/

/-- Five times the halves of 32 values. -/
theorem horizontal_five {α : Type} (f : Striped.Reduction α) (v : Nat → α) :
    let half (j : Nat) (v : Nat → α) (i : Nat) := f.add (v i) (v (i+j))
    Striped.horizontal f 5 ((List.range 32).map v) =
      half 1 (half 2 (half 4 (half 8 (half 16 v)))) 0 := rfl

theorem stripe_next {k : Nat} : List.zipWith adding.add ((List.range 32).map (lanes h p k))
    (squares h p (32*k) 32) = (List.range 32).map (lanes h p (k+1)) := by
  rw [squares, List.zipWith_map, List.zipWith_self]; rfl

theorem run_lanes (n k : Nat) :
    Striped.run adding 5 ((List.range 32).map (lanes h p k)) (squares h p (32*k) n) =
      sum h p (merge (lanes h p (k + n/32))) (32*(k + n/32)) (n%32) := by
  rw [Striped.run, squares_length]
  by_cases l : 32 ≤ n
  · rw [ite_eq_left (show 2^5 ≤ n from l), show 2^5 = 32 from rfl, squares_take l, stripe_next,
      squares_drop, show 32*k + 32 = 32*(k+1) by omega, run_lanes (n-32) (k+1),
      show k + 1 + (n-32)/32 = k + n/32 by omega, show (n-32)%32 = n%32 by omega]
  · rw [ite_eq_right (show ¬ 2^5 ≤ n from l), horizontal_five, show n/32 = 0 by omega,
      show n%32 = n by omega, Nat.add_zero, sum_fold]
    rfl
termination_by n

/-- The function of `kernels/square_mean.h` is the reduction of `AsIf.Optimizations.Striped`. -/
theorem tree_run (n : Nat) : tree h p n = Striped.tree adding 5 (squares h p 0 n) := by
  have r := run_lanes (h := h) (p := p) n 0
  rw [Nat.zero_add, Nat.mul_zero] at r
  exact r.symm

theorem tree_adds (n : Nat) :
    ∃ l, (squares h p 0 n).Perm l ∧ Adds l (tree h p n) := by
  rw [tree_run]
  exact Striped.tree_correct (f := adding) 5 squares_ok

/-! ## The mean -/

/-- The mean of the squares as the serial loop has it, and `+0` for an empty row. -/
def mean (h : Heap) (p : Nat) (n : MathCore.W) : MathCore.W :=
  bif n == 0#32 then 0#32 else d2f (ddiv (sum h p 0#64 0 n.toNat) (u32d n))

/-- What the guard accepts is the mean for each sum that is near enough. -/
theorem guard_near {s t : W64} {n a : MathCore.W} (hs : s.toNat ≤ binary64.inf)
    (le : s.toNat ≤ t.toNat + (n.toNat - 1)) (ge : t.toNat ≤ s.toNat + (n.toNat - 1))
    (h : meanGuard t n = some a) : a = d2f (ddiv s (u32d n)) := by
  unfold meanGuard at h
  dsimp only at h
  cases c : (!(n == 0#32) && !BitVec.ult inf t &&
      MathCore.feq (d2f (ddiv (below t (Machine.up n - 1#64)) (u32d n)))
        (d2f (ddiv (above t (Machine.up n - 1#64)) (u32d n)))) with
  | false => rw [c] at h; exact absurd h (by simp)
  | true =>
    rw [c, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at c
    obtain ⟨⟨n0, t1⟩, e⟩ := c
    have t1 : t.toNat ≤ binary64.inf := by
      rw [BitVec.ult_eq_decide] at t1
      exact Nat.le_of_not_gt (of_decide_eq_false t1)
    have r := steps_word n0
    have nl := n.isLt
    have big : (binary64.inf : Nat) = 0x7ff0000000000000 := rfl
    have w := below_word (p := t) (r := Machine.up n - 1#64)
    have v := above_word (p := t) (r := Machine.up n - 1#64) (by omega)
    rw [r] at w v
    obtain ⟨a1, a2⟩ := mean_word (a := below t (Machine.up n - 1#64)) (by omega) n0
    obtain ⟨b1, b2⟩ := mean_word (a := above t (Machine.up n - 1#64)) (by omega) n0
    obtain ⟨s1, _⟩ := mean_word hs n0
    have same := feq_bits a2 b2 e
    have q : OrderedMean.mean (OrderedMean.count n.toNat) (t.toNat - (n.toNat - 1)) =
        OrderedMean.mean (OrderedMean.count n.toNat)
          (min (t.toNat + (n.toNat - 1)) binary64.inf) := by
      rw [← w, ← v, ← a1, ← b1, same]
    have p : 0 < n.toNat := Nat.pos_of_ne_zero fun e => n0 (BitVec.eq_of_toNat_eq e)
    obtain ⟨c1, c2, _⟩ := OrderedMean.count_exact p (by omega)
    have z := OrderedMean.endpoint c1 c2 hs le ge q
    rw [← w, ← a1, ← s1] at z
    rw [← Option.some.inj h]
    exact (BitVec.eq_of_toNat_eq z).symm

/-- **The sum in 32 lanes can stand for the serial sum if the guard accepts it**, for every row. -/
theorem guard_mean {n a : MathCore.W} (g : meanGuard (tree h p n.toNat) n = some a) :
    a = mean h p n := by
  have t1 : (tree h p n.toNat).toNat ≤ binary64.inf ∧ n ≠ 0#32 := by
    cases c : (BitVec.ult inf (tree h p n.toNat) || n == 0#32) with
    | true => rw [meanGuard_none c] at g; cases g
    | false =>
      obtain ⟨c, d⟩ := Bool.or_eq_false_iff.1 c
      rw [BitVec.ult_eq_decide] at c
      exact ⟨Nat.le_of_not_gt (of_decide_eq_false c), beq_eq_false_iff_ne.1 d⟩
  obtain ⟨l, perm, ha⟩ := tree_adds (h := h) (p := p) n.toNat
  have big : (binary64.inf : Nat) = 0x7ff0000000000000 := rfl
  rcases ha with ⟨_, bad⟩ | ⟨ok, st⟩
  · have bad : 0x7ff0000000000000 < (tree h p n.toNat).toNat % 2^63 := of_decide_eq_true bad
    omega
  rcases sum_adds (h := h) (p := p) (b := 0) n.toNat with ⟨⟨x, m, bad⟩, _⟩ | ⟨_, ss⟩
  · have fine := ok x (perm.mem_iff.1 m)
    have bad : 0x7ff0000000000000 < x.toNat % 2^63 := of_decide_eq_true bad
    omega
  have d := OrderDistance.distance ss st (perm.map _)
  rw [List.length_map, squares_length] at d
  rw [mean, beq_eq_false_iff_ne.2 t1.2, Bool.cond_false]
  exact guard_near ss.bound d.1 d.2 g

/-! ## The guard in the form of the machine code -/

/-- `t - d`, or 0 if that is below 0. -/
theorem cut_below {t d : W64} :
    Tr.sel.eval (Bi.xor.eval (Bi.ult.eval t d) 1#64) (Bi.sub.eval t d) 0#64 = below t d := by
  rw [below_code]
  show cond (bit64 (BitVec.ult t d) ^^^ 1#64 == 0#64) 0#64 (t - d) = _
  cases BitVec.ult t d <;> rfl

/-- `t + d`, or `+∞` if that is above it. -/
theorem cut_above {t d : W64} :
    Tr.sel.eval (Bi.ult.eval (Bi.add.eval t d) 0x7ff0000000000000#64) (Bi.add.eval t d)
      0x7ff0000000000000#64 = above t d := by
  show cond (bit64 (BitVec.ult (t + d) Leaf.inf) == 0#64) Leaf.inf (t + d) = _
  unfold above
  cases BitVec.ult (t + d) Leaf.inf <;> rfl

/-- A word for the sum that is at most `+∞` is the sum. -/
theorem like_small {w t : W64} (l : Tag.d.Same w t) (le : w.toNat ≤ 0x7ff0000000000000) :
    w = t := by
  rcases l with e | ⟨n, _⟩
  · exact e
  · have n : 0x7ff0000000000000 < w.toNat % 2^63 := of_decide_eq_true n
    omega

/-! ## The normalization of a row -/

theorem count_count (n : W64) : count (count n) = count n := by
  apply BitVec.eq_of_toNat_eq
  show ((((n.setWidth 32).setWidth 64).setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, count, Un.eval]
  omega

theorem lo_count (n : W64) : (lo n).toNat = (count n).toNat := by
  show _ = ((n.setWidth 32).setWidth 64).toNat
  rw [BitVec.toNat_setWidth, lo]
  omega

/-- `as_if_rms_ordered_rows(x, y, n, eps)`: `y[i] = x[i] / sqrt (mean + eps)`, in the roundings of
`factor`. The rows are one, or they do not meet. Nothing is asked of the numbers. -/
def rms (c : Call) : HCallee where
  call := { c with heap := true }
  pre
    | [x, y, n, _], h => Rows h x y (count n).toNat
    | _, _ => False
  post
    | [x, y, n, eps], h, vs, K => vs = [] ∧ Floats h y.toNat (count n).toNat
        (fun i => Bi.smul.eval (factor (up (mean h x.toNat (lo n))) eps) (float h x.toNat i)) K
    | _, _, _, _ => False

/-- The factor reads the low half of its words. -/
theorem factor_lo {m m' e e' : W64} (hm : lo m = lo m') (he : lo e = lo e') :
    factor m e = factor m' e' := by
  show Bi.sdiv.eval _ (Un.ssqrt.eval (up (MathCore.fadd (lo m) (lo e)))) =
    Bi.sdiv.eval _ (Un.ssqrt.eval (up (MathCore.fadd (lo m') (lo e'))))
  rw [hm, he]

/-- What `as_if_mean_apply` leaves, if it gets the mean. -/
theorem rms_done {x y n n' m eps eps' : W64} {h K : Heap}
    (po : Floats h y.toNat (count n').toNat
      (fun i => Bi.smul.eval (factor m eps') (float h x.toNat i)) K)
    (hn : count n' = count n) (he : lo eps' = lo eps) (e : lo m = mean h x.toNat (lo n)) :
    Floats h y.toNat (count n).toNat
      (fun i => Bi.smul.eval (factor (up (mean h x.toNat (lo n))) eps) (float h x.toNat i)) K := by
  rw [← hn]
  have f : factor m eps' = factor (up (mean h x.toNat (lo n))) eps :=
    factor_lo (by rw [lo_up]; exact e) he
  rw [← f]
  exact po

theorem lo_ne {n : W64} (h : (count n).toNat ≠ 0) : lo n ≠ 0#32 := fun e => h (by
  rw [← lo_count, e]; rfl)

/-- The mean of an empty row. -/
theorem mean_zero {n : W64} (z : (count n).toNat = 0) : mean h p (lo n) = 0#32 := by
  have e : lo n = 0#32 := BitVec.eq_of_toNat_eq (by rw [lo_count, z]; rfl)
  rw [mean, e]; rfl

/-- The mean from the serial loop. -/
theorem mean_serial {n : W64} (z : (count n).toNat ≠ 0) :
    d2f (ddiv (sum h p 0#64 0 (count (count n)).toNat) (u32d (lo n))) = mean h p (lo n) := by
  rw [mean, beq_eq_false_iff_ne.2 (lo_ne z), Bool.cond_false, count_count, lo_count]

/-- The mean from the sum in lanes, if the guard accepts it. -/
theorem mean_tree {n : W64} {a : MathCore.W}
    (g : meanGuard (tree h p (count (count n)).toNat) (lo n) = some a) : a = mean h p (lo n) :=
  guard_mean (by rw [lo_count, ← count_count]; exact g)

/-- The two ends of the guard are equal floats: then the lower one is the mean. -/
theorem mean_ends {n t l u q : W64} (ht : tree h p (count (count n)).toNat = t)
    (le : t.toNat ≤ 0x7ff0000000000000) (z : (count n).toNat ≠ 0)
    (hl : l = below t (count n - 1#64)) (hu : u = above t (count n - 1#64))
    (hq : q = u32d (lo n)) (e : MathCore.feq (d2f (ddiv l q)) (d2f (ddiv u q)) = true) :
    d2f (ddiv l q) = mean h p (lo n) := by
  subst ht hl hu hq
  refine mean_tree ?_
  rw [meanGuard_some (Bool.or_eq_false_iff.2 ⟨by
    rw [BitVec.ult_eq_decide]; exact decide_eq_false (Nat.not_lt.2 le),
    beq_eq_false_iff_ne.2 (lo_ne z)⟩)]
  show (bif MathCore.feq (d2f (ddiv (below _ (count n - 1#64)) _))
    (d2f (ddiv (above _ (count n - 1#64)) _)) then
    some (d2f (ddiv (below _ (count n - 1#64)) _)) else none) = _
  rw [e]; rfl

/-! The parts of the guard and of the division, as each machine has them. -/

theorem x86_count (n : W64) : (Un.i2d 64).eval (count n) = u32d (lo n) := i2d64_up (lo n)

theorem arm_count (n : W64) : (Un.u2d 32).eval (count n) = u32d (lo n) := by
  show dofInteger (lo (up (lo n))).toNat false = _
  rw [lo_up]; rfl

/-- `b.hs` or `csel` for `lo`: the carry is clear. -/
theorem twice_not {a b : W64} :
    Bi.eq.eval (Bi.xor.eval (Bi.ult.eval a b) 1#64) 0#64 = Bi.ult.eval a b := by
  show bit64 (bit64 (BitVec.ult a b) ^^^ 1#64 == 0#64) = bit64 (BitVec.ult a b)
  cases BitVec.ult a b <;> rfl

theorem arm_below {t d : W64} :
    Tr.sel.eval (Bi.ult.eval t d) 0#64 (Bi.sub.eval t d) = below t d := by
  rw [below_code]
  show cond (bit64 (BitVec.ult t d) == 0#64) (t - d) 0#64 = _
  cases BitVec.ult t d <;> rfl

theorem cut_above' {t d u : W64} (e : u = t + d) :
    Tr.sel.eval (Bi.ult.eval u 0x7ff0000000000000#64) u 0x7ff0000000000000#64 = above t d := by
  subst e; exact cut_above

/-- `leaq (n, t)` and `decq`. -/
theorem x86_upper (n t : W64) : n + t + 18446744073709551615#64 = t + (n - 1#64) := by
  rw [less_one, BitVec.add_comm n t, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem lo_d2s (v : W64) : lo (Un.d2s.eval v) = d2f v := lo_up _

/-- `ucomiss` with `jne` and `jp`, both not taken. -/
theorem x86_same {a b : W64}
    (f : (Bi.xor.eval (Bi.xor.eval (Bi.or.eval (Bi.slts.eval a b) (Bi.slts.eval b a)) 1#64) 1#64 ==
      0#64) = true)
    (g : (Bi.suno.eval a b == 0#64) = true) : MathCore.feq (lo a) (lo b) = true := by
  replace f : ((bit64 (MathCore.flt (lo a) (lo b)) ||| bit64 (MathCore.flt (lo b) (lo a))) ^^^
    1#64 ^^^ 1#64 == 0#64) = true := f
  replace g : (bit64 (isNaN32 (lo a) || isNaN32 (lo b)) == 0#64) = true := g
  rw [feq_flags]
  revert f g
  generalize MathCore.flt (lo a) (lo b) = p
  generalize MathCore.flt (lo b) (lo a) = q
  generalize (isNaN32 (lo a) || isNaN32 (lo b)) = r
  revert p q r
  decide

/-- `fcmp` with `b.ne`, not taken. -/
theorem arm_same {a b : W64} (f : (Bi.eq.eval (Bi.seqs.eval a b) 0#64 == 0#64) = true) :
    MathCore.feq (lo a) (lo b) = true := by
  replace f : (bit64 (bit64 (MathCore.feq (lo a) (lo b)) == 0#64) == 0#64) = true := f
  revert f
  generalize MathCore.feq (lo a) (lo b) = p
  revert p
  decide

end AsIf.Machine.Lines.Square
