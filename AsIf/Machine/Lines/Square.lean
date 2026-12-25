import AsIf.Machine.Lines

/-!
The contracts of the pieces of `kernels/square_mean.h`: the sum of the squares of a row of binary32
numbers in binary64, one after the other, and the row times one factor.

`Floats h p N m K` says that the heap `K` is `h` apart from the `N` floats at `p`, and that these
are those of `m`, up to which NaN.
-/

namespace AsIf.Machine.Lines.Square

open AsIf.Math64 AsIf.Optimizations Sym

variable {h K : Heap} {p N : Nat} {m : Nat → W64}

theorem blt_true {i j : Nat} (h : j < i) : Nat.blt j i = true := by rw [Nat.blt_eq]; exact h

theorem blt_false {i j : Nat} (h : i ≤ j) : Nat.blt j i = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; omega

theorem beq_false {i j : Nat} (h : j ≠ i) : Nat.beq j i = false := by
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact h

/-- The float at the place `i`, in the low half of a word. -/
def float (h : Heap) (p i : Nat) : W64 := BitVec.ofNat 64 (h.mem.read (p + 4*i) 4)

/-- Two floats are equal, or both are NaN. -/
abbrev Like4 (v w : W64) : Prop := Tag.s.Same v w

theorem lo_low (x : W64) : lo (BitVec.ofNat 64 (x.toNat % 256^4)) = lo x := by
  apply BitVec.eq_of_toNat_eq
  unfold lo
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem like_low {w v : W64} (l : Like4 w v) : Like4 ((Un.zext 32).eval w) v := by
  have e : lo ((Un.zext 32).eval w) = lo w := by
    apply BitVec.eq_of_toNat_eq
    show (((w.setWidth 32).setWidth 64).setWidth 32).toNat = (w.setWidth 32).toNat
    simp only [BitVec.toNat_setWidth]
    omega
  unfold Like4 Tag.Same at l ⊢
  rw [e]
  exact l

/-- The heap is `h` with the floats `m` at `p`. -/
def Floats (h : Heap) (p N : Nat) (m : Nat → W64) (K : Heap) : Prop :=
  ∃ l, l.length = N ∧ K = h.fill 4 p l ∧ ∀ i < N, Like4 (l.getD i 0#64) (m i)

theorem Floats.start : Floats h p N (float h p) h :=
  ⟨_, Heap.words_length, (Heap.fill_words (by decide)).symm, fun i lt => by
    rw [Heap.words_getD lt]; exact .inl rfl⟩

theorem Floats.congr {m' : Nat → W64} (o : Floats h p N m K) (e : ∀ i < N, m i = m' i) :
    Floats h p N m' K := by
  obtain ⟨l, hl, hk, s⟩ := o
  exact ⟨l, hl, hk, fun i lt => e i lt ▸ s i lt⟩

/-- A load from another array. -/
theorem Floats.load (o : Floats h p N m K) {q M i : Nat} {w : Bool} (a : h.Array 4 q M w)
    (ap : Apart q (4*M) p (4*N)) (lt : i < M) :
    allowed K.rd (q + 4*i) 4 = true ∧ float K q i = float h q i := by
  obtain ⟨l, rfl, rfl, -⟩ := o
  refine ⟨a.read.get (k := 4) lt, congrArg _ (Mem.read_congr fun j g => ?_)⟩
  show cond (h.wr _ && span p (4*l.length) _) _ _ = _
  rw [ap.not (span_iff.2 (by omega)), Bool.and_false, Bool.cond_false]

/-- A load from the array itself. -/
theorem Floats.back (o : Floats h p N m K) (a : h.Array 4 p N true) {i : Nat} (lt : i < N) :
    allowed K.rd (p + 4*i) 4 = true ∧ Like4 (float K p i) (m i) := by
  obtain ⟨l, rfl, rfl, s⟩ := o
  refine ⟨a.read.get (k := 4) lt, ?_⟩
  unfold float
  rw [Heap.read_fill a lt]
  have := s i lt
  unfold Like4 Tag.Same at this ⊢
  rw [lo_low]
  exact this

/-- A store to the array. -/
theorem Floats.put (o : Floats h p N m K) (a : h.Array 4 p N true) {i : Nat} (lt : i < N)
    {v w : W64} (s : Like4 v w) : allowed K.wr (p + 4*i) 4 = true ∧
      Floats h p N (fun j => cond (Nat.beq j i) w (m j)) (K.store (p + 4*i) 4 v.toNat) := by
  obtain ⟨l, rfl, rfl, e⟩ := o
  refine ⟨a.get (k := 4) lt, l.set i v, List.length_set, Heap.store_fill lt v, fun j lj => ?_⟩
  by_cases c : j = i
  · subst c
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self lt]
    show Like4 v (cond (Nat.beq j j) w (m j))
    rw [Nat.beq_refl]
    exact s
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c),
      ← List.getD_eq_getElem?_getD]
    show Like4 _ (cond (Nat.beq j i) w (m j))
    rw [beq_false c]
    exact e j lj

theorem up4 {a : W64} {n : Nat} (h : a.toNat = n) (r : n + 4 < 2^64) :
    (a + 4#64).toNat = n + 4 := by
  rw [BitVec.toNat_add, h]; exact Nat.mod_eq_of_lt r

theorem indexed4 {a i : W64} {n : Nat} (h : a.toNat = n) (r : n + 4*i.toNat < 2^64) :
    (Bi.add.eval a (Bi.shl.eval i 2#64)).toNat = n + 4*i.toNat := by
  show (a + i <<< 2).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h]
  omega

/-- A pointer and a constant distance `d`, which can stand for a negative one. -/
theorem at_ {a : W64} {s d t : Nat} (h : a.toNat = s) (e : (s + d % 2^64) % 2^64 = t) :
    (a + BitVec.ofNat 64 d).toNat = t := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h]; exact e

/-- The same for a register of 32 bits. -/
theorem low_add {c : W64} {d m : Nat} (h : (c.toNat + d % 2^64) % 2^64 % 2^32 = m) :
    ((Un.zext 32).eval (c + BitVec.ofNat 64 d)).toNat = m := by
  show (((c + BitVec.ofNat 64 d).setWidth 32).setWidth 64).toNat = m
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  omega

theorem or_above {x k : W64} : (bit64 (BitVec.ult x k) ||| bit64 (x == k)) =
    bit64 (decide (x.toNat ≤ k.toNat)) := by
  have e : BitVec.ult x k = decide (x.toNat < k.toNat) := rfl
  rw [e]
  by_cases c : x = k
  · subst c
    rw [beq_self_eq_true, decide_eq_true (Nat.le_refl _), decide_eq_false (Nat.lt_irrefl _)]; rfl
  · have d : x.toNat ≠ k.toNat := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.2 c]
    by_cases l : x.toNat < k.toNat
    · rw [decide_eq_true l, decide_eq_true (Nat.le_of_lt l)]; rfl
    · rw [decide_eq_false l, decide_eq_false (by omega)]; rfl

/-- `cmp x, k` and `ja`. -/
theorem x86_above {x k : W64} :
    (Bi.xor.eval (Bi.or.eval (Bi.ult.eval x k) (Bi.eq.eval x k)) 1#64 == 0#64) =
      decide (x.toNat ≤ k.toNat) := by
  show ((bit64 (BitVec.ult x k) ||| bit64 (x == k)) ^^^ 1#64 == 0#64) = _
  rw [or_above]
  cases decide (x.toNat ≤ k.toNat) <;> rfl

/-- `cmp x, k` and `b.hi`. -/
theorem arm_above {x k : W64} :
    (Bi.and.eval (Bi.xor.eval (Bi.ult.eval x k) 1#64) (Bi.eq.eval (Bi.eq.eval x k) 0#64) == 0#64) =
      decide (x.toNat ≤ k.toNat) := by
  have o := or_above (x := x) (k := k)
  show ((bit64 (BitVec.ult x k) ^^^ 1#64) &&& bit64 (bit64 (x == k) == 0#64) == 0#64) = _
  revert o
  generalize BitVec.ult x k = a
  generalize (x == k) = b
  generalize decide (x.toNat ≤ k.toNat) = c
  revert a b c
  decide

/-- `cmp 0, x` and `jae`. -/
theorem above_zero {x : W64} :
    (Bi.xor.eval (Bi.ult.eval 0#64 x) 1#64 == 0#64) = false ↔ x.toNat ≤ 0 := by
  have e : BitVec.ult 0#64 x = decide (0 < x.toNat) := rfl
  show (bit64 (BitVec.ult 0#64 x) ^^^ 1#64 == 0#64) = false ↔ _
  rw [e]
  by_cases c : 0 < x.toNat
  · rw [decide_eq_true c]; exact ⟨fun h => absurd h (by decide), fun h => absurd c (by omega)⟩
  · rw [decide_eq_false c]; exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- The rest of a row, after the full stripes. -/
theorem sub_and {x y : W64} (e : y.toNat = 32*(x.toNat/32)) :
    (Bi.sub.eval x y).toNat = x.toNat % 32 := by
  show (x - y).toNat = _
  have := x.isLt
  rw [BitVec.toNat_sub, e]
  omega

/-- The number of places in the full stripes, for a mask `m` that clears the low 5 bits. -/
theorem and_stripes {x : W64} (lt : x.toNat < 2^32) {m : Nat}
    (hm : (List.range 32).all (fun i => m.testBit i == decide (5 ≤ i)) = true) (hl : m < 2^64) :
    (Bi.and.eval x (BitVec.ofNat 64 m)).toNat = 32*(x.toNat/32) := by
  show (x &&& BitVec.ofNat 64 m).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 32*(x.toNat/32) = 2^5*(x.toNat/2^5) from rfl, Nat.testBit_two_pow_mul,
    Nat.testBit_div_two_pow]
  show _ = (decide (5 ≤ i) && x.toNat.testBit (i - 5 + 5))
  by_cases l : i < 32
  · have b := List.all_eq_true.1 hm i (List.mem_range.2 l)
    rw [beq_iff_eq] at b
    rw [b]
    by_cases c : 5 ≤ i
    · simp only [c, decide_true, Bool.and_true, Bool.true_and, Nat.sub_add_cancel]
    · simp only [c, decide_false, Bool.and_false, Bool.false_and]
  · have z : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have g : 5 ≤ i := by omega
    simp only [z, Bool.false_and, Nat.sub_add_cancel g, Bool.and_false]

open Lean Meta Elab Tactic in
/-- Close `a = b` for two sides that the kernel finds equal by computation. -/
elab "wp_same" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (_, a, _) := t.eq? | throwError "wp_same: this is no equation"
    if t.hasExprMVar then throwError "wp_same: the equation has holes"
    g.assign (← mkExpectedTypeHint (← mkEqRefl a) t)
  replaceMainGoal []

open Lean Meta Elab Tactic in
/-- The goal without the marks that `have` leaves on it, for `wp_cut`. -/
elab "wp_plain" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).consumeMData]

/-! ## The sum -/

/-- The square in binary32, as a double. -/
def term (x : W64) : W64 := Un.s2d.eval (Bi.smul.eval x x)

/-- `s` and the squares of the `n` floats from the place `b` on, one after the other. -/
def sum (h : Heap) (p : Nat) (s : W64) (b : Nat) : Nat → W64
  | 0 => s
  | n+1 => Bi.dadd.eval (sum h p s b n) (term (float h p (b+n)))

/-- An unsigned number of 32 bits in a register. -/
def count (n : W64) : W64 := (Un.zext 32).eval n

theorem and_same (x : W64) : Bi.and.eval x x = x := BitVec.and_self

theorem count_lt (n : W64) : (count n).toNat < 2^32 := by
  show ((n.setWidth 32).setWidth 64).toNat < _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- `as_if_mean_serial_sum(x, n)`. -/
def serial (c : Call) : HCallee where
  call := { c with heap := true }
  pre
    | [x, n], h => h.Array 4 x.toNat (count n).toNat false
    | _, _ => False
  post
    | [x, n], h, vs, K => vs = [sum h x.toNat 0#64 0 (count n).toNat] ∧ K = h
    | _, _, _, _ => False

/-! ## A single on the stack that can be any NaN -/

/-- Each NaN becomes the same double. -/
theorem s2d_nan {v : W64} (h : isNaN32 (lo v) = true) : Un.s2d.eval v = 0x7ff8000000000000#64 := by
  have h : 0x7f800000 < (lo v).toNat % 2^31 := of_decide_eq_true h
  show f2d (lo v) = _
  unfold f2d Fused.read
  dsimp only
  change (match (if 0x7f800000 < (lo v).toNat % 2^31 then Fused.Exact.nan else _) with
    | .nan => _ | e => _) = _
  rw [ite_eq_left h]

theorem s2d_same {v w : W64} (h : Tag.s.Same v w) : Un.s2d.eval v = Un.s2d.eval w := by
  rcases h with e | ⟨a, b⟩
  · show f2d (lo v) = f2d (lo w)
    rw [e]
  · rw [s2d_nan a, s2d_nan b]

theorem s2d_low (v : W64) : Un.s2d.eval ((Un.zext 32).eval v) = Un.s2d.eval v :=
  s2d_same (like_low (.inl rfl))

/-- The code stores a single that can be a NaN. Its four bytes, as a double, are the same number. -/
theorem any_single {X : HCtx} {Q : Post} {K : Heap} {ρ : Defs} {i : Nat} {a : Val} {k : Prog}
    (h : ∀ v, Un.s2d.eval ((Un.zext 32).eval v) = Un.s2d.eval (a.eval X.base ρ) →
      k.wpH X Q K (ρ.set i v)) :
    (Prog.any i (some (.s, a)) k).wpH X Q K ρ := fun v s => h v ((s2d_low v).trans (s2d_same s))

/-! ## The sum in 32 lanes -/

/-- The sum in each lane after `k` stripes. -/
def lanes (h : Heap) (p : Nat) : Nat → Nat → W64
  | 0, _ => 0#64
  | k+1, j => Bi.dadd.eval (lanes h p k j) (term (float h p (32*k + j)))

/-- The lanes `j` further on, added to the first ones. -/
def halve (j : Nat) (v : Nat → W64) (i : Nat) : W64 := Bi.dadd.eval (v i) (v (i+j))

/-- One sum of the 32 lanes. -/
def merge (v : Nat → W64) : W64 := halve 1 (halve 2 (halve 4 (halve 8 (halve 16 v)))) 0

/-- `as_if_mean_tree(x, n)`: the full stripes, and then the others one after the other. -/
def tree (h : Heap) (p n : Nat) : W64 := sum h p (merge (lanes h p (n/32))) (32*(n/32)) (n%32)

theorem merge_zero : merge (lanes h p 0) = 0#64 := by
  show merge (fun _ => 0#64) = 0#64
  decide +kernel

theorem tree_short {n : Nat} (lt : n < 32) : tree h p n = sum h p 0#64 0 n := by
  unfold tree
  rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, merge_zero]

/-- The place `j` of the next stripe. -/
theorem lanes_succ (h : Heap) (p k j : Nat) :
    Bi.dadd.eval (lanes h p k j) (Un.s2d.eval (Bi.smul.eval (float h p (32*k + j))
      (float h p (32*k + j)))) = lanes h p (k+1) j := by rw [lanes, term]

theorem plus_swap (a b : W64) : Bi.dadd.eval a b = Bi.dadd.eval b a := dadd_comm a b

/-- The two forms of a merge that differ in the order of the operands only. -/
macro "wp_merge" : tactic =>
  `(tactic| simp only [merge, halve, Nat.reduceAdd, Nat.zero_add, plus_swap])

def treed (c : Call) : HCallee where
  call := { c with heap := true }
  pre
    | [x, n], h => h.Array 4 x.toNat (count n).toNat false
    | _, _ => False
  post
    | [x, n], h, vs, K => vs = [tree h x.toNat (count n).toNat] ∧ K = h
    | _, _, _, _ => False

/-! ## The row times one factor -/

/-- The factor `1 / sqrt (m + eps)`. -/
def factor (m eps : W64) : W64 :=
  Bi.sdiv.eval 0x3f800000#64 (Un.ssqrt.eval (Bi.sadd.eval m eps))

/-- `n` floats from `x`, which go to `y`. The two rows are one, or they do not meet. -/
def Rows (h : Heap) (x y : W64) (n : Nat) : Prop :=
  h.Array 4 x.toNat n false ∧ h.Array 4 y.toNat n true ∧
    (x = y ∨ Apart x.toNat (4*n) y.toNat (4*n))

/-- `as_if_mean_apply(x, y, n, m, eps)`. -/
def apply (c : Call) : HCallee where
  call := { c with heap := true }
  pre
    | [x, y, n, _, _], h => Rows h x y (count n).toNat
    | _, _ => False
  post
    | [x, y, n, m, eps], h, vs, K => vs = [] ∧ Floats h y.toNat (count n).toNat
        (fun i => Bi.smul.eval (factor m eps) (float h x.toNat i)) K
    | _, _, _, _ => False

/-- `i` floats are done. -/
def Done (h : Heap) (x y : W64) (n : Nat) (s : W64) (i : Nat) (K : Heap) : Prop :=
  Floats h y.toNat n (fun j => cond (Nat.blt j i) (Bi.smul.eval s (float h x.toNat j))
    (float h y.toNat j)) K

theorem smul_right {a b : W64} (l : Like4 a b) (x : W64) : Bi.smul.eval x a = Bi.smul.eval x b :=
  congrArg up (fmul_eq (.inl rfl) l)

variable {x y s : W64} {n i : Nat}

theorem Done.begin : Done h x y n s 0 h := Floats.start.congr fun _ _ => rfl

/-- The next float of `x`, which may be the one of `y` that is still there. -/
theorem Done.load (o : Done h x y n s i K) (r : Rows h x y n) (lt : i < n) :
    allowed K.rd (x.toNat + 4*i) 4 = true ∧ Like4 (float K x.toNat i) (float h x.toNat i) := by
  obtain ⟨ax, ay, rfl | ap⟩ := r
  · have b := Floats.back o ay lt
    rw [blt_false (Nat.le_refl i)] at b
    exact b
  · have b := Floats.load o ax ap lt
    exact ⟨b.1, .inl (congrArg lo b.2)⟩

theorem Done.next (o : Done h x y n s i K) (r : Rows h x y n) (lt : i < n) {v : W64}
    (e : Like4 v (Bi.smul.eval s (float h x.toNat i))) :
    allowed K.wr (y.toNat + 4*i) 4 = true ∧
      Done h x y n s (i+1) (K.store (y.toNat + 4*i) 4 v.toNat) := by
  have t := Floats.put o r.2.1 lt e
  refine ⟨t.1, t.2.congr fun j _ => ?_⟩
  by_cases c : j = i
  · subst c
    rw [Nat.beq_refl, blt_true (Nat.lt_succ_self j)]; rfl
  · rw [beq_false c]
    by_cases l : j < i
    · rw [blt_true l, blt_true (show j < i+1 by omega)]; rfl
    · rw [blt_false (show i ≤ j by omega), blt_false (show i+1 ≤ j by omega)]; rfl

theorem Done.all (o : Done h x y n s n K) :
    Floats h y.toNat n (fun i => Bi.smul.eval s (float h x.toNat i)) K :=
  Floats.congr o fun j lt => by rw [blt_true lt]; rfl

section
variable {X : HCtx} {Q : Post} {ρ : Defs} {a b : Val} {k : Prog}

/-- A register that holds any NaN of binary32 if it holds one. -/
theorem any_nan4 {i : Nat} (next : ∀ v, Like4 v (a.eval X.base ρ) → k.wpH X Q K (ρ.set i v)) :
    (Prog.any i (some (.s, a)) k).wpH X Q K ρ := next

theorem load4 {w : Bool} (ar : h.Array 4 p N w) (i : Nat) {j : Nat}
    (e : (a.eval X.base ρ).toNat = p + 4*i) (lt : i < N)
    (next : ∀ v, v = float h p i → k.wpH X Q h (ρ.set j v)) :
    (Prog.peek j 4 a k).wpH X Q h ρ :=
  Prog.peek_at _ e (ar.read.get (k := 4) lt) next

/-- The next product goes to `y`. -/
theorem store4 (o : Done h x y n s i K) (r : Rows h x y n) (lt : i < n)
    (e : (a.eval X.base ρ).toNat = y.toNat + 4*i)
    (l : Like4 (b.eval X.base ρ) (Bi.smul.eval s (float h x.toNat i)))
    (next : ∀ K', Done h x y n s (i+1) K' → k.wpH X Q K' ρ) :
    (Prog.put 4 a b k).wpH X Q K ρ := by
  have t := Done.next o r lt l
  exact Prog.put_at _ _ e rfl t.1 (next _ t.2)

end

end AsIf.Machine.Lines.Square
