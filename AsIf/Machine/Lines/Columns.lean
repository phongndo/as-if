import AsIf.Machine.Lines
import AsIf.Machine.Math64.Exact
import AsIf.Machine.RangeOps

/-!
Several output arrays with the same number of words in each.

`Cols h C N p t m K` says that the heap `K` is `h` apart from the `N` words at each of the places `p
0` to `p (C-1)`, and that word `i` of array `c` is `m c i`. The tag `t c` says how: `.word` for the
same word, and `.d` for the same double, where a NaN counts as any other one.

A loop over the places writes the words of place `b` in any order: `Part` has the arrays that are
done in the list `D`. `stage new old b` has the new words below the place `b` and the old ones from
there on.
-/

namespace AsIf.Machine.Lines

open AsIf.Math64 Sym

variable {h K : Heap} {C N : Nat} {p : Nat → Nat} {t : Nat → Tag} {m : Nat → Nat → W64}

structure Cols (h : Heap) (C N : Nat) (p : Nat → Nat) (t : Nat → Tag) (m : Nat → Nat → W64)
    (K : Heap) : Prop where
  rd : K.rd = h.rd
  wr : K.wr = h.wr
  live : K.live = h.live
  rest : ∀ a, (∀ c < C, span (p c) (8*N) a = false) → K.mem a = h.mem a
  same : ∀ c < C, ∀ i < N, (t c).Same (view K (p c) (i : Nat)) (m c i)

/-- The arrays can be written, and no two of them meet. -/
structure Places (h : Heap) (C N : Nat) (p : Nat → Nat) : Prop where
  room : ∀ c < C, h.Array 8 (p c) N true
  apart : ∀ c < C, ∀ d < C, c ≠ d → Apart (p c) (8*N) (p d) (8*N)

theorem Tag.Same.refl (t : Tag) (v : W64) : t.Same v v := by
  cases t <;> first | exact rfl | exact Or.inl rfl

theorem Cols.start : Cols h C N p t (fun c i => view h (p c) (i : Nat)) h :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => Tag.Same.refl ..⟩

theorem Cols.congr {m' : Nat → Nat → W64} (o : Cols h C N p t m K)
    (e : ∀ c < C, ∀ i < N, m c i = m' c i) : Cols h C N p t m' K :=
  { o with same := fun c lc i li => e c lc i li ▸ o.same c lc i li }

/-- A load from another array. `q` is any place in it. -/
theorem Cols.load (o : Cols h C N p t m K) {q M : Nat} {w : Bool} (a : h.Array 8 q M w)
    (ap : ∀ c < C, Apart q (8*M) (p c) (8*N)) {x j : Nat} (e : x = q + 8*j) (lt : j < M) :
    allowed K.rd x 8 = true ∧ BitVec.ofNat 64 (K.mem.read x 8) = view h q (j : Nat) := by
  have r := a.room
  have s {i : Nat} (g : i < 8) : span q (8*M) (x+i) = true := span_iff.2 (by omega)
  refine ⟨allowed_iff.2 ⟨by omega, fun i g => ?_⟩, ?_⟩
  · rw [o.rd]; exact a.rd (s g)
  · rw [← view_at (x := x) (by omega)]
    exact congrArg _ (Mem.read_congr fun i g => o.rest _ fun c l => (ap c l).not (s g))

/-- A load from one of the arrays. -/
theorem Cols.back (o : Cols h C N p t m K) (pl : Places h C N p) {x c i : Nat} (lc : c < C)
    (e : x = p c + 8*i) (lt : i < N) :
    allowed K.rd x 8 = true ∧ (t c).Same (BitVec.ofNat 64 (K.mem.read x 8)) (m c i) := by
  have a := pl.room c lc
  have r := a.room
  refine ⟨allowed_iff.2 ⟨by omega, fun j g => ?_⟩, ?_⟩
  · rw [o.rd]; exact a.rd (span_iff.2 (by omega))
  · rw [view_at (p := p c) (i := i) (by omega)]; exact o.same c lc i lt

/-- The words `m`, but `w` at place `i` of array `c`. -/
def upd (m : Nat → Nat → W64) (c i : Nat) (w : W64) : Nat → Nat → W64 := fun d j =>
  cond (Nat.beq d c && Nat.beq j i) w (m d j)

/-- A store to one of the arrays. -/
theorem Cols.put (o : Cols h C N p t m K) (pl : Places h C N p) {x c i : Nat} (lc : c < C)
    {v w : W64} (e : x = p c + 8*i) (lt : i < N) (s : (t c).Same v w) :
    allowed K.wr x 8 = true ∧ Cols h C N p t (upd m c i w) (K.store x 8 v.toNat) := by
  subst e
  have a := pl.room c lc
  have r := a.room
  have al : allowed h.wr (p c + 8*i) 8 = true := a.get (k := 8) lt
  have out {b : Nat} (g : ¬ (p c + 8*i ≤ b ∧ b < p c + 8*i + 8)) :
      (K.store (p c + 8*i) 8 v.toNat).mem b = K.mem b := by
    show cond _ _ _ = _
    rw [Mem.write_out _ _ (by omega)]
    cases K.wr b <;> rfl
  refine ⟨o.wr ▸ al, ⟨o.rd, o.wr, o.live, fun b g => ?_, fun d ld j lj => ?_⟩⟩
  · rw [out fun k => ?_, o.rest b g]
    have := g c lc
    rw [span_iff.2 (by omega)] at this
    cases this
  · rw [← view_at (x := p d + 8*j) (by omega)]
    unfold upd
    by_cases g : d = c ∧ j = i
    · obtain ⟨rfl, rfl⟩ := g
      rw [Nat.beq_refl, Nat.beq_refl, Bool.and_self, Bool.cond_true]
      have rd : (K.store (p d + 8*j) 8 v.toNat).mem.read (p d + 8*j) 8 =
          (K.mem.write (p d + 8*j) 8 v.toNat).read (p d + 8*j) 8 := Mem.read_congr fun k g => by
        show cond (K.wr _) _ _ = _
        rw [o.wr, show h.wr _ = true from a.ok _ (span_iff.2 (by omega))]; rfl
      rw [rd, Mem.read_write_prefix _ _ _ (Nat.le_refl 8),
        Nat.mod_eq_of_lt (by rw [pow256]; exact v.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact s
    · have ne : (Nat.beq d c && Nat.beq j i) = false := by
        cases e : Nat.beq d c <;> cases f : Nat.beq j i <;> try rfl
        exact absurd ⟨Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true f⟩ g
      rw [ne, Bool.cond_false]
      have far : (K.store (p c + 8*i) 8 v.toNat).mem.read (p d + 8*j) 8 =
          K.mem.read (p d + 8*j) 8 := Mem.read_congr fun k g' => out fun q => by
        by_cases e : d = c
        · subst e; omega
        · have n := (pl.apart d ld c lc e).not (span_iff.2 (show p d ≤ p d + 8*j + k ∧ _ by omega))
          rw [span_iff.2 (by omega)] at n
          cases n
      rw [far, view_at (p := p d) (i := j) (by omega)]
      exact o.same d ld j lj

/-! ## One place in all arrays -/

/-- The words `w c` are at the place `b` of the arrays `c` in `D`, and `m` is everywhere else. -/
def Part (h : Heap) (C N : Nat) (p : Nat → Nat) (t : Nat → Tag) (m : Nat → Nat → W64) (b : Nat)
    (w : Nat → W64) (D : List Nat) (K : Heap) : Prop :=
  Cols h C N p t (fun c i => cond (Nat.beq i b && D.contains c) (w c) (m c i)) K

theorem Cols.part (o : Cols h C N p t m K) (b : Nat) (w : Nat → W64) :
    Part h C N p t m b w [] K :=
  o.congr fun c _ i _ => by rw [List.contains_nil, Bool.and_false]; rfl

variable {b : Nat} {w : Nat → W64} {D : List Nat}

theorem Part.back (o : Part h C N p t m b w D K) (pl : Places h C N p) {x c : Nat} (lc : c < C)
    (e : x = p c + 8*b) (lt : b < N) (n : D.contains c = false) :
    allowed K.rd x 8 = true ∧ (t c).Same (BitVec.ofNat 64 (K.mem.read x 8)) (m c b) := by
  have := Cols.back o pl lc e lt
  rwa [n, Bool.and_false, Bool.cond_false] at this

theorem Part.put (o : Part h C N p t m b w D K) (pl : Places h C N p) {x c : Nat} (lc : c < C)
    {v : W64} (e : x = p c + 8*b) (lt : b < N) (s : (t c).Same v (w c)) :
    allowed K.wr x 8 = true ∧ Part h C N p t m b w (c::D) (K.store x 8 v.toNat) := by
  have q := Cols.put o pl lc e lt s
  refine ⟨q.1, q.2.congr fun d _ i _ => ?_⟩
  unfold upd
  rw [List.contains_cons]
  by_cases g : d = c
  · subst g
    rw [Nat.beq_refl, Bool.true_and, beq_self_eq_true, Bool.true_or, Bool.and_true]
    dsimp only
    cases h : Nat.beq i b <;> rfl
  · have ne : Nat.beq d c = false := by
      cases e : Nat.beq d c
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) g
    rw [ne, Bool.false_and, Bool.cond_false, beq_eq_false_iff_ne.2 g, Bool.false_or]

/-- The new words below the place `b`, and the old ones from there on. -/
def stage (new old : Nat → Nat → W64) (b : Nat) : Nat → Nat → W64 := fun c i =>
  cond (Nat.blt i b) (new c i) (old c i)

variable {new old : Nat → Nat → W64}

theorem below {i j : Nat} : Nat.blt i j = decide (i < j) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]

theorem stage_at {c : Nat} : stage new old b c b = old c b := by
  unfold stage
  rw [below, decide_eq_false (Nat.lt_irrefl b)]; rfl

/-- All arrays have their word at the place `b`. -/
theorem Part.all (o : Part h C N p t (stage new old b) b (new · b) D K)
    (all : (List.range C).all (D.contains ·) = true) :
    Cols h C N p t (stage new old (b+1)) K := by
  refine Cols.congr o fun c lc i _ => ?_
  rw [List.all_eq_true.1 all c (List.mem_range.2 lc), Bool.and_true]
  unfold stage
  by_cases g : i = b
  · subst g
    rw [Nat.beq_refl, below, below, decide_eq_true (Nat.lt_succ_self i)]; rfl
  · have ne : Nat.beq i b = false := by
      cases e : Nat.beq i b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) g
    have eb : Nat.blt i (b+1) = Nat.blt i b := by
      rw [below, below, decide_eq_decide]; omega
    rw [ne, eb]; rfl

theorem Cols.begin (o : Cols h C N p t old K) : Cols h C N p t (stage new old 0) K :=
  o.congr fun _ _ _ _ => rfl

theorem Cols.done (o : Cols h C N p t (stage new old N) K) : Cols h C N p t new K :=
  o.congr fun c _ i li => by unfold stage; rw [below, decide_eq_true li]; rfl

/-! ## Steps -/

section
variable {X : HCtx} {Q : Post} {ρ : Defs} {a e : Val} {k : Prog}

theorem load_apart (o : Cols h C N p t m K) {q M : Nat} {wr : Bool} (ar : h.Array 8 q M wr)
    (ap : ∀ c < C, Apart q (8*M) (p c) (8*N)) (i : Nat) {j : Nat}
    (e : (a.eval X.base ρ).toNat = q + 8*i) (lt : i < M)
    (next : ∀ v, v = view h q (i : Nat) → k.wpH X Q K (ρ.set j v)) :
    (Prog.peek j 8 a k).wpH X Q K ρ := by
  have l := Cols.load o ar ap e lt
  exact Prog.peek_at _ rfl l.1 fun v hv => next v (hv.trans l.2)

/-- A load of the word at the place `b` of the array `c`, which has its old word. -/
theorem load_col (o : Part h C N p t m b w D K) (pl : Places h C N p) (c : Nat) {j : Nat}
    (e : (a.eval X.base ρ).toNat = p c + 8*b) (lt : b < N) (lc : c < C)
    (n : D.contains c = false)
    (next : ∀ v, (t c).Same v (m c b) → k.wpH X Q K (ρ.set j v)) :
    (Prog.peek j 8 a k).wpH X Q K ρ := by
  have l := o.back pl lc e lt n
  exact Prog.peek_at _ rfl l.1 fun v hv => next v (hv ▸ l.2)

theorem store_col (o : Part h C N p t m b w D K) (pl : Places h C N p) (c : Nat)
    (ad : (a.eval X.base ρ).toNat = p c + 8*b) (lt : b < N) (lc : c < C)
    (s : (t c).Same (e.eval X.base ρ) (w c))
    (next : ∀ K', Part h C N p t m b w (c::D) K' → k.wpH X Q K' ρ) :
    (Prog.put 8 a e k).wpH X Q K ρ := by
  have q := o.put pl lc ad lt s
  exact Prog.put_at _ _ rfl rfl q.1 (next _ q.2)

end

/-- A load before anything has changed. -/
theorem load_first {q M : Nat} {wr : Bool} (ar : h.Array 8 q M wr) (i : Nat) {j : Nat}
    (e : (a.eval X.base ρ).toNat = q + 8*i) (lt : i < M)
    (next : ∀ v, v = view h q (i : Nat) → k.wpH X Q h (ρ.set j v)) :
    (Prog.peek j 8 a k).wpH X Q h ρ :=
  Prog.peek_at _ e (ar.read.get (k := 8) lt) fun v hv =>
    next v (hv.trans (view_at (x := q + 8*i) (by omega)))

/-- A place in a part of an array. -/
theorem view_on {q i j : Nat} : view h (q + 8*i) (j : Nat) = view h q (i + j : Nat) := by
  unfold view
  exact congrArg (fun x : Int => BitVec.ofNat 64 (h.mem.read x.toNat 8)) (by omega)

/-! ## Operations on doubles that may be any NaN -/

theorem dadd_left {s s' : W64} (l : Like s s') (x : W64) : Bi.dadd.eval s x = Bi.dadd.eval
  s' x := by
  rcases l with rfl | ⟨a, b⟩
  · rfl
  · exact (Math64.Exact.dadd_left_nan x a).trans (Math64.Exact.dadd_left_nan x b).symm

theorem dadd_right {s s' : W64} (l : Like s s') (x : W64) : Bi.dadd.eval x s = Bi.dadd.eval x
  s' := by
  rcases l with rfl | ⟨a, b⟩
  · rfl
  · exact (Math64.Exact.dadd_right_nan x a).trans (Math64.Exact.dadd_right_nan x b).symm

theorem dsub_left {s s' : W64} (l : Like s s') (x : W64) : Bi.dsub.eval s x = Bi.dsub.eval
  s' x := by
  rcases l with rfl | ⟨a, b⟩
  · rfl
  · exact (Math64.Exact.dsub_left_nan x a).trans (Math64.Exact.dsub_left_nan x b).symm

theorem dsub_right {s s' : W64} (l : Like s s') (x : W64) :
    Bi.dsub.eval x s = Bi.dsub.eval x s' := by
  have neg {a : W64} (h : isNaN64 a = true) : isNaN64 (dneg a) = true := by
    cases e : isNaN64 (dneg a)
    · have := Range.isNaN64_neg e
      rw [dneg_dneg, h] at this
      cases this
    · rfl
  rcases l with rfl | ⟨a, b⟩
  · rfl
  · exact (Math64.Exact.dadd_right_nan x (neg a)).trans
      (Math64.Exact.dadd_right_nan x (neg b)).symm

theorem dmul_right_nan (a : W64) {b : W64} (h : isNaN64 b = true) :
    dmul a b = 0x7ff8000000000000#64 := by
  rw [dmul_eq, Math64.Exact.see_nan h]
  cases see a <;> rfl

theorem dmul_right {s s' : W64} (l : Like s s') (x : W64) :
    Bi.dmul.eval x s = Bi.dmul.eval x s' := by
  rcases l with rfl | ⟨a, b⟩
  · rfl
  · exact (dmul_right_nan x a).trans (dmul_right_nan x b).symm

theorem times_comm (a b : W64) : Bi.dmul.eval a b = Bi.dmul.eval b a := by
  show dmul a b = dmul b a
  exact dmul_comm a b

theorem plus_comm (a b : W64) : Bi.dadd.eval a b = Bi.dadd.eval b a := by
  show dadd a b = dadd b a
  exact dadd_comm a b

theorem dmul_left {s s' : W64} (l : Like s s') (x : W64) :
    Bi.dmul.eval s x = Bi.dmul.eval s' x := by
  show dmul s x = dmul s' x
  rw [dmul_comm, dmul_comm (a := s')]; exact dmul_right l x

/-- Replace a word that may be any NaN by the value that it is like, below an operation. -/
macro "like_at " h:term : tactic => `(tactic|
  simp only [dadd_left $h, dadd_right $h, dsub_left $h, dsub_right $h, dmul_left $h, dmul_right $h])

end AsIf.Machine.Lines
