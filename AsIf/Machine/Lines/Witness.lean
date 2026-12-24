import AsIf.Machine.Example
import AsIf.Machine.Lines.Corr
import AsIf.Machine.Lines.Correlate
import AsIf.Machine.Lines.Uniform

/-!
The hypotheses of the contracts for the line filters and for the shared correlation hold together.

`exists_start` gives a state right before a call, with any arguments and any heap that has nothing
below `2^41`: these are all hypotheses of `Transforms` before the precondition. The theorems
`..._met` give a heap and arguments with the precondition, for all sizes up to a bound. In `ones`
each word is 1, so that the rows of `lanes_met` are all there and its counts grow.
-/

namespace AsIf.Machine.Lines.Witness

open AsIf.Math64 AsIf.Optimizations Sym

/-! ## A state with a heap besides -/

/-- The state `s` with the heap `h` besides. -/
def over (s : State) (h : Heap) : State :=
  { s with
    mem := fun a => cond (h.rd a) (h.mem a) (s.mem a)
    rd := fun a => s.rd a || h.rd a
    wr := fun a => s.wr a || h.wr a
    live := fun p => (h.live p).or (s.live p) }

theorem over_mem {s : State} {h : Heap} {a : Nat} (e : h.rd a = false) :
    (over s h).mem a = s.mem a := by
  show cond (h.rd a) _ _ = _
  rw [e]; rfl

theorem over_args {s : State} {h : Heap} : ∀ {l : List (Nat × Tag)} {args : List W64},
    Args s l args → Args (over s h) l args
  | [], [], _ => trivial
  | [], _::_, r => False.elim r
  | (_, _)::_, [], r => False.elim r
  | (_, _)::_, _::_, r => ⟨And.left r, over_args (And.right r)⟩

/-- `Ready` for the memory of the caller and a heap hold together. -/
theorem over_in {A : Abi} {P : List Chunk} {E : Env} {frame : Nat} {s : State} {h : Heap}
    (r : Ready A P E frame s) (far : ∀ a, 2^41 ≤ a → s.rd a = false) (free : ∀ p, s.live p = none)
    (up : ∀ a, h.rd a = true → 2^41 ≤ a) :
    h.In ⟨s.rd, s.wr, s.live⟩ (over s h) ∧
      Ready A P E frame (Rest.of ⟨s.rd, s.wr, s.live⟩ (over s h)) := by
  have m (a : Nat) (e : s.rd a = true) : (over s h).mem a = s.mem a :=
    over_mem (by
      cases g : h.rd a with
      | false => rfl
      | true => rw [far a (up a g)] at e; exact e.symm)
  refine ⟨⟨fun a e => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a e => far a (up a e),
    fun p _ => free p⟩, ?_⟩
  · show cond (h.rd a) _ _ = _
    rw [e]; rfl
  · exact {
      program := fun c d => by
        have l := r.program c d
        exact ⟨l.size, l.room, l.rd, l.wr, fun i a b => by
          show ((over s h).mem _).toNat = _
          rw [m _ (l.rd i a b)]; exact l.byte i a b⟩
      place := r.place
      top := r.top
      env := r.env
      mode := r.mode
      align := r.align
      room := r.room
      stack := r.stack
      sub := r.sub
      back := r.back
      goes := by
        have e : A.back (Rest.of ⟨s.rd, s.wr, s.live⟩ (over s h)) = A.back s := by
          unfold Abi.back
          cases k : A.link with
          | some l => rfl
          | none =>
            have b := (allowed_iff.1 (r.back k)).2
            show BitVec.ofNat 64 (Mem.read (over s h).mem (s.reg A.sp).toNat 8) =
              BitVec.ofNat 64 (Mem.read s.mem (s.reg A.sp).toNat 8)
            rw [Mem.read_congr (m := (over s h).mem) (m' := s.mem) (a := (s.reg A.sp).toNat)
              (n := 8) fun i lt => m _ (b i lt)]
        rw [e]; exact r.goes }

/-- **There is a state right before each call with any arguments and any heap above `2^41`.** -/
theorem exists_start (A : Abi) (P : List Chunk) (c : Call) (args : List W64) (ctl : W64) (h : Heap)
    (hP : separate 0x10000 P = true) (hm : A.mode ctl = true) (hA : A.Plain)
    (hc : Call.plain A c = true) (len : args.length = c.args.length)
    (up : ∀ a, h.rd a = true → 2^41 ≤ a) :
    ∃ (E : Env) (s : State) (R : Rest), s.pc = E.base + BitVec.ofNat 64 c.id ∧
      Ready A P E c.frame (R.of s) ∧ Args s c.args args ∧ h.In R s := by
  obtain ⟨E, s, pc, r, a, -, -, -, far, free⟩ := exists_call A P c args ctl hP hm hA hc len
  have o := over_in r far free up
  exact ⟨E, over s h, ⟨s.rd, s.wr, s.live⟩, pc, o.2, over_args a, o.1⟩

/-! ## A heap of ones -/

/-- The word 1 at each of the places from `b` on, in `L` bytes. -/
def ones (b L : Nat) : Heap where
  mem := fun a => cond (span b L a && Nat.beq (a % 8) 0) 1#8 0#8
  rd := span b L
  wr := span b L
  live := fun _ => none
  out := fun a e => by
    show cond (span b L a && _) _ _ = _
    rw [e]; rfl
  sub := fun _ h => h

theorem small {n : Nat} (h : n < 2^64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem word {n : Nat} (h : n < 2^64) : ∃ w : W64, w.toNat = n := ⟨BitVec.ofNat 64 n, small h⟩

theorem ofNat_same (w : W64) : BitVec.ofNat 64 w.toNat = w := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable {b L p n : Nat} {l : List W64}

theorem inside {k : Nat} {w : Bool} (lo : b ≤ p) (hi : p + k*n ≤ b + L) (top : b + L ≤ 2^64) :
    (ones b L).Array k p n w :=
  ⟨by omega, fun a s => by
    have := span_iff.1 s
    cases w <;> exact span_iff.2 (by omega)⟩

theorem above (hb : b = 2^41) : ∀ a, ((ones b L).fill 8 b l).rd a = true → 2^41 ≤ a := fun _ r => by
  have := (span_iff (p := b) (n := L)).1 r
  omega

/-- The words of the list that is there from `b` on. -/
theorem listed {j : Nat} (room : 8*l.length ≤ L) (top : b + L ≤ 2^64) (lt : j < l.length) :
    BitVec.ofNat 64 (((ones b L).fill 8 b l).mem.read (b + 8*j) 8) = l.getD j 0#64 := by
  have e := Heap.read_fill (h := ones b L) (k := 8) (p := b) (l := l)
    (inside (Nat.le_refl _) (Nat.add_le_add_left room _) top) lt
  have s : (l.getD j 0#64).toNat < 256^8 := by rw [pow256]; exact (l.getD j 0#64).isLt
  rw [e, Nat.mod_eq_of_lt s, ofNat_same]

/-- Behind the list each word is 1. -/
theorem behind (hb : b % 8 = 0) (hp : p % 8 = 0) (lo : b + 8*l.length ≤ p)
    (hi : p + 8*n + 8 ≤ b + L) : view ((ones b L).fill 8 b l) p (n : Nat) = 1#64 := by
  have r : ((ones b L).fill 8 b l).mem.read (p + 8*n) 8 = 1 % 256^8 := by
    refine Mem.read_eq fun i lt => ?_
    have s : span b L (p + 8*n + i) = true := span_iff.2 (by omega)
    have t : span b (8*l.length) (p + 8*n + i) = false := span_not.2 (by omega)
    have m : (p + 8*n + i) % 8 = i := by omega
    have c : ∀ i < 8, (cond (Nat.beq i 0) 1#8 0#8 : Byte).toNat = 1 / 256^i % 256 := by decide
    show (cond (span b L (p + 8*n + i) && span b (8*l.length) (p + 8*n + i)) _
      (cond (span b L (p + 8*n + i) && Nat.beq ((p + 8*n + i) % 8) 0) 1#8 0#8) : Byte).toNat = _
    rw [s, t, m]
    exact c i lt
  have e : BitVec.ofNat 64 (((ones b L).fill 8 b l).mem.read (p + 8*n) 8) =
      view ((ones b L).fill 8 b l) p (n : Nat) := view_at (by omega)
  exact e.symm.trans ((congrArg (BitVec.ofNat 64) r).trans (by decide))

end

/-! ## The line filters -/

/-- An array that the code reads and one that it writes. -/
theorem two {n m : Nat} (hn : n ≤ 2^50) (hm : m ≤ 2^50) : ∃ (h : Heap) (i o : W64),
    h.Array 8 i.toNat n false ∧ h.Array 8 o.toNat m true ∧ Apart i.toNat (8*n) o.toNat (8*m) ∧
      ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := word (n := b) (by omega)
  obtain ⟨o, ho⟩ := word (n := b + 8*n) (by omega)
  refine ⟨(ones b (8*n + 8*m)).fill 8 b [], i, o, ?_, ?_, ?_, above hb⟩
  · rw [hi]; exact (inside (Nat.le_refl _) (by omega) (by omega)).fill
  · rw [ho]; exact (inside (by omega) (by omega) (by omega)).fill
  · rw [hi, ho]; exact .inl (Nat.le_refl _)

/-- **The uniform filter, for all sizes and lengths up to `2^40`.** -/
theorem uniform_line_met (length size : W64) (l0 : 0 < length.toNat) (hl : length.toNat ≤ 2^40)
    (hs : size.toNat ≤ 2^40) : ∃ (h : Heap) (i o : W64),
      UniformLine.pre [i, o, length, size] h ∧ ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨h, i, o, x, y, z, up⟩ := two (n := size.toNat + length.toNat - 1) (m := length.toNat)
    (by omega) (by omega)
  exact ⟨h, i, o, ⟨l0, x, y, z⟩, up⟩

theorem uniform_group_met (length size : W64) (l0 : 0 < length.toNat) (hl : length.toNat ≤ 2^40)
    (hs : size.toNat ≤ 2^40) : ∃ (h : Heap) (i o : W64),
      UniformGroup.pre [i, o, length, size] h ∧ ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨h, i, o, x, y, z, up⟩ := two (n := 16*(size.toNat + length.toNat - 1))
    (m := 16*length.toNat) (by omega) (by omega)
  exact ⟨h, i, o, ⟨l0, x, y, z⟩, up⟩

/-- **The correlation, for up to 16 lines, sizes up to `2^20`, lengths up to `2^40` and each kind of
filter.** -/
theorem correlate_met (W : Nat) (s1 s2 length k : W64) (hW : W ≤ 16) (h1 : s1.toNat ≤ 2^20)
    (h2 : s2.toNat ≤ 2^20) (hl : length.toNat ≤ 2^40) (hk : k.toNat < 2^32)
    (same : k = 0#64 ∨ s1 = s2) : ∃ (h : Heap) (i o f : W64),
      Correlate.pre W [i, o, length, f] h ∧ Correlate.field h f 1 = s1 ∧
        Correlate.field h f 2 = s2 ∧ Correlate.flag h f = k ∧
        ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = W*s1.toNat := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = W*length.toNat := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = W*(s1.toNat + length.toNat + s2.toNat) := ⟨_, rfl⟩
  have a1 : A ≤ 16*2^20 := by rw [hA]; exact Nat.mul_le_mul hW h1
  have b1 : B ≤ 16*2^40 := by rw [hB]; exact Nat.mul_le_mul hW hl
  have c1 : C ≤ 16*(2^20 + 2^40 + 2^20) := by rw [hC]; exact Nat.mul_le_mul hW (by omega)
  have c0 : A ≤ C := by rw [hA, hC]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨f, hf⟩ := word (n := b) (by omega)
  obtain ⟨w, hw⟩ := word (n := b + 32 + 8*s1.toNat) (by omega)
  obtain ⟨i, hi⟩ := word (n := b + 32 + 8*(s1.toNat + s2.toNat + 1) + 8*A) (by omega)
  obtain ⟨o, ho⟩ := word (n := b + 32 + 8*(s1.toNat + s2.toNat + 1) + 8*C) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = 32 + 8*(s1.toNat + s2.toNat + 1) + 8*C + 8*B := ⟨_, rfl⟩
  have top : b + L ≤ 2^64 := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = (ones b L).fill 8 b [w, s1, s2, k] := ⟨_, rfl⟩
  have up : ∀ a, h.rd a = true → 2^41 ≤ a := by rw [hh]; exact above hb
  have ar {p n : Nat} {v : Bool} (lo : b ≤ p) (hi : p + 8*n ≤ b + L) : h.Array 8 p n v := by
    rw [hh]; exact (inside lo hi top).fill
  have fd (j : Nat) (lt : j < 4) : Correlate.field h f j = [w, s1, s2, k].getD j 0#64 := by
    unfold Correlate.field
    rw [hf, hh]
    exact listed (show 8*4 ≤ L by omega) top lt
  have f0 : Correlate.field h f 0 = w := fd 0 (by decide)
  have f1 : Correlate.field h f 1 = s1 := fd 1 (by decide)
  have f2 : Correlate.field h f 2 = s2 := fd 2 (by decide)
  have f3 : Correlate.flag h f = k := by
    have e : BitVec.ofNat 64 (h.mem.read (f.toNat + 24) 8) = k := fd 3 (by decide)
    have r := congrArg BitVec.toNat e
    rw [small (Nat.lt_of_lt_of_eq (Mem.read_lt _ _ _) (pow256 8))] at r
    unfold Correlate.flag
    rw [Mem.read_prefix (n := 8) _ _ (by decide), r,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq hk (pow256 4).symm), ofNat_same]
  refine ⟨h, i, o, f, ⟨⟨Correlate.kindOf k, view h (Correlate.field h f 0).toNat, s1.toNat,
    s2.toNat, ?_⟩, ?_⟩, f1, f2, f3, up⟩
  · unfold Correlate.kindOf
    by_cases z : k.toNat = 0
    · rw [ite_eq_left z]; trivial
    · rw [ite_eq_right z]
      have e : s1.toNat = s2.toNat :=
        congrArg BitVec.toNat (same.resolve_left fun q => z (congrArg BitVec.toNat q))
      by_cases u : k.toNat < 2^31
      · rw [ite_eq_left u]; exact e
      · rw [ite_eq_right u]; exact e
  · constructor
    · exact ⟨rfl, (congrArg BitVec.toNat f1).symm, (congrArg BitVec.toNat f2).symm,
        (congrArg Correlate.kindOf f3).symm⟩
    all_goals simp only [f0, hf, hw, hi, ho, ← hA, ← hB, ← hC]
    · exact ar (Nat.le_refl _) (by omega)
    · omega
    · exact ar (by omega) (by omega)
    · omega
    · exact ar (by omega) (by omega)
    · exact ar (by omega) (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)

/-! ## The shared correlation -/

/-- Five arrays, one behind the other. -/
theorem slot {n c d : Nat} (lt : c < d) : n*c + n ≤ n*d :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_succ n c).symm) (Nat.mul_le_mul_left n lt)

/-- **One row of the shared columns, for up to `2^40` columns.** -/
theorem columns_met (rec n : W64) (hn : n.toNat ≤ 2^40) : ∃ (h : Heap) (v mean ssq d e : W64),
    Corr.Columns.pre [v, rec, mean, ssq, d, e, n] h ∧ ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = n.toNat := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := word (n := b) (by omega)
  obtain ⟨mean, h0⟩ := word (n := b + 8*(N*1)) (by omega)
  obtain ⟨ssq, h1⟩ := word (n := b + 8*(N*2)) (by omega)
  obtain ⟨d, h2⟩ := word (n := b + 8*(N*3)) (by omega)
  obtain ⟨e, h3⟩ := word (n := b + 8*(N*4)) (by omega)
  have pl : ∀ c < 4, Corr.Columns.place mean ssq d e c = b + 8*(N*(c+1))
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2
    | 3, _ => h3
    | _+4, lt => by omega
  have top : b + 8*(N*5) ≤ 2^64 := by omega
  refine ⟨(ones b (8*(N*5))).fill 8 b [], v, mean, ssq, d, e,
    ⟨by omega, ?_, ⟨fun c lc => ?_, fun c lc j lj ne => ?_⟩, fun c lc => ?_⟩, above hb⟩
  all_goals rw [← hN]
  · rw [hv]; exact (inside (Nat.le_refl _) (by omega) top).fill
  · rw [pl c lc]
    have := slot (n := N) (show c+1 < 5 by omega)
    exact (inside (by omega) (by omega) top).fill
  · rw [pl c lc, pl j lj]
    rcases Nat.lt_or_gt_of_ne ne with g | g
    · have := slot (n := N) (show c+1 < j+1 by omega)
      exact .inl (by omega)
    · have := slot (n := N) (show j+1 < c+1 by omega)
      exact .inr (by omega)
  · rw [hv, pl c lc]
    have := slot (n := N) (show 0 < c+1 by omega)
    exact .inl (by omega)

/-- **A block of rows for the sums of products, for up to `2^20` rows that are up to `2^20` words
apart, and up to `2^40` columns.** -/
theorem cross_met (step rows n : W64) (hs : step.toNat ≤ 2^20) (hr : rows.toNat ≤ 2^20)
    (hn : n.toNat ≤ 2^40) : ∃ (h : Heap) (c m w : W64),
      Corr.Cross.pre [c, m, w, step, rows, n] h ∧ ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = rows.toNat*step.toNat := ⟨_, rfl⟩
  have s1 : S ≤ 2^20*2^20 := by rw [hS]; exact Nat.mul_le_mul hr hs
  obtain ⟨c, hc⟩ := word (n := b) (by omega)
  obtain ⟨m, hm⟩ := word (n := b + 8*n.toNat) (by omega)
  obtain ⟨w, hw⟩ := word (n := b + 16*n.toNat + 8*S) (by omega)
  have top : b + (16*n.toNat + 16*S + 8) ≤ 2^64 := by omega
  refine ⟨(ones b (16*n.toNat + 16*S + 8)).fill 8 b [], c, m, w,
    ⟨by omega, by omega, ?_, fun r lt => ?_⟩, above hb⟩
  · rw [hc]; exact (inside (Nat.le_refl _) (by omega) top).fill
  · have := Nat.le_trans (Nat.mul_le_mul_right step.toNat (Nat.le_of_lt lt)) (Nat.le_of_eq hS.symm)
    rw [hc, hm, hw]
    exact ⟨⟨(inside (by omega) (by omega) top).fill, .inr (by omega)⟩,
      (inside (by omega) (by omega) top).fill, .inr (by omega)⟩

/-- If each count starts with 1 and each number is there, the count after `i` rows is `i+1`. -/
theorem count_grows {h : Heap} {l : Corr.Lanes.Args} {state count : W64} {y R : Nat}
    (start : view h count.toNat (y : Nat) = 1#64)
    (there : ∀ i < R, view h l.xone.toNat (i*l.step.toNat : Nat) = 1#64)
    (one : ∀ i < R, view h l.one.toNat (i*l.step.toNat + y : Nat) = 1#64) :
    ∀ i ≤ R, Corr.Lanes.lane h l state count y i 5 = BitVec.ofNat 64 (i+1)
  | 0, _ => start
  | i+1, le => by
    have z : view h l.xone.toNat (i*l.step.toNat : Nat) ≠ 0#64 := by rw [there i le]; decide
    rw [Corr.Lanes.lane_next z]
    show Corr.Lanes.lane h l state count y i 5 +
      view h l.one.toNat (i*l.step.toNat + y : Nat) = _
    rw [count_grows start there one i (Nat.le_of_succ_le le), one i le]
    exact (BitVec.ofNat_add (i+1) 1).symm

/-- **The lanes of pairs, for up to 32 lanes and up to `2^20` rows that are up to `2^20` words
apart.** Each number is there in all rows. -/
theorem lanes_met (step rows n : W64) (hs : step.toNat ≤ 2^20) (hr : rows.toNat ≤ 2^20)
    (hn : n.toNat ≤ 32) : ∃ (h : Heap) (a state count : W64),
      Corr.Lanes.pre [a, state, count] h ∧ (Corr.Lanes.args h a).step = step ∧
        (Corr.Lanes.args h a).rows = rows ∧ (Corr.Lanes.args h a).n = n ∧
        ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = rows.toNat*step.toNat := ⟨_, rfl⟩
  have s1 : S ≤ 2^20*2^20 := by rw [hS]; exact Nat.mul_le_mul hr hs
  have row {i : Nat} (lt : i < rows.toNat) : i*step.toNat ≤ S :=
    Nat.le_trans (Nat.mul_le_mul_right step.toNat (Nat.le_of_lt lt)) (Nat.le_of_eq hS.symm)
  obtain ⟨a, ha⟩ := word (n := b) (by omega)
  obtain ⟨x, hx⟩ := word (n := b + 72) (by omega)
  obtain ⟨xone, hxone⟩ := word (n := b + 72 + 8*(S+32)) (by omega)
  obtain ⟨vy, hvy⟩ := word (n := b + 72 + 16*(S+32)) (by omega)
  obtain ⟨ok, hok⟩ := word (n := b + 72 + 24*(S+32)) (by omega)
  obtain ⟨one, hone⟩ := word (n := b + 72 + 32*(S+32)) (by omega)
  obtain ⟨table, htable⟩ := word (n := b + 72 + 40*(S+32)) (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = b + 72 + 40*(S+32) + 8*(rows.toNat + 2) := ⟨_, rfl⟩
  obtain ⟨state, hstate⟩ := word (n := T) (by omega)
  obtain ⟨count, hcount⟩ := word (n := T + 1280) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, b + L = T + 1536 := ⟨T + 1536 - b, by omega⟩
  have top : b + L ≤ 2^64 := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = (ones b L).fill 8 b [x, xone, vy, ok, one, step, table, rows, n] :=
    ⟨_, rfl⟩
  have up : ∀ a, h.rd a = true → 2^41 ≤ a := by rw [hh]; exact above hb
  have ar {p n : Nat} {v : Bool} (lo : b ≤ p) (hi : p + 8*n ≤ b + L) : h.Array 8 p n v := by
    rw [hh]; exact (inside lo hi top).fill
  have fd (j : Nat) (lt : j < 9) :
      view h a.toNat (j : Nat) = [x, xone, vy, ok, one, step, table, rows, n].getD j 0#64 := by
    have e : BitVec.ofNat 64 (h.mem.read (b + 8*j) 8) = view h a.toNat (j : Nat) :=
      view_at (by omega)
    rw [← e, hh]
    exact listed (show 8*9 ≤ L by omega) top lt
  have get : Corr.Lanes.args h a = ⟨x, xone, vy, ok, one, step, table, rows, n⟩ := by
    unfold Corr.Lanes.args
    rw [fd 0 (by decide), fd 1 (by decide), fd 2 (by decide), fd 3 (by decide), fd 4 (by decide),
      fd 5 (by decide), fd 6 (by decide), fd 7 (by decide), fd 8 (by decide)]
    rfl
  have hold {p k : Nat} (al : p % 8 = 0) (lo : b + 8*9 ≤ p) (hi : p + 8*k + 8 ≤ b + L) :
      view h p (k : Nat) = 1#64 := by
    rw [hh]; exact behind (by omega) al lo hi
  have pl : ∀ c < 6, Corr.Lanes.place state count c = T + 256*c
    | 0, _ => by show state.toNat + _ = _; rw [hstate]
    | 1, _ => by show state.toNat + _ = _; rw [hstate]
    | 2, _ => by show state.toNat + _ = _; rw [hstate]
    | 3, _ => by show state.toNat + _ = _; rw [hstate]
    | 4, _ => by show state.toNat + _ = _; rw [hstate]
    | 5, _ => hcount
    | _+6, lt => by omega
  have reads {q M : Nat} (lo : b ≤ q) (hi : q + 8*M ≤ T) : Corr.Lanes.Reads h state count n q M :=
    ⟨ar lo (by omega), fun c lc => .inl (by rw [pl c lc]; omega)⟩
  have panel {w : W64} {M : Nat} (lo : b ≤ w.toNat) (hi : w.toNat + 8*S + 8*M ≤ T) (i : Nat)
      (lt : i < rows.toNat) :
      Corr.Lanes.Reads h state count n (w.toNat + 8*(i*step.toNat)) M := by
    have := row lt
    exact reads (by omega) (by omega)
  have grow (y : Nat) (ly : y < n.toNat) := count_grows (h := h) (state := state)
    (l := ⟨x, xone, vy, ok, one, step, table, rows, n⟩) (y := y) (R := rows.toNat)
    (by rw [hcount]; exact hold (by omega) (by omega) (by omega))
    (fun i lt => by
      have := row lt
      show view h xone.toNat (i*step.toNat : Nat) = _
      rw [hxone]; exact hold (by omega) (by omega) (by omega))
    (fun i lt => by
      have := row lt
      show view h one.toNat (i*step.toNat + y : Nat) = _
      rw [hone]; exact hold (by omega) (by omega) (by omega))
  refine ⟨h, a, state, count, ⟨⟨x, xone, vy, ok, one, step, table, rows, n⟩, ?_⟩, by rw [get],
    by rw [get], by rw [get], up⟩
  exact {
    args := get.symm
    fields := by rw [ha]; exact ar (Nat.le_refl _) (by omega)
    small := hn
    rows := show rows.toNat < 2^63 by omega
    out := ⟨fun c lc => by
        show h.Array 8 _ n.toNat true
        rw [pl c lc]; exact ar (by omega) (by omega),
      fun c lc d ld ne => by
        show Apart _ (8*n.toNat) _ (8*n.toNat)
        rw [pl c lc, pl d ld]
        rcases Nat.lt_or_gt_of_ne ne with g | g
        · exact .inl (by omega)
        · exact .inr (by omega)⟩
    xone := panel (w := xone) (by omega) (by omega)
    x := panel (w := x) (by omega) (by omega)
    vy := panel (w := vy) (M := n.toNat) (by omega) (by omega)
    ok := panel (w := ok) (M := n.toNat) (by omega) (by omega)
    one := panel (w := one) (M := n.toNat) (by omega) (by omega)
    table := ⟨rows.toNat + 2, reads (q := table.toNat) (by omega) (by omega), fun i lt y ly => by
      have lt : i < rows.toNat := lt
      rw [grow y ly (i+1) lt, small (n := i+1+1) (by omega)]
      omega⟩ }

end AsIf.Machine.Lines.Witness
