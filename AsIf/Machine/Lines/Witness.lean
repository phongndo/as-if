import AsIf.Machine.Example
import AsIf.Machine.Lines.Corr
import AsIf.Machine.Lines.Correlate
import AsIf.Machine.Lines.Uniform
import AsIf.Machine.Lines.UniformGroups

/-!
The hypotheses of the contracts for the line filters and for the shared correlation hold together.

`exists_start` gives a state right before a call, with any arguments and any heap that has nothing
below `2^41`: these are all hypotheses of `Transforms` before the precondition. The theorems
`..._met` give a heap and arguments with the precondition, for all sizes up to a bound. In `ones`
each word is 1, so that the rows of `lanes_met` are all there and its counts grow. `block_met` has
any numbers, and gives the hypotheses of `Corr.Lanes.held_next` too.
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

/-- **The loop over the groups, for up to `2^16` lines, lengths up to `2^40`, and up to `2^20`
places on both sides of a line of the input.** A line of the output has no such places. -/
theorem uniform_groups_met (lines length size s1 s2 : W64) (hn : lines.toNat ≤ 2^16)
    (l0 : 0 < length.toNat) (hl : length.toNat ≤ 2^40) (h1 : s1.toNat ≤ 2^20)
    (h2 : s2.toNat ≤ 2^20) (hs : size.toNat ≤ s1.toNat + s2.toNat + 1) :
    ∃ (h : Heap) (ib ob : W64), UniformGroups.pre [ib, ob, lines, length, size] h ∧
      UniformGroups.width h ib = length.toNat + s1.toNat + s2.toNat ∧
      UniformGroups.width h ob = length.toNat ∧ ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = lines.toNat/16 := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = G*(length.toNat + s1.toNat + s2.toNat) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = G*length.toNat := ⟨_, rfl⟩
  have i1 : I ≤ 2^12*(2^40 + 2^20 + 2^20) := by rw [hI]; exact Nat.mul_le_mul (by omega) (by omega)
  have o1 : O ≤ 2^12*2^40 := by rw [hO]; exact Nat.mul_le_mul (by omega) hl
  obtain ⟨ib, hi⟩ := word (n := b) (by omega)
  obtain ⟨ob, ho⟩ := word (n := b + 48) (by omega)
  obtain ⟨di, hx⟩ := word (n := b + 96) (by omega)
  obtain ⟨dq, hy⟩ := word (n := b + 96 + 8*(16*I)) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = 96 + 8*(16*I) + 8*(16*O) := ⟨_, rfl⟩
  have top : b + L ≤ 2^64 := by omega
  obtain ⟨l, el⟩ : ∃ l, l = [di, 1#64, length, 1#64, s1, s2, dq, 1#64, length, 1#64, 0#64, 0#64] :=
    ⟨_, rfl⟩
  have ll : l.length = 12 := by rw [el]; rfl
  obtain ⟨h, hh⟩ : ∃ h, h = (ones b L).fill 8 b l := ⟨_, rfl⟩
  have up : ∀ a, h.rd a = true → 2^41 ≤ a := by rw [hh]; exact above hb
  have ar {p n : Nat} {v : Bool} (lo : b ≤ p) (hi : p + 8*n ≤ b + L) : h.Array 8 p n v := by
    rw [hh]; exact (inside lo hi top).fill
  have fi (j : Nat) (lt : j < 6) : UniformGroups.field h ib j = l.getD j 0#64 := by
    unfold UniformGroups.field
    rw [hi, hh]
    exact listed (by omega) top (by omega)
  have fo (j : Nat) (lt : j < 6) : UniformGroups.field h ob j = l.getD (6 + j) 0#64 := by
    unfold UniformGroups.field
    rw [ho, hh, show b + 48 + 8*j = b + 8*(6 + j) by omega]
    exact listed (by omega) top (by omega)
  have d0 : UniformGroups.data h ib = di := (fi 0 (by decide)).trans (by rw [el]; rfl)
  have d1 : UniformGroups.data h ob = dq := (fo 0 (by decide)).trans (by rw [el]; rfl)
  have wi : UniformGroups.width h ib = length.toNat + s1.toNat + s2.toNat := by
    unfold UniformGroups.width
    rw [fi 2 (by decide), fi 4 (by decide), fi 5 (by decide), el]; rfl
  have wo : UniformGroups.width h ob = length.toNat := by
    unfold UniformGroups.width
    rw [fo 2 (by decide), fo 4 (by decide), fo 5 (by decide), el]; rfl
  refine ⟨h, ib, ob, ⟨by omega, fun _ => ?_⟩, wi, wo, up⟩
  exact {
    l0 := l0
    si := by rw [hi]; exact ar (Nat.le_refl _) (by omega)
    so := by rw [ho]; exact ar (by omega) (by omega)
    wi := by rw [wi]; omega
    wo := Nat.le_of_eq wo.symm
    ai := by rw [d0, hx, wi, ← hG, ← hI]; exact ar (by omega) (by omega)
    ao := by rw [d1, hy, wo, ← hG, ← hO]; exact ar (by omega) (by omega)
    ap := by rw [d0, d1, hx, hy, wi, wo, ← hG, ← hI, ← hO]; exact .inl (by omega)
    ti := by rw [hi, d1, hy, wo, ← hG, ← hO]; exact .inl (by omega)
    to := by rw [ho, d1, hy, wo, ← hG, ← hO]; exact .inl (by omega) }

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

/-! ## A block of rows with any numbers

`lanes_met` has the hypotheses of the code. `Corr.Lanes.held_next` has more: the block holds the
next rows of two columns, and the memory holds what the loop over all rows has before them. -/

section
open Corr.Lanes
open SharedCorrWords (codeLane)

/-- Word `k` from `b` on is `W k`, in `L` bytes. -/
def words (b L : Nat) (W : Nat → W64) : Heap where
  mem := fun a => cond (span b L a) (BitVec.ofNat 8 ((W ((a-b)/8)).toNat / 256^((a-b)%8))) 0#8
  rd := span b L
  wr := span b L
  live := fun _ => none
  out := fun a e => by
    show cond (span b L a) _ _ = _
    rw [e]; rfl
  sub := fun _ h => h

variable {b L p : Nat} {W : Nat → W64}

theorem words_in {k n : Nat} {w : Bool} (lo : b ≤ p) (hi : p + k*n ≤ b + L) (top : b + L ≤ 2^64) :
    (words b L W).Array k p n w :=
  ⟨by omega, fun a s => by
    have := span_iff.1 s
    cases w <;> exact span_iff.2 (by omega)⟩

theorem words_at {i j : Nat} (e : p + 8*j = b + 8*i) (hi : 8*i + 8 ≤ L) :
    view (words b L W) p (j : Nat) = W i := by
  have r : (words b L W).mem.read (p + 8*j) 8 = (W i).toNat % 256^8 := by
    refine Mem.read_eq fun k lt => ?_
    have s : span b L (p + 8*j + k) = true := span_iff.2 (by omega)
    have d : (p + 8*j + k - b) / 8 = i := by omega
    have m : (p + 8*j + k - b) % 8 = k := by omega
    show (cond (span b L (p + 8*j + k)) (BitVec.ofNat 8 ((W ((p + 8*j + k - b)/8)).toNat /
      256^((p + 8*j + k - b)%8))) 0#8 : Byte).toNat = _
    rw [s, d, m]
    exact BitVec.toNat_ofNat _ 8
  have g : BitVec.ofNat 64 ((words b L W).mem.read (p + 8*j) 8) =
      view (words b L W) p (j : Nat) := view_at (by omega)
  rw [← g, r, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (W i).isLt (pow256 8).symm), ofNat_same]

/-- The struct, five panels with `S` words each, the table with `R` words, the five sums with 32
words each, and the counts. -/
def data (S R : Nat) (head : List W64) (x xone vy ok one table : Nat → W64)
    (sums : Nat → Nat → W64) (count : Nat → W64) (t : Nat) : W64 :=
  if t < 9 then head.getD t 0#64 else
  if t < 9 + S then x (t - 9) else
  if t < 9 + 2*S then xone (t - (9 + S)) else
  if t < 9 + 3*S then vy (t - (9 + 2*S)) else
  if t < 9 + 4*S then ok (t - (9 + 3*S)) else
  if t < 9 + 5*S then one (t - (9 + 4*S)) else
  if t < 9 + 5*S + R then table (t - (9 + 5*S)) else
  if t < 9 + 5*S + R + 160 then sums ((t - (9 + 5*S + R)) / 32) ((t - (9 + 5*S + R)) % 32) else
    count (t - (9 + 5*S + R + 160))

section
variable {S R r : Nat} {head : List W64} {x xone vy ok one table count : Nat → W64}
  {sums : Nat → Nat → W64}

local macro "pick " f:term : tactic => `(tactic| (
  unfold data
  (repeat' split) <;> first | omega | exact congrArg $f (by omega)))

theorem data_head (lt : r < 9) :
    data S R head x xone vy ok one table sums count r = head.getD r 0#64 := ite_eq_left lt
theorem data_x (lt : r < S) :
    data S R head x xone vy ok one table sums count (9 + r) = x r := by pick x
theorem data_xone (lt : r < S) :
    data S R head x xone vy ok one table sums count (9 + S + r) = xone r := by pick xone
theorem data_vy (lt : r < S) :
    data S R head x xone vy ok one table sums count (9 + 2*S + r) = vy r := by pick vy
theorem data_ok (lt : r < S) :
    data S R head x xone vy ok one table sums count (9 + 3*S + r) = ok r := by pick ok
theorem data_one (lt : r < S) :
    data S R head x xone vy ok one table sums count (9 + 4*S + r) = one r := by pick one
theorem data_table (lt : r < R) :
    data S R head x xone vy ok one table sums count (9 + 5*S + r) = table r := by pick table
theorem data_count :
    data S R head x xone vy ok one table sums count (9 + 5*S + R + 160 + r) = count r := by
  pick count
theorem data_sums {c : Nat} (lc : c < 5) (lr : r < 32) :
    data S R head x xone vy ok one table sums count (9 + 5*S + R + (32*c + r)) = sums c r := by
  have d : (9 + 5*S + R + (32*c + r) - (9 + 5*S + R)) / 32 = c := by omega
  have m : (9 + 5*S + R + (32*c + r) - (9 + 5*S + R)) % 32 = r := by omega
  unfold data
  (repeat' split) <;> first | omega | rw [d, m]

end

theorem cell {k s y : Nat} (lt : y < s) : (k*s + y) / s = k ∧ (k*s + y) % s = y := by
  have pos : 0 < s := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
  exact ⟨Nat.zero_add k, rfl⟩

/-- The five sums by their places. -/
def nth (s : SharedCorr.Pair W64) : Nat → W64
  | 0 => s.mx
  | 1 => s.my
  | 2 => s.sx
  | 3 => s.sy
  | _ => s.c

/-- **The hypotheses of `held_next` hold together with those of the code**, for any numbers, any
missing ones and any table, after any number `a` of rows up to `2^40`. The block has up to `2^20`
rows that are up to `2^20` words apart, and up to 32 lanes, but no more than a row has words. -/
theorem block_met (step rows n : W64) (a : Nat) (inv : Nat → W64) (unit : W64) (mx : Nat → Bool)
    (my : Nat → Nat → Bool) (u : Nat → W64) (v : Nat → Nat → W64) (s0 : 0 < step.toNat)
    (hs : step.toNat ≤ 2^20) (hr : rows.toNat ≤ 2^20) (hn : n.toNat ≤ 32)
    (ns : n.toNat ≤ step.toNat) (ha : a ≤ 2^40) :
    ∃ (h : Heap) (p state count : W64), pre [p, state, count] h ∧ (args h p).step = step ∧
      (args h p).rows = rows ∧ (args h p).n = n ∧
      (∀ k ≤ a + rows.toNat, view h (args h p).table.toNat (k : Nat) = inv k) ∧
      (∀ y < n.toNat, Block h (args h p) y unit mx (my y) u (v y) a rows.toNat ∧
        Near (pair (held h state count y)) (codeLane (Corr.ops inv) unit mx (my y) u (v y) a).2 ∧
        held h state count y 5 =
          BitVec.ofNat 64 (codeLane (Corr.ops inv) unit mx (my y) u (v y) a).1) ∧
      ∀ a, h.rd a = true → 2^41 ≤ a := by
  obtain ⟨b, hb⟩ : ∃ b : Nat, b = 2^41 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = rows.toNat*step.toNat := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = a + rows.toNat + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 9 + 5*S + R := ⟨_, rfl⟩
  have s1 : S ≤ 2^20*2^20 := by rw [hS]; exact Nat.mul_le_mul hr hs
  have row {i : Nat} (lt : i < rows.toNat) : i*step.toNat + step.toNat ≤ S := by
    have := Nat.mul_le_mul_right step.toNat (show i + 1 ≤ rows.toNat from lt)
    rw [Nat.succ_mul] at this
    exact Nat.le_trans this (Nat.le_of_eq hS.symm)
  obtain ⟨p, hp⟩ := word (n := b) (by omega)
  obtain ⟨x, hx⟩ := word (n := b + 8*9) (by omega)
  obtain ⟨xone, hxone⟩ := word (n := b + 8*(9 + S)) (by omega)
  obtain ⟨vy, hvy⟩ := word (n := b + 8*(9 + 2*S)) (by omega)
  obtain ⟨ok, hok⟩ := word (n := b + 8*(9 + 3*S)) (by omega)
  obtain ⟨one, hone⟩ := word (n := b + 8*(9 + 4*S)) (by omega)
  obtain ⟨table, htable⟩ := word (n := b + 8*(9 + 5*S)) (by omega)
  obtain ⟨state, hstate⟩ := word (n := b + 8*T) (by omega)
  obtain ⟨count, hcount⟩ := word (n := b + 8*(T + 160)) (by omega)
  obtain ⟨W, hW⟩ : ∃ W, W = data S R [x, xone, vy, ok, one, step, table, rows, n]
      (fun t => u (a + t/step.toNat)) (fun t => if mx (a + t/step.toNat) then 1#64 else 0#64)
      (fun t => if my (t%step.toNat) (a + t/step.toNat) then
        v (t%step.toNat) (a + t/step.toNat) else 0#64)
      (fun t => if my (t%step.toNat) (a + t/step.toNat) then unit else 0#64)
      (fun t => if my (t%step.toNat) (a + t/step.toNat) then 1#64 else 0#64) inv
      (fun c y => nth (codeLane (Corr.ops inv) unit mx (my y) u (v y) a).2 c)
      (fun y => BitVec.ofNat 64 (codeLane (Corr.ops inv) unit mx (my y) u (v y) a).1) := ⟨_, rfl⟩
  have top : b + 8*(T + 192) ≤ 2^64 := by omega
  obtain ⟨h, hh⟩ : ∃ h, h = words b (8*(T + 192)) W := ⟨_, rfl⟩
  have up : ∀ a, h.rd a = true → 2^41 ≤ a := fun a r => by
    rw [hh] at r
    exact Nat.le_trans (Nat.le_of_eq hb.symm) ((span_iff (p := b) (n := 8*(T + 192))).1 r).1
  have ar {q m : Nat} {w : Bool} (lo : b ≤ q) (hi : q + 8*m ≤ b + 8*(T + 192)) :
      h.Array 8 q m w := by rw [hh]; exact words_in lo hi top
  have is {q j : Nat} (i : Nat) (e : q + 8*j = b + 8*i) (lt : i < T + 192) :
      view h q (j : Nat) = W i := by rw [hh]; exact words_at e (by omega)
  have fd (j : Nat) (lt : j < 9) :
      view h p.toNat (j : Nat) = [x, xone, vy, ok, one, step, table, rows, n].getD j 0#64 := by
    rw [is j (by omega) (by omega), hW]; exact data_head lt
  have get : args h p = ⟨x, xone, vy, ok, one, step, table, rows, n⟩ := by
    unfold args
    rw [fd 0 (by decide), fd 1 (by decide), fd 2 (by decide), fd 3 (by decide), fd 4 (by decide),
      fd 5 (by decide), fd 6 (by decide), fd 7 (by decide), fd 8 (by decide)]
    rfl
  have tab : ∀ k ≤ a + rows.toNat, view h table.toNat (k : Nat) = inv k := fun k le => by
    rw [is (9 + 5*S + k) (by omega) (by omega), hW]; exact data_table (by omega)
  have sum (c y : Nat) (lc : c < 5) (ly : y < n.toNat) : view h (state.toNat + 256*c) (y : Nat) =
      nth (codeLane (Corr.ops inv) unit mx (my y) u (v y) a).2 c := by
    rw [is (9 + 5*S + R + (32*c + y)) (by omega) (by omega), hW]
    exact data_sums lc (by omega)
  have num (y : Nat) (ly : y < n.toNat) : view h count.toNat (y : Nat) =
      BitVec.ofNat 64 (codeLane (Corr.ops inv) unit mx (my y) u (v y) a).1 := by
    rw [is (9 + 5*S + R + 160 + y) (by omega) (by omega), hW]; exact data_count
  have same (y : Nat) (ly : y < n.toNat) : pair (held h state count y) =
      (codeLane (Corr.ops inv) unit mx (my y) u (v y) a).2 := by
    show SharedCorr.Pair.mk (view h (state.toNat + 256*0) (y : Nat))
      (view h (state.toNat + 256*1) (y : Nat)) (view h (state.toNat + 256*2) (y : Nat))
      (view h (state.toNat + 256*3) (y : Nat)) (view h (state.toNat + 256*4) (y : Nat)) = _
    rw [sum 0 y (by decide) ly, sum 1 y (by decide) ly, sum 2 y (by decide) ly,
      sum 3 y (by decide) ly, sum 4 y (by decide) ly]
    rfl
  have B (y : Nat) (ly : y < n.toNat) : Block h ⟨x, xone, vy, ok, one, step, table, rows, n⟩ y
      unit mx (my y) u (v y) a rows.toNat := by
    have at0 (k : Nat) : k*step.toNat / step.toNat = k := Nat.mul_div_cancel k s0
    have ys : y < step.toNat := by omega
    constructor
    · intro k lt
      have := row lt
      show (view h xone.toNat (k*step.toNat : Nat) == 0#64) = _
      rw [is (9 + S + k*step.toNat) (by omega) (by omega), hW, data_xone (by omega), at0]
      cases mx (a + k) <;> rfl
    · intro k lt _
      have := row lt
      show view h x.toNat (k*step.toNat : Nat) = _
      rw [is (9 + k*step.toNat) (by omega) (by omega), hW, data_x (by omega), at0]
    · intro k lt
      have := row lt
      obtain ⟨d, m⟩ := cell (k := k) ys
      show view h vy.toNat (k*step.toNat + y : Nat) = _
      rw [is (9 + 2*S + (k*step.toNat + y)) (by omega) (by omega), hW, data_vy (by omega), d, m]
    · intro k lt
      have := row lt
      obtain ⟨d, m⟩ := cell (k := k) ys
      show view h ok.toNat (k*step.toNat + y : Nat) = _
      rw [is (9 + 3*S + (k*step.toNat + y)) (by omega) (by omega), hW, data_ok (by omega), d, m]
    · intro k lt
      have := row lt
      obtain ⟨d, m⟩ := cell (k := k) ys
      show view h one.toNat (k*step.toNat + y : Nat) = _
      rw [is (9 + 4*S + (k*step.toNat + y)) (by omega) (by omega), hW, data_one (by omega), d, m]
  have pl : ∀ c < 6, place state count c = b + 8*T + 256*c
    | 0, _ => by show state.toNat + _ = _; rw [hstate]
    | 1, _ => by show state.toNat + _ = _; rw [hstate]
    | 2, _ => by show state.toNat + _ = _; rw [hstate]
    | 3, _ => by show state.toNat + _ = _; rw [hstate]
    | 4, _ => by show state.toNat + _ = _; rw [hstate]
    | 5, _ => by show count.toNat = _; rw [hcount]; omega
    | _+6, lt => by omega
  have reads {q M : Nat} (lo : b ≤ q) (hi : q + 8*M ≤ b + 8*T) : Reads h state count n q M :=
    ⟨ar lo (by omega), fun c lc => .inl (by rw [pl c lc]; omega)⟩
  have panel {w : W64} {M : Nat} (lo : b ≤ w.toNat) (hi : w.toNat + 8*S ≤ b + 8*T)
      (le : M ≤ step.toNat) (i : Nat) (lt : i < rows.toNat) :
      Reads h state count n (w.toNat + 8*(i*step.toNat)) M := by
    have := row lt
    exact reads (by omega) (by omega)
  refine ⟨h, p, state, count, ⟨⟨x, xone, vy, ok, one, step, table, rows, n⟩, ?_⟩, by rw [get],
    by rw [get], by rw [get], by rw [get]; exact tab, fun y ly => ⟨by rw [get]; exact B y ly,
      by rw [same y ly]; exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl⟩, num y ly⟩, up⟩
  exact {
    args := get.symm
    fields := by rw [hp]; exact ar (Nat.le_refl _) (by omega)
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
    xone := panel (w := xone) (by omega) (by omega) s0
    x := panel (w := x) (by omega) (by omega) s0
    vy := panel (w := vy) (M := n.toNat) (by omega) (by omega) ns
    ok := panel (w := ok) (M := n.toNat) (by omega) (by omega) ns
    one := panel (w := one) (M := n.toNat) (by omega) (by omega) ns
    table := ⟨R, reads (q := table.toNat) (by omega) (by omega), fun i lt y ly => by
      have lt : i < rows.toNat := lt
      have B := B y ly
      have le := codeLane_le (Corr.ops inv) unit mx (my y) u (v y) (a + (i+1))
      have r := (lane_rel (R := Eq) (h := h) (l := ⟨x, xone, vy, ok, one, step, table, rows, n⟩)
        (state := state) (count := count) (y := y) (fun _ _ _ _ _ _ e => e ▸ rfl) (same y ly)
        (num y ly) (i+1) (by omega) (fun k le => tab k (by omega))
        ⟨fun k g => B.xone k (by omega), fun k g => B.x k (by omega), fun k g => B.vy k (by omega),
          fun k g => B.ok k (by omega), fun k g => B.one k (by omega)⟩).2
      rw [r, small (by omega)]
      omega⟩ }

end

end AsIf.Machine.Lines.Witness
