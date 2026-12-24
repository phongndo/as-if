import AsIf.Machine.Lines
import AsIf.Machine.Math64.Exact

/-!
The contracts of `as_if_correlate_line` and `as_if_correlate_group`: the arrays hold what
`LineBatch.correlateLine` and `LineBatch.correlateGroup` make.

The filter is a struct in memory with a pointer to the middle weight, the two sizes and `symmetric`.
`part` is the running sum of one result and `mem` the array with the first `n` results, in the order
of the machine code. `W` is the number of lines: 1 or 16. `same` says that a line of the group is
what the function for one line makes.
-/

namespace AsIf.Machine.Lines

open AsIf.Math64 AsIf.Optimizations Sym

namespace Correlate

/-! ## The filter in memory -/

/-- The word `j` of the struct, and its field `symmetric`, which has 4 bytes. -/
def field (h : Heap) (f : W64) (j : Nat) : W64 := BitVec.ofNat 64 (h.mem.read (f.toNat + 8*j) 8)
def flag (h : Heap) (f : W64) : W64 := BitVec.ofNat 64 (h.mem.read (f.toNat + 24) 4)

/-- What `symmetric` says as a number with 32 bits and a sign. -/
def kindOf (s : W64) : LineBatch.Kind :=
  if s.toNat = 0 then .general else if s.toNat < 2^31 then .symmetric else .antisymmetric

/-- `F` is the filter of the struct. -/
structure IsFilter (h : Heap) (f : W64) (F : LineBatch.Filter W64) : Prop where
  fw : F.fw = view h (field h f 0).toNat
  size1 : F.size1 = (field h f 1).toNat
  size2 : F.size2 = (field h f 2).toNat
  kind : F.kind = kindOf (flag h f)

theorem filter_ext {F F' : LineBatch.Filter W64} (a : F'.kind = F.kind) (b : F'.fw = F.fw)
    (c : F'.size1 = F.size1) (d : F'.size2 = F.size2) : F' = F := by
  cases F; cases F'; cases a; cases b; cases c; cases d; rfl

/-- There is only one. -/
theorem IsFilter.only {h : Heap} {f : W64} {F F' : LineBatch.Filter W64} (a : IsFilter h f F)
    (b : IsFilter h f F') : F' = F :=
  filter_ext (b.kind.trans a.kind.symm) (b.fw.trans a.fw.symm) (b.size1.trans a.size1.symm)
    (b.size2.trans a.size2.symm)

/-- The numbers that the function reads for a filter: the struct, the weights around their middle,
and the `W` lines with `size1` rows before and `size2` rows behind the results. -/
structure Good (W : Nat) (i o length f : W64) (h : Heap) (F : LineBatch.Filter W64) : Prop where
  is : IsFilter h f F
  fields : h.Array 8 f.toNat 4 false
  before : 8*F.size1 ≤ (field h f 0).toNat
  weights : h.Array 8 ((field h f 0).toNat - 8*F.size1) (F.size1 + F.size2 + 1) false
  above : 8*(W*F.size1) ≤ i.toNat
  lines : h.Array 8 (i.toNat - 8*(W*F.size1)) (W*(F.size1 + length.toNat + F.size2)) false
  out : h.Array 8 o.toNat (W*length.toNat) true
  apart : Apart f.toNat (8*4) o.toNat (8*(W*length.toNat))
  apart' : Apart ((field h f 0).toNat - 8*F.size1) (8*(F.size1 + F.size2 + 1)) o.toNat
    (8*(W*length.toNat))
  apart'' : Apart (i.toNat - 8*(W*F.size1)) (8*(W*(F.size1 + length.toNat + F.size2))) o.toNat
    (8*(W*length.toNat))

/-- The output meets nothing that the function reads. A filter that counts as symmetric or
antisymmetric has as many weights before its middle as behind it. -/
def pre (W : Nat) : List W64 → Heap → Prop
  | [i, o, length, f], h => ∃ F, Good W i o length f h F
  | _, _ => False

/-- The line that `LineBatch.correlateLine` makes is in the array, and nothing else has changed. -/
def linePost : List W64 → Heap → List W64 → Heap → Prop
  | [i, o, length, f], h, vs, K => vs = [] ∧ ∀ A, Doubles A → ∀ F, IsFilter h f F →
      Out h o.toNat length.toNat (LineBatch.correlateLine A F length.toNat
        (view h i.toNat) (view h o.toNat)) K
  | _, _, _, _ => False

/-- The same for `LineBatch.correlateGroup` with 16 lines and 8 results at once. -/
def groupPost : List W64 → Heap → List W64 → Heap → Prop
  | [i, o, length, f], h, vs, K => vs = [] ∧ ∀ A, Doubles A → ∀ F, IsFilter h f F → ∀ junk,
      Out h o.toNat (16*length.toNat) (LineBatch.correlateGroup A F 2 8 length.toNat junk
        (view h i.toNat) (view h o.toNat)) K
  | _, _, _, _ => False

def line (c : Call) : HCallee := ⟨{ c with heap := true }, pre 1, linePost⟩
def group (c : Call) : HCallee := ⟨{ c with heap := true }, pre 16, groupPost⟩

/-! ## One result -/

/-- The sum with `t` terms after the first one. -/
def part (F : LineBatch.Filter W64) (x : LineBatch.Mem W64) (t : Nat) : W64 :=
  LineBatch.loop (fun t a => F.term steps a (x (t - F.size1)) (x (-(t - F.size1)))
    (F.fw (t - F.size1))) t (dmul (x F.first) (F.fw F.first))

theorem part_zero (F : LineBatch.Filter W64) (x : LineBatch.Mem W64) :
    part F x 0 = dmul (x F.first) (F.fw F.first) := rfl

theorem part_succ (F : LineBatch.Filter W64) (x : LineBatch.Mem W64) (t : Nat) :
    part F x (t+1) = F.term steps (part F x t) (x (t - F.size1)) (x (-(t - F.size1)))
      (F.fw (t - F.size1)) := rfl

/-- Only a few of the steps matter. -/
theorem at_eq {A : LineBatch.Steps W64} (D : Doubles A) (F : LineBatch.Filter W64)
    (x : LineBatch.Mem W64) : F.at A x = part F x F.count := by
  unfold LineBatch.Filter.at part
  have t : F.term A = F.term steps := by
    unfold LineBatch.Filter.term
    funext s a b w
    rw [D.even, D.odd, D.plain]
    rfl
  rw [t, D.first]

/-! ## The array -/

/-- The numbers around the place `e` of the line that it belongs to. -/
def around (v : LineBatch.Mem W64) (W : Nat) (e : Int) : LineBatch.Mem W64 := fun j => v (e + j*W)

/-- The array with the first `n` results. -/
def mem (F : LineBatch.Filter W64) (W : Nat) (v o : LineBatch.Mem W64) (n : Nat) :
    LineBatch.Mem W64 :=
  fun e => if 0 ≤ e ∧ e < n then part F (around v W e) F.count else o e

theorem mem_zero (F : LineBatch.Filter W64) (W : Nat) (v o : LineBatch.Mem W64) :
    mem F W v o 0 = o := funext fun e => ite_eq_right (by omega)

theorem mem_new {F : LineBatch.Filter W64} {W : Nat} {v o : LineBatch.Mem W64} {n H k : Nat}
    (lt : k < H) : mem F W v o (n+H) (n + k : Nat) = part F (around v W (n + k : Nat)) F.count :=
  ite_eq_left (by omega)

theorem mem_old {F : LineBatch.Filter W64} {W : Nat} {v o : LineBatch.Mem W64} {n H i : Nat}
    (c : i < n ∨ n + H ≤ i) : mem F W v o (n+H) i = mem F W v o n i := by
  unfold mem
  by_cases d : i < n
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One more result. -/
theorem mem_succ (F : LineBatch.Filter W64) (W : Nat) (v o : LineBatch.Mem W64) (n : Nat) :
    LineBatch.set (mem F W v o n) n (part F (around v W n) F.count) = mem F W v o (n+1) := by
  funext e
  unfold mem LineBatch.set
  dsimp only
  by_cases c : e = n
  · subst c; rw [ite_eq_left rfl, ite_eq_left (by omega)]
  · rw [ite_eq_right c]
    by_cases d : 0 ≤ e ∧ e < n
    · rw [ite_eq_left d, ite_eq_left (by omega)]
    · rw [ite_eq_right d, ite_eq_right (by omega)]

theorem line_eq {A : LineBatch.Steps W64} (D : Doubles A) (F : LineBatch.Filter W64)
    (length : Nat) (v o : LineBatch.Mem W64) :
    LineBatch.correlateLine A F length v o = mem F 1 v o length := by
  rw [LineBatch.correlateLine_eq]
  funext e
  rw [LineBatch.loop_set (fun e => F.at A fun j => v (e + j))]
  unfold mem around
  split
  · rw [at_eq D]
    exact congrArg (part F · F.count) (funext fun j => congrArg v (by omega))
  · rfl

theorem group_eq {A : LineBatch.Steps W64} (D : Doubles A) (F : LineBatch.Filter W64)
    {length : Nat} (junk v o : LineBatch.Mem W64) {i : Nat} (lt : i < 16*length) :
    LineBatch.correlateGroup A F 2 8 length junk v o i = mem F 16 v o (16*length) i := by
  have e := congrFun (LineBatch.correlate_lane A F (m := 2) (H := 8) (k := i % 16) (by omega) length
    junk v o) (i / 16 : Nat)
  rw [line_eq D] at e
  unfold LineBatch.lane at e
  have p : ((i / 16 : Nat) : Int) * (2*8 : Nat) + (i % 16 : Nat) = i := by omega
  rw [p] at e
  rw [e]
  unfold mem
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  exact congrArg (part F · F.count) (funext fun j => congrArg v (by omega))

/-- **Line `k` of a group is the line that the function for one line makes**, if both read the same
numbers and the same filter. A NaN counts as any other one. `LineBatch.batch_eq` asks the two pieces
of code for equal words, so this says it up to which NaN. -/
theorem same {i o i' o' length f f' : W64} {h K h' K' : Heap} {k : Nat} (hk : k < 16)
    {F : LineBatch.Filter W64} (F1 : IsFilter h f F) (F2 : IsFilter h' f' F)
    (g : groupPost [i, o, length, f] h [] K) (l : linePost [i', o', length, f'] h' [] K')
    (e : ∀ j : Int, -F.size1 ≤ j → j < length.toNat + F.size2 →
      view h' i'.toNat j = view h i.toNat (j*16 + k)) {n : Nat} (hn : n < length.toNat) :
    Like (view K o.toNat (16*n + k : Nat)) (view K' o'.toNat n) := by
  have a := (g.2 _ steps_doubles F F1 (view h o.toNat)).like (16*n + k) (by omega)
  have b := (l.2 _ steps_doubles F F2).like n hn
  rw [group_eq steps_doubles F _ _ _ (by omega)] at a
  rw [line_eq steps_doubles] at b
  unfold mem at a b
  rw [ite_eq_left (by omega)] at a b
  rw [← at_eq steps_doubles] at a b
  rw [F.at_congr steps (y := around (view h i.toNat) 16 (16*n + k : Nat))
    fun j j0 j1 => by
      unfold around
      rw [e _ (by omega) (by omega)]
      exact congrArg _ (by omega)] at b
  exact a.trans b.symm

/-! ## Where the loops are -/

/-- The first `n` results are there, and there are more. -/
structure Results (F : LineBatch.Filter W64) (W : Nat) (i o length : W64) (h : Heap) (n : Nat)
    (K : Heap) : Prop where
  lt : n < W*length.toNat
  out : Out h o.toNat (W*length.toNat) (mem F W (view h i.toNat) (view h o.toNat) n) K

/-- The function for one line keeps the sum `s` of the next result in the array. -/
structure Terms (F : LineBatch.Filter W64) (i o length : W64) (h : Heap) (n t : Nat) (s : W64)
    (K : Heap) : Prop where
  lt : n < 1*length.toNat
  more : t < F.count
  sum : Like s (part F (around (view h i.toNat) 1 n) t)
  out : Out h o.toNat (1*length.toNat)
    (LineBatch.set (mem F 1 (view h i.toNat) (view h o.toNat) n) n
    (part F (around (view h i.toNat) 1 n) t)) K

/-- A symmetric or antisymmetric filter has as many weights before the middle as behind it. -/
theorem half (F : LineBatch.Filter W64) (k : F.kind ≠ .general) :
    F.count = F.size1 ∧ F.first = 0 ∧ F.size2 = F.size1 := by
  obtain ⟨kind, fw, size1, size2, odd⟩ := F
  unfold LineBatch.Filter.count LineBatch.Filter.first
  cases kind
  · exact ⟨rfl, rfl, odd.symm⟩
  · exact ⟨rfl, rfl, odd.symm⟩
  · exact absurd rfl k

theorem whole {F : LineBatch.Filter W64} (k : F.kind = .general) :
    F.count = F.size1 + F.size2 ∧ F.first = F.size2 := by
  unfold LineBatch.Filter.count LineBatch.Filter.first
  rw [k]; exact ⟨rfl, rfl⟩

section
variable {F : LineBatch.Filter W64} {i o length : W64} {h K : Heap} {n t : Nat} {s : W64}

theorem part_first {x : LineBatch.Mem W64} {j : Int} (e : F.first = j) :
    part F x 0 = dmul (x j) (F.fw j) := by subst e; rfl

/-- The array after one more term. -/
theorem Terms.put (q : Terms F i o length h n t s K) {v : W64} {K' : Heap}
    (l : Like v (part F (around (view h i.toNat) 1 n) (t+1)))
    (w : Out h o.toNat (1*length.toNat) (LineBatch.set (LineBatch.set
      (mem F 1 (view h i.toNat) (view h o.toNat) n) n (part F (around (view h i.toNat) 1 n) t)) n
      (part F (around (view h i.toNat) 1 n) (t+1))) K') :
    (t + 1 < F.count → Terms F i o length h n (t+1) v K') ∧ (t + 1 = F.count →
      Out h o.toNat (1*length.toNat) (mem F 1 (view h i.toNat) (view h o.toNat) (n+1)) K') := by
  rw [LineBatch.set_set] at w
  refine ⟨fun lt => ⟨q.lt, lt, l, w⟩, fun e => ?_⟩
  rw [e, mem_succ] at w
  exact w

/-- The array after the first term. -/
theorem Results.put (q : Results F 1 i o length h n K) {v : W64} {K' : Heap}
    (l : Like v (part F (around (view h i.toNat) 1 n) 0))
    (w : Out h o.toNat (1*length.toNat) (LineBatch.set
      (mem F 1 (view h i.toNat) (view h o.toNat) n) n
        (part F (around (view h i.toNat) 1 n) 0)) K') :
    (0 < F.count → Terms F i o length h n 0 v K') ∧ (0 = F.count →
      Out h o.toNat (1*length.toNat) (mem F 1 (view h i.toNat) (view h o.toNat) (n+1)) K') := by
  refine ⟨fun lt => ⟨q.lt, lt, l, w⟩, fun e => ?_⟩
  rw [congrArg (part F (around (view h i.toNat) 1 n)) e, mem_succ] at w
  exact w

theorem done {f : W64} (e : n = length.toNat)
    (w : Out h o.toNat (1*length.toNat) (mem F 1 (view h i.toNat) (view h o.toNat) n) K)
    (g : Good 1 i o length f h F) : linePost [i, o, length, f] h [] K := by
  refine ⟨rfl, fun A D F' is => ?_⟩
  cases g.is.only is
  rw [line_eq D]
  rwa [Nat.one_mul, e] at w

end

section
variable {X : HCtx} {Q : Post} {ρ : Defs} {a : Val} {k : Prog} {h : Heap} {f : W64} {i : Nat}

/-- A load of a field of the struct at the start. -/
theorem load_field (ar : h.Array 8 f.toNat 4 false) (j : Nat) (lt : j < 4)
    (e : (a.eval X.base ρ).toNat = f.toNat + 8*j)
    (next : ∀ v, v = field h f j → k.wpH X Q h (ρ.set i v)) :
    (Prog.peek i 8 a k).wpH X Q h ρ := Prog.peek_at _ e (ar.get lt) next

theorem load_flag (ar : h.Array 8 f.toNat 4 false) (e : (a.eval X.base ρ).toNat = f.toNat + 24)
    (next : ∀ v, v = flag h f → k.wpH X Q h (ρ.set i v)) :
    (Prog.peek i 4 a k).wpH X Q h ρ := by
  refine Prog.peek_at _ e (allowed_iff.2 ⟨?_, fun x lt => ?_⟩) next
  · have := ar.room; omega
  · exact ar.ok _ (span_iff.2 (by omega))

end

theorem flag_lt (h : Heap) (f : W64) : (flag h f).toNat < 2^32 := by
  unfold flag
  rw [BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Mem.read_lt ..)

theorem top32 {s : W64} (lt : s.toNat < 2^32) : s >>> 31 = bit64 (decide (2^31 ≤ s.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases c : 2^31 ≤ s.toNat
  · rw [decide_eq_true c]; show _ = 1; omega
  · rw [decide_eq_false c]; show _ = 0; omega

theorem zext32 {s : W64} (lt : s.toNat < 2^32) : (Un.zext 32).eval s = s := by
  apply BitVec.eq_of_toNat_eq
  show ((s.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt lt]
  exact Nat.mod_eq_of_lt s.isLt

/-- `test s, s` and `js`. -/
theorem x86_neg32 {s : W64} (lt : s.toNat < 2^32) :
    (Bi.shr.eval s 31#64 == 0#64) = decide (s.toNat < 2^31) := by
  show (s >>> 31 == 0#64) = _
  rw [top32 lt]
  by_cases c : s.toNat < 2^31
  · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl

/-- `test s, s` and `jle` for a number with 32 bits and a sign. -/
theorem x86_test32 {s : W64} (lt : s.toNat < 2^32) :
    (Bi.or.eval (Bi.eq.eval s 0#64) (Bi.shr.eval s 31#64) == 0#64) =
      decide (0 < s.toNat ∧ s.toNat < 2^31) := by
  show (bit64 (s == 0#64) ||| s >>> 31 == 0#64) = _
  rw [top32 lt]
  by_cases c : s = 0#64
  · subst c; rfl
  · have d : s.toNat ≠ 0 := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.2 c]
    by_cases l : 2^31 ≤ s.toNat
    · rw [decide_eq_true l, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false l, decide_eq_true (by omega)]; rfl

/-- `cmp s, 0` and `js`. -/
theorem x86_sign {s : W64} (lt : s.toNat < 2^32) :
    (Bi.shr.eval ((Un.zext 32).eval s) 31#64 == 0#64) = decide (s.toNat < 2^31) := by
  rw [zext32 lt]
  show (s >>> 31 == 0#64) = _
  rw [top32 lt]
  by_cases c : s.toNat < 2^31
  · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl

/-- `cmp s, 0` and `jle` for a number with 32 bits and a sign. -/
theorem x86_pos32 {s : W64} (lt : s.toNat < 2^32) :
    (Bi.or.eval (Bi.eq.eval s 0#64) (Bi.xor.eval (Bi.shr.eval ((Un.zext 32).eval s) 31#64)
      (Bi.shr.eval (Bi.and.eval s (Bi.xor.eval s ((Un.zext 32).eval s))) 31#64)) == 0#64) =
      decide (0 < s.toNat ∧ s.toNat < 2^31) := by
  rw [zext32 lt]
  show (bit64 (s == 0#64) ||| (s >>> 31 ^^^ (s &&& (s ^^^ s)) >>> 31) == 0#64) = _
  rw [BitVec.xor_self, BitVec.and_zero, BitVec.zero_ushiftRight, BitVec.xor_zero, top32 lt]
  by_cases c : s = 0#64
  · subst c; rfl
  · have d : s.toNat ≠ 0 := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.2 c]
    by_cases l : 2^31 ≤ s.toNat
    · rw [decide_eq_true l, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false l, decide_eq_true (by omega)]; rfl

/-- `-s`. -/
theorem minus {s : W64} (lt : s.toNat < 2^63) : (Bi.sub.eval 0#64 s).toInt = -(s.toNat : Int) := by
  show (0#64 - s).toInt = _
  rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt (x := s) (by omega)]
  have c : ((2:Int)^63) = 9223372036854775808 := by decide
  show ((0:Int) - (s.toNat : Int)).bmod (2^64) = _
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem shl3 {s : W64} (lt : 8*s.toNat < 2^64) : (Bi.shl.eval s 3#64).toNat = 8*s.toNat := by
  have := indexed (a := 0#64) (i := s) (n := 0) rfl (by omega)
  rw [Nat.zero_add] at this
  rw [← this]
  show _ = (0#64 + _).toNat
  rw [BitVec.zero_add]

theorem less {a b : W64} (le : b.toNat ≤ a.toNat) :
    (Bi.sub.eval a b).toNat + b.toNat = a.toNat := by
  have l := a.isLt
  show (a - b).toNat + _ = _
  rw [BitVec.toNat_sub]
  omega

theorem sum_mod {a b : W64} : (Bi.add.eval a b).toNat = (a.toNat + b.toNat) % 2^64 :=
  BitVec.toNat_add ..

/-- A shift by a constant. -/
theorem shl_by {s : W64} (k : Nat) (hk : k < 64) (lt : 2^k*s.toNat < 2^64) :
    (Bi.shl.eval s (BitVec.ofNat 64 k)).toNat = 2^k*s.toNat := by
  show (s <<< (BitVec.ofNat 64 k % 64#64 : W64)).toNat = _
  rw [BitVec.shiftLeft_eq', BitVec.toNat_umod, BitVec.toNat_ofNat, show
    (64#64 : W64).toNat = 64 from
    rfl, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)), Nat.mod_eq_of_lt hk,
      BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt lt]

/-- The place of the weight that is multiplied first, as the code selects it. -/
theorem first_sel {F : LineBatch.Filter W64} {s a : W64} (kd : F.kind = kindOf s)
    (e : F.size2 = a.toNat) :
    F.first = ((Tr.sel.eval (Bi.eq.eval s 0#64) a 0#64).toNat : Int) := by
  unfold LineBatch.Filter.first
  by_cases c : s = 0#64
  · subst c
    rw [kd, show Tr.sel.eval (Bi.eq.eval 0#64 0#64) a 0#64 = a from rfl, ← e]
    rfl
  · have q : Bi.eq.eval s 0#64 = 0#64 := by
      show bit64 (s == 0#64) = _
      rw [beq_eq_false_iff_ne.2 c]; rfl
    have n : ¬s.toNat = 0 := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [kd, q, show Tr.sel.eval 0#64 a 0#64 = 0#64 from rfl]
    unfold kindOf
    rw [ite_eq_right n]
    by_cases l : s.toNat < 2^31
    · rw [ite_eq_left l]; rfl
    · rw [ite_eq_right l]; rfl

/-- The pointer `8*s` before `a`. -/
theorem behind {a s : W64} (le : 8*s.toNat ≤ a.toNat) :
    (Bi.sub.eval a (Bi.shl.eval s 3#64)).toNat + 8*s.toNat = a.toNat := by
  have l := a.isLt
  have e := shl3 (s := s) (by omega)
  show (a - Bi.shl.eval s 3#64).toNat + _ = _
  rw [BitVec.toNat_sub, e]
  omega

theorem sign_bit {s : W64} (lt : s.toNat < 2^32) :
    (Bi.and.eval (Bi.shr.eval s 31#64) 1#64 == 0#64) = decide (s.toNat < 2^31) := by
  show (s >>> 31 &&& 1#64 == 0#64) = _
  rw [top32 lt]
  by_cases c : s.toNat < 2^31
  · rw [decide_eq_true c, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c, decide_eq_true (by omega)]; rfl

theorem kind_even {s : W64} (a : 0 < s.toNat) (b : s.toNat < 2^31) : kindOf s = .symmetric := by
  unfold kindOf; rw [ite_eq_right (by omega), ite_eq_left b]
theorem kind_odd {s : W64} (a : 2^31 ≤ s.toNat) : kindOf s = .antisymmetric := by
  unfold kindOf; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem kind_plain {s : W64} (a : s.toNat = 0) : kindOf s = .general := by
  unfold kindOf; rw [ite_eq_left a]

theorem Results.start {F : LineBatch.Filter W64} {W : Nat} {i o length : W64} {h : Heap}
    (lt : 0 < W*length.toNat) : Results F W i o length h 0 h := ⟨lt, mem_zero F W _ _ ▸ .start⟩

/-- `cmp s, 1` and `b.lt` for a number with 32 bits and a sign. -/
theorem arm_pos {s : W64} (lt : s.toNat < 2^32) :
    (Bi.eq.eval (Bi.eq.eval (Bi.shr.eval ((Un.zext 32).eval (s + 18446744073709551615#64)) 31#64)
      (Bi.shr.eval (Bi.and.eval (Bi.xor.eval s 1#64) (Bi.xor.eval s
        ((Un.zext 32).eval (s + 18446744073709551615#64)))) 31#64)) 0#64 == 0#64) =
      decide (0 < s.toNat ∧ s.toNat < 2^31) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (Un.zext 32).eval (s + 18446744073709551615#64) := ⟨_, rfl⟩
  have ny : y.toNat = (s.toNat + 18446744073709551615) % 2^64 % 2^32 := by
    subst hy
    show (((s + 18446744073709551615#64).setWidth 32).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  rw [← hy]
  show (bit64 (bit64 (y >>> 31 == ((s ^^^ 1#64) &&& (s ^^^ y)) >>> 31) == 0#64) == 0#64) = _
  rw [BitVec.ushiftRight_and_distrib, BitVec.ushiftRight_xor_distrib,
    BitVec.ushiftRight_xor_distrib,
    top32 lt, top32 (s := y) (by omega), show (1#64 : W64) >>> 31 = 0#64 from by decide]
  have c1 : s.toNat = 0 ∨ (0 < s.toNat ∧ s.toNat < 2^31) ∨ 2^31 ≤ s.toNat := by omega
  rcases c1 with c | c | c
  · rw [decide_eq_false (show ¬ 2^31 ≤ s.toNat by omega), decide_eq_true
      (show 2^31 ≤ y.toNat by omega), decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false (show ¬ 2^31 ≤ s.toNat by omega), decide_eq_false
      (show ¬ 2^31 ≤ y.toNat by omega), decide_eq_true c]; rfl
  · rw [decide_eq_true c, decide_eq_false (show ¬ (0 < s.toNat ∧ s.toNat < 2^31) by omega)]
    cases decide (2^31 ≤ y.toNat) <;> rfl

/-- More than the terms that are left when `n` results are to do. -/
def toDo (h : Heap) (f : W64) (n : Nat) : Nat :=
  n * ((field h f 1).toNat + (field h f 2).toNat + 3)

theorem toDo_succ (h : Heap) (f : W64) (n : Nat) : toDo h f (n+1) =
    toDo h f n + ((field h f 1).toNat + (field h f 2).toNat + 3) := Nat.succ_mul ..

/-! ## The group -/

/-- The sum of line `k` of the row at `n` with `t` terms. -/
def cell (F : LineBatch.Filter W64) (v : LineBatch.Mem W64) (n t k : Nat) : W64 :=
  part F (around v 16 (n + k : Nat)) t

/-- All 8 results of the row at `n` are in the array. -/
theorem cells {F : LineBatch.Filter W64} {v o : LineBatch.Mem W64} {h K : Heap} {p N n t : Nat}
    {D : List Nat} (r : Row h p N (mem F 16 v o n) n (cell F v n t) D K) (e : t = F.count)
    (all : (List.range 8).all (D.contains ·) = true := by decide)
    (le : D.all (Nat.blt · 8) = true := by decide) : Out h p N (mem F 16 v o (n+8)) K := by
  subst e
  exact r.out all le (fun k lt => mem_new lt) fun i c => mem_old c

theorem groupDone {F : LineBatch.Filter W64} {i o length f : W64} {h K : Heap} {n : Nat}
    (e : n = 16*length.toNat)
    (w : Out h o.toNat (16*length.toNat) (mem F 16 (view h i.toNat) (view h o.toNat) n) K)
    (g : Good 16 i o length f h F) : groupPost [i, o, length, f] h [] K := by
  refine ⟨rfl, fun A D F' is junk => ?_⟩
  cases g.is.only is
  subst e
  exact w.congr fun j lt => (group_eq D F junk _ _ lt).symm

theorem toDo_le {h : Heap} {f : W64} {n m : Nat} (le : n ≤ m) : toDo h f n ≤ toDo h f m :=
  Nat.mul_le_mul_right _ le

/-- A pointer `x` that is `b` bytes behind the numbers of row `n` for the distance `d`, and a
constant that leads to number `k` of the row. -/
theorem near {i n b k : Nat} {d : Int} {x c : W64} (hx : (x.toNat : Int) = i + 8*n + b + 128*d)
    (hc : (c.toNat + b) % 2^64 = 8*k) (lo : 0 ≤ (i : Int) + 128*d)
    (hi : (i : Int) + 8*(n + k) + 128*d < 2^64) :
    ((x + c).toNat : Int) = i + 8*(((n + k : Nat) : Int) + d*(16 : Nat)) := by
  rw [BitVec.toNat_add]
  have := c.isLt
  omega

section
variable {X : HCtx} {Q : Post} {ρ : Defs} {a : Val} {p : Prog} {F : LineBatch.Filter W64}
  {i o length f : W64} {h K : Heap} {n : Nat}

/-- A load of number `k` of the row at `n + 16*d`. -/
theorem load_num (g : Good 16 i o length f h F) (r : Results F 16 i o length h n K)
    (row : ∃ q, n = 8*q) {x : W64} {b : Nat} {d : Int}
    (hx : (x.toNat : Int) = i.toNat + 8*n + b + 128*d) (lo : -(F.size1 : Int) ≤ d)
    (hi : d ≤ F.size2) (k : Nat) {j : Nat}
    (e : a.eval X.base ρ = x + BitVec.ofNat 64 ((8*k + (2^64 - b)) % 2^64)) (hb : b < 128)
    (lt : k < 8)
    (next : ∀ v, v = view h i.toNat (((n + k : Nat) : Int) + d*(16 : Nat)) →
      p.wpH X Q K (ρ.set j v)) :
    (Prog.peek j 8 a p).wpH X Q K ρ := by
  have rl := g.lines.room
  have ab := g.above
  have := r.lt
  have ⟨q, hq⟩ := row
  have at' := near (k := k) (c := BitVec.ofNat 64 ((8*k + (2^64 - b)) % 2^64)) hx
    (by rw [BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  exact load_at r.out g.lines g.apart'' i.toNat _ (e ▸ at') (by omega) next

/-- A load of the weight for the distance `d`. -/
theorem load_weight {W N : Nat} {m : LineBatch.Mem W64} {l : W64}
    (g : Good W i l length f h F) (r : Out h l.toNat N m K) (eN : N = W*length.toNat)
    (d : Int) {j : Nat} (e : ((a.eval X.base ρ).toNat : Int) = (field h f 0).toNat + 8*d)
    (lo : -(F.size1 : Int) ≤ d) (hi : d ≤ F.size2)
    (next : ∀ v, v = view h (field h f 0).toNat d → p.wpH X Q K (ρ.set j v)) :
    (Prog.peek j 8 a p).wpH X Q K ρ := by
  subst eN
  have rw' := g.weights.room
  have be := g.before
  refine load_at r g.weights g.apart' (field h f 0).toNat d e ?_ next
  omega

end

/-- The constant in the address of a number. -/
macro "wp_far" : tactic => `(tactic| (
  (try wp_defs) <;> wp_prune <;> wp_inline <;>
    first | exact Eq.refl _ | exact (BitVec.add_zero _).symm))

/-! ## Steps of the machine code -/

theorem dadd_like {s t : W64} (p : W64) (l : Like s t) : dadd s p = dadd t p := by
  rcases l with rfl | ⟨a, b⟩
  · rfl
  · rw [Math64.Exact.dadd_left_nan p a, Math64.Exact.dadd_left_nan p b]

variable {F : LineBatch.Filter W64} {x : LineBatch.Mem W64} {t : Nat} {s : W64}

theorem part_even (k : F.kind = .symmetric) (l : Like s (part F x t)) :
    dadd s (dmul (dadd (x (t - F.size1)) (x (-(t - F.size1)))) (F.fw (t - F.size1))) =
      part F x (t+1) := by
  rw [part_succ, dadd_like _ l]; unfold LineBatch.Filter.term; rw [k]; rfl

theorem part_odd (k : F.kind = .antisymmetric) (l : Like s (part F x t)) :
    dadd s (dmul (dsub (x (t - F.size1)) (x (-(t - F.size1)))) (F.fw (t - F.size1))) =
      part F x (t+1) := by
  rw [part_succ, dadd_like _ l]; unfold LineBatch.Filter.term; rw [k]; rfl

theorem part_plain (k : F.kind = .general) (l : Like s (part F x t)) :
    dadd s (dmul (x (t - F.size1)) (F.fw (t - F.size1))) = part F x (t+1) := by
  rw [part_succ, dadd_like _ l]; unfold LineBatch.Filter.term; rw [k]; rfl

/-! The same in the order of the machine code -/

theorem even_x (k : F.kind = .symmetric) : dadd (part F x t) (dmul (F.fw (t - F.size1))
    (dadd (x (t - F.size1)) (x (-(t - F.size1))))) = part F x (t+1) := by
  rw [dmul_comm, part_even k (.refl _)]
theorem odd_x (k : F.kind = .antisymmetric) : dadd (part F x t) (dmul (F.fw (t - F.size1))
    (dsub (x (t - F.size1)) (x (-(t - F.size1))))) = part F x (t+1) := by
  rw [dmul_comm, part_odd k (.refl _)]
theorem plain_x (k : F.kind = .general) : dadd (part F x t) (dmul (F.fw (t - F.size1))
    (x (t - F.size1))) = part F x (t+1) := by
  rw [dmul_comm, part_plain k (.refl _)]

theorem first_x : dmul (F.fw F.first) (x F.first) = part F x 0 := by rw [dmul_comm]; rfl

section
variable {v w : LineBatch.Mem W64} {n c : Nat}

theorem even_cell (fw : F.fw = w) (k : F.kind = .symmetric) : Bi.dadd.eval (cell F v n t c)
    (Bi.dmul.eval (w (t - F.size1)) (Bi.dadd.eval (v ((n + c : Nat) + (t - F.size1) * (16 : Nat)))
      (v ((n + c : Nat) + -(t - F.size1) * (16 : Nat))))) = cell F v n (t+1) c := by
  subst fw; exact even_x k
theorem odd_cell (fw : F.fw = w) (k : F.kind = .antisymmetric) : Bi.dadd.eval (cell F v n t c)
    (Bi.dmul.eval (w (t - F.size1)) (Bi.dsub.eval (v ((n + c : Nat) + (t - F.size1) * (16 : Nat)))
      (v ((n + c : Nat) + -(t - F.size1) * (16 : Nat))))) = cell F v n (t+1) c := by
  subst fw; exact odd_x k
theorem plain_cell (fw : F.fw = w) (k : F.kind = .general) : Bi.dadd.eval (cell F v n t c)
    (Bi.dmul.eval (w (t - F.size1)) (v ((n + c : Nat) + (t - F.size1) * (16 : Nat)))) =
      cell F v n (t+1) c := by
  subst fw; exact plain_x k

/-! The same for code that adds the sum to the product. -/

theorem even_cell' (fw : F.fw = w) (k : F.kind = .symmetric) :
    Bi.dadd.eval (Bi.dmul.eval (w (t - F.size1)) (Bi.dadd.eval
      (v ((n + c : Nat) + (t - F.size1) * (16 : Nat)))
      (v ((n + c : Nat) + -(t - F.size1) * (16 : Nat))))) (cell F v n t c) = cell F v n (t+1) c :=
  (dadd_comm ..).trans (even_cell fw k)
theorem odd_cell' (fw : F.fw = w) (k : F.kind = .antisymmetric) :
    Bi.dadd.eval (Bi.dmul.eval (w (t - F.size1)) (Bi.dsub.eval
      (v ((n + c : Nat) + (t - F.size1) * (16 : Nat)))
      (v ((n + c : Nat) + -(t - F.size1) * (16 : Nat))))) (cell F v n t c) = cell F v n (t+1) c :=
  (dadd_comm ..).trans (odd_cell fw k)
theorem plain_cell' (fw : F.fw = w) (k : F.kind = .general) :
    Bi.dadd.eval (Bi.dmul.eval (w (t - F.size1)) (v ((n + c : Nat) + (t - F.size1) * (16 : Nat))))
      (cell F v n t c) = cell F v n (t+1) c :=
  (dadd_comm ..).trans (plain_cell fw k)

theorem first_cell {z : W64} (hz : z = F.fw F.first) {j : Int} (e : F.first = j) :
    Bi.dmul.eval z (v ((n + c : Nat) + j * (16 : Nat))) = cell F v n 0 c := by
  subst hz e; exact first_x (F := F) (x := around v 16 (n + c : Nat))

end

end Correlate

end AsIf.Machine.Lines
