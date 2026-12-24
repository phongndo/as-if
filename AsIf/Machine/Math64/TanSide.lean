import AsIf.Machine.Math64.Doubling
import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Math64.LimbBlocks
import AsIf.Machine.Math64.SeriesCalls
import AsIf.Machine.Math64.Shared
import AsIf.Math64.DefinedTanSide
import AsIf.Math64.TanSide

/-!
The contracts of the functions behind `asif_m64_tan_above` and `asif_m64_tanpi_above`: `ratio_side`,
`tan_side` and `tanpi_side`, in the form of `LimbCalls.lean`. Each frees all that it allocates, so
the heap stays as it was. The contracts of the two searches are in `Shared.lean`, because their
callers see no memory.

The bounds of `n` are the conditions of `AsIf.Math64.Defined`: the theorems `NAME.defined` say that
C defines the function for these arguments. `asif_m64_more` stops the program before the size gets
there.
-/

namespace AsIf.Machine

open AsIf.Math64 Sym

/-- `asif_m64_ratio_side(flip, t, ym, k, n)`. The upper halves of `flip` and `k` are free. -/
def RatioSide.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [_, t, _, _, n] => h.Array 8 t.toNat n.toNat false ∧ 0 < n.toNat ∧ n.toNat < 2^57
  | _ => False

def RatioSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [i, t, ym, k, n] => vs = [up (asif_m64_ratio_side (lo i) (h.words 8 t.toNat n.toNat) ym (lo k)
      n.toNat)] ∧ h' = h
  | _ => False

/-- `asif_m64_tan_side(m, up, down, ym, k, n)`. It has only arrays of its own. -/
def TanSide.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, _, _, n] => 0 < n.toNat ∧ n.toNat < 2^56
  | _ => False

def TanSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [m, u, d, ym, k, n] =>
    vs = [up (asif_m64_tan_side m (lo u) (lo d) ym (lo k) n.toNat)] ∧ h' = h
  | _ => False

/-- `asif_m64_tanpi_side(m, s, ym, k, n)`. It has only arrays of its own. -/
def TanpiSide.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, _, n] => 0 < n.toNat ∧ n.toNat < 2^57
  | _ => False

def TanpiSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [m, s, ym, k, n] => vs = [up (asif_m64_tanpi_side m (lo s) ym (lo k) n.toNat)] ∧ h' = h
  | _ => False

def RatioSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, RatioSide.pre, RatioSide.post⟩
def TanSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, TanSide.pre, TanSide.post⟩
def TanpiSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, TanpiSide.pre, TanpiSide.post⟩

/-! ## The conditions of C -/

section Defined

open Defined

variable {h : Heap} {i t m s u d k ym n : W64}

theorem RatioSide.defined (a : RatioSide.pre [i, t, ym, k, n] h) : asif_m64_ratio_side_defined
    (lo i) (h.words 8 t.toNat n.toNat) ym (lo k) n.toNat = true :=
  ratio_side_defined _ _ _ (by simp) a.2.1 a.2.2

theorem TanSide.defined (a : TanSide.pre [m, u, d, ym, k, n] h) :
    asif_m64_tan_side_defined m (lo u) (lo d) ym (lo k) n.toNat = true :=
  tan_side_defined _ _ _ _ _ a.1 a.2

theorem TanpiSide.defined (a : TanpiSide.pre [m, s, ym, k, n] h) :
    asif_m64_tanpi_side_defined m (lo s) ym (lo k) n.toNat = true :=
  tanpi_side_defined _ _ _ _ a.1 a.2

end Defined

/-! ## The calls in a heap with several arrays -/

theorem RatioSide.on {K : Heap} {bs : List Block} {j : Nat} {l : List W64} {i t ym k n : W64}
    (s : Source K bs j t.toNat n.toNat l) (n0 : 0 < n.toNat) (hn : n.toNat < 2^57) :
    RatioSide.pre [i, t, ym, k, n] K ∧ ∀ u K', RatioSide.post [i, t, ym, k, n] K [u] K' →
      u = up (asif_m64_ratio_side (lo i) l ym (lo k) n.toNat) ∧ K' = K := by
  refine ⟨⟨s.array, n0, hn⟩, fun u K' p => ?_⟩
  obtain ⟨e, k⟩ := p
  rw [s.words] at e
  exact ⟨(List.cons.inj e).1, k⟩

/-! ## The proofs

On both machines these functions call the same functions in the same order as the C source. -/

section
variable {X : HCtx} {Q : Post} {l : Callees} {hs : HCallees} {g i : Nat} {a : List Val} {k : Prog}
  {K : Heap} {ρ : Defs} {d : HCallee}

/-- `Prog.heap0` with a lemma `t` that gives the precondition, and `S` from the postcondition. -/
theorem _root_.AsIf.Machine.Sym.Prog.call0 {S : Heap → Prop} (e : X.specs = HeapCalls.specs l hs)
    (hd : hs.look g = some d) (args : List W64) (ha : a.map (·.eval X.base ρ) = args)
    (t : d.pre args K ∧ ∀ K', d.post args K [] K' → S K') (h : ∀ K', S K' → k.wpH X Q K' ρ) :
    (Prog.heap g a i 0 k).wpH X Q K ρ :=
  Prog.heap0 e hd args ha t.1 fun K' p => h K' (t.2 K' p)

/-- `Prog.heap1` in the same way. -/
theorem _root_.AsIf.Machine.Sym.Prog.call1 {S : W64 → Heap → Prop}
    (e : X.specs = HeapCalls.specs l hs) (hd : hs.look g = some d) (args : List W64)
    (ha : a.map (·.eval X.base ρ) = args)
    (t : d.pre args K ∧ ∀ v K', d.post args K [v] K' → S v K')
    (h : ∀ v K', S v K' → k.wpH X Q K' (ρ.set i v)) : (Prog.heap g a i 1 k).wpH X Q K ρ :=
  Prog.heap1 e hd args ha t.1 fun v K' p => h v K' (t.2 v K' p)

end

/-- `heap_call e v := t` does one call without a result. `e` says what the calls do, and
`v : Blocks ..` becomes the state of the heap after the call, from the lemma `t` for it.
`heap_call e [q] := t` is for a call with a result, and `q` is a pattern for what `t` says of it. -/
syntax "heap_call " ident ident " := " term : tactic
syntax "heap_call " ident " [" rcasesPat "]" " := " term : tactic

/-- The list of the blocks after a call. -/
macro "blocks_list " v:ident : tactic => `(tactic| try dsimp only [List.nil_append,
  List.cons_append, List.set_cons_zero, List.set_cons_succ, List.eraseIdx_cons_zero] at $v:ident)

macro_rules
  | `(tactic| heap_call $e $v := $t) => `(tactic| (
      refine Prog.call0 (S := ?S) $e rfl ?args ?ha ?ht ?hk
      case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
      case ht => exact $t
      clear $v
      intro K' $v:ident
      blocks_list $v
      repeat wp_step))
  | `(tactic| heap_call $e [$q] := $t) => `(tactic| (
      refine Prog.call1 (S := ?S) $e rfl ?args ?ha ?ht ?hk
      case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
      case ht => exact $t
      intro u K' p
      obtain $q := p
      repeat wp_step))

/-- The arrays all have `n` limbs. -/
macro "limbs_len" : tactic => `(tactic| simp only [Defined.copy_length, Defined.whole_length,
  Defined.shr_length, Defined.mul_limb_length, Defined.add_length, Defined.cos_rest_length,
  Defined.sin_rest_length, Defined.pi_length,
  Defined.quarter_length, Blocks.limbs_len] <;> rfl)

/-- An array of the caller, for a function that writes only its own arrays. -/
theorem Blocks.mine {h K : Heap} {bs : List Block} {q n : Nat} (v : Blocks h bs K)
    (a : h.Array 8 q n false) (n0 : 0 < n) (own : bs.all (·.own) = true) {i : Nat} :
    Source K bs i q n (h.words 8 q n) :=
  v.kept a n0 fun b m w => by rw [List.all_eq_true.1 own b m] at w; cases w

/-! ### The results -/

namespace TanSide

/-- The code clears the upper half of a 32-bit value. -/
theorem clear_up (x : W) : (Un.zext 32).eval (up x) = up x := congrArg up (lo_up x)
theorem lo_clear (x : W64) : lo ((Un.zext 32).eval x) = lo x := lo_up (lo x)
/-- The lowest bit of a 32-bit value. -/
theorem lo_lowest (x : W) : lo (Bi.and.eval (up x) 1#64) = x &&& 1#32 :=
  (lo_and _ _).trans (congrArg (· &&& 1#32) (lo_up x))

/-- The test of a 32-bit argument. -/
theorem test (i : W64) : (Bi.eq.eval ((Un.zext 32).eval i) 0#64 == 0#64) = (lo i != 0#32) := by
  show ((cond (up (lo i) == up 0#32) 1#64 0#64 : W64) == 0#64) = _
  have e : (up (lo i) == up 0#32) = (lo i == 0#32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, up_inj]
  rw [e, bne]
  cases lo i == 0#32 <;> rfl

/-- The result of `tan_side` as the code has it. -/
theorem result {m u d ym k n : W64} : (Un.zext 32).eval (up (asif_m64_ratio_side
    (lo (Bi.and.eval ((Un.zext 32).eval (up (asif_m64_quarter (limbs n.toNat) m
      (lo ((Un.zext 32).eval u)) (lo ((Un.zext 32).eval d)) n.toNat).1)) 1#64))
    (asif_m64_quarter (limbs n.toNat) m (lo ((Un.zext 32).eval u)) (lo ((Un.zext 32).eval d))
      n.toNat).2 ym (lo ((Un.zext 32).eval k)) n.toNat)) =
    up (asif_m64_tan_side m (lo u) (lo d) ym (lo k) n.toNat) := by
  rw [clear_up, clear_up, lo_lowest, lo_clear, lo_clear, lo_clear]
  rfl

end TanSide

theorem TanpiSide.result {m s ym k n : W64} : (Un.zext 32).eval (up (asif_m64_ratio_side (lo 0#64)
    (asif_m64_shr (asif_m64_mul_limb (asif_m64_pi (limbs n.toNat) n.toNat) n.toNat m).2 n.toNat
      (lo ((Un.zext 32).eval s))) ym (lo ((Un.zext 32).eval k)) n.toNat)) =
    up (asif_m64_tanpi_side m (lo s) ym (lo k) n.toNat) := by
  rw [TanSide.clear_up, TanSide.lo_clear, TanSide.lo_clear]
  rfl

namespace RatioSide

variable {i k ym : W64} {l : List W64} {n : Nat}

/-- The four arrays at the end, with `flip` 0. -/
theorem plain (z : (Bi.eq.eval ((Un.zext 32).eval i) 0#64 == 0#64) = false) :
    TanSide.settle (asif_m64_copy (limbs n) l n) (asif_m64_sin_rest (limbs n) l n)
      (asif_m64_whole (limbs n) 1#64 n) (asif_m64_cos_rest (limbs n) l n) ym (lo k) n =
    asif_m64_ratio_side (lo i) l ym (lo k) n := by
  rw [TanSide.test] at z
  rw [TanSide.ratio_side_eq, z, Bool.cond_false]

theorem flipped (z : (Bi.eq.eval ((Un.zext 32).eval i) 0#64 == 0#64) = true) :
    TanSide.settle (asif_m64_whole (limbs n) 1#64 n) (asif_m64_cos_rest (limbs n) l n)
      (asif_m64_copy (limbs n) l n) (asif_m64_sin_rest (limbs n) l n) ym (lo k) n =
    asif_m64_ratio_side (lo i) l ym (lo k) n := by
  rw [TanSide.test] at z
  rw [TanSide.ratio_side_eq, z, Bool.cond_true]

end RatioSide

/-! ## The two searches

At the head of its loop a search has each argument of 32 bits twice: in the register for the call,
and in one that a call keeps. -/

/-- The loop of `tan_above` for the arguments `m, u, d, ym, k`. `u1, d1, k1` and `u2, d2, k2` are
the two copies, and `n` is the number of limbs. -/
def TanAbove.Loop (args vs : List W64) : Prop :=
  match args, vs with
  | [m, u, d, ym, k], [u1, d1, k1, n, u2, d2, k2] =>
    (lo u1 = lo u ∧ lo d1 = lo d ∧ lo k1 = lo k) ∧ (lo u2 = lo u ∧ lo d2 = lo d ∧ lo k2 = lo k) ∧
      Doubling.Going (asif_m64_tan_side m (lo u) (lo d) ym (lo k))
        (limit fun n => asif_m64_tan_above n m (lo u) (lo d) ym (lo k)) n
  | _, _ => False

/-- The same for `tanpi_above`. -/
def TanpiAbove.Loop (args vs : List W64) : Prop :=
  match args, vs with
  | [m, s, ym, k], [s1, k1, n, s2, k2] =>
    (lo s1 = lo s ∧ lo k1 = lo k) ∧ (lo s2 = lo s ∧ lo k2 = lo k) ∧
      Doubling.Going (asif_m64_tanpi_side m (lo s) ym (lo k))
        (limit fun n => asif_m64_tanpi_above n m (lo s) ym (lo k)) n
  | _, _ => False

theorem TanAbove.start {m u d ym k : W64}
    (h : Ends fun n => asif_m64_tan_above n m (lo u) (lo d) ym (lo k)) :
    TanAbove.Loop [m, u, d, ym, k] [u, d, k,
      (Un.zext 32).eval (Bi.shr.eval ((Un.zext 32).eval k) 6#64 + 5#64), (Un.zext 32).eval u,
      (Un.zext 32).eval d, (Un.zext 32).eval k] :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨TanSide.lo_clear u, TanSide.lo_clear d, TanSide.lo_clear k⟩,
    .of_ends h (Math64.tan_above_mono ..) (fun _ => TanSide.tan_above_eq ..)
      (Doubling.first_size k)⟩

theorem TanpiAbove.start {m s ym k : W64}
    (h : Ends fun n => asif_m64_tanpi_above n m (lo s) ym (lo k)) :
    TanpiAbove.Loop [m, s, ym, k] [s, k,
      (Un.zext 32).eval (Bi.shr.eval ((Un.zext 32).eval k) 6#64 + 5#64), (Un.zext 32).eval s,
      (Un.zext 32).eval k] :=
  ⟨⟨rfl, rfl⟩, ⟨TanSide.lo_clear s, TanSide.lo_clear k⟩,
    .of_ends h (Math64.tanpi_above_mono ..) (fun _ => TanSide.tanpi_above_eq ..)
      (Doubling.first_size k)⟩

theorem TanSide.on {K : Heap} {m u d ym k n u' d' k' : W64} (n0 : 0 < n.toNat)
    (hn : n.toNat < 2^55) (e : lo u = lo u' ∧ lo d = lo d' ∧ lo k = lo k') :
    TanSide.pre [m, u, d, ym, k, n] K ∧ ∀ r K', TanSide.post [m, u, d, ym, k, n] K [r] K' →
      r = up (asif_m64_tan_side m (lo u') (lo d') ym (lo k') n.toNat) ∧ K' = K := by
  refine ⟨⟨n0, Nat.lt_trans hn (by decide)⟩, fun r K' p => ?_⟩
  obtain ⟨a, b⟩ := p
  rw [e.1, e.2.1, e.2.2] at a
  exact ⟨(List.cons.inj a).1, b⟩

theorem TanpiSide.on {K : Heap} {m s ym k n s' k' : W64} (n0 : 0 < n.toNat)
    (hn : n.toNat < 2^55) (e : lo s = lo s' ∧ lo k = lo k') :
    TanpiSide.pre [m, s, ym, k, n] K ∧ ∀ r K', TanpiSide.post [m, s, ym, k, n] K [r] K' →
      r = up (asif_m64_tanpi_side m (lo s') ym (lo k') n.toNat) ∧ K' = K := by
  refine ⟨⟨n0, Nat.lt_trans hn (by decide)⟩, fun r K' p => ?_⟩
  obtain ⟨a, b⟩ := p
  rw [e.1, e.2] at a
  exact ⟨(List.cons.inj a).1, b⟩

theorem More.on {K : Heap} {n : W64} : More.pre [n] K ∧ ∀ r K', More.post [n] K [r] K' →
    r = n + n ∧ n.toNat < 2^54 ∧ K' = K :=
  ⟨trivial, fun _ _ p => ⟨(List.cons.inj p.1).1, p.2⟩⟩

namespace TanSide

/-- The lowest bit of a 32-bit result. -/
theorem lowest (x : W) : Bi.and.eval ((Un.zext 32).eval (up x)) 1#64 = up (x &&& 1#32) := by
  rw [clear_up]
  exact (BitVec.setWidth_and (x := x) (y := 1#32)).symm

end TanSide

theorem TanAbove.stop {m u d ym k n : W64}
    (g : Doubling.Going (asif_m64_tan_side m (lo u) (lo d) ym (lo k))
      (limit fun n => asif_m64_tan_above n m (lo u) (lo d) ym (lo k)) n)
    (z : (asif_m64_tan_side m (lo u) (lo d) ym (lo k) n.toNat == 0#32) = false) :
    Bi.and.eval ((Un.zext 32).eval (up (asif_m64_tan_side m (lo u) (lo d) ym (lo k) n.toNat)))
      1#64 = up (limit fun n => asif_m64_tan_above n m (lo u) (lo d) ym (lo k)) :=
  (TanSide.lowest _).trans (congrArg up (g.stop (beq_eq_false_iff_ne.1 z)))

theorem TanpiAbove.stop {m s ym k n : W64}
    (g : Doubling.Going (asif_m64_tanpi_side m (lo s) ym (lo k))
      (limit fun n => asif_m64_tanpi_above n m (lo s) ym (lo k)) n)
    (z : (asif_m64_tanpi_side m (lo s) ym (lo k) n.toNat == 0#32) = false) :
    Bi.and.eval ((Un.zext 32).eval (up (asif_m64_tanpi_side m (lo s) ym (lo k) n.toNat)))
      1#64 = up (limit fun n => asif_m64_tanpi_above n m (lo s) ym (lo k)) :=
  (TanSide.lowest _).trans (congrArg up (g.stop (beq_eq_false_iff_ne.1 z)))

end AsIf.Machine
