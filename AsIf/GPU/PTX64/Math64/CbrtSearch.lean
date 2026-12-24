import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.CbrtSearch

/-!
**The PTX text of `asif_m64_cbrt_search` computes the Lean definition**, for all words. The
mathematics of the loop is in `AsIf/Machine/Math64/CbrtSearch.lean`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.Machine.CbrtSearch

abbrev searchSpec : Spec := Calls64.asif_m64_cbrt_search Math64.cbrtSearch

/-- `h * 2^64 + l < m * 2^43` by three comparisons of words. -/
theorem words_ult (m h l x y : W64) :
    let z := Tr.sel.eval (Bi.ult.eval h (m >>> 21)) x y
    Tr.sel.eval (Bi.eq.eval h (m >>> 21)) (Tr.sel.eval (Bi.ult.eval l (m <<< 43)) x z) z =
      cond (decide (h.toNat * 2^64 + l.toNat < m.toNat * 2^43)) x y := by
  have hm := m.isLt
  have hl := l.isLt
  have e1 : (m >>> 21).toNat = m.toNat / 2^21 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have e2 : (m <<< 43).toNat = m.toNat * 2^43 % 2^64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have eq : (h == m >>> 21) = decide (h.toNat = m.toNat / 2^21) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← e1, BitVec.toNat_inj]
  have ult (a b : W64) : Bi.ult.eval a b = bit64 (decide (a.toNat < b.toNat)) := rfl
  dsimp only
  rw [sel_ev, sel_ev, sel_ev, eq_ev, ult, ult, beq_bit, beq_bit, beq_bit, eq, e1, e2]
  obtain ⟨k, hk⟩ : ∃ k, k = m.toNat * 2^43 := ⟨_, rfl⟩
  rw [← hk]
  by_cases a : h.toNat = m.toNat / 2^21
  · by_cases c : l.toNat < k % 2^64
    · rw [decide_eq_true a, decide_eq_true c, decide_eq_true (p := _ < k) (by omega)]
      simp only [Bool.not_true, Bool.cond_false, Bool.cond_true]
    · rw [decide_eq_true a, decide_eq_false c, decide_eq_false (p := _ < _ / _) (by omega),
        decide_eq_false (p := _ < k) (by omega)]
      simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true]
  · by_cases c : h.toNat < m.toNat / 2^21
    · rw [decide_eq_false a, decide_eq_true c, decide_eq_true (p := _ < k) (by omega)]
      simp only [Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true]
    · rw [decide_eq_false a, decide_eq_false c, decide_eq_false (p := _ < k) (by omega)]
      simp only [Bool.not_false, Bool.cond_false, Bool.cond_true]

/-- The step of the PTX code: `t^3` without its low 64 bits is compared with `m <<< 43` in two
words, the lower words only if the upper ones are equal. -/
theorem ptx_next {m y b lo hi : W64} (h1 : lo = m <<< 43) (h2 : hi = m >>> 21) :
    let s := Bi.add.eval b y
    let t := Bi.shl.eval s 1#64 + 0xffffffffffffffff#64
    let p := Bi.mulhu.eval t t
    let u := Bi.mulhu.eval t (Bi.mul.eval t t)
    let w := Bi.mul.eval p t
    let h := Bi.add.eval (Bi.mulhu.eval p t) (Tr.carry.eval u w 0#64)
    let z := Tr.sel.eval (Bi.ult.eval h hi) s y
    Tr.sel.eval (Bi.eq.eval h hi) (Tr.sel.eval (Bi.ult.eval (Bi.add.eval u w) lo) s z) z =
      cond (asif_m64_cbrt_above m (y + b) != 0) (y + b) y := by
  subst h1 h2
  intro s t p u w h z
  have hs : s = y + b := BitVec.add_comm _ _
  have ht : t = 2#64 * (y + b) - 1#64 := twice_pred y b
  have hu : Bi.mulhu.eval (t * t) t = u := mulhu_comm _ _
  have hl : cubeLo t = Bi.add.eval u w := by
    rw [add_ev, BitVec.add_comm, ← hu]; rfl
  have hh : cubeHi t = h := by
    unfold cubeHi
    dsimp only
    rw [hu, carry_comm]
    rfl
  rw [above_eq, ← ht, hl, hh, ← hs]
  exact words_ult _ _ _ _ _

namespace CbrtSearch
set_option maxRecDepth 100000

def call : Call := Lib.asif_m64_cbrt_search.call searchSpec

/-- The registers at the loop: `m <<< 43`, `m >>> 21`, the counter, the bit and the root. -/
def head : Head where
  vars := [(132, .word, 64), (136, .word, 64), (196, .word, 64), (192, .word, 64), (200, .word, 64)]
  regs := [(localEnd, .node localEnd), (goBack, .node back)]

def heads : Heads := [(7, head)]
def cfg : Cfg := Lib.asif_m64_cbrt_search.cfg [] [] noTable heads.cut 10 call

machine_literal first := cfg.prog call.args 50
machine_literal body := run cfg 50 7 (head.state cfg)

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [m], [lo, hi, b, n, y] => Loop m lo hi b n y
  | _, _ => False

/-- The counter. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 3 0).toNat

theorem first_wp (X : Ctx) (m r : W64) (regs : Defs) :
    first.wp X (Meets cfg heads X.base call searchSpec.f [m] (Inv [m]))
      (Defs.start regs r call.args [m]) := by
  unfold first call Func.call
  repeat wp_step
  unfold Prog.wp
  refine Meets.head rfl rfl ?_
  unfold head
  wp_ends
  wp_prune
  wp_inline
  exact ⟨shl_43 m, shr_21 m, going_first m⟩

attribute [local irreducible] asif_m64_cbrt_search in
theorem search_f (m : W64) : searchSpec.f 0 [m] = asif_m64_cbrt_search m := rfl

theorem body_wp (X : Ctx) (m r lo hi b n y : W64) (regs : Defs)
    (i : Inv [m] 7 [lo, hi, b, n, y]) :
    body.wp X (Meets cfg heads X.base call searchSpec.f [m] fun off us =>
        Inv [m] off us ∧ left [m] off us < left [m] 7 [lo, hi, b, n, y])
      ((Defs.start regs r call.args [m]).loop 128 [lo, hi, b, n, y]) := by
  replace i : Loop m lo hi b n y := i
  have h1 := i.1
  have h2 := i.2.1
  have g := i.2.2
  clear i
  have key := ptx_next (y := y) (b := b) h1 h2
  dsimp only at key
  unfold body call Func.call
  repeat wp_step
  wp_branch
  all_goals unfold Prog.wp
  · refine Meets.back rfl ⟨⟨(?_ : _ = _), BitVec.isLt _⟩, trivial⟩
    wp_ends
    wp_prune
    wp_inline
    rename_i z
    exact (going_last (m := m) g ((count_x86 _).1 z) key).trans (search_f m).symm
  · refine Meets.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rename_i z
    exact ⟨⟨rfl, rfl, going_step g ((count_x86 _).2 z) (shr_one b) key⟩, going_less g⟩

end CbrtSearch

attribute [local irreducible] Prog.wp Meets asif_m64_cbrt_search in
theorem cbrtSearch {W : World} : Fulfils W Lib.asif_m64_cbrt_search Specs.asif_m64_cbrt_search := by
  refine fulfils_cut (calls := []) (align := 1) (H := CbrtSearch.heads)
    (q := fun _ => CbrtSearch.body) Nat.lt_wfRel.wf CbrtSearch.Inv CbrtSearch.left
    CbrtSearch.first.eq (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) .nil rfl
    ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨CbrtSearch.body.eq, by decide +kernel⟩
  · intro X args regs ret _ _ _ _ hl _
    match args, hl with
    | [m], _ => exact CbrtSearch.first_wp X m ret regs
  · intro X args regs ret _ _ _ _ hl _ d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [m], _, [lo, hi, b, n, y], _ =>
      exact @CbrtSearch.body_wp X m ret lo hi b n y regs i

end AsIf.GPU.PTX64.Machine64
