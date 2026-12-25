import AsIf.Machine.Lines.Mean
import AsIf.X86.Lines.Apply
import AsIf.X86.Lines.SerialSum
import AsIf.X86.Lines.Tree

/-!
The bytes of `as_if_rms_ordered_rows` in the x86-64 image keep the contract `Square.rms`. The
function calls `as_if_mean_tree`, `as_if_mean_serial_sum` and `as_if_mean_apply`, and its own code
has the guard. At the offset in `nans` it reads the bits of the sum, which can be a NaN: each NaN is
above `+∞` as a number without a sign, and so the guard refuses it.
-/

namespace AsIf.X86.Lines.RmsRows

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Lines AsIf.Machine.Lines.Square

set_option maxRecDepth 100000

/-- A configuration for a function that calls the functions of `hs`. -/
abbrev ccfg (hs : HCallees) (c : Call) (nans : List (Nat × Nat)) : Cfg :=
  { Lines.cfg c [] nans with calls := HeapCalls.calls [] hs }

/-- The rule for a function without a loop that calls the functions of `hs`. -/
theorem fn_calls {E : Env} {c : HCallee} {hs : HCallees} {nans : List (Nat × Nat)} {fuel : Nat}
    {p : Prog} (hp : (ccfg hs c.call nans).prog c.call.args fuel = p)
    (hc : ((ccfg hs c.call nans).shape c.call &&
      p.all (Exit.goes (ccfg hs c.call nans) [] c.call)) = true)
    (kind : HeapCalls.kinds [] hs = true) (fh : ∀ d ∈ hs, Fn E d)
    (start : ∀ X K args regs ret, X.specs = HeapCalls.specs [] hs →
      args.length = c.call.args.length → c.pre args K →
      p.wpH X (MeetsH (ccfg hs c.call nans) [] X.base c.call (c.post args K) fun _ _ _ => False) K
        (Defs.start regs ret c.call.args args)) : Fn E c :=
  HeapCalls.cut (C := ccfg hs c.call nans) (l := []) (hs := hs) (H := []) (q := fun _ => .quit)
    Nat.lt_wfRel.wf (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => 0) hp hc (fun _ m => nomatch m)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl kind
    (fun _ m => nomatch m) fh (fun X K args regs ret _ _ => start X K args regs ret)
    fun _ _ _ _ _ _ _ _ _ _ _ _ m => nomatch m

abbrev args : List (Nat × Tag) := [(7, .word), (6, .word), (2, .word), (16, .half)]

def self : HCallee :=
  rms (X64.call ImageLoop.as_if_rms_ordered_rows.offset args [] 0xd0)

def callees : HCallees := [SerialSum.self, Tree.self, Apply.self]
def nans : List (Nat × Nat) := [(0x2206, 16)]
abbrev cfg : Cfg := ccfg callees self.call nans

machine_literal whole := cfg.prog self.call.args 200

example : whole.all (Exit.goes cfg [] self.call) = true := by decide +kernel

/-- The last call. What is left to prove is that its argument is the mean. -/
local macro "wp_last " e:ident ppSpace x:ident ppSpace y:ident ppSpace n:ident ppSpace pr:ident
    ppSpace cc:ident : tactic => `(tactic| (
  wp_go
  wp_plain
  wp_cut
  wp_vals
  refine Prog.heap0 $e rfl [$x, $y, count $n, _, _] rfl (by exact $pr) fun K' po => ?_
  obtain ⟨-, po⟩ := po
  wp_go
  unfold Prog.wpH
  refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, rms_done po $cc ?_ ?_⟩
  all_goals (clear po; wp_vals)
  · first
      | rfl
      | exact AsIf.Machine.lo_up _))

/-- The sum one after the other, the mean and the last call. -/
local macro "wp_serial " e:ident ppSpace x:ident ppSpace y:ident ppSpace n:ident ppSpace px:ident
    ppSpace pr:ident ppSpace nz:ident ppSpace cc:ident : tactic => `(tactic| (
  wp_go
  wp_plain
  wp_cut
  wp_vals
  refine Prog.heap1 $e rfl [$x, count $n] rfl (by exact $px) fun v K' po => ?_
  obtain ⟨hv, hk⟩ := po
  subst hk
  replace hv := (List.cons.inj hv).1.symm
  wp_last $e $x $y $n $pr $cc
  rw [lo_d2s]
  show d2f (ddiv v ((Un.i2d 64).eval (count $n))) = _
  rw [x86_count, ← hv]
  exact mean_serial $nz))

theorem whole_wp (X : HCtx) (e : X.specs = HeapCalls.specs [] callees) (h : Heap)
    (x y n eps ret : W64) (regs : Defs) (p : Rows h x y (count n).toNat) :
    whole.wpH X (MeetsH cfg [] X.base self.call (self.post [x, y, n, eps] h) fun _ _ _ => False) h
      (Defs.start regs ret args [x, y, n, eps]) := by
  have cc := count_count n
  have pr : Rows h x y (count (count n)).toNat := by rw [cc]; exact p
  have px := pr.1
  unfold whole args
  wp_go
  wp_plain
  wp_cut
  wp_branch
  · rename_i z
    wp_vals
    wp_go
    wp_plain
    wp_cut
    wp_branch
    · rename_i g
      wp_vals
      wp_last e x y n pr cc
      exact Eq.trans (by decide) (mean_zero (congrArg BitVec.toNat (Limb.zero_iff.1 g))).symm
    · rename_i g
      wp_vals
      have nz : (count n).toNat ≠ 0 := fun q => Limb.zero_ne.1 g (BitVec.eq_of_toNat_eq q)
      wp_serial e x y n px pr nz cc
  · rename_i z
    wp_vals
    replace z : 32 ≤ (count n).toNat := Limb.le_iff.1 z
    have nz : (count n).toNat ≠ 0 := by omega
    wp_go
    wp_plain
    wp_cut
    wp_vals
    refine Prog.heap1 e rfl [x, count n] rfl (by exact px) fun t K' po => ?_
    obtain ⟨ht, rfl⟩ := po
    replace ht := (List.cons.inj ht).1.symm
    wp_run
    refine any_nan fun w hw => ?_
    replace hw : Tag.d.Same w t := by wp_vals; exact hw
    wp_go
    wp_plain
    wp_cut
    wp_branch
    · rename_i g
      wp_vals
      wp_serial e x y n px pr nz cc
    · rename_i g
      wp_vals
      rw [x86_above, decide_eq_true_eq] at g
      have wt : w = t := like_small hw g
      subst wt
      clear hw
      wp_go
      wp_plain
      wp_cut
      wp_branch
      · rename_i f
        clear f
        wp_vals
        wp_serial e x y n px pr nz cc
      · rename_i f
        wp_go
        wp_plain
        wp_cut
        wp_branch
        · rename_i f'
          clear f f'
          wp_vals
          wp_serial e x y n px pr nz cc
        · rename_i f'
          wp_vals
          have s := x86_same f f'
          rw [lo_d2s, lo_d2s] at s
          have m := mean_ends ht g nz (by rw [← less_one]; exact cut_below)
            (by exact cut_above' (x86_upper _ _)) (x86_count n) s
          wp_last e x y n pr cc
          rw [lo_d2s]
          exact m

/-- **The machine code of `as_if_rms_ordered_rows` is right.** -/
theorem right (E : Env) : Fn E self := by
  refine fn_calls (hs := callees) (nans := nans) whole.eq (by decide +kernel) rfl ?_ ?_
  · intro d hd
    simp only [callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact SerialSum.right E
    · exact Tree.right E
    · exact Apply.right E
  · intro X K as regs ret e hl p
    match as, hl with
    | [x, y, n, eps], _ => exact whole_wp X e K x y n eps ret regs p

end AsIf.X86.Lines.RmsRows
