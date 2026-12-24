import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbSteps
import AsIf.Machine.Math64.Quarter
import AsIf.AArch64.Math64.Add
import AsIf.AArch64.Math64.Part
import AsIf.AArch64.Math64.Pi
import AsIf.AArch64.Math64.Shr

/-!
The bytes of `asif_m64_quarter` in the Apple silicon image reduce an angle to a quarter turn, with
the contracts of `asif_m64_pi` and the functions on limbs.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

variable {E : Env} {Ab : State → Prop}

namespace Quarter

open Machine.Quarter

set_option maxRecDepth 100000

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs, Pi.callee Calls64.asif_m64_pi,
  Shr.callee Calls64.asif_m64_shr, Whole.callee Calls64.asif_m64_whole,
  Copy.callee Calls64.asif_m64_copy, Add.callee Calls64.asif_m64_add,
  Sub.callee Calls64.asif_m64_sub, Part.callee Calls64.asif_m64_part,
  Free.callee Calls64.asif_m64_free]

def self : HCallee := Machine.Quarter.callee Calls64.asif_m64_quarter

/-- The registers at the loop: `h` in `x22`, `r` in `x23`, `d` in `x24`, the quarter turns in `x26`,
the number of doublings in `x25`, and the guard in `x20`. `n` is in `x19` and `t` in `x21`. -/
def head : Head where
  vars := [(22, .word, 64), (23, .word, 64), (24, .word, 64), (26, .word, 64), (25, .word, 64),
    (20, .word, 64)]
  regs := [(19, .node 4), (21, .node 0), (31, .plus 31 (2^64-96))] ++
    (A64.keep.filter (Nat.blt 27)).filterMap fun r => cond (Nat.beq r 29) none (some (r, .node r))
  saved := [(2^64-96, .node 28), (2^64-88, .node 27), (2^64-80, .node 26), (2^64-72, .node 25),
    (2^64-64, .node 24), (2^64-56, .node 23), (2^64-48, .node 22), (2^64-40, .node 21),
    (2^64-32, .node 20), (2^64-24, .node 19), (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x2cc8, head)]
def cfg : Cfg := A64.hcfg [] callees self.call heads.cut

machine_literal first := cfg.prog self.call.args 200
machine_literal body := run cfg 200 0x2cc8 (head.state cfg)

def Inv (args : List W64) (K₀ : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [t, m, u, dn, n], [h, r, d, q, c, g] => At K₀ t m u dn n h r d q c (n + g) g K
  | _, _ => False

/-- The number of doublings to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat := (vs.getD 4 0).toNat

theorem body_wp (X : HCtx) (K₀ K : Heap) (t m u dn n ret h r d q c g : W64) (regs : Defs)
    (es : X.specs = HeapCalls.specs [] callees) (p : Machine.Quarter.pre [t, m, u, dn, n] K₀)
    (inv : Inv [t, m, u, dn, n] K₀ 0x2cc8 [h, r, d, q, c, g] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (Machine.Quarter.post [t, m, u, dn, n] K₀)
      fun off us K' => Inv [t, m, u, dn, n] K₀ off us K' ∧ left [t, m, u, dn, n] K₀ off us K' <
        left [t, m, u, dn, n] K₀ 0x2cc8 [h, r, d, q, c, g] K) K
      ((Defs.start regs ret self.call.args [t, m, u, dn, n]).loop 128 [h, r, d, q, c, g]) := by
  obtain ⟨-, n0, n1⟩ := p
  obtain ⟨l, hL⟩ : ∃ l, n + g = l := ⟨_, rfl⟩
  have s : At K₀ t m u dn n h r d q c l g K := hL ▸ inv
  have ⟨⟨h0, r0, d0⟩, c0, cl, hg, hl, hq, b⟩ := s
  have ⟨l0, l1⟩ := s.lengths n1
  have ⟨z1, z2⟩ := sizes m (lo dn) l.toNat ((lo u).toNat - c.toNat)
  have z3 := half_length l.toNat
  have nx := next m (lo dn) l.toNat ((lo u).toNat - c.toNat) rfl rfl rfl
  generalize turns m (lo dn) l.toNat ((lo u).toNat - c.toNat) = st at b hq z1 z2 nx
  have go {K' : Heap} {T : List W64} {s u : Turns} (e : u = s)
      (b : Blocks K₀ (arrays t h r d T l.toNat s) K') : Blocks K₀ (arrays t h r d T l.toNat u) K' :=
    e ▸ b
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body
  unfold arrays at b
  dsimp only [self, Machine.Quarter.callee, Calls64.asif_m64_quarter, A64.call]
  repeat wp_step
  wp_call0 es (Copy.on b 3 (n := l) rfl z1 (b.source 2 rfl (by decide) z2)) => b
  · wp_args
    exact hL
  wp_call1 es (Add.on b 2 (n := l) rfl z2 (b.source 3 rfl (by decide) (by simp [z1]))) => x ⟨-, b⟩
  · wp_args
    exact hL
  wp_call0 es (Copy.on b 3 (n := l) rfl (by simp [z1])
    (b.source 2 rfl (by decide) (by simp [z2]))) => b
  · wp_args
    exact hL
  wp_call1 es (Sub.on b 3 (n := l) rfl (by simp [z1]) (b.source 1 rfl (by decide) z3)) => x ⟨hx, b⟩
  · wp_args
    exact hL
  rw [← hx] at nx
  wp_branch
  all_goals rename_i z
  · -- the difference is negative
    replace z : x ≠ 0#64 := by
      wp_vals
      exact beq_eq_false_iff_ne.1 z
    rw [beq_false_of_ne z] at nx
    replace b := go nx b
    have e : lo ((Un.zext 32).eval (Bi.shl.eval ((Un.zext 32).eval q) 1#64)) =
        (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2 := by
      rw [nx, arm_double, hq]
      rfl
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · replace z' : c + 0xffffffffffffffff#64 = 0#64 := by
        wp_vals
        exact arm_last z'
      unfold arrays at b
      have z4 := (sizes m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2
      repeat wp_step
      wp_call0 es (Part.on b 0 (s := g) (n := n) rfl (by simp)
        (b.source 2 rfl (by decide) z4) rfl (by omega)) => b
      wp_call0 es (Free.on b 1 rfl h0) => b
      wp_call0 es (Free.on b 1 rfl r0) => b
      wp_call0 es (Free.on b 1 rfl d0) => b
      subst hQ
      refine MeetsH.back rfl ⟨[Bi.and.eval ((Un.zext 32).eval
        (Bi.shl.eval ((Un.zext 32).eval q) 1#64)) 3#64],
        rfl, ⟨⟨?_, by rw [low_bits]; exact Half.small _⟩, trivial⟩, s.done z' e b⟩
      refine congrArg lo (?_ : (Val.node _).eval _ _ = _)
      wp_vals
      rfl
    · replace z' : c + 0xffffffffffffffff#64 ≠ 0#64 := by
        wp_vals
        exact arm_more z'
      subst hQ
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have more := s.more e b z'
      rw [← hL] at more
      refine ⟨more, ?_⟩
      show (c + 0xffffffffffffffff#64).toNat < c.toNat
      rw [below c0]
      omega
  · -- the difference is the new remainder
    replace z : x = 0#64 := by
      wp_vals
      exact beq_iff_eq.1 z
    rw [z] at nx
    repeat wp_step
    wp_call0 es (Copy.on b 2 (n := l) rfl (by simp [z2])
      (b.source 3 rfl (by decide) (by simp [z1]))) => b
    · wp_args
      exact hL
    replace b := go nx b
    have e : lo (Bi.or.eval ((Un.zext 32).eval (Bi.shl.eval ((Un.zext 32).eval q) 1#64)) 1#64) =
        (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2 := by
      rw [nx, arm_one, hq]
      rfl
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · replace z' : c + 0xffffffffffffffff#64 = 0#64 := by
        wp_vals
        exact arm_last z'
      unfold arrays at b
      have z4 := (sizes m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2
      repeat wp_step
      wp_call0 es (Part.on b 0 (s := g) (n := n) rfl (by simp)
        (b.source 2 rfl (by decide) z4) rfl (by omega)) => b
      wp_call0 es (Free.on b 1 rfl h0) => b
      wp_call0 es (Free.on b 1 rfl r0) => b
      wp_call0 es (Free.on b 1 rfl d0) => b
      subst hQ
      refine MeetsH.back rfl ⟨[Bi.and.eval (Bi.or.eval ((Un.zext 32).eval
        (Bi.shl.eval ((Un.zext 32).eval q) 1#64)) 1#64) 3#64],
        rfl, ⟨⟨?_, by rw [low_bits]; exact Half.small _⟩, trivial⟩, s.done z' e b⟩
      refine congrArg lo (?_ : (Val.node _).eval _ _ = _)
      wp_vals
      rfl
    · replace z' : c + 0xffffffffffffffff#64 ≠ 0#64 := by
        wp_vals
        exact arm_more z'
      subst hQ
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have more := s.more e b z'
      rw [← hL] at more
      refine ⟨more, ?_⟩
      show (c + 0xffffffffffffffff#64).toNat < c.toNat
      rw [below c0]
      omega

theorem first_wp (X : HCtx) (K₀ : Heap) (t m u dn n ret : W64) (regs : Defs)
    (es : X.specs = HeapCalls.specs [] callees) (p : Machine.Quarter.pre [t, m, u, dn, n] K₀) :
    first.wpH X (MeetsH cfg heads X.base self.call (Machine.Quarter.post [t, m, u, dn, n] K₀)
      (Inv [t, m, u, dn, n] K₀)) K₀ (Defs.start regs ret self.call.args [t, m, u, dn, n]) := by
  obtain ⟨at', n0, n1⟩ := p
  have b := (Blocks.start K₀).borrow at' n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  dsimp only [self, Machine.Quarter.callee, Calls64.asif_m64_quarter, A64.call]
  repeat wp_step
  have hg := arm_guard u
  have hl := arm_size n1 hg
  have gl := guard_le (lo u)
  generalize hL : n + (Un.zext 32).eval (Bi.shr.eval ((Un.zext 32).eval u) 6#64 + 1#64) = l at hl
  have l0 : 0 < l.toNat := by omega
  have l1 : l.toNat < 2^57 := by omega
  wp_call1 es (Limbs.on b (n := l) rfl l0) => h ⟨h0, b⟩
  · wp_args
    exact hL
  wp_call1 es (Limbs.on b (n := l) rfl l0) => r ⟨r0, b⟩
  · wp_args
    exact hL
  wp_call1 es (Limbs.on b (n := l) rfl l0) => d ⟨d0, b⟩
  · wp_args
    exact hL
  wp_call0 es (Pi.on b 1 (n := l) rfl (by simp) l0 l1) => b
  · wp_args
    exact hL
  wp_call0 es (Shr.on b 1 (s := 1#64) (n := l) rfl (by simp)) => b
  · wp_args
    exact hL
  wp_call0 es (Whole.on b 2 (c := m) (n := l) rfl (by simp) l0) => b
  · wp_args
    exact hL
  wp_call0 es (Shr.on b 2 (s := (Un.zext 32).eval ((Un.zext 32).eval dn + 53#64)) (n := l) rfl
    (by simp)) => b
  · wp_args
    exact hL
  rw [down_add] at b
  replace b : Blocks K₀ (arrays t h r d (K₀.words 8 t.toNat n.toNat) l.toNat
    (turns m (lo dn) l.toNat 0)) _ := b
  wp_branch
  all_goals rename_i z
  · have u0 : lo u = 0#32 := by
      have := (Half.ne u).symm
      wp_vals
      rw [z] at this
      exact of_decide_eq_true (by simpa using this)
    unfold arrays at b
    have z4 := (sizes m (lo dn) l.toNat 0).2
    repeat wp_step
    wp_call0 es (Part.on b 0
      (s := (Un.zext 32).eval (Bi.shr.eval ((Un.zext 32).eval u) 6#64 + 1#64))
      (n := n) rfl (by simp) (b.source 2 rfl (by decide) z4) rfl (by omega)) => b
    wp_call0 es (Free.on b 1 rfl h0) => b
    wp_call0 es (Free.on b 1 rfl r0) => b
    wp_call0 es (Free.on b 1 rfl d0) => b
    subst hQ
    refine MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨?_, by decide⟩, trivial⟩, none u0 hl hg b⟩
    refine congrArg lo (?_ : (Val.node _).eval _ _ = _)
    wp_vals
    show up (lo u) = 0#64
    rw [u0]
    rfl
  · have u0 : lo u ≠ 0#32 := by
      have := (Half.ne u).symm
      wp_vals
      rw [z] at this
      simpa using this
    repeat wp_step
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have st := At.start ⟨h0, r0, d0⟩ u0 hl hg b
    rw [← hL] at st
    exact st

/-- **The machine code of `asif_m64_quarter` is right**, if that of its callees is. -/
theorem right (hs : ∀ d ∈ callees, A64.HFn E Ab d) : A64.HFn E Ab self := by
  refine A64.hfn_cut (l := []) (H := heads) (q := fun _ => body) Nat.lt_wfRel.wf Inv left first.eq
    (by decide +kernel) ?_ rfl (fun _ m => nomatch m) hs ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ es hl p
    match args, hl with
    | [t, m, u, dn, n], _ => exact first_wp X K t m u dn n ret regs es p
  · intro X K₀ K args regs ret _ es hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [t, m, u, dn, n], _, [h, r, d, q, c, g], _ =>
      exact body_wp X K₀ K t m u dn n ret h r d q c g regs es p inv

end Quarter

@[inherit_doc Quarter.right]
theorem quarter : A64.HFn E Ab (Machine.Quarter.callee Calls64.asif_m64_quarter) :=
  Quarter.right fun d hd => by
    simp only [Quarter.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact pi
    · exact shr E Ab
    · exact whole E Ab
    · exact copy E Ab
    · exact A64.HFn₀.fn (d := Machine.Add.callee Calls64.asif_m64_add) (Add.transforms E Ab)
    · exact sub E Ab
    · exact part E Ab
    · exact free

end AsIf.AArch64.Machine64
