import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbSteps
import AsIf.Machine.Math64.Quarter
import AsIf.X86.Math64.Add
import AsIf.X86.Math64.Part
import AsIf.X86.Math64.Pi
import AsIf.X86.Math64.Shr

/-!
The bytes of `asif_m64_quarter` in the x86-64 image reduce an angle to a quarter turn, with the
contracts of `asif_m64_pi` and the functions on limbs.
-/

namespace AsIf.X86.Machine64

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

/-- The registers at the loop: `h` in `r12`, `r` in `r13`, `d` in `rbp`, the quarter turns in `rbx`,
the number of doublings in `r14`, and the size of the arrays in `r15`. The guard, `n` and `t` are on
the stack. -/
def head : Head where
  vars := [(12, .word, 64), (13, .word, 64), (5, .word, 64), (3, .word, 64), (14, .word, 64),
    (15, .word, 64)]
  slots := [(2^64-56, .word, 64)]
  regs := [(4, .plus 4 (2^64-88))]
  saved := [(2^64-80, .node 8), (2^64-64, .node 7), (2^64-48, .node 3), (2^64-40, .node 12),
    (2^64-32, .node 13), (2^64-24, .node 14), (2^64-16, .node 15), (2^64-8, .node 5),
    (0, .node 127)]

def heads : Heads := [(0x1e6a, head)]
def cfg : Cfg := X64.hcfg [] callees self.call heads.cut

machine_literal first := cfg.prog self.call.args 200
machine_literal body := run cfg 200 0x1e6a (head.state cfg)

def Inv (args : List W64) (K₀ : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [t, m, u, dn, n], [h, r, d, q, c, l, g] => At K₀ t m u dn n h r d q c l g K
  | _, _ => False

/-- The number of doublings to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat := (vs.getD 4 0).toNat

theorem body_wp (X : HCtx) (K₀ K : Heap) (t m u dn n ret h r d q c l g : W64) (regs : Defs)
    (es : X.specs = HeapCalls.specs [] callees) (p : Machine.Quarter.pre [t, m, u, dn, n] K₀)
    (inv : Inv [t, m, u, dn, n] K₀ 0x1e6a [h, r, d, q, c, l, g] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (Machine.Quarter.post [t, m, u, dn, n] K₀)
      fun off us K' => Inv [t, m, u, dn, n] K₀ off us K' ∧ left [t, m, u, dn, n] K₀ off us K' <
        left [t, m, u, dn, n] K₀ 0x1e6a [h, r, d, q, c, l, g] K) K
      ((Defs.start regs ret self.call.args [t, m, u, dn, n]).loop 128 [h, r, d, q, c, l, g]) := by
  obtain ⟨-, n0, n1⟩ := p
  have s : At K₀ t m u dn n h r d q c l g K := inv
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
  dsimp only [self, Machine.Quarter.callee, Calls64.asif_m64_quarter, X64.call]
  repeat wp_step
  wp_call0 es (Copy.on b 3 (n := l) rfl z1 (b.source 2 rfl (by decide) z2)) => b
  wp_call1 es (Add.on b 2 (n := l) rfl z2 (b.source 3 rfl (by decide) (by simp [z1]))) => x ⟨-, b⟩
  wp_call0 es (Copy.on b 3 (n := l) rfl (by simp [z1])
    (b.source 2 rfl (by decide) (by simp [z2]))) => b
  wp_call1 es (Sub.on b 3 (n := l) rfl (by simp [z1]) (b.source 1 rfl (by decide) z3)) => x ⟨hx, b⟩
  rw [← hx] at nx
  wp_branch
  all_goals rename_i z
  · -- the difference is negative
    replace z : x ≠ 0#64 := by
      wp_vals
      exact Limb.x86_more.1 z
    rw [beq_false_of_ne z] at nx
    replace b := go nx b
    have e : lo ((Un.zext 32).eval (Bi.add.eval ((Un.zext 32).eval q) ((Un.zext 32).eval q))) =
        (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2 := by
      rw [nx, x86_double, hq]
      rfl
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · replace z' : c + 0xffffffffffffffff#64 = 0#64 := by
        wp_vals
        exact Limb.zero_iff.1 z'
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
        (Bi.add.eval ((Un.zext 32).eval q) ((Un.zext 32).eval q))) 3#64],
        rfl, ⟨⟨?_, by rw [low_bits]; exact Half.small _⟩, trivial⟩, s.done z' e b⟩
      refine congrArg lo (?_ : (Val.node _).eval _ _ = _)
      wp_vals
      rfl
    · replace z' : c + 0xffffffffffffffff#64 ≠ 0#64 := by
        wp_vals
        exact Limb.zero_ne.1 z'
      subst hQ
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_slots
      wp_prune
      wp_inline
      refine ⟨s.more e b z', ?_⟩
      show (c + 0xffffffffffffffff#64).toNat < c.toNat
      rw [below c0]
      omega
  · -- the difference is the new remainder
    replace z : x = 0#64 := by
      wp_vals
      exact Limb.x86_last.1 z
    rw [z] at nx
    repeat wp_step
    wp_call0 es (Copy.on b 2 (n := l) rfl (by simp [z2])
      (b.source 3 rfl (by decide) (by simp [z1]))) => b
    replace b := go nx b
    have e : lo ((Un.zext 32).eval ((Un.zext 32).eval (Bi.add.eval ((Un.zext 32).eval q)
        ((Un.zext 32).eval q)) + 1#64)) =
        (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2 := by
      rw [nx, x86_one, x86_double, hq]
      rfl
    repeat wp_step
    wp_branch
    all_goals rename_i z'
    · replace z' : c + 0xffffffffffffffff#64 = 0#64 := by
        wp_vals
        exact Limb.zero_iff.1 z'
      unfold arrays at b
      have z4 := (sizes m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2
      repeat wp_step
      wp_call0 es (Part.on b 0 (s := g) (n := n) rfl (by simp)
        (b.source 2 rfl (by decide) z4) rfl (by omega)) => b
      wp_call0 es (Free.on b 1 rfl h0) => b
      wp_call0 es (Free.on b 1 rfl r0) => b
      wp_call0 es (Free.on b 1 rfl d0) => b
      subst hQ
      refine MeetsH.back rfl ⟨[Bi.and.eval ((Un.zext 32).eval ((Un.zext 32).eval
        (Bi.add.eval ((Un.zext 32).eval q) ((Un.zext 32).eval q)) + 1#64)) 3#64],
        rfl, ⟨⟨?_, by rw [low_bits]; exact Half.small _⟩, trivial⟩, s.done z' e b⟩
      refine congrArg lo (?_ : (Val.node _).eval _ _ = _)
      wp_vals
      rfl
    · replace z' : c + 0xffffffffffffffff#64 ≠ 0#64 := by
        wp_vals
        exact Limb.zero_ne.1 z'
      subst hQ
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_slots
      wp_prune
      wp_inline
      refine ⟨s.more e b z', ?_⟩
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
  dsimp only [self, Machine.Quarter.callee, Calls64.asif_m64_quarter, X64.call]
  repeat wp_step
  have hl := x86_size (u := u) n1
  have hg := x86_guard u
  have gl := guard_le (lo u)
  generalize hL : Bi.add.eval n (Bi.shr.eval ((Un.zext 32).eval u) 6#64) + 1#64 = l at hl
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
  · have z : lo u = 0#32 := by
      have := (Half.ne u).symm
      wp_vals
      rw [z] at this
      exact of_decide_eq_true (by simpa using this)
    unfold arrays at b
    have z4 := (sizes m (lo dn) l.toNat 0).2
    repeat wp_step
    wp_call0 es (Part.on b 0 (s := Bi.shr.eval ((Un.zext 32).eval u) 6#64 + 1#64) (n := n) rfl
      (by simp) (b.source 2 rfl (by decide) z4) rfl (by omega)) => b
    wp_call0 es (Free.on b 1 rfl h0) => b
    wp_call0 es (Free.on b 1 rfl r0) => b
    wp_call0 es (Free.on b 1 rfl d0) => b
    subst hQ
    refine MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, by decide⟩, trivial⟩, none z hl hg b⟩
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
    wp_slots
    wp_prune
    wp_inline
    rw [hL]
    exact At.start ⟨h0, r0, d0⟩ u0 hl hg b

/-- **The machine code of `asif_m64_quarter` is right**, if that of its callees is. -/
theorem right (hs : ∀ d ∈ callees, X64.HFn E Ab d) : X64.HFn E Ab self := by
  refine X64.hfn_cut (l := []) (H := heads) (q := fun _ => body) Nat.lt_wfRel.wf Inv left first.eq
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
    | [t, m, u, dn, n], _, [h, r, d, q, c, l, g], _ =>
      exact body_wp X K₀ K t m u dn n ret h r d q c l g regs es p inv

end Quarter

@[inherit_doc Quarter.right]
theorem quarter : X64.HFn E Ab (Machine.Quarter.callee Calls64.asif_m64_quarter) :=
  Quarter.right fun d hd => by
    simp only [Quarter.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact pi
    · exact shr E Ab
    · exact whole E Ab
    · exact copy E Ab
    · exact X64.HFn₀.fn (d := Machine.Add.callee Calls64.asif_m64_add) (Add.transforms E Ab)
    · exact sub E Ab
    · exact part E Ab
    · exact free

end AsIf.X86.Machine64
