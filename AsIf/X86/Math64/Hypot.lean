import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Hypot

/-! The functions behind `hypot` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Hypot

/-- `X64.fn₀_of` for a function whose code depends on where the program is loaded. -/
theorem fn_of_base {E : Env} {Ab : State → Prop} {l : Callees} {c : Callee} {fuel : Nat} {p : Prog}
    (hp : (X64.cfg l c.call).prog c.call.args fuel = p)
    (hc : (X64.cfg l c.call).checks c.call p = true) (calls : ∀ d ∈ l, X64.Fn₀ E Ab d)
    (h : ∀ X args regs ret, X.base = E.base → X.rom = X64.rodata → X.fn = l.fn → X.pre = l.need →
      args.length = c.call.args.length → c.pre args →
      p.wp X (Good X.base c.call c.f args) (Defs.start regs ret c.call.args args)) :
    X64.Fn₀ E Ab c :=
  implements_at hp hc List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls calls) h

/-- The instruction `vmovapd 0x9400(%rip), %xmm2` at 0x5db1 in `asif_m64_hypot_guess` faults if its
address is not a multiple of 16. It is one if the program is loaded at a multiple of 16. -/
theorem aligned {b : W64} (h : b.toNat % 16 = 0) :
    bit64 (b + 0x9400#64 &&& 15#64 == 0#64) ≠ 0#64 := by
  have e : b + 0x9400#64 &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_add, show (0x9400#64).toNat = 0x9400 from rfl, show (0#64).toNat = 0 from rfl]
    omega
  rw [e]
  decide

end Hypot

lift_program HypotGuess (X64.cfg []) Calls64.asif_m64_hypot_guess 100

/-- **The machine code of `asif_m64_hypot_guess` is right.** The instruction at 0x5db1,
`vmovapd 0x9400(%rip), %xmm2`, faults for an address that is not a multiple of 16. The program is at
a multiple of 4096 (`Ready.place`), so this one is. -/
theorem hypot_guess {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.hypot_guess Calls64.asif_m64_hypot_guess) := by
  refine Implements.placed fun place => ?_
  have al : E.base.toNat % 16 = 0 := by
    have : E.base.toNat % 4096 = 0 := place
    omega
  refine Hypot.fn_of_base HypotGuess.prog_eq HypotGuess.checks nofun ?_
  rintro ⟨base, mem, rd, wr, ctl, _, _, _⟩ args regs ret rfl rfl rfl rfl hl hp
  match args, hl, hp with
  | [m, n, d, g], _, hp =>
    obtain ⟨k0, k1, e⟩ := Math64.Hypot.guess_eq (g := g) hp
    machine_goal
    refine ⟨Hypot.aligned al, ?_⟩
    rw [Math64.Trig.u64d_halves, Math64.Trig.u64d_halves]
    intro x1 x2 x3 x4
    rw [Math64.Hypot.not_below x4 (by decide +kernel)]
    refine ⟨fun h => ⟨k0, ?_⟩, fun h => ⟨k1, ?_⟩⟩
    · exact Math64.Hypot.guess_above e (Bool.not_eq_true' _ ▸ h)
    · exact Math64.Hypot.guess_below e (Bool.not_eq_false' _ ▸ h)

end AsIf.X86.Machine64
