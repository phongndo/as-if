import AsIf.Machine.Link
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Exact

/-! `fma` and `fmaf` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program Exact.RoundEven (X64.cfg []) Calls64.asif_m64_round_even 200

theorem round_even {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.round_even Calls64.asif_m64_round_even) := by
  refine X64.fn₀_of Exact.RoundEven.prog_eq Exact.RoundEven.checks nofun ?_
  machine_goal [l, h, e]
  intro x1
  refine ⟨fun t => ?_, fun t => ?_⟩
  · intro x2 x3 x4 w5 x6 x7 x8 x9
    have q := Math64.Exact.round_even_of (l := l) (h := h) (e := e) (s := x1) (q := x2) (r1 := x4)
      (r0 := x3) (h1 := x7) (h0 := x8) (c := x9) rfl t rfl rfl rfl rfl rfl rfl
    refine ⟨fun u => ?_, fun u => ⟨fun v => ?_, fun v => ?_⟩⟩
    · rw [q, u]; rfl
    · rw [q, u, Math64.Exact.tie_x86 v]; exact (Math64.Exact.cap_stay _).symm
    · rw [q, u, Math64.Exact.tie_x86 v]; rfl
  · exact (Math64.Exact.round_even_big rfl t).symm

/-- `as_if_fmaf_cr` reads the lowest bit of a sum that can be a NaN. The result does not depend on
it then. -/
abbrev Exact.fmafCfg (c : Call) : Cfg := { X64.cfg [] c with
  loose := fun o => cond (Nat.beq o (Image64.as_if_fmaf_cr.offset + 0x19)) (some 0) none }

lift_program Exact.Fmaf Exact.fmafCfg Calls64.as_if_fmaf_cr 200

theorem fmaf_cr {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.fmaf_cr Calls64.as_if_fmaf_cr) := by
  refine implements (C := Exact.fmafCfg Calls64.as_if_fmaf_cr) Exact.Fmaf.prog_eq
    Exact.Fmaf.checks List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls (l := []) nofun) ?_
  machine_goal [x, y, z]
  have r := BitVec.isLt (as_if_fmaf_cr (lo x) (lo y) (lo z))
  intro x1 x2 u same
  have q : _ = d2f (Math64.Exact.odd x2 (Math64.Exact.rest x1 (f2d (lo z)) x2)) :=
    Math64.Exact.fmaf_eq (lo x) (lo y) (lo z)
  cases n : isNaN64 x2 with
  | true =>
    have nu : isNaN64 u = true := same.elim (fun e => e ▸ n) (·.1)
    have k := (Math64.Exact.d2f_of_nan nu).trans (Math64.Exact.fmaf_nan n).symm
    refine ⟨fun o => ?_, fun _ => ⟨k, r⟩⟩
    intro x4
    have e : x4 = 0x7ff8000000000000#64 := Math64.Exact.rest_nan _ _ n
    refine ⟨fun v => ?_, fun _ => ⟨k, r⟩⟩
    rw [(Math64.Exact.flags_x86 x4).1, e] at v
    exact absurd v (by decide +kernel)
  | false =>
    obtain rfl : u = x2 := same.resolve_right fun e => by rw [n] at e; exact absurd e.2 (by decide)
    refine ⟨fun o => ?_, fun o => ⟨by rw [q, Math64.Exact.odd_odd _ o], r⟩⟩
    intro x4
    obtain ⟨f1, f2⟩ := Math64.Exact.flags_x86 x4
    rw [f1, (Math64.Exact.flags_x86 x2).2, ← Bool.not_not (!dle 0#64 x4 || _), ← f1, f2,
      Math64.Exact.not_beq, f1]
    refine ⟨fun v => ?_, fun v => ⟨by rw [q]; exact congrArg d2f (Math64.Exact.odd_stay v).symm, r⟩⟩
    have m := Math64.Exact.odd_move (r := x4) o v
    refine ⟨fun w => ⟨?_, r⟩, fun w => ⟨?_, r⟩⟩
    · rw [Bool.not_eq_true'] at w
      rw [w, Bool.cond_false] at m
      rw [q]; exact congrArg d2f m.symm
    · rw [Bool.not_eq_false'] at w
      rw [w, Bool.cond_true] at m
      rw [q]; exact congrArg d2f m.symm

end AsIf.X86.Machine64
