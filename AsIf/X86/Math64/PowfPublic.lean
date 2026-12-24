import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.PowfPublic
import AsIf.X86.Math64.Cbrt
import AsIf.X86.Math64.Exp
import AsIf.X86.Math64.Log
import AsIf.X86.Math64.Pow
import AsIf.X86.Math64.PowNear
import AsIf.X86.Math64.PowTie

/-! `as_if_powf_cr` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 (powfSign powfMain powfLow powfHigh PowfArgs leaf way_true way_false)

/-- The end of the function, from the converted `x`. -/
theorem powf_tail {x y s : W} {n : Sscaled} (args : PowfArgs x y) (en : Ends (as_if_powf_cr · x y))
    (eq : ∀ n, as_if_powf_cr n x y = powfMain n x y) (hs : s = powfSign x y)
    (hn : n = asif_m64_normalize (asif_m64_widen32 (x &&& 0x7fffffff#32))) :
    let m := n.m
    let e := n.e
    (4503599627370496 ≤ m.toNat ∧ m.toNat < 9007199254740992) ∧
      let t := dmul (asif_m64_ln ⟨m, e⟩).hi (f2d y)
      if* !dle 0x4056400000000000#64 t ||
          !(dlt t 0x4056400000000000#64 || dlt 0x4056400000000000#64 t) then
        if* !dle t 0xc05a000000000000#64 ||
            !(dlt 0xc05a000000000000#64 t || dlt t 0xc05a000000000000#64) then
          let k := drint (dmul t 0x40671547652b82fe#64)
          let r := dfma k 0xbf762e42fefa39ef#64 t
          let j := (Un.d2iX 32).eval k &&& 127#64
          (lo j).toNat < 128 ∧
            let d := dmul
              (dadd (asif_m64_exp_core r 0#64 (lo j)).hi (asif_m64_exp_core r 0#64 (lo j)).lo)
              (up (lo ((Un.d2iX 32).eval k >>> 7) + 1023#32) <<< 52)
            let c := d2f (dmul d 0x3feffffffffff800#64)
            isNaN32 c = false ∧
              let h := d2f (dmul d 0x3ff0000000000400#64)
              isNaN32 h = false ∧
              if* c == h then (s ||| c = limit (as_if_powf_cr · x y)) ∧
                (limit (as_if_powf_cr · x y)).toNat < 4294967296 else
                (x &&& 0x7fffffff#32 ≠ 0#32 ∧ y &&& 0x7fffffff#32 ≠ 0#32 ∧
                  Ends fun n => asif_m64_powf_near n c (x &&& 0x7fffffff#32) y) ∧
                ((limit fun n => asif_m64_powf_near n c (x &&& 0x7fffffff#32) y) ||| s =
                  limit (as_if_powf_cr · x y)) ∧
                  (limit (as_if_powf_cr · x y)).toNat < 4294967296 else
          (s = limit (as_if_powf_cr · x y)) ∧ (limit (as_if_powf_cr · x y)).toNat < 4294967296 else
        (s ||| 0x7f800000#32 = limit (as_if_powf_cr · x y)) ∧
          (limit (as_if_powf_cr · x y)).toNat < 4294967296 := by
  subst hn hs
  intro m e
  refine ⟨args.significand, ?_⟩
  intro t
  have ht : t = Math64.powfSum x y := dmul_comm ..
  obtain ⟨n, m0, m1⟩ := args.main en eq
  rw [← ht] at n m0 m1
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩ <;>
    rw [Math64.PowerRound.not_above] at a
  · rw [Math64.PowerRound.not_above] at b
    obtain ⟨q, m2, m3⟩ := (m1 (Math64.of_not_true a)).2 (Math64.of_not_true b)
    intro k r j
    have cut : Range.Cuts 32 k := @Places.exp_near _ q
    obtain ⟨i, v⟩ := Math64.exp_near_form (t := t) cut.i32.1
    refine ⟨i, ?_⟩
    intro d c
    have vc : c = powfLow t := congrArg (fun d => d2f (dmul d 0x3feffffffffff800#64)) v
    have vh : d2f (dmul d 0x3ff0000000000400#64) = powfHigh t :=
      congrArg (fun d => d2f (dmul d 0x3ff0000000000400#64)) v
    obtain ⟨n0, n1⟩ := Math64.powf_numbers q
    rw [← vc] at n0 m2 m3
    rw [← vh] at n1 m2 m3
    refine ⟨n0, n1, fun g => ⟨m2 g, BitVec.isLt _⟩, fun g => ?_⟩
    obtain ⟨p, o⟩ := m3 g
    exact ⟨p, (BitVec.or_comm ..).trans o, BitVec.isLt _⟩
  · rw [Math64.PowerRound.not_above] at b
    exact ⟨(m1 (Math64.of_not_true a)).1 (Math64.of_not_false b), BitVec.isLt _⟩
  · exact ⟨m0 (Math64.of_not_false a), BitVec.isLt _⟩

noncomputable abbrev powfCallees (N : W64 → Sscaled) : Callees :=
  [Math64.normalizeAs N Calls64.asif_m64_normalize, Math64.parity32 Calls64.asif_m64_parity32,
    Math64.ln Calls64.asif_m64_ln, Math64.exp_core Calls64.asif_m64_exp_core,
    Math64.powf_near Calls64.asif_m64_powf_near]
lift_program PowfCr (X64.cfg [Math64.regs Calls64.asif_m64_normalize,
  Math64.regs Calls64.asif_m64_parity32, Math64.regs Calls64.asif_m64_ln,
  Math64.regs Calls64.asif_m64_exp_core, Math64.regs Calls64.asif_m64_powf_near])
  Calls64.as_if_powf_cr 400

theorem powf_from {E : Env} {Ab : State → Prop} (N : W64 → Sscaled)
    (hN : ∀ u, N u = asif_m64_normalize u) (h : ∀ d ∈ powfCallees N, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.powf Calls64.as_if_powf_cr) := by
  refine X64.fn_of PowfCr.prog_eq PowfCr.checks (l := powfCallees N) h ?_
  clear h
  machine_goal [x, y]
  have eq := fun n => Math64.powf_eq n x y
  dsimp only at eq
  refine ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · exact ⟨leaf (way_true eq (by rw [h1]; exact Bool.or_true _)), BitVec.isLt _⟩
  · exact ⟨leaf (way_true eq (by rw [h2]; rfl)), BitVec.isLt _⟩
  replace eq := way_false eq (by rw [h1, h2]; rfl)
  intro x1
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;>
    replace h3 := (Math64.junk_byte _ _ _).symm.trans h3
  · exact ⟨leaf (way_true eq h3), BitVec.isLt _⟩
  replace eq := way_false eq h3
  intro w2 x3 x4 v x6
  have sign : lo x3 = powfSign (lo x) (lo y) := by
    change lo (cond (w2 == 1#32) (x &&& 0x80000000#64) 0#64) = _
    unfold powfSign
    cases asif_m64_parity32 (lo y &&& 0x7fffffff#32) == 1#32
    · rfl
    · exact Machine.lo_and ..
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩ <;>
    replace h4 := (Math64.both_bytes v x (by decide) (by decide) _ _).symm.trans h4 <;>
    rw [Bool.and_comm] at h4
  · rw [sign]
    exact ⟨leaf (way_true eq h4), BitVec.isLt _⟩
  replace eq := way_false eq h4
  have special (c : ((x &&& 0x7fffffff#64 == 0#64 || x &&& 0x7fffffff#64 == 0x7f800000#64) ||
      y &&& 0x7fffffff#64 == 0x7f800000#64) = true) :
      (lo x3 ||| cond (BitVec.slt (lo y) 0#32 ==
        !BitVec.ult (x &&& 0x7fffffff#64) 0x3f800001#64) 0#32 0x7f800000#32 =
          limit fun n => as_if_powf_cr n (lo x) (lo y)) ∧
        (limit fun n => as_if_powf_cr n (lo x) (lo y)).toNat < 4294967296 := by
    rw [sign]
    exact ⟨leaf (way_true eq c), BitVec.isLt _⟩
  refine ⟨fun h5 _ _ => special (by rw [h5]; exact Bool.or_true _), fun h5 => ?_⟩
  refine ⟨fun s => ⟨fun a _ _ => ?_, fun a => ⟨fun b _ _ => ?_, fun b u _ => ?_⟩⟩,
    fun s => ⟨fun a _ _ => ?_, fun a => ⟨fun b _ _ => ?_, fun b u _ => ?_⟩⟩⟩
  · rw [Math64.negative_zero32 s, Math64.abs_neg32 s (d := 0#32) (by decide),
      Math64.lit_beq x 0 (by decide)] at a
    exact special (by rw [a]; rfl)
  · rw [Math64.abs_neg32 s (d := 0x7f800000#32) (by decide),
      Math64.lit_beq x 0x7f800000 (by decide)] at b
    exact special (by rw [b, Bool.or_true]; rfl)
  rotate_left
  · rw [← Math64.abs_pos32 s, Math64.lit_beq x 0x7f800000 (by decide)] at a
    exact special (by rw [a, Bool.or_true]; rfl)
  · rw [← Math64.abs_pos32 s, Math64.lit_beq x 0 (by decide)] at b
    exact special (by rw [b]; rfl)
  all_goals
    obtain ⟨x0, xi⟩ : (x &&& 0x7fffffff#64 == 0#64) = false ∧
        (x &&& 0x7fffffff#64 == 0x7f800000#64) = false := by
      first
        | rw [Math64.negative_zero32 s, Math64.abs_neg32 s (d := 0#32) (by decide),
            Math64.lit_beq x 0 (by decide)] at a
          rw [Math64.abs_neg32 s (d := 0x7f800000#32) (by decide),
            Math64.lit_beq x 0x7f800000 (by decide)] at b
          exact ⟨a, b⟩
        | rw [← Math64.abs_pos32 s, Math64.lit_beq x 0x7f800000 (by decide)] at a
          rw [← Math64.abs_pos32 s, Math64.lit_beq x 0 (by decide)] at b
          exact ⟨b, a⟩
    replace eq := way_false eq (by rw [x0, xi, h5]; rfl)
    have args := Math64.powf_args x0 xi (Math64.of_not_false (Bool.or_eq_false_iff.mp h3).1) h2 h5
      (Math64.of_not_false (Bool.or_eq_false_iff.mp h3).2)
    intro x8
    refine ⟨fun g => ?_, fun g => ?_⟩ <;>
      replace g := (Math64.one_byte u (by decide) _ _).symm.trans g <;>
      rw [Bool.and_comm] at g
    · exact ⟨leaf (way_true eq g), BitVec.isLt _⟩
    replace eq := way_false eq g
    have small := Math64.lit_ult x 0x800000 (by decide)
    have r := Math64.widen_range args.x0 args.x1
    refine ⟨fun g => ?_, fun g => ?_⟩
    · have w := Math64.widen_low_x86 args.x0 (of_decide_eq_true (small.trans g))
      rw [up_lo_and_lit x _ (by decide)] at w
      rw [← w] at r
      exact ⟨⟨r.1, Nat.lt_trans r.2 (by decide)⟩, powf_tail args hp eq sign
        ((hN _).trans (congrArg asif_m64_normalize w))⟩
    · have w := Math64.widen_high x (of_decide_eq_false (small.trans g))
      rw [← w] at r
      exact ⟨⟨r.1, Nat.lt_trans r.2 (by decide)⟩, powf_tail args hp eq sign
        ((hN _).trans (congrArg asif_m64_normalize w))⟩

/-- **The bytes of `as_if_powf_cr` in this image compute the Lean definition**, if those of
`ln_side` do what its contract says. -/
theorem powf {E : Env} {Ab : State → Prop}
    (side : X64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    X64.Fn E Ab (Math64.powf Calls64.as_if_powf_cr) :=
  powf_from _ (fun _ => rfl) (Math64.all_five (Math64.normalizeAs_eq _ ▸ normalize.fn) parity32 ln
    exp_core (powf_near (Math64.all_two powf_tie side)))

end AsIf.X86.Machine64
