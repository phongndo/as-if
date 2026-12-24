import AsIf.GPU.PTX64.Math64.Cbrt
import AsIf.GPU.PTX64.Math64.Exp
import AsIf.GPU.PTX64.Math64.Log
import AsIf.GPU.PTX64.Math64.Pow
import AsIf.GPU.PTX64.Math64.PowNear
import AsIf.GPU.PTX64.Math64.PowPublic
import AsIf.Machine.Math64.PowfPublic

/-!
**The PTX text of `as_if_powf_cr` computes the Lean definition**, for all arguments for which the
search of the definition ends. The search `asif_m64_ln_side` and the test `asif_m64_powf_tie` are
hypotheses.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 (powfSign powfMain powfLow powfHigh PowfArgs leaf way_true way_false)

ptx_lift as_if_powf_cr

/-- The conversion of a subnormal number, with the test of its shift. -/
theorem widen_low_ptx {a : W} (h0 : 0 < a.toNat) (h : a.toNat < 2^23) :
    let c := clz32 (up a)
    (bif BitVec.ult (lo c + 21#32) 64#32 then up a <<< ((c + 21#64).toNat % 64) else 0#64) -
      up (lo c + 32#32) <<< 52 + 0x3a80000000000000#64 = asif_m64_widen32 a := by
  obtain ⟨l, hl, -, c, -⟩ := Math64.low_parts h0 h
  have t : ∀ l < 23, BitVec.ult (lo (BitVec.ofNat 64 (31 - l)) + 21#32) 64#32 = true ∧
      (BitVec.ofNat 64 (31 - l) + 21#64).toNat % 64 =
        (up (lo (BitVec.ofNat 64 (31 - l)) + 32#32) - 11#64).toNat % 64 := by decide +kernel
  rw [← Math64.widen_low_arm h0 h]
  dsimp only
  rw [c, (t l hl).1, (t l hl).2, Bool.cond_true]

/-- `cvt32` for the whole register. It is a theorem about a variable, because the kernel opens the
conversion of a concrete number. -/
theorem cvt32_up {s : W64} (h : Range.Cuts 32 s) :
    (bif isNaN64 s || isNaN64 s then 0x80000000#64 else (Un.d2iA 32).eval s) = up (d2i32 s) := by
  rw [num_of_cuts h, Bool.or_self, Bool.cond_false]
  exact h.i32.2

/-- The end of the function, from the converted `x`. -/
theorem powf_tail {x y s X : W} {n : Sscaled} (args : PowfArgs x y)
    (en : Machine.Ends (as_if_powf_cr · x y)) (eq : ∀ n, as_if_powf_cr n x y = powfMain n x y)
    (hs : s = powfSign x y) (hX : X = x &&& 0x7fffffff#32)
    (hn : n = asif_m64_normalize (asif_m64_widen32 (x &&& 0x7fffffff#32))) :
    let m := n.m
    let e := n.e
    (2^52 ≤ m.toNat ∧ m.toNat < 2^53) ∧
      let t := dmul (asif_m64_ln ⟨m, e⟩).hi (f2d y)
      if* dlt 0x4056400000000000#64 t then
        (s ||| 0x7f800000#32 = limit (as_if_powf_cr · x y)) ∧
          (up (limit (as_if_powf_cr · x y))).toNat < 4294967296 else
        if* dlt t 0xc05a000000000000#64 then (s = limit (as_if_powf_cr · x y)) ∧
          (up (limit (as_if_powf_cr · x y))).toNat < 4294967296 else
          let k := drint (dmul t 0x40671547652b82fe#64)
          let r := dfma k 0xbf762e42fefa39ef#64 t
          let i := bif isNaN64 k || isNaN64 k then 0x80000000#64 else (Un.d2iA 32).eval k
          (lo (i &&& 127#64)).toNat < 128 ∧
            let d := dmul (dadd (asif_m64_exp_core r 0#64 (lo (i &&& 127#64))).hi
              (asif_m64_exp_core r 0#64 (lo (i &&& 127#64))).lo)
              (up (lo (i >>> 7) + 1023#32) <<< 52)
            let c := d2f (dmul d 0x3feffffffffff800#64)
            let h := d2f (dmul d 0x3ff0000000000400#64)
            isNaN32 c = false ∧ isNaN32 h = false ∧
              if* c == h then ∀ u : W64, Tag.s.Same u (up c) →
                (s ||| lo u = limit (as_if_powf_cr · x y)) ∧
                  (up (limit (as_if_powf_cr · x y))).toNat < 4294967296 else
                (X ≠ 0#32 ∧ y &&& 0x7fffffff#32 ≠ 0#32 ∧
                  Machine.Ends fun n => asif_m64_powf_near n c X y) ∧
                ((limit fun n => asif_m64_powf_near n c X y) ||| s =
                  limit (as_if_powf_cr · x y)) ∧
                  (up (limit (as_if_powf_cr · x y))).toNat < 4294967296 := by
  subst hn hs hX
  intro m e
  refine ⟨args.significand, ?_⟩
  intro t
  have ht : t = Math64.powfSum x y := dmul_comm ..
  obtain ⟨-, m0, m1⟩ := args.main en eq
  rw [← ht] at m0 m1
  refine ⟨fun a => ⟨m0 a, word_lt _⟩, fun a => ⟨fun b => ⟨(m1 a).1 b, word_lt _⟩, fun b => ?_⟩⟩
  obtain ⟨q, m2, m3⟩ := (m1 a).2 b
  intro k r i
  have cut : Range.Cuts 32 k := @Places.exp_near _ q
  have hi : i = up (d2i32 k) := cvt32_up cut
  obtain ⟨j, v⟩ := Math64.exp_near_form (t := t) hi
  refine ⟨j, ?_⟩
  intro d c h
  have vc : c = powfLow t := congrArg (fun d => d2f (dmul d 0x3feffffffffff800#64)) v
  have vh : h = powfHigh t := congrArg (fun d => d2f (dmul d 0x3ff0000000000400#64)) v
  obtain ⟨n0, n1⟩ := Math64.powf_numbers q
  rw [← vc] at n0 m2 m3
  rw [← vh] at n1 m2 m3
  refine ⟨n0, n1, fun g u hu => ⟨?_, word_lt _⟩, fun g => ?_⟩
  · rw [same_s hu n0]
    exact m2 g
  · obtain ⟨p, o⟩ := m3 g
    exact ⟨p, (BitVec.or_comm ..).trans o, word_lt _⟩

theorem normalize_exists : ∃ N : W64 → Sscaled, N = asif_m64_normalize := ⟨_, rfl⟩

/-- `asif_m64_normalize` as a name that the kernel cannot unfold. With the function itself the check
of the goal runs out of memory. A variable does not work either: the kernel computes `Nat.beq` fast
only for terms without variables, and the numbers of the called functions start at `2^32`. -/
noncomputable def normalizeFn : W64 → Sscaled := Classical.choose normalize_exists

theorem normalizeFn_eq : normalizeFn = asif_m64_normalize := Classical.choose_spec normalize_exists

noncomputable abbrev normalizeSpec : Spec :=
  Calls64.asif_m64_normalize (Math64.normalizeAs normalizeFn)

theorem normalize_named {W : World} :
    Fulfils W Lib.asif_m64_normalize normalizeSpec := by
  unfold normalizeSpec
  rw [normalizeFn_eq, show Math64.normalizeAs asif_m64_normalize = Math64.normalize from
    funext Math64.normalizeAs_eq]
  exact normalize

theorem powf_fits : Lib.as_if_powf_cr.fits Specs.as_if_powf_cr
    [Func.callee Lib.asif_m64_parity32 Specs.asif_m64_parity32,
      Func.callee Lib.asif_m64_normalize normalizeSpec,
      Func.callee Lib.asif_m64_ln Specs.asif_m64_ln,
      Func.callee Lib.asif_m64_exp_core Specs.asif_m64_exp_core,
      Func.callee Lib.asif_m64_powf_near Specs.asif_m64_powf_near]
    Lib.as_if_powf_cr.keep noTable.size = true := by
  decide +kernel

/-- **The PTX text of `as_if_powf_cr` is right**, if `powf_tie` and `ln_side` are. -/
theorem powf {W : World} (h : HasMath64 W)
    (t : Fulfils W Lib.asif_m64_powf_tie Specs.asif_m64_powf_tie)
    (s : Fulfils W Lib.asif_m64_ln_side Specs.asif_m64_ln_side) :
    Fulfils W Lib.as_if_powf_cr Specs.as_if_powf_cr := by
  have n : Fulfils W Lib.asif_m64_normalize normalizeSpec := normalize_named
  refine fulfils_of (align := 1) (calls := [
    Func.callee Lib.asif_m64_parity32 Specs.asif_m64_parity32,
    Func.callee Lib.asif_m64_normalize normalizeSpec,
    Func.callee Lib.asif_m64_ln Specs.asif_m64_ln,
    Func.callee Lib.asif_m64_exp_core Specs.asif_m64_exp_core,
    Func.callee Lib.asif_m64_powf_near Specs.asif_m64_powf_near])
    Progs.as_if_powf_cr.prog_eq Progs.as_if_powf_cr.checks powf_fits
    (h.call Lib.asif_m64_parity32.mem parity32 <| h.call Lib.asif_m64_normalize.mem n <|
      h.call Lib.asif_m64_ln.mem (ln h) <| h.call Lib.asif_m64_exp_core.mem (exp_core h) <|
      h.call Lib.asif_m64_powf_near.mem (powf_near h t s) .nil) rfl ?_
  ptx_goal [x, y]
  ptx_contract
  have eq := fun n => Math64.powf_eq n x y
  dsimp only at eq
  have low (a : W64) : lo (a &&& 0x7fffffff#64) = lo a &&& 0x7fffffff#32 := AsIf.Machine.lo_and ..
  rw [Bool.or_comm, max_ult]
  refine ⟨fun h1 => ⟨leaf (way_true eq h1), word_lt _⟩, fun h1 => ⟨fun h2 => ⟨trivial, ?_⟩,
    fun h2 => ⟨leaf (way_true (way_false eq h1) (by rw [← Bool.not_and, h2]; rfl)), word_lt _⟩⟩⟩
  replace h2 : (!BitVec.ult (x &&& 0x7fffffff#64) 0x7f800001#64 ||
      !BitVec.ult (y &&& 0x7fffffff#64) 0x7f800001#64) = false := by
    rw [← Bool.not_and, h2]; rfl
  replace eq := way_false (way_false eq h1) h2
  intro w1 x2
  have w : w1 = asif_m64_parity32 (lo y &&& 0x7fffffff#32) := congrArg asif_m64_parity32 (low y)
  have sign : lo x2 = powfSign (lo x) (lo y) := by
    change lo (cond (w1 == 1#32) (x &&& 0x80000000#64) 0#64) = _
    unfold powfSign
    rw [w]
    cases asif_m64_parity32 (lo y &&& 0x7fffffff#32) == 1#32
    · rfl
    · exact AsIf.Machine.lo_and ..
  rw [← w, ← sign] at eq
  have one : (!x &&& 0x7fffffff#64 == 0x3f800000#64 || w1 == 0#32) =
      !(x &&& 0x7fffffff#64 == 0x3f800000#64 && w1 != 0#32) := by
    rw [bne, Bool.not_and, Bool.not_not]
  rw [one]
  refine ⟨fun h4 => ?_, fun h4 => ⟨leaf (way_true eq (Math64.of_not_false h4)), word_lt _⟩⟩
  replace eq := way_false eq (Math64.of_not_true h4)
  have special (c : ((x &&& 0x7fffffff#64 == 0#64 || x &&& 0x7fffffff#64 == 0x7f800000#64) ||
      y &&& 0x7fffffff#64 == 0x7f800000#64) = true) :
      (lo x2 ||| cond (BitVec.slt (lo y) 0#32 ==
        !BitVec.ult (x &&& 0x7fffffff#64) 0x3f800001#64) 0#32 0x7f800000#32 =
          limit fun n => as_if_powf_cr n (lo x) (lo y)) ∧
        (up (limit fun n => as_if_powf_cr n (lo x) (lo y))).toNat < 4294967296 :=
    ⟨leaf (way_true eq c), word_lt _⟩
  refine ⟨fun h5 => special (by rw [h5]; exact Bool.or_true _), fun h5 => ?_⟩
  have sq : (!BitVec.slt (lo x) 0#32 || !w1 == 0#32) = !(BitVec.slt (lo x) 0#32 && w1 == 0#32) :=
    (Bool.not_and ..).symm
  rw [sq]
  have root (a : (x &&& 0x7fffffff#64 == 0#64) = false)
      (b : (x &&& 0x7fffffff#64 == 0x7f800000#64) = false)
      (c : (BitVec.slt (lo x) 0#32 && w1 == 0#32) = true) :
      fdiv (fsub (lo x) (lo x)) (fsub (lo x) (lo x)) =
        limit fun n => as_if_powf_cr n (lo x) (lo y) :=
    leaf (way_true (way_false eq (by rw [a, b, h5]; rfl)) c)
  have neg0 (s : BitVec.slt (lo x) 0#32 = true) := (Math64.abs_neg32 s (c := 0x80000000#32)
    (d := 0#32) (by decide)).trans (Math64.lit_beq x 0 (by decide))
  have negInf (s : BitVec.slt (lo x) 0#32 = true) := (Math64.abs_neg32 s (c := 0xff800000#32)
    (d := 0x7f800000#32) (by decide)).trans (Math64.lit_beq x 0x7f800000 (by decide))
  have pos (s : BitVec.slt (lo x) 0#32 = false) (n : Nat) (l : n < 2^32) :
      (x &&& 0x7fffffff#64 == BitVec.ofNat 64 n) = (lo x == BitVec.ofNat 32 n) :=
    (Math64.lit_beq x n l).symm.trans (congrArg (· == BitVec.ofNat 32 n) (Math64.abs_pos32 s))
  refine ⟨fun s => ⟨fun a => special (by rw [← neg0 s, a]; rfl), fun a =>
      ⟨fun b => special (by rw [← negInf s, b, Bool.or_true]; rfl), fun b => ?_⟩⟩,
    fun s => ⟨fun a => special (by rw [pos s 0x7f800000 (by decide), a, Bool.or_true]; rfl),
      fun a => ⟨fun b => special (by rw [pos s 0 (by decide), b]; rfl), fun b => ?_⟩⟩⟩
  rw [neg0 s] at a
  rw [negInf s] at b
  rotate_left
  rw [← pos s 0x7f800000 (by decide)] at a
  rw [← pos s 0 (by decide)] at b
  have ⟨a, b⟩ := And.intro b a
  all_goals
    refine ⟨fun c => ?_, fun c => ⟨root a b (Math64.of_not_false c), word_lt _⟩⟩
    replace eq := way_false (way_false eq (by rw [a, b, h5]; rfl)) (Math64.of_not_true c)
    have h2 := Bool.or_eq_false_iff.mp h2
    have args := Math64.powf_args a b (Math64.of_not_false h2.1) (Bool.or_eq_false_iff.mp h1).1 h5
      (Math64.of_not_false h2.2)
    have small := Math64.lit_ult x 0x800000 (by decide)
    have r := Math64.widen_range args.x0 args.x1
    refine ⟨fun g => ?_, fun g => ?_⟩
    · have w := widen_low_ptx args.x0 (of_decide_eq_true (small.trans g))
      rw [up_lo_and_lit x _ (by decide)] at w
      dsimp only at w
      rw [← w] at r
      exact ⟨⟨r.1, Nat.lt_trans r.2 (by decide)⟩, powf_tail args hp eq sign (low x)
        ((congrFun normalizeFn_eq _).trans (congrArg asif_m64_normalize w))⟩
    · have w := Math64.widen_high x (of_decide_eq_false (small.trans g))
      rw [← w] at r
      exact ⟨⟨r.1, Nat.lt_trans r.2 (by decide)⟩, powf_tail args hp eq sign (low x)
        ((congrFun normalizeFn_eq _).trans (congrArg asif_m64_normalize w))⟩

end AsIf.GPU.PTX64.Machine64
