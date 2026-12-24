import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.PairRange
import AsIf.MathCore.AlgTools
import AsIf.MathCore.RsqrtTools

/-!
# The loop of `asif_trigamma_ge1_df`

The C function adds 1 to `x` until `x.hi ≥ 10`. The definition in Source.lean stops after 64 rounds,
and its value is then the default. The machine code does not stop. So the proof needs `Ends`: the
loop is over after at most 64 rounds. That is not so for every pair `x`. The contract has a
condition on the range of `x` that its callers fulfil, and `ends_of` proves `Ends` from it: a round
adds 1 to `x` with an error that is far below 1/2, so 20 rounds are enough (`Good.ends`).
-/

namespace AsIf.Machine.Math32.Trigamma

open AsIf.MathCore Grid

section Rounds

variable {σ : Type} {c : σ → Bool} {f : σ → σ}

/-- The number of rounds, if there are at most `n`. -/
def rounds (c : σ → Bool) (f : σ → σ) : Nat → σ → Nat
  | 0, _ => 0
  | n+1, s => cond (c s) (rounds c f n (f s) + 1) 0

theorem rounds_same {r : σ} : ∀ {n m : Nat} {s : σ}, whileLoop c f n s = some r → n ≤ m →
    rounds c f m s = rounds c f n s
  | 0, 0, _, _, _ => rfl
  | 0, m+1, s, h, _ => by
    cases e : c s with
    | true => rw [whileLoop, e] at h; cases h
    | false => rw [rounds, rounds, e]; rfl
  | n+1, m+1, s, h, le => by
    cases e : c s with
    | true =>
      rw [whileLoop, e] at h
      rw [rounds, rounds, e, Bool.cond_true, Bool.cond_true,
        rounds_same h (Nat.le_of_succ_le_succ le)]
    | false => rw [rounds, rounds, e]; rfl

/-- From the state `s` the loop ends in the state `r` after at most `m` rounds. -/
def To (c : σ → Bool) (f : σ → σ) (m : Nat) (s r : σ) : Prop := ∃ n ≤ m, whileLoop c f n s = some r

variable {m : Nat} {s r : σ}

theorem To.done (h : To c f m s r) (e : c s = false) : s = r := by
  obtain ⟨n, _, h⟩ := h
  cases n <;> rw [whileLoop, e] at h <;> exact Option.some.inj h

theorem To.next (h : To c f m s r) (e : c s = true) :
    To c f m (f s) r ∧ rounds c f m (f s) < rounds c f m s := by
  obtain ⟨n, le, h⟩ := h
  cases n with
  | zero => rw [whileLoop, e] at h; cases h
  | succ n =>
    have a := rounds_same h le
    rw [whileLoop, e] at h
    refine ⟨⟨n, Nat.le_of_succ_le le, h⟩, ?_⟩
    rw [a, rounds, e, Bool.cond_true, rounds_same (c := c) h (Nat.le_of_succ_le le)]
    exact Nat.lt_succ_self _

end Rounds

def more (s : DF × DF) : Bool := flt s.2.hi 0x41200000#32
def round (s : DF × DF) : DF × DF :=
  (asif_df_add s.1 (asif_df_div ⟨0x3f800000#32, 0#32⟩ (asif_df_mul s.2 s.2)),
    asif_df_add_f s.2 0x3f800000#32)

/-- The loop is over after at most 64 rounds. -/
def Ends (x : DF) : Prop := (whileLoop more round 64 (⟨0#32, 0#32⟩, x)).isSome = true

/-- The asymptotic series behind the loop. -/
def last (s : DF × DF) : DF :=
  let invx : DF := asif_df_div ⟨0x3f800000#32, 0#32⟩ s.2
  let inv2 : DF := asif_df_mul invx invx
  let w : W := inv2.hi
  let p : W := fmaf w 0x3f955555#32 0xbe819608#32
  let p : W := fmaf w p 0x3d9b13b1#32
  let p : W := fmaf w p 0xbd088889#32
  let q : DF := asif_df_add_f ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ (fmul w p)
  let q : DF := asif_df_add ⟨0xbd088889#32, 0x30888889#32⟩ (asif_df_mul q inv2)
  let q : DF := asif_df_add ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ (asif_df_mul q inv2)
  let inv3 : DF := asif_df_mul inv2 invx
  let res : DF := asif_df_add invx (asif_df_mul_f inv2 0x3f000000#32)
  asif_df_add s.1 (asif_df_add res (asif_df_mul inv3 q))

/-- At the head of the loop. -/
def At (x : DF) (s : DF × DF) : Prop := ∃ r, To more round 64 s r ∧ asif_trigamma_ge1_df x = last r

theorem start {x : DF} (h : Ends x) : At x (⟨0#32, 0#32⟩, x) := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.mp h
  refine ⟨r, ⟨64, Nat.le_refl _, e⟩, ?_⟩
  show last ((whileLoop more round 64 (⟨0#32, 0#32⟩, x)).getD default) = last r
  rw [e]; rfl

variable {x : DF} {s : DF × DF}

theorem At.done (h : At x s) (e : flt s.2.hi 0x41200000#32 = false) :
    asif_trigamma_ge1_df x = last s := by
  obtain ⟨r, t, v⟩ := h
  rw [v, t.done e]

/-- The rounds that are left. -/
def left (s : DF × DF) : Nat := rounds more round 64 s

theorem At.next (h : At x s) (e : flt s.2.hi 0x41200000#32 = true) :
    At x (round s) ∧ left (round s) < left s := by
  obtain ⟨r, t, v⟩ := h
  exact ⟨⟨r, (t.next e).1, v⟩, (t.next e).2⟩

/-! ### The loop ends for an argument from 1/2 on -/

section Ending

open EFT EFT.Lane Alg

/-- `2^149` is the number 1, in units of `2^-149`. -/
structure Good (x : DF) : Prop where
  hi : finite x.hi
  lo : finite x.lo
  half : 2^149 ≤ 2 * val x.hi
  small : 2^20 * val x.lo ≤ 2^149 ∧ -2^149 ≤ 2^20 * val x.lo

theorem one_val : finite 0x3f800000#32 ∧ val 0x3f800000#32 = 2^149 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

theorem ten_val : finite 0x41200000#32 ∧ val 0x41200000#32 = 10 * 2^149 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

theorem zero_val : finite 0#32 ∧ val 0#32 = 0 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

/-- Sums up to `2^24` are far from an overflow. -/
theorem room {z : Int} (a : -2^173 ≤ z) (b : z ≤ 2^173) : z.natAbs ≤ 2^276 :=
  Nat.le_trans (show z.natAbs ≤ 2^173 by omega) (by decide +kernel)

variable {a b x : W}

theorem add_near (ha : finite a) (hb : finite b) (l : -2^173 ≤ val a + val b)
    (h : val a + val b ≤ 2^173) : finite (fadd a b) ∧
      2^24 * (val a + val b - val (fadd a b)).natAbs ≤ (val (fadd a b)).natAbs :=
  have f := fadd_finite ha hb (room l h)
  ⟨f, rn_error (fadd_rn ha hb f)⟩

theorem sub_near (ha : finite a) (hb : finite b) (l : -2^173 ≤ val a - val b)
    (h : val a - val b ≤ 2^173) : finite (fsub a b) :=
  (sub_result ha hb).iff.mpr (no_overflow_small (room l h))

/-- `1 + b` without an error, for `0 ≤ b ≤ 2^23`. -/
theorem sum_one {a b : W} (ha : finite a) (hb : finite b) (a0 : 0 ≤ val a) (a1 : val a ≤ 2^172)
    (b0 : 0 ≤ val b) (b1 : val b ≤ 2^172) : Pair (val a + val b) (asif_df_2sum a b) := by
  obtain ⟨f, e⟩ := add_near ha hb (by omega) (by omega)
  exact pair_2sum ha hb f (sub_near f ha (by omega) (by omega))

theorem add_one {x : DF} (hi : finite x.hi) (lo : finite x.lo) (h0 : 0 ≤ val x.hi)
    (h1 : val x.hi ≤ 10 * 2^149) (s : 2^20 * val x.lo ≤ 2^149 ∧ -2^149 ≤ 2^20 * val x.lo) :
    Good (asif_df_add_f x 0x3f800000#32) ∧
      2 * val x.hi + 2^149 ≤ 2 * val (asif_df_add_f x 0x3f800000#32).hi := by
  obtain ⟨f1, e1⟩ := one_val
  have p := sum_one hi f1 h0 (by omega) (by omega) (by omega)
  have ps := p.sum
  have pe := p.small
  obtain ⟨tf, te⟩ := add_near p.lo lo (by omega) (by omega)
  have sf := (add_near p.hi tf (by omega) (by omega)).1
  have q := pair_fast p.hi tf sf (.inl (by omega))
  have qs := q.sum
  have qe := q.small
  rw [show asif_df_add_f x 0x3f800000#32 = asif_df_fast2sum (asif_df_2sum x.hi 0x3f800000#32).hi
    (fadd (asif_df_2sum x.hi 0x3f800000#32).lo x.lo) from rfl]
  exact ⟨⟨q.hi, q.lo, by omega, by omega⟩, by omega⟩

theorem Good.ends : ∀ (n : Nat) {a x : DF}, Good x → 20 * 2^149 ≤ 2 * val x.hi + n * 2^149 →
    (whileLoop more round n (a, x)).isSome = true
  | 0, a, x, g, h => by
    have e : more (a, x) = false := by
      show flt x.hi _ = false
      rw [flt_eq g.hi ten_val.1, ten_val.2, decide_eq_false_iff_not]
      omega
    rw [whileLoop, e]; rfl
  | n+1, a, x, g, h => by
    cases e : more (a, x) with
    | false => rw [whileLoop, e]; rfl
    | true =>
      have l : flt x.hi 0x41200000#32 = true := e
      rw [flt_eq g.hi ten_val.1, ten_val.2, decide_eq_true_eq] at l
      have half := g.half
      obtain ⟨g', more⟩ := add_one g.hi g.lo (by omega) (by omega) g.small
      rw [whileLoop, e, Bool.cond_true]
      exact Good.ends n (x := asif_df_add_f x 0x3f800000#32) g' (by omega)

theorem ends {x : DF} (g : flt x.hi 0x41200000#32 = true → Good x) : Ends x := by
  cases e : flt x.hi 0x41200000#32 with
  | true =>
    have := (g e).half
    exact (g e).ends 64 (by omega)
  | false =>
    have e : more (⟨0#32, 0#32⟩, x) = false := e
    show (whileLoop more round (63+1) (_, x)).isSome = true
    rw [whileLoop, e]; rfl

theorem positive (h : x.toNat < 0x7f800000) : finite x ∧ 0 ≤ val x := by
  refine ⟨by unfold finite; rw [F_sign, F_inf]; omega, ?_⟩
  rw [val_signed, ite_eq_right (by omega)]
  exact Int.natCast_nonneg _

/-- For the call `asif_trigamma_ge1_df (1 - x)` with a negative `x`, here `y = -x`. -/
theorem ends_sum {y : W} (h : y.toNat < 0x4b000000) : Ends (asif_df_2sum 0x3f800000#32 y) := by
  obtain ⟨f, p⟩ := positive (show y.toNat < 0x7f800000 by omega)
  have top : val y ≤ 2^172 := by
    have := increasing F.nt h
    rw [show value F.n 0x4b000000 = 2^172 by decide +kernel] at this
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨f1, e1⟩ := one_val
  have q := sum_one f1 f (by omega) (by omega) p top
  have qs := q.sum
  have qe := q.small
  refine ends fun l => ?_
  rw [flt_eq q.hi ten_val.1, ten_val.2, decide_eq_true_eq] at l
  exact ⟨q.hi, q.lo, by omega, by omega⟩

/-! ### The conditions of the contracts

`x.hi` is at least 1/2, and `x.lo` is at most `2^-20` if there is a round. Some condition is needed:
for `x = -2^49` the loop never ends, because the low float stops at `2^24`, and for `x = -54.5` it
needs 65 rounds, more than the 64 in Source.lean. -/

/-- Up to `2^-20`, with any sign. -/
local notation "small" => ([(0, 0x35800000), (0x80000000, 0xb5800000)] : Span)

theorem small_val {y : W} (h : Span.Is y small) :
    finite y ∧ 2^20 * val y ≤ 2^149 ∧ -2^149 ≤ 2^20 * val y := by
  have m : y.toNat % 2^31 ≤ 0x35800000 := by
    have lt := y.isLt
    simp only [Span.Is, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff] at h
    omega
  have v : value F.n (y.toNat % 2^31) ≤ 2^129 := by
    rcases Nat.eq_or_lt_of_le m with e | l
    · rw [e]; decide +kernel
    · exact Nat.le_trans (Nat.le_of_lt (increasing F.nt l)) (by decide +kernel)
  refine ⟨show y.toNat % 2^31 < 0x7f800000 by omega, ?_⟩
  rw [val_signed]
  split <;> omega

theorem small_of {y : W} (h : (val y).natAbs ≤ 2^129) : Span.Is y small := by
  have m : y.toNat % 2^31 ≤ 0x35800000 := Nat.le_of_not_lt fun g => by
    have := increasing F.nt g
    rw [show value F.n 0x35800000 = 2^129 by decide +kernel] at this
    rw [val_signed] at h
    split at h <;> omega
  simp only [Span.Is, Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff]
  have := y.isLt
  omega

theorem ends_of {x : DF} (h : Span.Is x.hi [(0x3f000000, 0x7f800000)])
    (l : Span.Is (cond (flt x.hi 0x41200000#32) x.lo 0#32) small) : Ends x := by
  refine ends fun e => ?_
  rw [e, Bool.cond_true] at l
  have h := Range32.is_one.mp (h.yes (T := [(0x3f000000, 0x411fffff)])
    (c := .test .flt 0x41200000 []) rfl (by decide +kernel) e)
  obtain ⟨f, -⟩ := positive (show x.hi.toNat < 0x7f800000 by omega)
  refine ⟨f, (small_val l).1, ?_, (small_val l).2⟩
  have : value F.n 0x3f000000 ≤ value F.n x.hi.toNat := by
    rcases Nat.eq_or_lt_of_le h.1 with e | l
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (increasing F.nt l)
  rw [show value F.n 0x3f000000 = 2^148 by decide +kernel] at this
  rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `asif_trigamma_pos_df` calls `asif_trigamma_ge1_df` with `x + 1` if `x < 1`. -/
theorem next {x : DF} (h : Span.Is x.hi [(0, 0x7f800000)])
    (l : Span.Is (cond (flt x.hi 0x41200000#32) x.lo 0#32) small) :
    Span.Is (cond (flt x.hi 0x3f800000#32) (asif_df_add_f x 0x3f800000#32).hi 0x3f800000#32)
      [(0x3f000000, 0x7f800000)] ∧
    Span.Is (cond (flt x.hi 0x3f800000#32) (asif_df_add_f x 0x3f800000#32).lo 0#32) small := by
  cases e : flt x.hi 0x3f800000#32 with
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    unfold Span.Is
    decide +kernel
  | true =>
    have h := h.yes (T := [(0, 0x3f7fffff)]) (c := .test .flt 0x3f800000 []) rfl
      (by decide +kernel) e
    have t : flt x.hi 0x41200000#32 = true :=
      h.true (c := .test .flt 0x41200000 []) rfl (by decide +kernel)
    rw [t, Bool.cond_true] at l
    have r := Range32.addWord_has (p := x)
      (P := ⟨Range32.hull [(0, 0x3f7fffff)], Range32.hull small⟩) ⟨Range32.hull_has h,
        Range32.hull_has l⟩ (Range32.point_has 0x3f800000#32)
    rw [Bool.cond_true, Bool.cond_true]
    exact ⟨Range32.within_set r.1.span (by decide +kernel),
      Range32.within_set r.2.span (by decide +kernel)⟩

/-- The second part of `1 - x` for `-2^23 < x < 0`, in the call of `asif_trigamma_ge1_df` for these
`x`. -/
theorem low (x : W) : Span.Is (cond (BitVec.ult 0x80000000#32 x && BitVec.ult x 0xcb000000#32)
    (cond (flt (asif_df_2sum 0x3f800000#32 (fneg x)).hi 0x41200000#32)
      (asif_df_2sum 0x3f800000#32 (fneg x)).lo 0#32) 0#32) small := by
  cases c : BitVec.ult 0x80000000#32 x && BitVec.ult x 0xcb000000#32 with
  | false => rw [Bool.cond_false]; unfold Span.Is; decide +kernel
  | true =>
    rw [Bool.and_eq_true] at c
    have c0 : 0x80000000 < x.toNat := of_decide_eq_true c.1
    have c1 : x.toNat < 0xcb000000 := of_decide_eq_true c.2
    have z : (fneg x).toNat ≤ 0x4b000000 := by rw [Exps.neg_toNat]; omega
    rw [Bool.cond_true]
    cases e : flt (asif_df_2sum 0x3f800000#32 (fneg x)).hi 0x41200000#32 with
    | false => rw [Bool.cond_false]; unfold Span.Is; decide +kernel
    | true =>
      rw [Bool.cond_true]
      generalize fneg x = y at *
      obtain ⟨f, p⟩ := positive (show y.toNat < 0x7f800000 by omega)
      have top : val y ≤ 2^172 := by
        have : value F.n y.toNat ≤ value F.n 0x4b000000 := by
          rcases Nat.eq_or_lt_of_le z with e | l
          · rw [e]; exact Nat.le_refl _
          · exact Nat.le_of_lt (increasing F.nt l)
        rw [show value F.n 0x4b000000 = 2^172 by decide +kernel] at this
        rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      obtain ⟨f1, e1⟩ := one_val
      have q := sum_one f1 f (by omega) (by omega) p top
      have qs := q.sum
      have qe := q.small
      rw [flt_eq q.hi ten_val.1, ten_val.2, decide_eq_true_eq] at e
      exact small_of (by omega)

end Ending

end AsIf.Machine.Math32.Trigamma
