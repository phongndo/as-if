import AsIf.Machine.Math64.Doubling
import AsIf.Machine.Math64.SeriesBlocks
import AsIf.Machine.Math64.TanSide
import AsIf.Math64.TrigSide

/-!
What the bytes of `trig_side`, `sinpi_side`, `trig_above` and `sinpi_above` need on both machines:
the results in the form in which the code computes them, and the state at the head of the two
searches. The contracts are in `SeriesCalls.lean` and `Shared.lean`.
-/

namespace AsIf.Machine

open AsIf.Math64 AsIf.Math64.TrigSide Sym

namespace TrigSide

/-- An odd number of quarter turns exchanges sine and cosine: `other` as AArch64 computes it. -/
theorem arm_other (q : W) (c : W64) : lo (Bi.xor.eval (Bi.and.eval ((Un.zext 32).eval (up q)) 1#64)
    (Tr.sel.eval (Bi.eq.eval ((Un.zext 32).eval c) 0#64) 0#64 1#64)) =
      (q &&& 1#32) ^^^ bit (lo c != 0#32) := by
  have t := TanSide.test c
  rw [TanSide.lowest, ← t]
  refine (lo_xor _ _).trans ?_
  rw [lo_up]
  refine congrArg (q &&& 1#32 ^^^ ·) ?_
  generalize Bi.eq.eval ((Un.zext 32).eval c) 0#64 = v
  unfold Tr.eval
  dsimp only
  cases v == 0#64 <;> rfl

/-- `other` as x86-64 computes it. -/
theorem x86_other (q : W) (c : W64) : lo (Bi.xor.eval (Bi.xor.eval (Bi.eq.eval
    (Bi.and.eval ((Un.zext 32).eval c) ((Un.zext 32).eval c)) 0#64) 1#64)
      (Bi.and.eval ((Un.zext 32).eval (up q)) 1#64)) = (q &&& 1#32) ^^^ bit (lo c != 0#32) := by
  have t := TanSide.test c
  rw [TanSide.lowest, ← t]
  refine (lo_xor _ _).trans ?_
  rw [lo_up, BitVec.xor_comm]
  refine congrArg (q &&& 1#32 ^^^ ·) ?_
  generalize (Un.zext 32).eval c = v
  show lo (cond (v &&& v == 0#64) 1#64 0#64 ^^^ 1#64) =
    bit ((cond (v == 0#64) 1#64 0#64 : W64) == 0#64)
  rw [BitVec.and_self]
  cases v == 0#64 <;> rfl

/-- The result of `trig_side` as the code has it, for a computation `o` of `other`. -/
theorem result {c m u d ym yk n o : W64} (h : lo o = ((asif_m64_quarter (limbs n.toNat) m
      (lo ((Un.zext 32).eval u)) (lo ((Un.zext 32).eval d)) n.toNat).1 &&& 1#32) ^^^
        bit (lo c != 0#32)) :
    (Un.zext 32).eval (up (asif_m64_angle_side (lo o) (asif_m64_quarter (limbs n.toNat) m
      (lo ((Un.zext 32).eval u)) (lo ((Un.zext 32).eval d)) n.toNat).2 ym
        (lo ((Un.zext 32).eval yk)) n.toNat)) =
      up (asif_m64_trig_side (lo c) m (lo u) (lo d) ym (lo yk) n.toNat) := by
  rw [h, TanSide.clear_up, TanSide.lo_clear, TanSide.lo_clear, TanSide.lo_clear]
  rfl

end TrigSide

theorem SinpiSide.result {c m k ym yk n : W64} : (Un.zext 32).eval (up (asif_m64_angle_side
    (lo ((Un.zext 32).eval c))
    (asif_m64_shr (asif_m64_mul_limb (asif_m64_pi (limbs n.toNat) n.toNat) n.toNat m).2 n.toNat
      (lo ((Un.zext 32).eval k))) ym (lo ((Un.zext 32).eval yk)) n.toNat)) =
    up (asif_m64_sinpi_side (lo c) m (lo k) ym (lo yk) n.toNat) := by
  rw [TanSide.clear_up, TanSide.lo_clear, TanSide.lo_clear, TanSide.lo_clear]
  rfl

theorem TrigSide.on {K : Heap} {c m u d ym yk n c' u' d' y' : W64} (n0 : 0 < n.toNat)
    (hn : n.toNat < 2^55) (e : lo c = lo c' ∧ lo u = lo u' ∧ lo d = lo d' ∧ lo yk = lo y') :
    TrigSide.pre [c, m, u, d, ym, yk, n] K ∧ ∀ r K',
      TrigSide.post [c, m, u, d, ym, yk, n] K [r] K' →
        r = up (asif_m64_trig_side (lo c') m (lo u') (lo d') ym (lo y') n.toNat) ∧ K' = K := by
  refine ⟨⟨n0, Nat.lt_trans hn (by decide)⟩, fun r K' p => ?_⟩
  obtain ⟨a, b⟩ := p
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at a
  exact ⟨(List.cons.inj a).1, b⟩

theorem SinpiSide.on {K : Heap} {c m k ym yk n c' k' y' : W64} (n0 : 0 < n.toNat)
    (hn : n.toNat < 2^55) (e : lo c = lo c' ∧ lo k = lo k' ∧ lo yk = lo y') :
    SinpiSide.pre [c, m, k, ym, yk, n] K ∧ ∀ r K', SinpiSide.post [c, m, k, ym, yk, n] K [r] K' →
      r = up (asif_m64_sinpi_side (lo c') m (lo k') ym (lo y') n.toNat) ∧ K' = K := by
  refine ⟨⟨n0, Nat.lt_trans hn (by decide)⟩, fun r K' p => ?_⟩
  obtain ⟨a, b⟩ := p
  rw [e.1, e.2.1, e.2.2] at a
  exact ⟨(List.cons.inj a).1, b⟩

/-! ## The two searches

At the head of its loop a search has each argument of 32 bits twice, as in `TanSide.lean`. -/

/-- The loop of `trig_above` for the arguments `c, m, u, d, ym, yk`. `c1, u1, d1, y1` and
`c2, u2, d2, y2` are the two copies, and `n` is the number of limbs. -/
def TrigAbove.Loop (args vs : List W64) : Prop :=
  match args, vs with
  | [c, m, u, d, ym, yk], [c1, u1, d1, y1, n, c2, u2, d2, y2] =>
    (lo c1 = lo c ∧ lo u1 = lo u ∧ lo d1 = lo d ∧ lo y1 = lo yk) ∧
    (lo c2 = lo c ∧ lo u2 = lo u ∧ lo d2 = lo d ∧ lo y2 = lo yk) ∧
      Doubling.Going (asif_m64_trig_side (lo c) m (lo u) (lo d) ym (lo yk))
        (limit fun n => asif_m64_trig_above n (lo c) m (lo u) (lo d) ym (lo yk)) n
  | _, _ => False

/-- The same for `sinpi_above`. -/
def SinpiAbove.Loop (args vs : List W64) : Prop :=
  match args, vs with
  | [c, m, k, ym, yk], [c1, k1, y1, n, c2, k2, y2] =>
    (lo c1 = lo c ∧ lo k1 = lo k ∧ lo y1 = lo yk) ∧
    (lo c2 = lo c ∧ lo k2 = lo k ∧ lo y2 = lo yk) ∧
      Doubling.Going (asif_m64_sinpi_side (lo c) m (lo k) ym (lo yk))
        (limit fun n => asif_m64_sinpi_above n (lo c) m (lo k) ym (lo yk)) n
  | _, _ => False

/-- The first number of limbs is `yk/64 + 5`. The two copies of the arguments are here or there the
arguments with a clear upper half. -/
theorem TrigAbove.start {c m u d ym yk c1 u1 d1 y1 c2 u2 d2 y2 : W64}
    (h : Ends fun n => asif_m64_trig_above n (lo c) m (lo u) (lo d) ym (lo yk))
    (a : lo c1 = lo c ∧ lo u1 = lo u ∧ lo d1 = lo d ∧ lo y1 = lo yk)
    (b : lo c2 = lo c ∧ lo u2 = lo u ∧ lo d2 = lo d ∧ lo y2 = lo yk) :
    TrigAbove.Loop [c, m, u, d, ym, yk] [c1, u1, d1, y1,
      (Un.zext 32).eval (Bi.shr.eval ((Un.zext 32).eval yk) 6#64 + 5#64), c2, u2, d2, y2] :=
  ⟨a, b, .of_ends h (Math64.trig_above_mono ..) (fun _ => trig_above_eq ..)
    (Doubling.first_size yk)⟩

/-- The arguments with a clear upper half. -/
theorem TrigAbove.cleared (c u d yk : W64) : lo ((Un.zext 32).eval c) = lo c ∧
    lo ((Un.zext 32).eval u) = lo u ∧ lo ((Un.zext 32).eval d) = lo d ∧
      lo ((Un.zext 32).eval yk) = lo yk :=
  ⟨TanSide.lo_clear c, TanSide.lo_clear u, TanSide.lo_clear d, TanSide.lo_clear yk⟩

theorem SinpiAbove.start {c m k ym yk : W64}
    (h : Ends fun n => asif_m64_sinpi_above n (lo c) m (lo k) ym (lo yk)) :
    SinpiAbove.Loop [c, m, k, ym, yk] [c, k, yk,
      (Un.zext 32).eval (Bi.shr.eval ((Un.zext 32).eval yk) 6#64 + 5#64), (Un.zext 32).eval c,
      (Un.zext 32).eval k, (Un.zext 32).eval yk] :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨TanSide.lo_clear c, TanSide.lo_clear k, TanSide.lo_clear yk⟩,
    .of_ends h (Math64.sinpi_above_mono ..) (fun _ => sinpi_above_eq ..) (Doubling.first_size yk)⟩

theorem TrigAbove.stop {c m u d ym yk n : W64}
    (g : Doubling.Going (asif_m64_trig_side (lo c) m (lo u) (lo d) ym (lo yk))
      (limit fun n => asif_m64_trig_above n (lo c) m (lo u) (lo d) ym (lo yk)) n)
    (z : (asif_m64_trig_side (lo c) m (lo u) (lo d) ym (lo yk) n.toNat == 0#32) = false) :
    Bi.and.eval ((Un.zext 32).eval (up (asif_m64_trig_side (lo c) m (lo u) (lo d) ym (lo yk)
      n.toNat))) 1#64 =
        up (limit fun n => asif_m64_trig_above n (lo c) m (lo u) (lo d) ym (lo yk)) :=
  (TanSide.lowest _).trans (congrArg up (g.stop (beq_eq_false_iff_ne.1 z)))

theorem SinpiAbove.stop {c m k ym yk n : W64}
    (g : Doubling.Going (asif_m64_sinpi_side (lo c) m (lo k) ym (lo yk))
      (limit fun n => asif_m64_sinpi_above n (lo c) m (lo k) ym (lo yk)) n)
    (z : (asif_m64_sinpi_side (lo c) m (lo k) ym (lo yk) n.toNat == 0#32) = false) :
    Bi.and.eval ((Un.zext 32).eval (up (asif_m64_sinpi_side (lo c) m (lo k) ym (lo yk) n.toNat)))
      1#64 = up (limit fun n => asif_m64_sinpi_above n (lo c) m (lo k) ym (lo yk)) :=
  (TanSide.lowest _).trans (congrArg up (g.stop (beq_eq_false_iff_ne.1 z)))

end AsIf.Machine
