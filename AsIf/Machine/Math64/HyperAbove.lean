import AsIf.Machine.ArithWord
import AsIf.Machine.Math64.HyperSide
import AsIf.Machine.Math64.TanSide

/-!
What the proofs of `asif_m64_hyper_side` and `asif_m64_hyper_above` on both machines share: the
call of `hyper_side`, the number of limbs at the start of the search, and the loop of the search
with the invariant of `Doubling.lean`.
-/

namespace AsIf.Machine

open AsIf.Math64 AsIf.Math64.TrigSide Sym

theorem HyperSide.on {K : Heap} {kind m s zm ze n kind' s' ze' : W64} (n0 : 0 < n.toNat)
    (hn : n.toNat < 2^55) (e : lo kind = lo kind' ∧ lo s = lo s' ∧ lo ze = lo ze') :
    HyperSide.pre [kind, m, s, zm, ze, n] K ∧
      ∀ r K', HyperSide.post [kind, m, s, zm, ze, n] K [r] K' →
        r = up (asif_m64_hyper_side (lo kind') m (lo s') zm (lo ze') n.toNat) ∧ K' = K := by
  refine ⟨⟨n0, Nat.lt_trans hn (by decide)⟩, fun r K' p => ?_⟩
  obtain ⟨a, b⟩ := p
  rw [e.1, e.2.1, e.2.2] at a
  exact ⟨(List.cons.inj a).1, b⟩

namespace HyperAbove

/-- The larger one of `s` and `-ze`, for a `ze` that is not negative just `s`. -/
def low (s ze : W) : W :=
  let l := cond (BitVec.slt ze 0#32) (0#32 - ze) 0#32
  cond (BitVec.ult l s) s l

theorem start_eq (l : W) : (udiv l 64#32).toNat + 4 = l.toNat/64 + 4 := by
  rw [udiv, BitVec.toNat_udiv]
  rfl

theorem search_eq (fuel : Nat) (kind : W) (m : W64) (s : W) (zm : W64) (ze : W) :
    asif_m64_hyper_above fuel kind m s zm ze =
      doubling (asif_m64_hyper_side kind m s zm ze) fuel ((low s ze).toNat/64 + 4) := by
  rw [← start_eq]; rfl

/-- The loop for the arguments `kind, m, s, zm, ze`. `kind1, s1, ze1` are in the registers for the
call and `kind2, s2, ze2` in those that a call keeps, and `n` is the number of limbs. -/
def Loop (args vs : List W64) : Prop :=
  match args, vs with
  | [kind, m, s, zm, ze], [kind1, s1, ze1, n, kind2, s2, ze2] =>
    (lo kind1 = lo kind ∧ lo s1 = lo s ∧ lo ze1 = lo ze) ∧
      (lo kind2 = lo kind ∧ lo s2 = lo s ∧ lo ze2 = lo ze) ∧
      Doubling.Going (asif_m64_hyper_side (lo kind) m (lo s) zm (lo ze))
        (limit fun n => asif_m64_hyper_above n (lo kind) m (lo s) zm (lo ze)) n
  | _, _ => False

/-- The start of the search, for a number `n` of limbs that a machine computed. -/
theorem going {kind m s zm ze n : W64}
    (h : Ends fun n => asif_m64_hyper_above n (lo kind) m (lo s) zm (lo ze))
    (e : n.toNat = (low (lo s) (lo ze)).toNat/64 + 4) :
    Doubling.Going (asif_m64_hyper_side (lo kind) m (lo s) zm (lo ze))
      (limit fun n => asif_m64_hyper_above n (lo kind) m (lo s) zm (lo ze)) n := by
  obtain ⟨fuel, r⟩ := h.limit (Math64.hyper_above_mono ..)
  have := (low (lo s) (lo ze)).isLt
  rw [search_eq] at r
  exact ⟨by omega, by omega, fuel, e ▸ r⟩

theorem stop {kind m s zm ze n : W64}
    (g : Doubling.Going (asif_m64_hyper_side (lo kind) m (lo s) zm (lo ze))
      (limit fun n => asif_m64_hyper_above n (lo kind) m (lo s) zm (lo ze)) n)
    (z : (asif_m64_hyper_side (lo kind) m (lo s) zm (lo ze) n.toNat == 0#32) = false) :
    Bi.and.eval ((Un.zext 32).eval (up (asif_m64_hyper_side (lo kind) m (lo s) zm (lo ze)
      n.toNat))) 1#64 = up (limit fun n => asif_m64_hyper_above n (lo kind) m (lo s) zm (lo ze)) :=
  (TanSide.lowest _).trans (congrArg up (g.stop (beq_eq_false_iff_ne.1 z)))

/-! ### The first number of limbs, as the machines compute it -/

section Start

/-- With the sign of `ze` and one comparison without a sign. -/
theorem low_of (s ze : W) (c : Bool) (h : c = (BitVec.ult (0#32 - ze) s || 0#32 - ze == s)) :
    low s ze = cond (BitVec.slt ze 0#32) (cond c s (0#32 - ze)) s := by
  subst h
  unfold low
  dsimp only
  cases BitVec.slt ze 0#32
  · dsimp only [Bool.cond_false]
    by_cases z : s = 0#32
    · subst z; rfl
    · have : 0 < s.toNat := Nat.pos_of_ne_zero fun t => z (BitVec.eq_of_toNat_eq t)
      rw [show BitVec.ult 0#32 s = true from decide_eq_true this, Bool.cond_true]
  · dsimp only [Bool.cond_true]
    by_cases e : 0#32 - ze = s
    · rw [e, beq_self_eq_true, Bool.or_true, Bool.cond_true, Bool.cond_self]
    · rw [beq_false_of_ne e, Bool.or_false]

theorem not_flag (p : Bool) : Bi.xor.eval (bit64 p) 1#64 = bit64 (!p) := by cases p <;> rfl

theorem or_flag (p q : Bool) : Bi.or.eval (bit64 p) (bit64 q) = bit64 (p || q) := by
  cases p <;> cases q <;> rfl

theorem and_flag (p q : Bool) : Bi.and.eval (bit64 p) (bit64 q) = bit64 (p && q) := by
  cases p <;> cases q <;> rfl

theorem zero_flag (p : Bool) : Bi.eq.eval (bit64 p) 0#64 = bit64 (!p) := by cases p <;> rfl

theorem sel_flag (p : Bool) (a b : W64) : Tr.sel.eval (bit64 p) a b = cond p a b := by
  cases p <;> rfl

theorem sign_flag (z : W) : Bi.shr.eval (up z) 31#64 = bit64 (BitVec.slt z 0#32) := by
  have e : up z >>> 31 = up (z >>> 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_up, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, toNat_up]
  exact e.trans ((congrArg up (top32 z)).trans (by cases BitVec.slt z 0#32 <;> rfl))

theorem ult_flag (a b : W) : Bi.ult.eval (up a) (up b) = bit64 (BitVec.ult a b) :=
  congrArg bit64 (up_ult a b)

theorem eq_flag (a b : W) : Bi.eq.eval (up a) (up b) = bit64 (a == b) := by
  refine congrArg bit64 (Bool.eq_iff_iff.mpr ?_)
  rw [beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by rw [← lo_up a, h, lo_up], congrArg up⟩

theorem neg_word (z : W) : (Un.zext 32).eval (Bi.sub.eval 0#64 (up z)) = up (0#32 - z) := by
  show up (lo (0#64 - up z)) = _
  rw [lo_sub, lo_up]
  rfl

theorem size_eq {l : W64} {k : W} (h : l = up k) :
    ((Un.zext 32).eval (Bi.shr.eval l 6#64 + 4#64)).toNat = k.toNat/64 + 4 := by
  subst h
  show (up (lo (up k >>> 6 + 4#64))).toNat = _
  have := k.isLt
  rw [toNat_up]
  unfold lo
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight, toNat_up,
    Nat.shiftRight_eq_div_pow, show (4#64).toNat = 4 from rfl]
  omega

variable (s ze : W64)

/-- `neg`, `cmp`, `cmovbe`, `test`, `cmovns`, `shr`, `add`. -/
theorem x86_start : ((Un.zext 32).eval (Bi.shr.eval (Tr.sel.eval
    (Bi.xor.eval (Bi.shr.eval (Bi.and.eval ((Un.zext 32).eval ze) ((Un.zext 32).eval ze)) 31#64)
      1#64)
    ((Un.zext 32).eval s)
    (Tr.sel.eval (Bi.or.eval
        (Bi.ult.eval ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze)))
          ((Un.zext 32).eval s))
        (Bi.eq.eval ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze)))
          ((Un.zext 32).eval s)))
      ((Un.zext 32).eval s)
      ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze))))) 6#64 + 4#64)).toNat =
    (low (lo s) (lo ze)).toNat/64 + 4 := by
  apply size_eq
  have zs : (Un.zext 32).eval s = up (lo s) := rfl
  have zz : (Un.zext 32).eval ze = up (lo ze) := rfl
  have both : Bi.and.eval (up (lo ze)) (up (lo ze)) = up (lo ze) := BitVec.and_self
  rw [zs, zz, both, neg_word, sign_flag, not_flag, ult_flag, eq_flag, or_flag, sel_flag, sel_flag,
    low_of _ _ _ rfl]
  cases BitVec.slt (lo ze) 0#32
  · rfl
  · dsimp only [Bool.not_true, Bool.cond_false, Bool.cond_true]
    cases _ || _ <;> rfl

/-- `neg`, `cmp`, `csneg`, `cmp`, `csel`, `lsr`, `add`. -/
theorem arm_start : ((Un.zext 32).eval (Bi.shr.eval (Tr.sel.eval
    (Bi.shr.eval ((Un.zext 32).eval ((Un.zext 32).eval ze)) 31#64)
    (Tr.sel.eval (Bi.eq.eval (Bi.and.eval (Bi.xor.eval
          (Bi.ult.eval ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze)))
            ((Un.zext 32).eval s)) 1#64)
          (Bi.eq.eval (Bi.eq.eval ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze)))
            ((Un.zext 32).eval s)) 0#64)) 0#64)
      ((Un.zext 32).eval s)
      ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval ze))))
    ((Un.zext 32).eval s)) 6#64 + 4#64)).toNat = (low (lo s) (lo ze)).toNat/64 + 4 := by
  apply size_eq
  have zs : (Un.zext 32).eval s = up (lo s) := rfl
  have zz : (Un.zext 32).eval ze = up (lo ze) := rfl
  have again : (Un.zext 32).eval (up (lo ze)) = up (lo ze) := congrArg up (lo_up _)
  rw [zs, zz, again, neg_word, sign_flag, ult_flag, eq_flag, not_flag, zero_flag, and_flag,
    zero_flag, sel_flag, sel_flag, low_of _ _ _ rfl, Bool.not_and, Bool.not_not, Bool.not_not]
  cases BitVec.slt (lo ze) 0#32
  · rfl
  · dsimp only [Bool.cond_true]
    cases _ || _ <;> rfl

end Start

end HyperAbove

end AsIf.Machine
