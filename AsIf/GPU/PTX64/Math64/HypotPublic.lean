import AsIf.GPU.PTX64.Math64.Hypot
import AsIf.GPU.PTX64.Math64.HypotSearch
import AsIf.Machine.Math64.HypotPublic

/-!
**The PTX text of `as_if_hypot_cr` computes the Lean definition**, for all words.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Hypot

open Math64.Hypot

/-- `max` of the exponent and one is one more than the exponent of the Lean code. -/
theorem power_succ (a : W64) :
    (bif BitVec.ult a 0x10000000000000#64 then 1#64 else a >>> 52) = power a + 1#64 := by
  unfold power
  cases BitVec.ult a 0x10000000000000#64
  · exact (BitVec.sub_add_cancel _ _).symm
  · rfl

theorem apart_succ {i j k : W64} (h : k = i + 1#64 - (j + 1#64) - 1#64) : k + 1#64 = i - j := by
  rw [h, BitVec.sub_add_cancel]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The count of the shift, in 32 bits. -/
theorem count_eq {d : W64} {w : W} {k : W64} (hk : k + 1#64 = d) (hd : d.toNat ≤ 26)
    (hw : w = lo k <<< 1 + 2#32) : w.toNat = 2 * d.toNat := by
  have := k.isLt
  have e := congrArg BitVec.toNat hk
  rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl] at e
  rw [hw, BitVec.toNat_add, BitVec.toNat_shiftLeft, lo_toNat, Nat.shiftLeft_eq,
    show (2#32).toNat = 2 from rfl]
  omega

/-- The sum of the squares in the names of the machine. -/
theorem sum_ptx {m n d : W64} {w : W} (hd : d.toNat ≤ 26) (hw : w.toNat = 2 * d.toNat) :
    let a := n <<< 1 * n <<< 1
    let b := mulhu (n <<< 1) (n <<< 1)
    let c := m <<< 1 * m <<< 1
    let l := bif BitVec.slt w 64#32 then
        (bif BitVec.ult w 64#32 then a >>> (w.toNat % 64) else 0#64) |||
          bif BitVec.ult (64#32 - w) 64#32 then b <<< ((64#32 - w).toNat % 64) else 0#64
      else bif BitVec.ult (w - 64#32) 64#32 then b >>> ((w - 64#32).toNat % 64) else 0#64
    let h := (bif BitVec.ult w 64#32 then b >>> (w.toNat % 64) else 0#64) +
      mulhu (m <<< 1) (m <<< 1) + bit64 (carryOut l c false)
    asif_m64_hypot_sum m n d = ⟨h ++ (l + c), a &&& ~~~bif BitVec.ult w 64#32 then
      0xffffffffffffffff#64 <<< (w.toNat % 64) else 0#64, h >>> 44⟩ := by
  intro a b c l h
  have mask : ~~~(0xffffffffffffffff#64 <<< (2 * d.toNat)) = 1#64 <<< (2 * d.toNat) - 1#64 := by
    have key : ∀ k ≤ 26, ~~~(0xffffffffffffffff#64 <<< (2 * k)) = 1#64 <<< (2 * k) - 1#64 := by
      decide
    exact key _ hd
  have low : BitVec.ult w 64#32 = true := by
    rw [ult64, decide_eq_true_iff]; omega
  have el : l = shrLo b a (2 * d.toNat) := by
    rw [show l = _ from shrLo_code b a (by omega), hw, Nat.mod_eq_of_lt (by omega)]
  have eh : h = b >>> (2 * d.toNat) + mulhu (m <<< 1) (m <<< 1) + bit64 (carryOut l c false) := by
    show (bif _ then _ else _) + _ + _ = _
    rw [low, Bool.cond_true, hw, Nat.mod_eq_of_lt (by omega)]
  rw [sum_eq hd, low, Bool.cond_true, hw, Nat.mod_eq_of_lt (by omega : 2 * d.toNat < 64), mask,
    eh, el, ← double, ← double]
  rfl

/-- The test for a square that is equal, and for the rest and the lowest bit. -/
theorem tie_eq {a l h r y : W64} {t : Bool} (ht : t = even r y) :
    (!(a * a == l && mulhu a a == h) || !t) = !(same a l h && even r y) := by
  rw [ht]
  unfold same
  cases a * a == l <;> cases mulhu a a == h <;> cases even r y <;> rfl

theorem even_low (r y : W64) : (r == 0#64 && !(y &&& 1#64 == 0#64)) = !even r y := by
  unfold even bne
  cases r == 0#64 <;> cases y &&& 1#64 == 0#64 <;> rfl

theorem even_next (r y : W64) : (r == 0#64 && y &&& 1#64 == 0#64) = !even r (y + 1#64) := by
  rw [even_eq, next_bit, and_one_beq]
  cases r == 0#64 <;> cases y.getLsbD 0 <;> rfl

/-- The two tests together: the square of the odd number `a` before `2y` is greater. -/
theorem above_test {a l h r y g : W64} {v : Bool} (o : a = odd y g) (c : below a l h = false)
    (s : (!(same a l h && even r y)) = v) :
    (asif_m64_hypot_above ⟨h ++ l, r, g⟩ y != 0) = !v := by
  rw [above_eq, ← o, c, Bool.false_or, ← s, Bool.not_not]

/-- The last sum: the exponent is one too large, and `2^52` is subtracted. -/
theorem exit {i g z y out : W64} {t : Sradicand} (source : out = clamp i g (pick t y))
    (e : pick t y = z) :
    (let x := z + (i + 1#64 + g) <<< 52 - 0x10000000000000#64
     bif BitVec.ult x 0x7ff0000000000000#64 then x else 0x7ff0000000000000#64) = out := by
  have k : z + (i + 1#64 + g) <<< 52 - 0x10000000000000#64 = (i + g) <<< 52 + z := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat]
    omega
  rw [source, e, k]; rfl

end Hypot

ptx_lift as_if_hypot_cr

open Math64.Hypot in
theorem hypot {W : World} (h : HasMath64 W) :
    Fulfils W Lib.as_if_hypot_cr Specs.as_if_hypot_cr := by
  ptx_start as_if_hypot_cr [hypotGuess, hypotSearch] [x, y]
  intro x1 x2
  have e1 : x1 = larger x y := larger_eq _ _
  have e2 : x2 = smaller x y := rfl
  clear_value x1 x2
  subst e1 e2
  refine ⟨fun e => ?_, fun e => ?_⟩
  case refine_2 =>
    rw [hypot_special e]
    cases larger x y == 0x7ff0000000000000#64 <;> rfl
  have number := hypot_number e
  intro x3 x4
  have e3 : x3 = power (larger x y) + 1#64 := Hypot.power_succ _
  have e4 : x4 + 1#64 = power (larger x y) - power (smaller x y) :=
    Hypot.apart_succ (by rw [← e3, ← Hypot.power_succ (smaller x y)])
  clear_value x3 x4
  generalize hd : power (larger x y) - power (smaller x y) = d at e4
  refine ⟨fun f => ?_, fun f => ?_⟩
  case refine_2 =>
    refine (number.trans (main_far ?_)).symm
    rw [hd, far_test, ← e4]
    rw [Bool.and_eq_false_iff] at f
    rcases f with f | f
    · rw [Bool.not_eq_false'] at f; rw [f, Bool.or_true]
    · rw [f]; rfl
  rw [Bool.and_eq_true, Bool.not_eq_true'] at f
  have near : (BitVec.ult 26#64 d || smaller x y == 0#64) = false := by
    rw [f.1, far_test, ← e4, f.2]; rfl
  have source := number.trans (main_near (by rw [hd]; exact near))
  rw [hd] at source
  obtain ⟨hd', hb⟩ := near_le near
  rw [e4]
  intro n m x7 x8 x9 w l h' r
  have hm : m.toNat < 2^53 := digits_lt (larger x y)
  have hn : n.toNat < 2^53 := digits_lt (smaller x y)
  have m0 : 1 ≤ m.toNat := digits_pos (Nat.lt_of_lt_of_le hb (smaller_le x y))
  have small := sum_small hm hn hd'
  have halves : asif_m64_hypot_sum m n d = ⟨h' ++ (l + x9), r, h' >>> 44⟩ :=
    Hypot.sum_ptx hd' (Hypot.count_eq e4 hd' rfl)
  change _ = clamp _ (asif_m64_hypot_sum m n d).g (pick (asif_m64_hypot_sum m n d)
    (asif_m64_hypot_guess m n d (asif_m64_hypot_sum m n d).g)) at source
  rw [halves] at source small
  replace source : as_if_hypot_cr x y = clamp (power (larger x y)) (h' >>> 44)
    (pick ⟨h' ++ (l + x9), r, h' >>> 44⟩ (asif_m64_hypot_guess m n d (h' >>> 44))) := source
  replace small : (h' >>> 44).toNat ≤ 1 := small
  refine ⟨⟨m0, hm, hn, hd'⟩, ?_⟩
  rw [e3]
  clear_value h' r
  generalize l + x9 = L at source ⊢
  generalize h' >>> 44 = g at source small ⊢
  intro z
  have take {q} := Hypot.exit (z := q) source
  refine ⟨fun big => ?_, fun big => ⟨small, take (pick_big big)⟩⟩
  intro t
  have ot : t = odd z g := (Bisect.shl_word (by omega)).trans
    ((congrArg _ (Nat.mod_eq_of_lt (by omega)).symm).trans (odd_low small))
  clear_value t
  rw [HypotSearch.less_eq, Hypot.even_low, Hypot.even_next, Hypot.tie_eq rfl]
  refine ⟨fun c => have first := above_below (r := r) ot c; ?_, fun c => ⟨fun s =>
    ⟨small, take (pick_low (Hypot.above_test ot c s))⟩, fun s =>
      have first := Hypot.above_test ot c s; ?_⟩⟩
  all_goals
    intro t'
    have ot' : t' = odd (z + 1#64) g := (Bisect.shl_word (by omega)).trans
      ((congrArg _ (Nat.mod_eq_of_lt (by omega)).symm).trans (odd_next small))
    clear_value t'
    rw [HypotSearch.less_eq, Hypot.tie_eq rfl]
    exact ⟨fun c' => ⟨small, take (pick_next (above_below ot' c'))⟩, fun c' =>
      ⟨fun s' => take (pick_good big first (Hypot.above_test ot' c' s')), fun s' =>
        ⟨small, take (pick_next (Hypot.above_test ot' c' s'))⟩⟩⟩

end AsIf.GPU.PTX64.Machine64
