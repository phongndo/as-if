import AsIf.Machine.Math32.PairRange
import AsIf.Machine.Math32.PairDiv

/-!
Interval arithmetic for `asif_df_div`. The first quotient has the interval of a division. The other
two have the bound that `PairDiv.quotients` gives.
-/

namespace AsIf.Machine.Range32

open AsIf.MathCore
open Range (force force_eq forceInt forceInt_eq leb leb_iff)
open Real32 (rv)
open Model (Within)

/-- The largest size of a word with a key from `a` to `b`, in units of `2^-149`. -/
def size (a b : Int) : Nat := max (num a).natAbs (num b).natAbs

theorem size_le {w : W} {a b : Int} (h0 : num a ≤ EFT.Lane.val w) (h1 : EFT.Lane.val w ≤ num b) :
    (EFT.Lane.val w).natAbs ≤ size a b := by
  unfold size; omega

/-- The words that are at most `z/d`. -/
def upTo (z d : Nat) : Abs := forceInt (high z d d) fun k => .num (-k) k

theorem upTo_has {w : W} {z d : Nat} (fin : EFT.Lane.finite w)
    (h : ((EFT.Lane.val w).natAbs : Int) * d ≤ z) (hd : 0 < d) : (upTo z d).Has w := by
  unfold upTo
  rw [forceInt_eq]
  have f := finite_iff.mp fin
  have k : ((key w).natAbs : Int) ≤ high z d d := by
    unfold high
    obtain ⟨⟨_, _⟩, h' | ⟨h1, -⟩⟩ := low_spec (-(z:Int)) d d
    · rw [h']; omega
    · refine num_le.mp ?_
      have e : num ((key w).natAbs : Int) = ((EFT.Lane.val w).natAbs : Int) := by
        rw [val_key, num_eq (key w), num_nat]
        split <;> omega
      rw [e, num_neg]
      refine Int.le_of_mul_le_mul_right (a := (d:Int)) ?_ (by omega)
      rw [Int.neg_mul]
      omega
  exact ⟨nan_iff.mpr (by omega), by omega, by omega⟩

/-- `asif_df_div` -/
def divPair (P Q : Pair) : Pair :=
  match P.hi.inner, P.lo.inner, Q.hi.inner, Q.lo.inner with
  | some (a, b), some (c, d), some (e, f), some (g, h) =>
    force (size a b + 2^79) fun x => force (size c d) fun l => forceInt (num e) fun y =>
      cond (leb (2^109) y && Nat.ble (2^16 * size g h) y.toNat && Nat.ble x (2^179) &&
          Nat.ble l (2^179) && Nat.ble (size e f) (2^189))
        (share (upTo ((x + 2^14*(3*l + 2^80)) * 2^149) (2^14 * y.toNat)) fun R =>
          (fastSum (divRange P.hi Q.hi) R).use fun S T => addWord ⟨S, T⟩ R)
        ⟨.any, .any⟩
  | _, _, _, _ => ⟨.any, .any⟩

theorem nat_within {w : W} {n : Nat} (h : (EFT.Lane.val w).natAbs ≤ n) :
    Within (rv w) ((n:Rat)/2^149) := by
  have a := Rat.intCast_le_intCast.mpr (show EFT.Lane.val w ≤ (n:Int) by omega)
  have b := Rat.intCast_le_intCast.mpr (show -(n:Int) ≤ EFT.Lane.val w by omega)
  push_cast at a b
  unfold rv
  constructor <;> grind

theorem int_of {w : W} {x l y : Nat} (h : Within ((y:Rat)/2^149*rv w)
    ((x:Rat)/2^149/2^14 + 3*((l:Rat)/2^149) + 1/2^69)) :
    ((EFT.Lane.val w).natAbs : Int) * ((2^14*y : Nat) : Int) ≤
      (((x + 2^14*(3*l + 2^80)) * 2^149 : Nat) : Int) := by
  unfold rv at h
  obtain ⟨h0, h1⟩ := h
  have p : ∀ v : Int, (y:Rat)/2^149*((v:Rat)/2^149) = ((v*y : Int) : Rat)/2^298 := fun v => by
    rw [Rat.intCast_mul, Rat.intCast_natCast]; grind
  rw [p] at h0 h1
  have e : (x:Rat)/2^149/2^14 + 3*((l:Rat)/2^149) + 1/2^69 =
      (((x + 2^14*(3*l + 2^80)) * 2^135 : Int) : Rat)/2^298 := by
    push_cast; grind
  rw [e] at h0 h1
  have a : ((EFT.Lane.val w * y : Int) : Rat) ≤
      (((x + 2^14*(3*l + 2^80)) * 2^135 : Int) : Rat) := by grind
  have b : ((-((x + 2^14*(3*l + 2^80)) * 2^135) : Int) : Rat) ≤
      ((EFT.Lane.val w * y : Int) : Rat) := by
    rw [Rat.intCast_neg]; grind
  have a := Rat.intCast_le_intCast.mp a
  have b := Rat.intCast_le_intCast.mp b
  have m : ((EFT.Lane.val w).natAbs : Int) * (y:Int) = ((EFT.Lane.val w * y).natAbs : Int) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  have c : (EFT.Lane.val w * y).natAbs ≤ (x + 2^14*(3*l + 2^80)) * 2^135 := by omega
  rw [Int.natCast_mul, Int.mul_left_comm, m, ← Int.natCast_mul]
  refine Int.ofNat_le.mpr ?_
  generalize x + 2^14*(3*l + 2^80) = M at c ⊢
  omega

theorem divPair_has {P Q : Pair} {p q : DF} (hp : P.Has p) (hq : Q.Has q) :
    (divPair P Q).Has (asif_df_div p q) := by
  unfold divPair
  split
  · rename_i a b c d e f g h e1 e2 e3 e4
    obtain ⟨f1, a0, a1⟩ := hp.1.inner e1
    obtain ⟨f2, l0, l1⟩ := hp.2.inner e2
    obtain ⟨f3, b0, b1⟩ := hq.1.inner e3
    obtain ⟨f4, m0, m1⟩ := hq.2.inner e4
    rw [force_eq, force_eq, forceInt_eq]
    cases t : (leb (2^109) (num e) && Nat.ble (2^16 * size g h) (num e).toNat &&
        Nat.ble (size a b + 2^79) (2^179) && Nat.ble (size c d) (2^179) &&
        Nat.ble (size e f) (2^189)) with
    | false => exact ⟨trivial, trivial⟩
    | true =>
      simp only [Bool.and_eq_true, leb_iff, Nat.ble_eq] at t
      obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := t
      rw [Bool.cond_true, share_eq, Pair.use_eq]
      have cast : ∀ {m n : Nat}, m ≤ n → (m:Rat) ≤ n := fun h => by exact_mod_cast h
      obtain ⟨y, ey⟩ : ∃ y : Nat, num e = y := ⟨(num e).toNat, by omega⟩
      rw [ey] at b0 t1 t2 ⊢
      rw [Int.toNat_natCast] at t2 ⊢
      have low : ((y:Rat)/2^149) ≤ rv q.hi := by
        have := Rat.intCast_le_intCast.mpr b0
        rw [Rat.intCast_natCast] at this
        unfold rv; grind
      have t1 : ((2^109 : Nat) : Rat) ≤ y := cast (by omega)
      have t2 := cast t2
      have t3 := cast t3
      have t4 := cast t4
      have t5 := cast t5
      have s0 : (0:Rat) ≤ (size a b : Nat) := by exact_mod_cast Nat.zero_le _
      have s1 : (0:Rat) ≤ (size c d : Nat) := by exact_mod_cast Nat.zero_le _
      push_cast at t1 t2 t3 t4 t5
      obtain ⟨q2, q3, eq, g1, g2, n1, n2⟩ := Math32.PairDiv.quotients (a := p) (b := q)
        (X := ((size a b + 2^79 : Nat) : Rat)/2^149) (L := ((size c d : Nat) : Rat)/2^149)
        (Y := ((size e f : Nat) : Rat)/2^149) (β := (y:Rat)/2^149) f1 f2 f3 f4
        (nat_within (Nat.le_trans (size_le a0 a1) (Nat.le_add_right ..)))
        (nat_within (size_le l0 l1))
        (nat_within (size_le (by rw [ey]; exact b0) b1)) (by grind) low
        ((nat_within (size_le m0 m1)).mono (by grind)) (by push_cast; grind) (by push_cast; grind)
        (by grind) (by grind) (by grind)
      have pos : 0 < 2^14*y := by omega
      have r2 := upTo_has g1 (int_of n1) pos
      have r3 := upTo_has g2 (int_of n2) pos
      rw [eq]
      exact addWord_has (fastSum_has (divRange_has hp.1 hq.1) r2) r3
  · exact ⟨trivial, trivial⟩

def negPair (P : Pair) : Pair := P.use fun A B => ⟨negRange A, negRange B⟩

theorem negPair_has {P : Pair} {p : DF} (h : P.Has p) : (negPair P).Has ⟨fneg p.hi, fneg p.lo⟩ := by
  simp only [negPair, Pair.use_eq]
  exact ⟨negRange_has h.1, negRange_has h.2⟩

end AsIf.Machine.Range32
