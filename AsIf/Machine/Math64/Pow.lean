import AsIf.Machine.Arith
import AsIf.Machine.Convert
import AsIf.Machine.Float
import AsIf.Machine.Places
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Shared
import AsIf.Math64.Source.Pow
import AsIf.Math64.Source.Powf

/-!
The contracts of the functions behind `pow` and `powf`, for any registers, and what their proofs on
both machines share. The slow paths have no bound on their steps, see `Fuel.lean`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

def parity32 (c : Call) : Callee where
  call := c
  f
    | 0, [u] => up (asif_m64_parity32 (lo u))
    | _, _ => 0#64

def parity64 (c : Call) : Callee where
  call := c
  f
    | 0, [u] => up (asif_m64_parity64 u)
    | _, _ => 0#64

/-- `asif_m64_pow_ln(n)` for a significand from `normalize`. -/
def pow_ln (c : Call) : Callee where
  call := c
  pre
    | [m, _] => 2^52 ≤ m.toNat ∧ m.toNat < 2^53
    | _ => False
  f
    | 0, [m, e] => (asif_m64_pow_ln ⟨m, e⟩).hi
    | 1, [m, e] => (asif_m64_pow_ln ⟨m, e⟩).lo
    | _, _ => 0#64

/-- `asif_m64_pow_exp(t)` for `|t.hi| <= 746` and `|t.lo| <= 2^96`. -/
def pow_exp (c : Call) : Callee where
  call := c
  pre
    | [h, l] => In h (Places.within 0x4087500000000000) ∧
      In l (Places.within 0x45f0000000000000)
    | _ => False
  f
    | 0, [h, l] => (asif_m64_pow_exp ⟨h, l⟩).c
    | 1, [h, l] => up (asif_m64_pow_exp ⟨h, l⟩).sure
    | _, _ => 0#64

/-- What the tests for a tie need: `x, y > 0`, a significand of `b` bits in `y`, and exponents of at
most `r`. -/
structure TieArgs (b : Nat) (r : Int) (x y z : Sbinary) : Prop where
  x0 : x.m ≠ 0#64
  y0 : y.m ≠ 0#64
  y1 : y.m.toNat < 2^b
  xe : -r ≤ x.e.toInt ∧ x.e.toInt ≤ r
  ye : -r ≤ y.e.toInt ∧ y.e.toInt ≤ r
  ze : -r ≤ z.e.toInt ∧ z.e.toInt ≤ r

/-- `asif_m64_powf_tie(x, minus, y, z)`. It uses numbers of eight limbs. -/
def powf_tie (c : Call) : Callee where
  call := c
  pre
    | [xm, xe, _, ym, ye, zm, ze] => TieArgs 24 (2^10) ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩
    | _ => False
  f
    | 0, [xm, xe, i, ym, ye, zm, ze] =>
      up (asif_m64_powf_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩)
    | _, _ => 0#64

/-- `asif_m64_pow_tie(x, minus, y, z)`. It uses numbers of 32 limbs. -/
def pow_tie (c : Call) : Callee where
  call := c
  pre
    | [xm, xe, _, ym, ye, zm, ze] => TieArgs 53 (2^12) ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩
    | _ => False
  f
    | 0, [xm, xe, i, ym, ye, zm, ze] =>
      up (asif_m64_pow_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩)
    | _, _ => 0#64

/-- `asif_m64_powf_near(c, ux, uy)` for `x > 0` and `y` not zero. -/
noncomputable def powf_near (c : Call) : Callee where
  call := c
  pre
    | [v, x, y] => lo x ≠ 0#32 ∧ lo y &&& 0x7fffffff#32 ≠ 0#32 ∧
      Ends fun n => asif_m64_powf_near n (lo v) (lo x) (lo y)
    | _ => False
  f
    | 0, [v, x, y] => up (limit fun n => asif_m64_powf_near n (lo v) (lo x) (lo y))
    | _, _ => 0#64

/-- `asif_m64_pow_near(c, ux, uy)` for `x > 0` and `0 < |y| < 2^64`. -/
noncomputable def pow_near (c : Call) : Callee where
  call := c
  pre
    | [v, x, y] => x ≠ 0#64 ∧ y &&& 0x7fffffffffffffff#64 ≠ 0#64 ∧
      (y &&& 0x7fffffffffffffff#64).toNat < 0x43f0000000000000 ∧
      Ends fun n => asif_m64_pow_near n v x y
    | _ => False
  f
    | 0, [v, x, y] => limit fun n => asif_m64_pow_near n v x y
    | _, _ => 0#64

/-- `as_if_powf_cr(x, y)`, with binary32 words in the low halves. The contract of `as_if_pow_cr` is
`binary as_if_pow_cr`. -/
noncomputable def powf (c : Call) : Callee where
  call := c
  pre
    | [x, y] => Ends fun n => as_if_powf_cr n (lo x) (lo y)
    | _ => False
  f
    | 0, [x, y] => up (limit fun n => as_if_powf_cr n (lo x) (lo y))
    | _, _ => 0#64

/-! ### Lists of callees -/

section
variable {P : Callee → Prop} {a b c d e : Callee}

theorem all_two (ha : P a) (hb : P b) : ∀ d ∈ [a, b], P d :=
  List.forall_mem_cons.2 ⟨ha, List.forall_mem_cons.2 ⟨hb, nofun⟩⟩
theorem all_three (ha : P a) (hb : P b) (hc : P c) : ∀ d ∈ [a, b, c], P d :=
  List.forall_mem_cons.2 ⟨ha, all_two hb hc⟩
theorem all_five (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) :
    ∀ x ∈ [a, b, c, d, e], P x :=
  List.forall_mem_cons.2 ⟨ha, List.forall_mem_cons.2 ⟨hb, all_three hc hd he⟩⟩

end

/-! ### More steps do not change a result, and the value for enough steps -/

theorem mono_cond {α : Type} {b : Bool} {g h : Nat → Option α} (hg : Mono g) (hh : Mono h) :
    Mono fun n => cond b (g n) (h n) := by
  cases b
  · exact hh
  · exact hg

theorem limit_some {α : Type} [Inhabited α] (r : α) : limit (fun _ => some r) = r :=
  limit_eq (Mono.some r) (n := 0) rfl

theorem limit_map {α β : Type} [Inhabited α] [Inhabited β] {g : Nat → Option α} (f : α → β)
    (m : Mono g) (h : Ends fun n => (g n).bind fun a => some (f a)) :
    Ends g ∧ limit (fun n => (g n).bind fun a => some (f a)) = f (limit g) := by
  have b := limit_bind (f := fun a _ => some (f a)) m (fun a => Mono.some (f a)) h
  exact ⟨h.of_bind (f := fun a _ => some (f a)), b.2.trans (limit_some _)⟩

theorem powf_near_eq (n : Nat) (c ux uy : W) : asif_m64_powf_near n c ux uy =
    let x := asif_m64_split32 ux
    let y := asif_m64_split32 (uy &&& 0x7fffffff#32)
    let p := asif_m64_split32 c
    let z := Sbinary.mk (2#64 * p.m + 1#64) (p.e - 1#32)
    cond (BitVec.slt 40#32 y.e) (some c)
      (cond (asif_m64_powf_tie x (uy >>> 31) y z != 0#32) (some (c + (c &&& 1#32)))
        ((asif_m64_ln_side n (uy >>> 31) (cond (BitVec.slt 0#32 y.e) (y.m <<< y.e.toNat) y.m)
          (cond (BitVec.slt 0#32 y.e) 0#32 (-y.e)) (asif_m64_lead x).m (asif_m64_lead x).e
          (asif_m64_lead z).m (asif_m64_lead z).e).bind fun a => some (c + a))) := by
  unfold asif_m64_powf_near
  dsimp only
  cases asif_m64_ln_side n _ _ _ _ _ _ _ <;> rfl

theorem powf_near_mono (c ux uy : W) : Mono fun n => asif_m64_powf_near n c ux uy := by
  simp only [powf_near_eq]
  exact mono_cond (.some _) (mono_cond (.some _) (.bind (ln_side_mono ..) fun _ => .some _))

theorem pow_near_eq (n : Nat) (c ux uy : W64) : asif_m64_pow_near n c ux uy =
    let x := asif_m64_split64 ux
    let y := asif_m64_split64 (uy &&& 0x7fffffffffffffff#64)
    let p := asif_m64_split64 c
    let z := Sbinary.mk (2#64 * p.m + 1#64) (p.e - 1#32)
    let i := BitVec.setWidth 32 (uy >>> 63)
    cond (asif_m64_pow_tie x i y z != 0#32) (some (c + (c &&& 1#64)))
      ((asif_m64_ln_side n i (cond (BitVec.slt 0#32 y.e) (y.m <<< y.e.toNat) y.m)
        (cond (BitVec.slt 0#32 y.e) 0#32 (-y.e)) (asif_m64_lead x).m (asif_m64_lead x).e
        (asif_m64_lead z).m (asif_m64_lead z).e).bind
          fun a => some (c + BitVec.setWidth 64 a)) := by
  unfold asif_m64_pow_near
  dsimp only
  cases asif_m64_ln_side n _ _ _ _ _ _ _ <;> rfl

theorem pow_near_mono (c ux uy : W64) : Mono fun n => asif_m64_pow_near n c ux uy := by
  simp only [pow_near_eq]
  exact mono_cond (.some _) (.bind (ln_side_mono ..) fun _ => .some _)

theorem powf_mono (x y : W) : Mono (as_if_powf_cr · x y) := by
  unfold as_if_powf_cr
  dsimp only
  repeat' apply mono_cond
  all_goals first | exact .some _ | skip
  intro n m r e le
  dsimp only at e ⊢
  split at e
  · cases e
  · rename_i a
    have b := powf_near_mono _ _ _ a le
    dsimp only at b
    rw [b]
    exact e

theorem pow_mono (x y : W64) : Mono (as_if_pow_cr · x y) := by
  unfold as_if_pow_cr
  dsimp only
  repeat' apply mono_cond
  all_goals first | exact .some _ | skip
  intro n m r e le
  dsimp only at e ⊢
  split at e
  · cases e
  · rename_i a
    have b := pow_near_mono _ _ _ a le
    dsimp only at b
    rw [b]
    exact e

/-! ### `parity32` and `parity64` -/

theorem of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  rw [← Bool.not_not b, h]; rfl
theorem of_not_false {b : Bool} (h : (!b) = false) : b = true := by
  rw [← Bool.not_not b, h]; rfl

/-- The low `s` bits, as `bzhi` and as a shift of ones make them. -/
theorem mask_up {s : Nat} (h : s < 32) : 1#64 <<< s - 1#64 = up (1#32 <<< s - 1#32) :=
  (by decide +kernel : ∀ s < 32, 1#64 <<< s - 1#64 = up (1#32 <<< s - 1#32)) s h
theorem mask_ones32 {s : Nat} (h : s < 32) : ~~~(0xffffffff#32 <<< s) = 1#32 <<< s - 1#32 :=
  (by decide +kernel : ∀ s < 32, ~~~(0xffffffff#32 <<< s) = 1#32 <<< s - 1#32) s h
theorem mask_ones64 {s : Nat} (h : s < 64) :
    ~~~(0xffffffffffffffff#64 <<< s) = 1#64 <<< s - 1#64 :=
  (by decide +kernel : ∀ s < 64, ~~~(0xffffffffffffffff#64 <<< s) = 1#64 <<< s - 1#64) s h

/-- A comparison with a constant. -/
theorem ult_lit {w : Nat} {a : BitVec w} {n : Nat} (h : n < 2^w) :
    BitVec.ult a (BitVec.ofNat w n) = decide (a.toNat < n) := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A byte that `bzhi` takes as a count. -/
theorem byte_ult {a : W} {n : Nat} (h : a.toNat < n) (hn : n ≤ 64) :
    BitVec.ult (a &&& 255#32) (BitVec.ofNat 32 n) = true := by
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_and,
    show (255#32).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

theorem and_31 {a : W} (h : a.toNat < 32) : (a &&& 31#32).toNat = a.toNat := by
  rw [BitVec.toNat_and, show (31#32).toNat = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shr32_toNat (u : W) (n : Nat) : (u >>> n).toNat = u.toNat / 2^n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem shr64_toNat (u : W64) (n : Nat) : (u >>> n).toNat = u.toNat / 2^n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem parity32_small {u : W} (h : u.toNat < 0x3f800000) : asif_m64_parity32 u = 0#32 := by
  have e : BitVec.ult (u >>> 23) 127#32 = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, shr32_toNat, show (127#32).toNat = 127 from rfl]
    omega
  simp only [asif_m64_parity32, e, Bool.cond_true]

theorem parity32_large {u : W} (h : 0x4b800000 ≤ u.toNat) : asif_m64_parity32 u = 2#32 := by
  have e : BitVec.ult (u >>> 23) 127#32 = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, shr32_toNat,
      show (127#32).toNat = 127 from rfl]
    omega
  have f : BitVec.ult 150#32 (u >>> 23) = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, shr32_toNat, show (150#32).toNat = 150 from rfl]
    omega
  simp only [asif_m64_parity32, e, f, Bool.cond_true, Bool.cond_false]

theorem parity32_middle {u : W} (h : 0x3f800000 ≤ u.toNat) (g : u.toNat < 0x4b800000) :
    let s := 150#32 - u >>> 23
    let m := u &&& 0x7fffff#32 ||| 0x800000#32
    s.toNat ≤ 23 ∧ asif_m64_parity32 u =
      cond (m &&& (1#32 <<< s.toNat - 1#32) == 0#32) (2#32 - (m >>> s.toNat &&& 1#32)) 0#32 := by
  have e : BitVec.ult (u >>> 23) 127#32 = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, shr32_toNat,
      show (127#32).toNat = 127 from rfl]
    omega
  have f : BitVec.ult 150#32 (u >>> 23) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, shr32_toNat,
      show (150#32).toNat = 150 from rfl]
    omega
  constructor
  · rw [BitVec.toNat_sub, shr32_toNat, show (150#32).toNat = 150 from rfl]
    omega
  · simp only [asif_m64_parity32, e, f, Bool.cond_false, bne, cond_not]

/-- The significand in a register of 64 bits. -/
theorem parity32_word (u : W64) :
    (u &&& 0x7fffff#64) + 0x800000#64 = up (lo u &&& 0x7fffff#32 ||| 0x800000#32) := by
  rw [← or_lit_sum u _ _ (by decide), ← up_or, up_lo_and_lit u _ (by decide), up_ofNat (by decide)]

theorem parity64_word (u : W64) : (u &&& 0xfffffffffffff#64) + 0x10000000000000#64 =
    u &&& 0xfffffffffffff#64 ||| 0x10000000000000#64 := (or_lit_sum u _ _ (by decide)).symm

theorem parity64_exp (u : W64) : (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat / 2^52 := by
  rw [BitVec.toNat_setWidth, shr64_toNat]
  have := u.isLt
  omega

theorem parity64_small {u : W64} (h : u.toNat < 0x3ff0000000000000) :
    asif_m64_parity64 u = 0#32 := by
  have e : BitVec.ult (BitVec.setWidth 32 (u >>> 52)) 1023#32 = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, parity64_exp, show (1023#32).toNat = 1023 from rfl]
    omega
  simp only [asif_m64_parity64, e, Bool.cond_true]

theorem parity64_large {u : W64} (h : 0x4340000000000000 ≤ u.toNat) :
    asif_m64_parity64 u = 2#32 := by
  have e : BitVec.ult (BitVec.setWidth 32 (u >>> 52)) 1023#32 = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, parity64_exp,
      show (1023#32).toNat = 1023 from rfl]
    omega
  have f : BitVec.ult 0x433#32 (BitVec.setWidth 32 (u >>> 52)) = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, parity64_exp,
      show (0x433#32).toNat = 1075 from rfl]
    omega
  simp only [asif_m64_parity64, e, f, Bool.cond_true, Bool.cond_false]

theorem parity64_middle {u : W64} (h : 0x3ff0000000000000 ≤ u.toNat)
    (g : u.toNat < 0x4340000000000000) :
    let s := 0x433#32 - lo (u >>> 52)
    let m := u &&& 0xfffffffffffff#64 ||| 0x10000000000000#64
    s.toNat ≤ 52 ∧ asif_m64_parity64 u =
      cond (m &&& (1#64 <<< s.toNat - 1#64) == 0#64) (2#32 - (lo (m >>> s.toNat) &&& 1#32))
        0#32 := by
  have e : BitVec.ult (BitVec.setWidth 32 (u >>> 52)) 1023#32 = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, parity64_exp,
      show (1023#32).toNat = 1023 from rfl]
    omega
  have f : BitVec.ult 0x433#32 (BitVec.setWidth 32 (u >>> 52)) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, parity64_exp,
      show (0x433#32).toNat = 1075 from rfl]
    omega
  constructor
  · have := parity64_exp u
    unfold lo
    rw [BitVec.toNat_sub, this, show (0x433#32).toNat = 1075 from rfl]
    omega
  · simp only [asif_m64_parity64, e, f, Bool.cond_false, bne, cond_not]
    congr 2
    exact lo_and _ 1#64

end AsIf.Machine.Math64
