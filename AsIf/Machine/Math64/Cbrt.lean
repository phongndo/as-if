import AsIf.Machine.Arith
import AsIf.Machine.Lift
import AsIf.Math64.Source.Cbrt

/-!
The contracts of the functions behind the cube root, for any registers, and what their proofs on
both machines share.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64

/-- `asif_m64_normalize(u)` for the bits of a positive number: a significand and an exponent. -/
def normalize (c : Call) : Callee where
  call := c
  pre
    | [u] => 0 < u.toNat ∧ u.toNat < 2^63
    | _ => False
  f
    | 0, [u] => (asif_m64_normalize u).m
    | 1, [u] => (asif_m64_normalize u).e
    | _, _ => 0#64

/-- `asif_m64_cbrt_guess(m, r)` for a significand `m` with its leading bit. -/
def cbrtGuess (c : Call) : Callee where
  call := c
  pre
    | [m, r] => 2^52 ≤ m.toNat ∧ m.toNat < 2^53 ∧ r.toNat ≤ 2
    | _ => False
  f
    | _, [m, r] => asif_m64_cbrt_guess m r
    | _, _ => 0#64

/-- `asif_m64_cbrt_search(m)`, for all words. -/
def cbrtSearch (c : Call) : Callee where
  call := c
  f
    | _, [m] => asif_m64_cbrt_search m
    | _, _ => 0#64

/-- The leading zeros of a subnormal significand. -/
theorem clz64_subnormal {u : W64} (p : 0 < u.toNat) (h : u.ult 0x10000000000000#64 = true) :
    clz64 u = up (clzll u) ∧ 12 ≤ (up (clzll u)).toNat ∧ (up (clzll u)).toNat ≤ 63 := by
  have n : u ≠ 0#64 := fun e => by rw [e] at p; exact absurd p (by decide)
  have lt : u.toNat < 2^52 := of_decide_eq_true h
  have l := (Nat.log2_lt (Nat.ne_of_gt p)).mpr lt
  have e := clz64_up n
  refine ⟨e, ?_⟩
  rw [← e, clz64_eq n, BitVec.toNat_ofNat]
  omega

/-- `63 - n` as `bsr` leaves it. -/
theorem xor_63 {a : W64} (h : a.toNat ≤ 63) : a ^^^ 63#64 = 63#64 - a := by
  have key : ∀ n < 64, BitVec.ofNat 64 n ^^^ 63#64 = 63#64 - BitVec.ofNat 64 n := by decide +kernel
  have := key a.toNat (by omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem sub_mod_64 {a : W64} (h : 12 ≤ a.toNat ∧ a.toNat ≤ 63) :
    (a - 11#64).toNat % 64 = (a - 11#64).toNat := by
  refine toNat_mod_64 ?_
  rw [BitVec.toNat_sub, show (11#64).toNat = 11 from rfl]
  omega

end AsIf.Machine.Math64
