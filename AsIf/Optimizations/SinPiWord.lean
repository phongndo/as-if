import AsIf.Optimizations.TinySinPi

/-!
A 32-bit decomposition of the single 45-bit coefficient multiply.
Use the input's actual significand: no leading-zero count or special
subnormal rescaling. All divisions are by powers of two.
-/
namespace AsIf.TinySinPi.Word
open Grid Format ExpCut

def high (m : Nat) := m / 65536
def low (m : Nat) := m % 65536
def extra (m : Nat) := (m + (m*45)/1024)/8
def bottom (m : Nat) := low m * 0xdaa2 + extra m
def middle (m : Nat) := high m * 0xdaa2 + low m * 0xc90f + bottom m/65536
def twice (m : Nat) := high m * (8*0xc90f) + middle m/8192

theorem intermediates {m : Nat} (h : m < 16777216) :
    m*45 < 2^32 ∧ m+(m*45)/1024 < 2^32 ∧
    bottom m < 2^32 ∧ middle m < 2^32 ∧ twice m < 2^32 := by
  unfold twice middle bottom extra high low
  omega

theorem product (m : Nat) : twice m = m * A / 2^42 := by
  have e : m*1069/8192 = extra m := by
    unfold extra
    rw [show m*1069 = 1024*m + m*45 by omega,
      show 8192 = 1024*8 by decide, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide)]
  have first : m*A/8192 = m*0xc90fdaa2 + extra m := by
    unfold A
    rw [show m*0x1921fb54442d = 8192*(m*0xc90fdaa2)+m*1069 by omega,
      Nat.mul_add_div (by decide),e]
  have h : 65536 * high m + low m = m := Nat.div_add_mod m 65536
  have second : (m*0xc90fdaa2 + extra m)/65536 =
      8192 * (high m * (8*0xc90f)) + middle m := by
    have eq : m*0xc90fdaa2 + extra m =
        65536*(8192*(high m * (8*0xc90f)) + high m*0xdaa2 + low m*0xc90f) + bottom m := by
      unfold bottom
      omega
    rw [eq, Nat.mul_add_div (by decide)]
    unfold middle
    omega
  rw [show (2:Nat)^42=8192*65536*8192 by decide,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,first,second,Nat.mul_add_div (by decide)]
  rfl

def shift (m : Nat) :=
  if m < 5340354 then 0 else if m < 10680708 then 1 else 2

def leading (m : Nat) := twice m / 2^shift m
def field (c : Nat) := (c/N-1) + shift (sig c)
def code (c : Nat) := field c * N + (leading (sig c)+1)/2

theorem leading_eq (m : Nat) : leading m = m*A / (2^42 * 2^shift m) := by
  rw [leading,product,Nat.div_div_eq_div_mul]

private theorem bounds {c : Nat} (hc : c < 0x34000000) :
    field c ≤ 104 ∧ leading (sig c) / 2 < 2*N ∧
    (field c = 0 ∨ N ≤ leading (sig c)/2) := by
  have h : sig c < 16777216 := by unfold sig N; split <;> omega
  have l : c/N-1 = 0 ∨ N ≤ sig c := by unfold sig N; split <;> omega
  rw [leading_eq]
  unfold field shift N A
  unfold N at l
  split
  · omega
  · split <;> omega

private theorem binade {e m : Nat} (h : m < 2*N) (lo : e = 0 ∨ N ≤ m) :
    value N (e*N+m) = m*2^e ∧ spacing N (e*N+m) = 2^e := by
  by_cases l : m < N
  · have ez : e=0 := by omega
    subst e
    simp [value,spacing,Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]
  have eq : e*N+m = N*(e+1) + (m-N) := by
    rw [Nat.mul_succ N e,Nat.mul_comm e N,Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt l)]
  have r : m-N < N := by omega
  simp [eq,value,spacing,Nat.mul_add_div (by decide : 0 < N),
    Nat.div_eq_of_lt r, Nat.mod_eq_of_lt r, Nat.add_sub_of_le (Nat.le_of_not_gt l)]

/-- Leading bits locate the exact product on the half-step grid.
Both quantities are scaled by twice the denominator. -/
private theorem location (c : Nat) :
    leading (sig c) * (dyadic.d * 2^field c) ≤ 2*(dyadic.n * value N c) ∧
    2*(dyadic.n * value N c) < (leading (sig c)+1) * (dyadic.d * 2^field c) := by
  let m := sig c
  let d := 2^42 * 2^shift m
  let s := 2^(c/N-1)
  have hd : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hs : 0 < s := Nat.pow_pos (by decide)
  have u : leading m*d ≤ m*A := by rw [leading_eq]; exact Nat.div_mul_le_self _ _
  have v : m*A < (leading m+1)*d := by
    apply (Nat.div_lt_iff_lt_mul hd).mp
    rw [leading_eq]; exact Nat.lt_succ_self _
  have eq : dyadic.d * 2^field c = d*(2*s) := by
    unfold d s m field
    rw [Nat.pow_add]
    change 2^43 * _ = _
    rw [show (2:Nat)^43=2^42*2 by decide]
    ac_rfl
  rw [eq]
  change leading m * (d*(2*s)) ≤ 2*(A*(m*s)) ∧ 2*(A*(m*s)) < (leading m+1)*(d*(2*s))
  rw [show 2*(A*(m*s))=m*A*(2*s) by ac_rfl, ← Nat.mul_assoc,← Nat.mul_assoc _ d]
  exact ⟨Nat.mul_le_mul_right _ u, Nat.mul_lt_mul_of_pos_right v (Nat.mul_pos (by decide) hs)⟩

private theorem adjacent {i d z : Nat} (hd : 0 < d) (hi : i+1 < binary32.inf)
    (l : 2*(d*value N i) ≤ 2*z) (u : 2*z < 2*(d*value N (i+1))) :
    i ≤ round binary32 d z ∧ round binary32 d z ≤ i+1 := by
  have cut := (round_correct binary32 hd z).2
  constructor
  · by_cases h : i=0
    · simp [h]
    have inc : d*value N (i-1) < d*value N i :=
      scaled_increasing binary32 hd (by omega : i-1 < i)
    have lt : i-1 < round binary32 d z := by
      refine (cut (i-1) (by omega)).mpr (Or.inl ?_)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
      change d*value N (i-1) + d*value N i < 2*z
      omega
    omega
  · apply Nat.le_of_not_gt
    intro h
    have r : Above (d*value N (i+1)) (d*value N (i+1+1)) _ z :=
      (cut (i+1) hi).mp h
    have inc : d*value N (i+1) < d*value N (i+1+1) :=
      scaled_increasing binary32 hd (Nat.lt_succ_self (i+1))
    unfold Above at r
    omega

/-- The 32-bit algorithm, including the guard-bit increment, computes
the rounded fixed-point product. No second rounding at a binade carry. -/
theorem correct {c : Nat} (hc : c < limit) : code c = result c dyadic := by
  let a := leading (sig c)
  let q := a/2
  let d := dyadic.d
  let z := dyadic.n * value N c
  let v := d * 2^field c
  let i := field c * N + q
  have hd : 0 < d := by unfold d; decide
  have hv : 0 < v := Nat.mul_pos hd (Nat.pow_pos (by decide))
  obtain ⟨e,b,r⟩ := bounds (Nat.lt_trans hc (by decide))
  have hi : i+1 < binary32.inf := by
    change q < 2*N at b
    unfold N at b
    unfold i N
    change _ < 0x7f800000
    omega
  obtain ⟨v0,s0⟩ := binade b r
  have h0 : d * value N i = q * v := by
    unfold i q a v
    rw [v0]; ac_rfl
  have h1 : d * value N (i+1) = q*v+v := by
    rw [step (by decide : 0 < N), Nat.mul_add, h0]
    exact congrArg (fun t => q*v+d*t) s0
  have l : a*v ≤ 2*z := (location c).1
  have u : 2*z < (a+1)*v := (location c).2
  have parts : a = 2*q ∨ a = 2*q+1 := by unfold q; omega
  have near : i ≤ round binary32 d z ∧ round binary32 d z ≤ i+1 := by
    apply adjacent hd hi
    · rw [h0]
      exact Nat.le_trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right v (by omega)) l
    · rw [h1]
      apply Nat.lt_of_lt_of_le u
      rw [← Nat.succ_mul,← Nat.mul_assoc 2 q.succ v]
      exact Nat.mul_le_mul_right v (by omega)
  have test : i < round binary32 d z ↔ Above (q*v) (q*v+v) i z := by
    have eq : i < round binary32 d z ↔ Above (d*value N i) (d*value N (i+1)) i z :=
      (round_correct binary32 hd z).2 i (Nat.lt_of_succ_lt hi)
    rw [h0,h1] at eq
    exact eq
  change field c*N + (a+1)/2 = round binary32 d z
  rcases parts with even|odd
  · rw [even,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at u
    have down : ¬i < round binary32 d z := by rw [test]; unfold Above; omega
    unfold i at *
    omega
  · have ne : q*v+(q*v+v) ≠ 2*z := by
      rw [← h1,← h0,← Nat.mul_add]
      exact off_midpoint hc i
    rw [odd,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at l
    have up : i < round binary32 d z := test.mpr (Or.inl (by omega))
    unfold i at *
    omega

/-- The significand calculation, guard-bit increment and final packing
do not wrap at 32 bits. -/
theorem fits {c : Nat} (hc : c < limit) :
    sig c < 16777216 ∧ field c ≤ 104 ∧ leading (sig c)+1 < 2^32 ∧
    code c < 2^32 := by
  have m : sig c < 16777216 := by unfold sig N; split <;> omega
  obtain ⟨b,r,_⟩ := bounds (Nat.lt_trans hc (by decide))
  unfold N at r
  unfold code N
  omega

theorem verified :
    ∃ k, ∀ j ≥ k, ∀ c < limit, ∀ n,
      code c = result c (coefficient (ExpExpr.eval j Gaussian.pi) (argument c) n) := by
  obtain ⟨k,h⟩ := all_smaller
  exact ⟨k,fun j hj c hc n => (correct hc).trans (h j hj c hc n).symm⟩

end AsIf.TinySinPi.Word
