import AsIf.Optimizations.BFOne.Index

/-!
The exact finite-input census: count ordered raw word triples, with
both zero signs distinct. The result concerns gradual rounding at both
steps, independent of any flushing instruction on a particular CPU.
-/

namespace AsIf.BFOne.Census
open Grid AsIf.Dyadic HasSize
variable {g : Format} {via : Odd.Extension .bfloat16 g} {d : Nat}

abbrev Triple := Nat × Nat × Nat

def finite (x : Nat) := x < 65536 ∧ x%32768 < 0x7f80
def domain (r : Triple) := finite r.1 ∧ finite r.2.1 ∧ finite r.2.2
def errorAt (via : Odd.Extension .bfloat16 g) (r : Triple) :=
  domain r ∧ wrongAt via r.1 r.2.1 r.2.2
abbrev error := errorAt Odd.bfloat

abbrev pack := Format.bfloat16.pack

private theorem packed {m : Nat} (h : m < 0x7f80) (s : Bool) : finite (pack s m) := by
  cases s <;> simp only [pack, Format.pack, finite, Bool.false_eq_true,
    ↓reduceIte, show Format.bfloat16.sign = 32768 by rfl] <;> omega

theorem unpack {x : Nat} (h : finite x) : ∃ s m, m < 0x7f80 ∧ x = pack s m := by
  obtain ⟨s,m,b,eq⟩ := Format.words (f := .bfloat16) h.1
  have small : x%Format.bfloat16.sign < 0x7f80 := h.2
  rw [eq, (Format.packed s b).1] at small
  exact ⟨s,m,small,eq⟩

private theorem unpack_eq {s t : Bool} {x y : Nat} (hx : x < 0x7f80) (hy : y < 0x7f80)
    (h : pack s x = pack t y) : s = t ∧ x = y := by
  cases s <;> cases t <;> simp [pack, Format.pack, Format.bfloat16] at * <;> omega

private theorem valid_iff (d i j w e m : Nat) (s t : Bool) :
    validAt d (i,j,w,e,m,s,t) ↔ i < 128 ∧ j < 128 ∧
      256 < odd i * odd j ∧ odd i * odd j ≤ 511 ∧ 149+d ≤ w ∧ w < 386 ∧
      e ≤ w ∧ e ≤ cap i ∧ w-e ≤ cap j ∧ 0 < m ∧ m ≤ choices (w-d) := by
  simp only [validAt, factors, factorOK, splitOK, addOK, Nat.zero_le, true_and, and_true]
  constructor
  · rintro ⟨hw,bw,hi,lo,lt,low,up,hm,bm⟩
    obtain ⟨hj,l,u⟩ := (range i j).mp ⟨lo,lt⟩
    exact ⟨hi,hj,l,u,hw,bw,by omega,by omega,by omega,hm,by omega⟩
  · rintro ⟨hi,hj,l,u,hw,bw,he,ci,cj,hm,bm⟩
    obtain ⟨lo,lt⟩ := (range i j).mpr ⟨hj,l,u⟩
    exact ⟨hw,bw,hi,lo,lt,by omega,by omega,hm,by omega⟩

def frac (i j : Nat) := odd i * odd j / 2

private theorem odd_mul (i j : Nat) : odd i * odd j = odd (frac i j) := by
  have h : (odd i * odd j)%2 = 1 := by
    rw [Nat.mul_mod, show odd i % 2 = 1 by unfold odd; omega,
      show odd j % 2 = 1 by unfold odd; omega]
  unfold frac odd at *; omega

private theorem parity (a : Nat) : a % 2 = mant 128 a % 2 := by
  unfold mant; split <;> omega

private theorem signs (s t u b : Bool) : ((s ^^ t) ^^ u) = b ↔ ((s ^^ t) ^^ b) = u := by
  cases s <;> cases t <;> cases u <;> cases b <;> decide

def words : Key → Triple
  | (i,j,w,e,m,s,t) => (pack s (index i e), pack t (index j (w-e)),
                        pack ((s ^^ t) ^^ decide (frac i j % 2 = 1)) m)

private theorem valid_error (wide : Precision.Width via (16+d)) (r : Key) (h : validAt d r) :
    errorAt via (words r) := by
  obtain ⟨i,j,w,e,m,s,t⟩ := r
  obtain ⟨hi,hj,lo,up,hw,bw,he,ci,cj,hm,bm⟩ := (valid_iff ..).mp h
  have a := index_lt hi ci
  have b := index_lt hj cj
  have c := Nat.lt_of_le_of_lt bm (choices_lt (by omega))
  let k := 128*(w-132) + frac i j
  have mk : mant 128 k = frac i j := by
    unfold mant k frac
    split <;> omega
  have sk : w = 132 + shift 128 k := by unfold shift k frac; omega
  refine ⟨⟨packed a _, packed b _, packed c _⟩, (mismatchAt wide _ _ _ a b c).mpr
    ⟨k, by unfold k frac; omega, ?_, hm, (choices_iff hw sk _).mpr bm, ?_⟩⟩
  · rw [mid_eq, mk, ← sk, index_eq hi, index_eq hj, Nat.mul_mul_mul_comm, odd_mul,
      ← Nat.pow_add, Nat.add_sub_of_le he]
  · rw [parity k, mk, signs]

private theorem from_error (wide : Precision.Width via (16+d)) (r : Triple)
    (h : errorAt via r) : ∃ k, validAt d k ∧ words k = r := by
  obtain ⟨a,b,c⟩ := r
  change (finite a ∧ finite b ∧ finite c) ∧ wrongAt via a b c at h
  obtain ⟨⟨ha,hb,hd⟩,bad⟩ := h
  obtain ⟨s,x,hx,rfl⟩ := unpack ha
  obtain ⟨t,y,hy,rfl⟩ := unpack hb
  obtain ⟨u,m,hc,rfl⟩ := unpack hd
  obtain ⟨k,hk,prod,hm,tiny,sign⟩ := (mismatchAt wide _ _ _ hx hy hc).mp bad
  have l := minimum hm tiny
  have p : 0 < value 128 x * value 128 y := by
    rw [prod, BFOne.mid]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  have xp : 0 < x := pos.mp (Nat.pos_of_ne_zero fun z => by simp [z] at p)
  have yp : 0 < y := pos.mp (Nat.pos_of_ne_zero fun z => by simp [z] at p)
  obtain ⟨i,e,hi,ci,ix⟩ := recover xp hx
  obtain ⟨j,f,hj,cj,jy⟩ := recover yp hy
  rw [ix, jy, Nat.mul_mul_mul_comm, ← Nat.pow_add, odd_mul, mid_eq] at prod
  obtain ⟨fracEq,sum⟩ := unique prod
  have b : 128 ≤ mant 128 k := by
    unfold shift at l; unfold mant; split <;> omega
  have ub := mant_bound k
  have size : e+f < 386 := by unfold shift at sum; omega
  have bound := (choices_iff (w := e+f) (d := d) (by omega) sum m).mp tiny
  have mag : odd i * odd j = 2 * frac i j + 1 := odd_mul i j
  refine ⟨(i,j,e+f,e,m,s,t), (valid_iff ..).mpr (by omega), ?_⟩
  have xeq : index i e = x := inj ((index_eq hi _).trans ix.symm)
  have yeq : index j f = y := inj ((index_eq hj _).trans jy.symm)
  rw [parity k, ← fracEq, signs] at sign
  rw [words, Nat.add_sub_cancel_left, xeq, yeq, sign]

private theorem equal_keys (r : Key) (h : validAt d r) (r' : Key) (h' : validAt d r')
    (eq : words r = words r') : r = r' := by
  obtain ⟨i,j,w,e,m,s,t⟩ := r
  obtain ⟨a,b,z,f,n,u,v⟩ := r'
  obtain ⟨hi,hj,_,_,_,bw,he,ci,cj,_,bm⟩ := (valid_iff ..).mp h
  obtain ⟨ha,hb,_,_,_,bz,hf,ca,cb,_,bn⟩ := (valid_iff ..).mp h'
  simp only [words, Prod.mk.injEq] at eq
  obtain ⟨rfl,x⟩ := unpack_eq (index_lt hi ci) (index_lt ha ca) eq.1
  obtain ⟨rfl,y⟩ := unpack_eq (index_lt hj cj) (index_lt hb cb) eq.2.1
  obtain ⟨_,rfl⟩ := unpack_eq (Nat.lt_of_le_of_lt bm (choices_lt (by omega)))
    (Nat.lt_of_le_of_lt bn (choices_lt (by omega))) eq.2.2
  have x' := congrArg (value 128) x
  have y' := congrArg (value 128) y
  rw [index_eq hi, index_eq ha] at x'
  rw [index_eq hj, index_eq hb] at y'
  obtain ⟨rfl,rfl⟩ := unique x'
  obtain ⟨rfl,tot⟩ := unique y'
  rw [show w = z by omega]

/-- Exact number of ordered triples of finite BF16 words whose result
changes with an intermediate gradually rounded FMA at 24+d bits. -/
theorem errorsAt (wide : Precision.Width via (16+d)) : HasSize (errorAt via) (count d) := by
  apply (sizeAt d).image words equal_keys
  intro r
  constructor
  · rintro ⟨k,h,rfl⟩; exact valid_error wide k h
  · exact from_error wide r

set_option maxRecDepth 4096 in
theorem errors : HasSize error 732836715056 := by
  rw [← show count 0 = 732836715056 by decide +kernel]
  exact errorsAt (via := Odd.bfloat) ⟨rfl, Nat.le_refl _⟩

theorem empty {d : Nat} (big : 237 ≤ d) : count d = 0 := by
  rw [count, Nat.sub_eq_zero_of_le (by omega : 386 ≤ 149+d), total]

/-- Each additional bit through precision 261 eliminates some errors.
One lost family has odd factors 3 and 87, the least nonzero addend,
and exponent sum at the old lower bound. -/
theorem strict {d : Nat} (lo : d < 237) : count (d+1) < count d := by
  apply (sizeAt (d+1)).proper (sizeAt d)
  · rintro ⟨i,j,w,e,m,s,t⟩ h
    obtain ⟨hi,hj,a,b,hw,bw,he,ci,cj,hm,bm⟩ := (valid_iff ..).mp h
    refine (valid_iff ..).mpr ⟨hi,hj,a,b,by omega,bw,he,ci,cj,hm,Nat.le_trans bm ?_⟩
    apply Nat.le_of_not_gt
    intro rev
    have e := increasing (n := 128) (by decide) rev
    rw [choices_eq (by omega), choices_eq (by omega)] at e
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp e
    omega
  · refine ⟨(1,43,149+d,149,1,false,false), (valid_iff ..).mpr ?_, ?_⟩
    · rw [Nat.add_sub_cancel]
      exact ⟨by decide,by decide,by decide,by decide,by omega,by omega,by omega,
        by decide,by change 149+d-149 ≤ 254; omega,by decide,by decide⟩
    · intro h
      have := (valid_iff ..).mp h
      omega

private def raw (i : Nat) := if i < 32640 then i else i+128

private theorem raw_iff (x : Nat) : (∃ i, i < 65280 ∧ raw i = x) ↔ finite x := by
  unfold raw finite
  constructor
  · rintro ⟨i,b,rfl⟩; split <;> omega
  · intro h
    by_cases lo : x < 32768
    · exact ⟨x, by omega, ite_eq_left (by omega)⟩
    · exact ⟨x-128, by omega, by split <;> omega⟩

private theorem raw_inj {a b : Nat} (h : raw a = raw b) : a = b := by
  unfold raw at h; split at h <;> split at h <;> omega

private theorem raw_size : HasSize (fun i : Nat => i < 65280) 65280 :=
  ⟨List.range _, List.nodup_range, List.length_range, fun _ => List.mem_range⟩

/-- The denominator counts both signed zeros in each operand. -/
theorem triples : HasSize domain 278189309952000 := by
  have pair := fibers 0 65280 (fun _ j => j < 65280) (fun _ => 65280) (fun _ _ _ => raw_size)
  rw [total_const] at pair
  have all := fibers 0 65280 (fun _ (r : Nat × Nat) => 0 ≤ r.1 ∧ r.1 < 65280 ∧ r.2 < 65280)
    (fun _ => 65280 * 65280) (fun _ _ _ => pair)
  rw [total_const] at all
  refine all.image (fun r => (raw r.1, raw r.2.1, raw r.2.2)) ?_ ?_
  · rintro ⟨a,b,c⟩ _ ⟨x,y,z⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    exact ⟨raw_inj eq.1, raw_inj eq.2.1, raw_inj eq.2.2⟩
  · rintro ⟨a,b,c⟩
    simp only [domain, ← raw_iff]
    constructor
    · rintro ⟨⟨x,y,z⟩, ⟨_,hx,_,hy,hz⟩, eq⟩
      simp only [Prod.mk.injEq] at eq
      exact ⟨⟨x,hx,eq.1⟩,⟨y,hy,eq.2.1⟩,⟨z,hz,eq.2.2⟩⟩
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,⟨z,hz,rfl⟩⟩
      exact ⟨(x,y,z), ⟨Nat.zero_le _,hx,Nat.zero_le _,hy,hz⟩, rfl⟩

end AsIf.BFOne.Census
