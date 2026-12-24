import AsIf.Machine.Math64.HyperWays

/-!
The ways through each of `as_if_expm1_cr`, `as_if_cosh_cr`, `as_if_sinh_cr` and `as_if_tanh_cr`.
`NAME_eq` states the source as a choice of ways, and there is one theorem for each way, for both
machines. The finite pairs of `cosh`, `sinh` and `tanh` need the error bounds of the formal proof:
these theorems take `Places`.
-/

namespace AsIf.Machine.Math64

open AsIf.Machine.Sym AsIf.Math64 Range Places

namespace HyperWays

open ExpWays Hyper

variable {x : W64}

/-- An infinity as it is, and a NaN for a NaN, above the range of a function. -/
def large (x v : W64) : W64 := cond (BitVec.ult (mag x) 0x7ff0000000000001#64) v (dadd x x)

theorem large_eq (x v : W64) : (cond (BitVec.ult 0x7ff0000000000000#64 (mag x)) (some (dadd x x))
    (some v)) = some (large x v) := by
  unfold large
  rw [ult_next _ _ (by decide), cond_not]
  cases BitVec.ult (mag x) _ <;> rfl

/-- The two results as two ways. -/
theorem large_way {v w r : W64} (h : large x v = r) (e : w = v) :
    if* BitVec.ult (mag x) 0x7ff0000000000001#64 then w = r else dadd x x = r := by
  subst h e
  unfold large
  exact ⟨fun a => by rw [a]; rfl, fun a => by rw [a]; rfl⟩

/-! ### `as_if_expm1_cr` -/

theorem expm1_eq (n : Nat) (x : W64) : as_if_expm1_cr n x =
    cond (BitVec.ult (mag x) 0x3c90000000000000#64) (some x)
      (cond (dle 0xc043800000000000#64 x && dle x 0x40862e42fefa39ef#64)
        (finish (bit (BitVec.slt x 0#64)) (top x) (mag x) (asif_m64_expm1_guess x) n)
        (some (outside x 0xbff0000000000000#64))) := by
  have k : cond (top x == 0#64) 0#32 1#32 = bit (BitVec.slt x 0#64) := by
    rw [sign_zero]
    cases BitVec.slt x 0#64 <;> rfl
  rw [← finish_eq, ← outside_eq, ← k]
  unfold as_if_expm1_cr
  dsimp only
  rw [show dneg 0x4043800000000000#64 = 0xc043800000000000#64 from by decide +kernel, minus_one,
    cond_not]
  rfl

theorem expm1_mono (x : W64) : Mono (as_if_expm1_cr · x) := by
  simp only [expm1_eq]
  exact Mono.cond (Mono.some _) (Mono.cond (finish_mono ..) (Mono.some _))

theorem expm1_small (a : BitVec.ult (mag x) 0x3c90000000000000#64 = true) :
    x = limit (as_if_expm1_cr · x) :=
  (limit_some fun n => by rw [expm1_eq, a, Bool.cond_true]).symm

theorem expm1_out (a : BitVec.ult (mag x) 0x3c90000000000000#64 = false)
    (b : (dle 0xc043800000000000#64 x && dle x 0x40862e42fefa39ef#64) = false) :
    outside x 0xbff0000000000000#64 = limit (as_if_expm1_cr · x) :=
  (limit_some fun n => by rw [expm1_eq, a, b, Bool.cond_false, Bool.cond_false]).symm

theorem expm1_way (h : Ends (as_if_expm1_cr · x))
    (a : BitVec.ult (mag x) 0x3c90000000000000#64 = false)
    (b : (dle 0xc043800000000000#64 x && dle x 0x40862e42fefa39ef#64) = true) :
    In x (.num (-0x4043800000000000) 0x40862e42fefa39ef) ∧
      if* (asif_m64_expm1_guess x).sure == 0#32 then
        (Ends fun n => asif_m64_hyper_near n (bit (BitVec.slt x 0#64)) (mag x)
            (asif_m64_expm1_guess x).c) ∧
          (limit fun n => asif_m64_hyper_near n (bit (BitVec.slt x 0#64)) (mag x)
            (asif_m64_expm1_guess x).c) ||| top x = limit (as_if_expm1_cr · x)
        else (asif_m64_expm1_guess x).c ||| top x = limit (as_if_expm1_cr · x) := by
  obtain ⟨b0, b1⟩ := (Bool.and_eq_true _ _).mp b
  obtain ⟨-, n, l⟩ := dle_key.mp b0
  obtain ⟨-, -, u⟩ := dle_key.mp b1
  refine ⟨.of_key n ?_ ?_, finish_way h fun n => ?_⟩
  · rw [show key 0xc043800000000000#64 = -0x4043800000000000 from by decide +kernel] at l
    exact l
  · rw [show key 0x40862e42fefa39ef#64 = 0x40862e42fefa39ef from by decide +kernel] at u
    exact u
  · rw [expm1_eq, a, b, Bool.cond_false, Bool.cond_true]

/-! ### `as_if_cosh_cr` -/

theorem cosh_eq (n : Nat) (x : W64) : as_if_cosh_cr n x =
    cond (BitVec.ult (mag x) 0x3e40000000000000#64) (some 0x3ff0000000000000#64)
      (cond (BitVec.ult (mag x) 0x408633ce8fb9f87e#64)
        (cond (dlt (mag x) 0x4044000000000000#64)
          (finish 3#32 0#64 (mag x) (asif_m64_dd_near (asif_m64_cosh_dd (mag x)) 69#32) n)
          (finish 3#32 0#64 (mag x) (asif_m64_exp_far (mag x) 1#32) n))
        (some (large x 0x7ff0000000000000#64))) := by
  rw [← large_eq, ← finish_eq, ← finish_eq]
  unfold as_if_cosh_cr
  dsimp only
  rw [ult_next _ _ (by decide), cond_not]
  simp only [BitVec.zero_or]
  cases dlt (mag x) 0x4044000000000000#64 <;> rfl

theorem cosh_mono (x : W64) : Mono (as_if_cosh_cr · x) := by
  simp only [cosh_eq]
  exact Mono.cond (Mono.some _) (Mono.cond (Mono.cond (finish_mono ..) (finish_mono ..))
    (Mono.some _))

theorem cosh_small (a : BitVec.ult (mag x) 0x3e40000000000000#64 = true) :
    0x3ff0000000000000#64 = limit (as_if_cosh_cr · x) :=
  (limit_some fun n => by rw [cosh_eq, a, Bool.cond_true]).symm

theorem cosh_large (a : BitVec.ult (mag x) 0x3e40000000000000#64 = false)
    (b : BitVec.ult (mag x) 0x408633ce8fb9f87e#64 = false) :
    large x 0x7ff0000000000000#64 = limit (as_if_cosh_cr · x) :=
  (limit_some fun n => by rw [cosh_eq, a, b, Bool.cond_false, Bool.cond_false]).symm

/-- The range that `cosh` and `sinh` share. -/
theorem mag_746 (b : BitVec.ult (mag x) 0x408633ce8fb9f87e#64 = true) :
    In (mag x) (within 0x4087500000000000) := by
  have b : (mag x).toNat < 0x408633ce8fb9f87e := of_decide_eq_true b
  exact mag_range (by omega) (by decide)

theorem cosh_far (h : Ends (as_if_cosh_cr · x))
    (a : BitVec.ult (mag x) 0x3e40000000000000#64 = false)
    (b : BitVec.ult (mag x) 0x408633ce8fb9f87e#64 = true)
    (c : dlt (mag x) 0x4044000000000000#64 = false) :
    In (mag x) (within 0x4087500000000000) ∧
      if* (asif_m64_exp_far (mag x) 1#32).sure == 0#32 then
        (Ends fun n => asif_m64_hyper_near n 3#32 (mag x) (asif_m64_exp_far (mag x) 1#32).c) ∧
          (limit fun n => asif_m64_hyper_near n 3#32 (mag x) (asif_m64_exp_far (mag x) 1#32).c) =
            limit (as_if_cosh_cr · x)
        else (asif_m64_exp_far (mag x) 1#32).c = limit (as_if_cosh_cr · x) :=
  ⟨mag_746 b, finish_plain h fun n => by
    rw [cosh_eq, a, b, c, Bool.cond_false, Bool.cond_true, Bool.cond_false]⟩

theorem cosh_near (pl : Places) (h : Ends (as_if_cosh_cr · x))
    (a : BitVec.ult (mag x) 0x3e40000000000000#64 = false)
    (b : BitVec.ult (mag x) 0x408633ce8fb9f87e#64 = true)
    (c : dlt (mag x) 0x4044000000000000#64 = true) :
    let p := asif_m64_cosh_dd (mag x)
    let r := asif_m64_dd_near ⟨p.hi, p.lo⟩ 69#32
    In (mag x) (within 0x4087500000000000) ∧ (Float64.finite p.hi ∧ Float64.finite p.lo) ∧
      if* r.sure == 0#32 then
        (Ends fun n => asif_m64_hyper_near n 3#32 (mag x) r.c) ∧
          (limit fun n => asif_m64_hyper_near n 3#32 (mag x) r.c) = limit (as_if_cosh_cr · x)
        else r.c = limit (as_if_cosh_cr · x) := by
  have p := pl.cosh (mag x) (ult_false a) (below (mag_lt x) c (by decide))
  exact ⟨mag_746 b, ⟨p.hi, p.lo⟩, finish_plain h fun n => by
    rw [cosh_eq, a, b, c, Bool.cond_false, Bool.cond_true, Bool.cond_true]⟩

/-! ### `as_if_sinh_cr` -/

theorem sinh_eq (n : Nat) (x : W64) : as_if_sinh_cr n x =
    cond (BitVec.ult (mag x) 0x3e50000000000000#64) (some x)
      (cond (BitVec.ult (mag x) 0x408633ce8fb9f87e#64)
        (cond (dlt (mag x) 0x4044000000000000#64)
          (finish 2#32 (top x) (mag x) (asif_m64_dd_near (asif_m64_sinh_dd (mag x)) 65#32) n)
          (finish 2#32 (top x) (mag x) (asif_m64_exp_far (mag x) 1#32) n))
        (some (large x (top x ||| 0x7ff0000000000000#64)))) := by
  rw [← large_eq, ← finish_eq, ← finish_eq]
  unfold as_if_sinh_cr
  dsimp only
  rw [ult_next _ _ (by decide), cond_not]
  cases dlt (mag x) 0x4044000000000000#64 <;> rfl

theorem sinh_mono (x : W64) : Mono (as_if_sinh_cr · x) := by
  simp only [sinh_eq]
  exact Mono.cond (Mono.some _) (Mono.cond (Mono.cond (finish_mono ..) (finish_mono ..))
    (Mono.some _))

theorem sinh_small (a : BitVec.ult (mag x) 0x3e50000000000000#64 = true) :
    x = limit (as_if_sinh_cr · x) :=
  (limit_some fun n => by rw [sinh_eq, a, Bool.cond_true]).symm

theorem sinh_large (a : BitVec.ult (mag x) 0x3e50000000000000#64 = false)
    (b : BitVec.ult (mag x) 0x408633ce8fb9f87e#64 = false) :
    large x (top x ||| 0x7ff0000000000000#64) = limit (as_if_sinh_cr · x) :=
  (limit_some fun n => by rw [sinh_eq, a, b, Bool.cond_false, Bool.cond_false]).symm

theorem sinh_far {s : W64} (h : Ends (as_if_sinh_cr · x)) (hs : s = top x)
    (a : BitVec.ult (mag x) 0x3e50000000000000#64 = false)
    (b : BitVec.ult (mag x) 0x408633ce8fb9f87e#64 = true)
    (c : dlt (mag x) 0x4044000000000000#64 = false) :
    In (mag x) (within 0x4087500000000000) ∧
      if* (asif_m64_exp_far (mag x) 1#32).sure == 0#32 then
        (Ends fun n => asif_m64_hyper_near n 2#32 (mag x) (asif_m64_exp_far (mag x) 1#32).c) ∧
          (limit fun n => asif_m64_hyper_near n 2#32 (mag x) (asif_m64_exp_far (mag x) 1#32).c)
            ||| s = limit (as_if_sinh_cr · x)
        else (asif_m64_exp_far (mag x) 1#32).c ||| s = limit (as_if_sinh_cr · x) :=
  hs ▸ ⟨mag_746 b, finish_way h fun n => by
    rw [sinh_eq, a, b, c, Bool.cond_false, Bool.cond_true, Bool.cond_false]⟩

theorem sinh_near {s : W64} (pl : Places) (h : Ends (as_if_sinh_cr · x)) (hs : s = top x)
    (a : BitVec.ult (mag x) 0x3e50000000000000#64 = false)
    (b : BitVec.ult (mag x) 0x408633ce8fb9f87e#64 = true)
    (c : dlt (mag x) 0x4044000000000000#64 = true) :
    let p := asif_m64_sinh_dd (mag x)
    let r := asif_m64_dd_near ⟨p.hi, p.lo⟩ 65#32
    In (mag x) (within 0x4087500000000000) ∧ (Float64.finite p.hi ∧ Float64.finite p.lo) ∧
      if* r.sure == 0#32 then
        (Ends fun n => asif_m64_hyper_near n 2#32 (mag x) r.c) ∧
          (limit fun n => asif_m64_hyper_near n 2#32 (mag x) r.c) ||| s =
            limit (as_if_sinh_cr · x)
        else r.c ||| s = limit (as_if_sinh_cr · x) := by
  subst hs
  have p := pl.sinh (mag x) (ult_false a) (below (mag_lt x) c (by decide))
  exact ⟨mag_746 b, ⟨p.hi, p.lo⟩, finish_way h fun n => by
    rw [sinh_eq, a, b, c, Bool.cond_false, Bool.cond_true, Bool.cond_true]⟩

/-! ### `as_if_tanh_cr` -/

theorem tanh_eq (n : Nat) (x : W64) : as_if_tanh_cr n x =
    cond (BitVec.ult (mag x) 0x3e40000000000000#64) (some x)
      (cond (dlt (mag x) 0x4034000000000000#64)
        (finish 4#32 (top x) (mag x) (asif_m64_dd_near (asif_m64_tanh_dd (mag x)) 65#32) n)
        (some (large x (top x ||| 0x3ff0000000000000#64)))) := by
  rw [← large_eq, ← finish_eq]
  unfold as_if_tanh_cr
  dsimp only
  rw [cond_not]
  rfl

theorem tanh_mono (x : W64) : Mono (as_if_tanh_cr · x) := by
  simp only [tanh_eq]
  exact Mono.cond (Mono.some _) (Mono.cond (finish_mono ..) (Mono.some _))

theorem tanh_small (a : BitVec.ult (mag x) 0x3e40000000000000#64 = true) :
    x = limit (as_if_tanh_cr · x) :=
  (limit_some fun n => by rw [tanh_eq, a, Bool.cond_true]).symm

theorem tanh_large (a : BitVec.ult (mag x) 0x3e40000000000000#64 = false)
    (b : dlt (mag x) 0x4034000000000000#64 = false) :
    large x (top x ||| 0x3ff0000000000000#64) = limit (as_if_tanh_cr · x) :=
  (limit_some fun n => by rw [tanh_eq, a, b, Bool.cond_false, Bool.cond_false]).symm

theorem tanh_near {s : W64} (pl : Places) (h : Ends (as_if_tanh_cr · x)) (hs : s = top x)
    (a : BitVec.ult (mag x) 0x3e40000000000000#64 = false)
    (b : dlt (mag x) 0x4034000000000000#64 = true) :
    let p := asif_m64_tanh_dd (mag x)
    let r := asif_m64_dd_near ⟨p.hi, p.lo⟩ 65#32
    In (mag x) (within 0x4077500000000000) ∧ (Float64.finite p.hi ∧ Float64.finite p.lo) ∧
      if* r.sure == 0#32 then
        (Ends fun n => asif_m64_hyper_near n 4#32 (mag x) r.c) ∧
          (limit fun n => asif_m64_hyper_near n 4#32 (mag x) r.c) ||| s =
            limit (as_if_tanh_cr · x)
        else r.c ||| s = limit (as_if_tanh_cr · x) := by
  subst hs
  have l := below (mag_lt x) b (by decide)
  have p := pl.tanh (mag x) (ult_false a) l
  have l : (mag x).toNat < 0x4034000000000000 := l
  exact ⟨mag_range (by omega) (by decide), ⟨p.hi, p.lo⟩, finish_way h fun n => by
    rw [tanh_eq, a, b, Bool.cond_false, Bool.cond_true]⟩

end HyperWays

/-! More steps do not change a result: the form that `real/AsIfReal/Machine` takes. -/

theorem expm1_mono (x : W64) : Mono (as_if_expm1_cr · x) := HyperWays.expm1_mono x
theorem cosh_mono (x : W64) : Mono (as_if_cosh_cr · x) := HyperWays.cosh_mono x
theorem sinh_mono (x : W64) : Mono (as_if_sinh_cr · x) := HyperWays.sinh_mono x
theorem tanh_mono (x : W64) : Mono (as_if_tanh_cr · x) := HyperWays.tanh_mono x

end AsIf.Machine.Math64
