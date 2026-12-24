import AsIf.Machine.Math64.PowerRound

/-!
The ways through `as_if_exp_cr`, `as_if_exp2_cr` and `as_if_exp10_cr`, in the terms of the machine
code: the values outside of the range, and the call of `power_round`. For each function `out` is
the first one, and `slow` states what `machine_goal` leaves at the calls, for any word `e` whose low
half is the converted number of steps.
-/

namespace AsIf.Machine.Math64.ExpWays

open AsIf.Machine.Sym AsIf.Math64 Range Places PowerRound

/-- An infinity above the range, `l` below, and a NaN for a NaN. -/
def outside (x l : W64) : W64 :=
  cond (dlt 0#64 x) 0x7ff0000000000000#64 (cond (dlt x 0#64) l (dadd x x))

/-- The mantissas of the three bases, as `simp` leaves the condition. -/
macro "base_ok" : tactic => `(tactic| first
  | exact .inl trivial
  | exact .inl rfl
  | exact .inr ⟨by decide, by decide⟩)

theorem outside_eq (x l : W64) : cond (dlt 0#64 x) (some 0x7ff0000000000000#64)
    (cond (dlt x 0#64) (some l) (some (dadd x x))) = some (outside x l) := by
  unfold outside
  cases dlt 0#64 x <;> cases dlt x 0#64 <;> rfl

/-- The tests of x86 for these values. -/
theorem outside_x86 {x l r : W64} (h : outside x l = r) :
    if* !dlt 0#64 x then (if* !dlt x 0#64 then dadd x x = r else l = r)
      else 0x7ff0000000000000#64 = r := by
  subst h
  unfold outside
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · rw [(Bool.not_eq_true' _).mp a, (Bool.not_eq_true' _).mp b]; rfl
  · rw [(Bool.not_eq_true' _).mp a, (Bool.not_eq_false' _).mp b]; rfl
  · rw [(Bool.not_eq_false' _).mp a]; rfl

/-- The tests of AArch64 for these values. -/
theorem outside_arm {x l r : W64} (h : outside x l = r) :
    if* dlt 0#64 x then 0x7ff0000000000000#64 = r
      else if* dlt x 0#64 then l = r else dadd x x = r := by
  subst h
  unfold outside
  refine ⟨fun a => ?_, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩
  · rw [a]; rfl
  · rw [a, b]; rfl
  · rw [a, b]; rfl

/-- A range from two comparisons with constants. -/
theorem within_of {x a b : W64} {k : Nat} (h0 : -(k : Int) ≤ key a) (h1 : key b ≤ k)
    (l : key a ≤ key x) (u : key x ≤ key b) (n : isNaN64 x = false) : In x (within k) :=
  .of_key n (by omega) (by omega)

/-- What `machine_goal` leaves at the calls of `exp_core` and `power_round` that end a function `g`,
from the facts about the source: `k` is the number of steps, `e` the converted one, and `B` the
condition on the base in the form that the goal has. -/
theorem finish {B : Prop} {g : Nat → Option W64} {a b e k x mb : W64} {eb : W} (h : Ends g)
    (he : lo e = d2i32 k) (ha : In a (within 0x40d0000000000000))
    (hb : In b (within 0x40d0000000000000)) (hm : B)
    (f : ∀ n, g n = asif_m64_power_round n (asif_m64_exp_core a b (d2i32 k &&& 127#32))
      ((d2i32 k).sshiftRight 7) x mb eb) :
    (lo (e &&& 127#64)).toNat < 128 ∧
      let x6 := (asif_m64_exp_core a b (lo (e &&& 127#64))).hi
      let x7 := (asif_m64_exp_core a b (lo (e &&& 127#64))).lo
      let w8 := (lo e).sshiftRight 7
      (Float64.finite x6 ∧ Float64.finite x7 ∧ -1073741824 ≤ w8.toInt ∧ w8.toInt < 1073741824 ∧
        B ∧ Ends fun n => asif_m64_power_round n ⟨x6, x7⟩ w8 x mb eb) ∧
      (limit fun n => asif_m64_power_round n ⟨x6, x7⟩ w8 x mb eb) = limit g := by
  have w : lo (e &&& 127#64) = d2i32 k &&& 127#32 := by
    rw [lo_and, he]; rfl
  dsimp only
  rw [w, he]
  have t : g = fun n => asif_m64_power_round n (asif_m64_exp_core a b (d2i32 k &&& 127#32))
      ((d2i32 k).sshiftRight 7) x mb eb := funext f
  have p : FiniteDD (asif_m64_exp_core a b (d2i32 k &&& 127#32)) :=
    (Places.exp_core _ ha hb).finite (by decide)
  obtain ⟨b0, b1⟩ := Defined.exp_shift (d2i32 k)
  exact ⟨Defined.exp_index _, ⟨p.hi, p.lo, by omega, by omega, hm, t ▸ h⟩, by rw [t]⟩

/-- A subtraction of a product, as the machine code makes it with the negated constant. -/
theorem sub_product (x k : W64) {a b : W64} (h : b = dneg a) :
    dsub x (dmul k a) = dadd x (dmul k b) := by
  rw [h, dmul_dneg_right, dadd_product_2]

/-! ### `as_if_exp_cr` -/

theorem exp_reduce (x k : W64) : asif_m64_fast_two_sum
    (dsub x (dmul k 0x3f762e42fefa0000#64)) (dmul k (dneg 0x3d0cf79abc9e3b3a#64)) =
    ⟨dadd (dmul k 0xbd0cf79abc9e3b3a#64) (dadd x (dmul k 0xbf762e42fefa0000#64)),
      dsub (dmul k 0xbd0cf79abc9e3b3a#64)
        (dsub (dadd (dmul k 0xbd0cf79abc9e3b3a#64) (dadd x (dmul k 0xbf762e42fefa0000#64)))
          (dadd x (dmul k 0xbf762e42fefa0000#64)))⟩ := by
  rw [sub_product x k (b := 0xbf762e42fefa0000#64) (by decide +kernel),
    show dneg 0x3d0cf79abc9e3b3a#64 = 0xbd0cf79abc9e3b3a#64 from by decide +kernel,
    dadd_comm (dmul k 0xbd0cf79abc9e3b3a#64)]
  rfl

section
variable {x e : W64}

theorem exp_eq (n : Nat) (x : W64) : as_if_exp_cr n x =
    cond (dlt 0xc087500000000000#64 x && dle x 0x40862e42fefa39ef#64)
      (let k := drint (dmul x 0x40671547652b82fe#64)
      let r := asif_m64_fast_two_sum (dsub x (dmul k 0x3f762e42fefa0000#64))
        (dmul k (dneg 0x3d0cf79abc9e3b3a#64))
      asif_m64_power_round n (asif_m64_exp_core r.hi r.lo (d2i32 k &&& 127#32))
        ((d2i32 k).sshiftRight 7) x 0#64 0#32)
      (some (outside x 0#64)) := by
  rw [← outside_eq]
  unfold as_if_exp_cr
  rw [cond_not]
  rfl

theorem exp_out (c : (dlt 0xc087500000000000#64 x && dle x 0x40862e42fefa39ef#64) = false) :
    outside x 0#64 = limit (as_if_exp_cr · x) :=
  (limit_some fun n => by rw [exp_eq, c, Bool.cond_false]).symm

theorem exp_range (c : (dlt 0xc087500000000000#64 x && dle x 0x40862e42fefa39ef#64) = true) :
    In x (within 0x4087500000000000) := by
  obtain ⟨c0, c1⟩ := (Bool.and_eq_true _ _).mp c
  obtain ⟨-, n, l⟩ := dlt_key.mp c0
  obtain ⟨-, -, u⟩ := dle_key.mp c1
  exact within_of (a := 0xc087500000000000#64) (b := 0x40862e42fefa39ef#64)
    (by decide +kernel) (by decide +kernel) (Int.le_of_lt l) u n

theorem exp_slow {B : Prop} (hm : B) (h : Ends (as_if_exp_cr · x))
    (c : (dlt 0xc087500000000000#64 x && dle x 0x40862e42fefa39ef#64) = true)
    (he : Cuts 32 (drint (dmul x 0x40671547652b82fe#64)) →
      lo e = d2i32 (drint (dmul x 0x40671547652b82fe#64))) :
    let x1 := drint (dmul x 0x40671547652b82fe#64)
    let x2 := dadd x (dmul x1 0xbf762e42fefa0000#64)
    let x3 := dadd (dmul x1 0xbd0cf79abc9e3b3a#64) x2
    let x4 := dsub (dmul x1 0xbd0cf79abc9e3b3a#64) (dsub x3 x2)
    let x5 := e &&& 127#64
    (lo x5).toNat < 128 ∧
      let x6 := (asif_m64_exp_core x3 x4 (lo x5)).hi
      let x7 := (asif_m64_exp_core x3 x4 (lo x5)).lo
      let w8 := (lo e).sshiftRight 7
      (Float64.finite x6 ∧ Float64.finite x7 ∧ -1073741824 ≤ w8.toInt ∧ w8.toInt < 1073741824 ∧
        B ∧ Ends fun n => asif_m64_power_round n ⟨x6, x7⟩ w8 x 0#64 0#32) ∧
      (limit fun n => asif_m64_power_round n ⟨x6, x7⟩ w8 x 0#64 0#32) =
        limit (as_if_exp_cr · x) := by
  obtain ⟨t, b⟩ := exp_steps (exp_range c)
  rw [exp_reduce] at b
  refine finish h (he t) b.hi b.lo hm fun n => ?_
  rw [exp_eq, c, Bool.cond_true]
  dsimp only
  rw [exp_reduce]

/-! ### `as_if_exp2_cr` -/

theorem exp2_eq (n : Nat) (x : W64) : as_if_exp2_cr n x =
    cond (dlt 0xc090cc0000000000#64 x && dlt x 0x4090000000000000#64)
      (let k := drint (dmul x 0x4060000000000000#64)
      let r := dsub x (dmul k 0x3f80000000000000#64)
      let rh := dmul r 0x3fe62e42fefa39ef#64
      asif_m64_power_round n (asif_m64_exp_core rh
        (dadd (dfma r 0x3fe62e42fefa39ef#64 (dneg rh)) (dmul r 0x3c7abc9e3b39803f#64))
        (d2i32 k &&& 127#32)) ((d2i32 k).sshiftRight 7) x 0x200000000000000#64 1#32)
      (some (outside x 0#64)) := by
  rw [← outside_eq]
  unfold as_if_exp2_cr
  rw [cond_not]
  rfl

theorem exp2_out (c : (dlt 0xc090cc0000000000#64 x && dlt x 0x4090000000000000#64) = false) :
    outside x 0#64 = limit (as_if_exp2_cr · x) :=
  (limit_some fun n => by rw [exp2_eq, c, Bool.cond_false]).symm

theorem exp2_range (c : (dlt 0xc090cc0000000000#64 x && dlt x 0x4090000000000000#64) = true) :
    In x (within 0x4090cc0000000000) := by
  obtain ⟨c0, c1⟩ := (Bool.and_eq_true _ _).mp c
  obtain ⟨-, n, l⟩ := dlt_key.mp c0
  obtain ⟨-, -, u⟩ := dlt_key.mp c1
  exact within_of (a := 0xc090cc0000000000#64) (b := 0x4090000000000000#64)
    (by decide +kernel) (by decide +kernel) (Int.le_of_lt l) (Int.le_of_lt u) n

theorem exp2_slow {B : Prop} (hm : B) (h : Ends (as_if_exp2_cr · x))
    (c : (dlt 0xc090cc0000000000#64 x && dlt x 0x4090000000000000#64) = true)
    (he : Cuts 32 (drint (dmul x 0x4060000000000000#64)) →
      lo e = d2i32 (drint (dmul x 0x4060000000000000#64))) :
    let x1 := drint (dmul x 0x4060000000000000#64)
    let x2 := dadd x (dmul x1 0xbf80000000000000#64)
    let x3 := dadd (dmul x2 0x3c7abc9e3b39803f#64)
      (dfma x2 0x3fe62e42fefa39ef#64 (dneg (dmul x2 0x3fe62e42fefa39ef#64)))
    let x4 := e &&& 127#64
    (lo x4).toNat < 128 ∧
      let x5 := (asif_m64_exp_core (dmul x2 0x3fe62e42fefa39ef#64) x3 (lo x4)).hi
      let x6 := (asif_m64_exp_core (dmul x2 0x3fe62e42fefa39ef#64) x3 (lo x4)).lo
      let w7 := (lo e).sshiftRight 7
      (Float64.finite x5 ∧ Float64.finite x6 ∧ -1073741824 ≤ w7.toInt ∧ w7.toInt < 1073741824 ∧
        B ∧ Ends fun n => asif_m64_power_round n ⟨x5, x6⟩ w7 x 0x200000000000000#64 1#32) ∧
      (limit fun n => asif_m64_power_round n ⟨x5, x6⟩ w7 x 0x200000000000000#64 1#32) =
        limit (as_if_exp2_cr · x) := by
  have s (k : W64) := sub_product x k (a := 0x3f80000000000000#64) (b := 0xbf80000000000000#64)
    (by decide +kernel)
  obtain ⟨t, b⟩ := exp2_steps (exp2_range c)
  rw [s, dadd_comm (dfma _ _ _)] at b
  refine finish h (he t) b.hi b.lo hm fun n => ?_
  rw [exp2_eq, c, Bool.cond_true]
  dsimp only
  rw [s, dadd_comm (dfma _ _ _)]

/-! ### `as_if_exp10_cr` -/

/-- The rest of `x` after `k` steps. -/
def exp10Rest (x k : W64) : Sdd :=
  let d := dsub x (dmul k 0x3f63441350a00000#64)
  let a := asif_m64_two_prod d 0x40026bb1bbb55516#64
  asif_m64_fast_two_sum a.hi
    (dfma k 0x3d2348e4c44056f6#64 (dfma d (dneg 0x3caf48ad494ea3e9#64) a.lo))

theorem exp10_reduce (x k : W64) : exp10Rest x k =
    (let d := dadd x (dmul k 0xbf63441350a00000#64)
    let p := dmul d 0x40026bb1bbb55516#64
    let l := dfma k 0x3d2348e4c44056f6#64
      (dfma d 0xbcaf48ad494ea3e9#64 (dfma d 0x40026bb1bbb55516#64 (dneg p)))
    ⟨dadd p l, dsub l (dsub (dadd p l) p)⟩) := by
  unfold exp10Rest
  rw [sub_product x k (b := 0xbf63441350a00000#64) (by decide +kernel),
    show dneg 0x3caf48ad494ea3e9#64 = 0xbcaf48ad494ea3e9#64 from by decide +kernel]
  rfl

theorem exp10_eq (n : Nat) (x : W64) : as_if_exp10_cr n x =
    cond (dle x 0x40734413509f79fe#64 && dlt 0xc074400000000000#64 x)
      (cond (deq x 0x4037000000000000#64) (some 0x44b52d02c7e14af6#64)
        (let k := drint (dmul x 0x407a934f0979a371#64)
        let r := exp10Rest x k
        asif_m64_power_round n (asif_m64_exp_core r.hi r.lo (d2i32 k &&& 127#32))
          ((d2i32 k).sshiftRight 7) x 0x280000000000000#64 3#32))
      (some (outside x 0#64)) := by
  rw [← outside_eq]
  unfold as_if_exp10_cr
  rw [cond_not]
  rfl

theorem exp10_out (c : (dle x 0x40734413509f79fe#64 && dlt 0xc074400000000000#64 x) = false) :
    outside x 0#64 = limit (as_if_exp10_cr · x) :=
  (limit_some fun n => by rw [exp10_eq, c, Bool.cond_false]).symm

/-- The one argument with an exact table value. -/
theorem exp10_at (c : (dle x 0x40734413509f79fe#64 && dlt 0xc074400000000000#64 x) = true)
    (d : deq x 0x4037000000000000#64 = true) :
    0x44b52d02c7e14af6#64 = limit (as_if_exp10_cr · x) :=
  (limit_some fun n => by rw [exp10_eq, c, d, Bool.cond_true, Bool.cond_true]).symm

theorem exp10_range (c : (dle x 0x40734413509f79fe#64 && dlt 0xc074400000000000#64 x) = true) :
    In x (within 0x4074400000000000) := by
  obtain ⟨c1, c0⟩ := (Bool.and_eq_true _ _).mp c
  obtain ⟨-, n, l⟩ := dlt_key.mp c0
  obtain ⟨-, -, u⟩ := dle_key.mp c1
  exact within_of (a := 0xc074400000000000#64) (b := 0x40734413509f79fe#64)
    (by decide +kernel) (by decide +kernel) (Int.le_of_lt l) u n

theorem exp10_slow {B : Prop} (hm : B) (h : Ends (as_if_exp10_cr · x))
    (c : (dle x 0x40734413509f79fe#64 && dlt 0xc074400000000000#64 x) = true)
    (d : deq x 0x4037000000000000#64 = false)
    (he : Cuts 32 (drint (dmul x 0x407a934f0979a371#64)) →
      lo e = d2i32 (drint (dmul x 0x407a934f0979a371#64))) :
    let x1 := drint (dmul x 0x407a934f0979a371#64)
    let x2 := dadd x (dmul x1 0xbf63441350a00000#64)
    let x3 := dfma x1 0x3d2348e4c44056f6#64 (dfma x2 0xbcaf48ad494ea3e9#64
      (dfma x2 0x40026bb1bbb55516#64 (dneg (dmul x2 0x40026bb1bbb55516#64))))
    let x4 := dadd (dmul x2 0x40026bb1bbb55516#64) x3
    let x5 := dsub x3 (dsub x4 (dmul x2 0x40026bb1bbb55516#64))
    let x6 := e &&& 127#64
    (lo x6).toNat < 128 ∧
      let x7 := (asif_m64_exp_core x4 x5 (lo x6)).hi
      let x8 := (asif_m64_exp_core x4 x5 (lo x6)).lo
      let w9 := (lo e).sshiftRight 7
      (Float64.finite x7 ∧ Float64.finite x8 ∧ -1073741824 ≤ w9.toInt ∧ w9.toInt < 1073741824 ∧
        B ∧ Ends fun n => asif_m64_power_round n ⟨x7, x8⟩ w9 x 0x280000000000000#64 3#32) ∧
      (limit fun n => asif_m64_power_round n ⟨x7, x8⟩ w9 x 0x280000000000000#64 3#32) =
        limit (as_if_exp10_cr · x) := by
  obtain ⟨t, b⟩ := exp10_steps (exp10_range c)
  intro x1 x2 x3 x4 x5
  have b : Pair 0x40d0000000000000 (exp10Rest x x1) := b
  have r : exp10Rest x x1 = ⟨x4, x5⟩ := exp10_reduce x x1
  rw [r] at b
  clear_value x4 x5
  refine finish h (he t) b.hi b.lo hm fun n => ?_
  rw [exp10_eq, c, d, Bool.cond_true, Bool.cond_false]
  change asif_m64_power_round n (asif_m64_exp_core (exp10Rest x x1).hi (exp10Rest x x1).lo _)
    _ x _ _ = _
  rw [r]

/-- The test of the lower end on AArch64, `ccmp` after the test of the upper one. -/
theorem greater_and (b : Bool) (x l : W64) : (!(!b || deq x l) &&
    (b && dlt x l) == (b && (isNaN64 x || isNaN64 l))) = (b && dlt l x) := by
  cases b
  · rfl
  · rw [← greater x l]; rfl

/-- The test for one number on x86. -/
theorem not_equal {x a : W64} (n : isNaN64 x = false) (m : isNaN64 a = false) :
    (dlt x a || dlt a x) = !deq x a := by
  rw [deq_flags n m, Bool.not_not]

end

end AsIf.Machine.Math64.ExpWays
