import AsIf.MathCore.SincosPoint
import AsIf.MathCore.Compare

/-!
Arguments below `2^-25`: `sinpif` and `tanpif` round `π*x`. With `x = M/2^(23+K)` the product
`π*M/2^23` lies in `[2, 8)`, and one sweep of `M` covers every `K`.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT EFT.Lane Real32 Model Poly Packed Grid Fused

set_option maxRecDepth 100000
set_option Elab.async false

/-- The significand of `ax` as a number in `[1, 2)`, and the exponent. -/
def splitOf (ax : W) : W × W :=
  cond (BitVec.ult ax 0x800000#32)
    ((127#32 <<< 23) ||| ((ax <<< (clz ax - 8#32).toNat) &&& 0x7fffff#32),
      (-126#32) - (clz ax - 8#32))
    ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32), (ax >>> 23) - 127#32)

def tinyOf (ax : W) : W := asif_mc_scale_df_pow2 (argOf false (splitOf ax).1) (splitOf ax).2

theorem one_or {f : W} (h : f.toNat < 2^23) :
    ((127#32 <<< 23) ||| f).toNat = 0x3f800000 + f.toNat := or_eq_add (k := 23) h (by decide)

theorem split_spec {ax : W} (pos : 0 < ax.toNat) (lt : ax.toNat < 0x33000000) :
    ∃ M K : Nat, 2^23 ≤ M ∧ M < 2^24 ∧ 26 ≤ K ∧ K ≤ 149 ∧
      (splitOf ax).1.toNat = 0x3f800000 + (M - 2^23) ∧ (splitOf ax).2.toInt = -(K:Int) ∧
      value F.n ax.toNat*2^K = M*2^126 := by
  have hf := frac_eq ax
  by_cases sub : ax.toNat < 2^23
  · have c : BitVec.ult ax 0x800000#32 = true := by
      rw [BitVec.ult, decide_eq_true_eq]; simpa using sub
    have cz := clz_eq ax
    have l1 : ax.toNat.log2 < 23 := (Nat.log2_lt (by omega)).mpr sub
    have l2 : 2^ax.toNat.log2 ≤ ax.toNat := Nat.log2_self_le (by omega)
    have l3 : ax.toNat < 2^(ax.toNat.log2+1) := Nat.lt_log2_self
    generalize ax.toNat.log2 = l at *
    have z : (clz ax - 8#32).toNat = 23 - l := by
      rw [BitVec.toNat_sub, cz]; simp; omega
    have M1 : 2^23 ≤ ax.toNat*2^(23-l) := by
      calc 2^23 = 2^l*2^(23-l) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ l2
    have M2 : ax.toNat*2^(23-l) < 2^24 := by
      calc _ < 2^(l+1)*2^(23-l) := Nat.mul_lt_mul_of_pos_right l3 (Nat.pow_pos (by decide))
        _ = 2^24 := by rw [← Nat.pow_add]; congr 1; omega
    refine ⟨ax.toNat*2^(23-l), 149-l, M1, M2, by omega, by omega, ?_, ?_, ?_⟩
    · unfold splitOf
      rw [c, cond_t]
      have f : ((ax <<< (clz ax - 8#32).toNat) &&& 0x7fffff#32).toNat = ax.toNat*2^(23-l) - 2^23 := by
        rw [frac_eq, z, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega
      rw [← f]
      exact one_or (by rw [f]; omega)
    · unfold splitOf
      rw [c, cond_t]
      dsimp only
      have : ((-126#32) - (clz ax - 8#32)).toNat = 2^32 - (149-l) := by
        rw [BitVec.toNat_sub, z]; simp; omega
      rw [BitVec.toInt_eq_toNat_cond, this]
      split <;> omega
    · rw [value_low (by omega), Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
  · have c : BitVec.ult ax 0x800000#32 = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]; simp; omega
    have e1 : ax.toNat/2^23 ≤ 101 := by omega
    have e2 : 1 ≤ ax.toNat/2^23 := by omega
    refine ⟨2^23 + ax.toNat%2^23, 127 - ax.toNat/2^23, by omega, by omega, by omega, by omega,
      ?_, ?_, ?_⟩
    · unfold splitOf
      rw [c, cond_f, show 2^23 + ax.toNat%2^23 - 2^23 = ax.toNat%2^23 by omega, ← hf]
      exact one_or (by rw [hf]; omega)
    · unfold splitOf
      rw [c, cond_f]
      dsimp only
      have : ((ax >>> 23) - 127#32).toNat = 2^32 - (127 - ax.toNat/2^23) := by
        rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega
      rw [BitVec.toInt_eq_toNat_cond, this]
      split <;> omega
    · rw [value_fields (by omega), Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega

/-! ### The product -/

/-- `π`, in units of `2^-100`. -/
def pi100 : Int := 3982441812995697363688351113952

/-- Significands `m0 + step*n < m1`. The results are compared with the odd multiples of `2^-a`,
or, for subnormal results, with the even ones. -/
structure Tiny where
  m0 : Nat
  m1 : Nat
  step : Nat
  blocks : Nat
  a : Nat
  low : Bool
  skip : List Nat

def cross : Nat := 10680708

def tinies : List Tiny := [
  ⟨8388608, 10680708, 1, 70, 23, false, [236557, 601470, 966383, 1331296, 2226971]⟩,
  ⟨10680708, 16777216, 1, 187, 22, false, [34403, 399316, 764229, 1129142, 1494055, 1858968, 2223881, 3650318, 4015231, 4380144, 4745057, 5109970, 5474883, 5839796]⟩,
  ⟨8388608, 10680708, 4, 18, 23, true, [307941]⟩,
  ⟨10680708, 16777216, 4, 47, 22, true, [414976, 779889, 1144802]⟩]

namespace Tiny

/-- The box of the arguments, as a run with `g = 23`. -/
def box (u : Tiny) : Run := ⟨false, 23, u.m0, u.m1, 0, 0, 0, 0, 0, []⟩

/-- `2^-a`, the distance that the sweep guarantees, and the room for `sin (πx) - πx` or
`tan (πx) - πx`, in units of `2^-200`. -/
def half (u : Tiny) : Nat := 2^(200-u.a)
def far (u : Tiny) : Nat := 9*2^(178-u.a)
def room (u : Tiny) : Nat := 2^(177-u.a)

def offset (u : Tiny) : Int := if u.low then 0 else u.half

noncomputable def range (u : Tiny) : Bool := u.box.argCheck2 1 &&
  decide (2^161 + u.box.piRad ≤ u.box.piMid.toNat) && decide (u.box.piMid.toNat + u.box.piRad < 2^164) &&
  decide (u.box.piRad + u.box.top/2^21 < u.box.piMid.toNat) &&
  decide (u.box.argErr*2^40 + 2^101 < u.far) && decide (u.room + 2^120 < u.far) &&
  decide (u.m0 < u.m1 ∧ 2^23 ≤ u.m0 ∧ u.m1 ≤ 2^24 ∧ u.a ≤ 23 ∧ 22 ≤ u.a ∧ 0 < u.step ∧
    u.m1 ≤ u.m0 + u.step*(u.blocks*2^15)) &&
  decide ((2^25-1)*(u.half:Int) + 2*u.far < 2*(pi100*u.m0*2^77 - u.room)) &&
  decide (pi100*(u.m1-1 : Nat)*2^77 + u.room < (2^25+1)*(u.half:Int))

noncomputable def clear (u : Tiny) : Bool :=
  Sweep.forceMoments (moments 118 15) fun s =>
  Sweep.sweep s 118 15 (129-u.a) 71 u.far u.blocks
    [pi100*u.m0*2^77 + (if u.low then (u.half:Int) else 0), pi100*u.step*2^77, 0, 0] u.skip

/-- `V` and `P ± (δ + 2^-80)` lie strictly between the same two cuts `z*per + off`. -/
def inside (P V per off : Int) (δ : Nat) : Bool :=
  let c := (V-off)/per*per+off
  decide (c < V) && decide (c + δ + 2^120 < P) && decide (P + δ + 2^120 < c + per)

noncomputable def pointOk (u : Tiny) (n : Nat) : Bool :=
  forceNat (u.m0+u.step*n) fun M => Nat.ble u.m1 M ||
  forceWord (BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) fun x =>
  argPoint false x <| force2 fun h l =>
  forceInt ((val h + val l)*2^51) fun V => forceInt (pi100*M*2^77) fun P =>
  inside P V (2*u.half) u.offset u.room

end Tiny

theorem tiny_range : (tinies.all Tiny.range) = true := by decide +kernel
theorem tiny_clear : (tinies.all Tiny.clear) = true := by decide +kernel
theorem tiny_points : (tinies.all fun u => u.skip.all u.pointOk) = true := by decide +kernel

/-! ### Rounding -/

/-- The cut is on the same side of `V` and of all numbers near `P`. -/
def Apart (P V Z : Int) (δ : Nat) : Prop :=
  (Z < V ∧ Z + δ + 2^120 < P) ∨ (V < Z ∧ P + δ + 2^120 < Z)

theorem inside_sound {P V per off : Int} {δ : Nat} (pos : 0 < per)
    (h : Tiny.inside P V per off δ = true) (z : Int) : Apart P V (z*per+off) δ := by
  unfold Tiny.inside at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  have up := Int.lt_ediv_add_one_mul_self (V-off) pos
  generalize (V-off)/per = q at *
  rw [Int.add_mul, Int.one_mul] at up
  unfold Apart
  by_cases hz : z ≤ q
  · have := Int.mul_le_mul_of_nonneg_right hz (Int.le_of_lt pos)
    left; omega
  · have := Int.mul_le_mul_of_nonneg_right (show q+1 ≤ z by omega) (Int.le_of_lt pos)
    rw [Int.add_mul, Int.one_mul] at this
    right; omega

/-- The product with `π`, as the C function computes it. -/
structure Product (u : Tiny) (M : Nat) (r : DF) : Prop where
  fh : finite r.hi
  fl : finite r.lo
  normal : fadd r.hi r.lo = r.hi
  low : 2^150 ≤ val r.hi
  high : val r.hi < 2^153
  near : ((val r.hi + val r.lo)*2^51 - pi100*M*2^77).natAbs < u.far

theorem near_of {V X Y : Int} {E D : Nat} (m1 : -(E:Int) ≤ V - X) (m2 : V - X ≤ E)
    (prod : (X - Y).natAbs ≤ 2^59*(2^24*2^17)) (room : E + 2^101 < D) : (V - Y).natAbs < D := by
  omega

theorem product_scale (h l : W) (M : Nat) {x : W} (e : val x = (M*2^126 : Nat)) :
    (((val h + val l)*2^51 - piInt*M*2^17 : Int) : Rat) =
      ((rv h + rv l) - (piInt:Rat)/unit*rv x)*unit*2^40 := by
  unfold rv unit
  rw [e, Rat.intCast_natCast, Rat.natCast_mul, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul,
    Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast,
    show ((2^126 : Nat) : Rat) = 2^126 by decide +kernel,
    show ((2^51 : Int) : Rat) = 2^51 by decide +kernel,
    show ((2^17 : Int) : Rat) = 2^17 by decide +kernel]
  have p1 : (2:Rat)^160 = 2^149*2^11 := by decide +kernel
  have p2 : (2:Rat)^126 = 2^149/2^23 := by decide +kernel
  have p3 : (2:Rat)^40 = 2^17*2^23 := by decide +kernel
  have p4 : (2:Rat)^51 = 2^11*(2^17*2^23) := by decide +kernel
  have q1 : (2:Rat)^149 ≠ 0 := by decide +kernel
  have q2 : (2:Rat)^23 ≠ 0 := by decide +kernel
  have q3 : (2:Rat)^11 ≠ 0 := by decide +kernel
  rw [p1, p2, p4, p3]
  generalize (2:Rat)^149 = A at *
  generalize (2:Rat)^23 = B at *
  generalize (2:Rat)^11 = C at *
  generalize (2:Rat)^17 = D at *
  generalize (piInt : Rat) = p
  generalize (M : Rat) = m
  generalize (val h : Rat) = a
  generalize (val l : Rat) = b
  grind

theorem val_one {x : W} {M : Nat} (w : x.toNat = 0x3f800000 + (M - 2^23)) (h1 : 2^23 ≤ M)
    (h2 : M < 2^24) : finite x ∧ val x = (M*2^126 : Nat) := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [show 2^23 + f - 2^23 = f by omega] at w
  refine ⟨by unfold finite; rw [F_sign, F_inf, w]; omega, ?_⟩
  rw [val_signed, w, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), value_fields (by omega),
    show (0x3f800000 + f)%2^23 = f by omega, show (0x3f800000 + f)/2^23 - 1 = 126 by omega]

theorem product_near {u : Tiny} (ok : u.range = true) {M : Nat} (lo : u.m0 ≤ M) (hi : M < u.m1)
    {x : W} (fx : finite x) (e : val x = (M*2^126 : Nat)) : Product u M (argOf false x) := by
  unfold Tiny.range at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨arg, o1⟩, o2⟩, o3⟩, o4⟩, -⟩, sizes⟩, -⟩, -⟩ := ok
  have bx : Box [(1*u.box.mid, u.box.rad)] ([x].map rv) :=
    ⟨in_box (u := u.box) (s := 1) (m := M) (by change 23 ≤ 48; decide)
      (by unfold Run.first; change max u.m0 1 ≤ M; omega) hi
      (by rw [e, Int.one_mul]; rfl) (.inl rfl), trivial⟩
  have ff : ∀ i, finite (get [x] i) := finite_get (by simp [fx])
  have a := analyze_sound arg ff bx
  have r := arg2_run x
  have h0 : get (run argOps2 [x]) 0 = x := get_run argOps2 (l := [x]) (Nat.zero_lt_one)
  simp only [List.forall_mem_cons, Ex.value] at a
  generalize run argOps2 [x] = R at *
  rw [r.1]
  obtain ⟨fin, near, hc, ha, hb, -⟩ := a
  rw [Int.one_mul] at hc ha
  have o := ordered_of ha hb (by
    generalize u.box.piRad = r at *
    generalize u.box.piMid = p at *
    omega)
  have c1 := in_iff.mp hc
  refine ⟨fin 7, fin 9, ?_, ?_, ?_, ?_⟩
  · have f3 := fin 3
    have f6 := fin 6
    have f7 := fin 7
    have f8 := fin 8
    have f9 := fin 9
    clear near hc ha hb c1 fin h0
    generalize get R 3 = A at *
    generalize get R 6 = B at *
    generalize get R 7 = C at *
    generalize get R 9 = D at *
    generalize get R 8 = X at *
    obtain ⟨-, e1, e2, e3⟩ := r
    subst e3 e2 e1
    exact normal_of f3 f6 o f7 f9 f8
  · dsimp only
    generalize u.box.piRad = r at *
    generalize u.box.piMid = p at *
    omega
  · dsimp only
    generalize u.box.piRad = r at *
    generalize u.box.piMid = p at *
    omega
  · dsimp only
    rw [h0] at near
    unfold In at near
    have key := product_scale (get R 7) (get R 9) M e
    have two : (2:Rat)^40 = ((2^40 : Nat) : Rat) := by decide +kernel
    have p40 : (0:Rat) ≤ 2^40 := by decide +kernel
    have l1 := Rat.mul_le_mul_of_nonneg_right near.1 p40
    have l2 := Rat.mul_le_mul_of_nonneg_right near.2 p40
    dsimp only at l1 l2
    rw [show ((0:Int):Rat) = 0 from rfl, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, ← key] at l1 l2
    generalize (val (get R 7) + val (get R 9))*2^51 = V at *
    have E40 : (((u.box.argErr*2^40 : Nat) : Int) : Rat) = (u.box.argErr : Rat)*2^40 := by
      rw [Rat.intCast_natCast, Rat.natCast_mul, two]
    have m1 : -((u.box.argErr*2^40 : Nat) : Int) ≤ V - piInt*M*2^17 := by
      rw [← Rat.intCast_le_intCast, Rat.intCast_neg, E40]
      grind
    have m2 : V - piInt*M*2^17 ≤ ((u.box.argErr*2^40 : Nat) : Int) := by
      rw [← Rat.intCast_le_intCast, E40]
      grind
    have d : piInt*M*2^17 - pi100*M*2^77 = (piInt - pi100*2^60)*(M*2^17) := by grind
    have small : (piInt - pi100*2^60).natAbs ≤ 2^59 := by decide +kernel
    have M24 : M*2^17 ≤ 2^24*2^17 := Nat.mul_le_mul_right _ (by omega)
    have prod : ((piInt - pi100*2^60)*(M*2^17)).natAbs ≤ 2^59*(2^24*2^17) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul small M24
    rw [← d] at prod
    exact near_of m1 m2 prod o4

/-- Every cut is on the same side of the unrounded product and of `π*x`. -/
theorem tiny_apart {u : Tiny} (hu : u ∈ tinies) {n : Nat} (hi : u.m0 + u.step*n < u.m1) {x : W}
    (w : x = BitVec.ofNat 32 (0x3f800000 + (u.m0 + u.step*n - 2^23)))
    (h : Product u (u.m0 + u.step*n) (argOf false x)) (z : Int) :
    Apart (pi100*(u.m0 + u.step*n : Nat)*2^77)
      ((val (argOf false x).hi + val (argOf false x).lo)*2^51) (z*(2*u.half) + u.offset) u.room := by
  have r := List.all_eq_true.mp tiny_range u hu
  have c := List.all_eq_true.mp tiny_clear u hu
  have p := List.all_eq_true.mp tiny_points u hu
  have near := h.near
  have half0 : (0:Int) < u.half := by unfold Tiny.half; exact_mod_cast Nat.pow_pos (by decide)
  unfold Tiny.range at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨-, room⟩, -, m23, -, a23, a22, -, count⟩, -⟩, -⟩ := r
  by_cases mem : n ∈ u.skip
  · have ok := List.all_eq_true.mp p n mem
    have inside : Nat.ble u.m1 (u.m0 + u.step*n) = false := by
      rw [Bool.eq_false_iff]; intro b; have := Nat.le_of_ble_eq_true b; omega
    unfold Tiny.pointOk at ok
    rw [forceNat_eq, inside, Bool.false_or, forceWord_eq, ← w, argPoint_eq, force2_eq, forceInt_eq,
      forceInt_eq] at ok
    exact inside_sound (by omega) ok z
  · unfold Tiny.clear at c
    rw [Sweep.forceMoments_eq] at c
    have nb : n < u.blocks*2^15 := by
      apply Nat.lt_of_not_le
      intro le
      have := Nat.mul_le_mul_left u.step le
      omega
    have ev : eval [pi100*u.m0*2^77 + (if u.low then (u.half:Int) else 0), pi100*u.step*2^77, 0, 0] n =
        pi100*(u.m0 + u.step*n : Nat)*2^77 + (if u.low then (u.half:Int) else 0) := by
      simp only [eval]; push_cast; grind
    have H : (2:Int)^(129-u.a+71) = u.half := by
      unfold Tiny.half; rw [show 200-u.a = 129-u.a+71 by omega]; push_cast; rfl
    unfold Apart Tiny.offset
    by_cases low : u.low = true
    · have far := Sweep.sweep_sound (moments_of 118 15) c nb mem (z := 2*z+1) (by omega)
      rw [ev, H, ite_eq_left low, Int.add_mul, Int.one_mul, show 2*z*(u.half:Int) = z*(2*u.half) by grind] at far
      rw [ite_eq_left low]
      generalize pi100*(u.m0 + u.step*n : Nat)*2^77 = P at *
      generalize z*(2*(u.half:Int)) = Z at *
      omega
    · have far := Sweep.sweep_sound (moments_of 118 15) c nb mem (z := 2*z+1) (by omega)
      rw [ev, H, ite_eq_right low, Int.add_mul, Int.one_mul, show 2*z*(u.half:Int) = z*(2*u.half) by grind] at far
      rw [ite_eq_right low]
      generalize pi100*(u.m0 + u.step*n : Nat)*2^77 = P at *
      generalize z*(2*(u.half:Int)) = Z at *
      omega

/-- `y` is the correctly rounded value of everything within `δ` of `P/2^200/2^K`. -/
def Around (P : Int) (δ K : Nat) (y : W) : Prop := Right (P-δ) 0 0 K y ∧ Right (P+δ) 0 0 K y

/-- The room around `π*M/2^23`, in units of `2^-200`. -/
def roomOf (M : Nat) : Nat := if M < cross then 2^154 else 2^155

/-- The numbers around the product stay in the binade of the run. -/
theorem edges_of {half room far : Nat} {L T P P' : Int}
    (bottom : (2^25-1)*(half:Int) + 2*far < 2*(L - room))
    (top : T + room < (2^25+1)*(half:Int)) (P0 : L ≤ P) (P1 : P ≤ T) (a : P - room ≤ P')
    (b : P' ≤ P + room) (size : (2:Int)^120 < far) :
    (2^25-1)*(half:Int) + 2*2^120 < 2*P' ∧ P' < (2^25+1)*(half:Int) := by
  generalize (2:Int)^120 = E at *
  omega

theorem edge_of {half room far : Nat} {L P V : Int}
    (bottom : (2^25-1)*(half:Int) + 2*far < 2*(L - room)) (P0 : L ≤ P)
    (near : (V - P).natAbs < far) : (2^25-1)*(half:Int) < 2*V := by omega

theorem around_of {u : Tiny} (hu : u ∈ tinies) {n K : Nat} (hi : u.m0 + u.step*n < u.m1) {x k : W}
    (w : x.toNat = 0x3f800000 + (u.m0 + u.step*n - 2^23)) (hk : k.toInt = -(K:Int)) (k149 : K ≤ 149)
    (kind : if u.low then 151 ≤ K + u.a else K + u.a ≤ 150) :
    Around (pi100*(u.m0 + u.step*n : Nat)*2^77) u.room K
      (asif_mc_scale_df_pow2 (argOf false x) k) := by
  have r := List.all_eq_true.mp tiny_range u hu
  have r' := r
  unfold Tiny.range at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨-, room⟩, m01, m23, m24, a23, a22, s0, count⟩, bottom⟩, top⟩ := r
  have m0M : u.m0 ≤ u.m0 + u.step*n := Nat.le_add_right _ _
  obtain ⟨fx, vx⟩ := val_one w (by omega) (by omega)
  have A := product_near r' m0M hi fx vx
  have ap := tiny_apart hu hi (by apply BitVec.eq_of_toNat_eq; rw [w, toNat_small (by omega)]) A
  obtain ⟨fh, fl, normal, lo, hi', near⟩ := A
  generalize argOf false x = r at *
  -- The exponent of the product.
  have pos : r.hi.toNat < 2^31 := by
    apply Nat.lt_of_not_le
    intro h
    rw [val_signed, ite_eq_left h] at lo
    omega
  have v1 : (val r.hi).natAbs = value F.n (r.hi.toNat % 2^31) := (val_code r.hi).1
  have c1 : 0x40000000 ≤ r.hi.toNat % 2^31 := value_le.mp (by
    rw [← v1, show value F.n 0x40000000 = 2^150 by decide +kernel]; omega)
  have c2 : r.hi.toNat % 2^31 < 0x41800000 := by
    apply Nat.lt_of_not_le
    intro h
    have := value_le.mpr h
    rw [← v1, show value F.n 0x41800000 = 2^153 by decide +kernel] at this
    omega
  have y := scale_spec (k := k) (p := 0) (q := K) fh fl normal (by omega) (by omega)
    (by rw [hk]; omega) (by rw [hk]; omega) (by rw [hk]; omega)
  rw [show r.hi.toNat/2^31 = 0 by omega, Nat.zero_mul, Nat.zero_add] at y
  change (asif_mc_scale_df_pow2 r k).toNat = _ at y
  generalize asif_mc_scale_df_pow2 r k = y' at *
  -- The unrounded product is positive.
  have big := Int.mul_le_mul_of_nonneg_left (show (u.m0 : Int) ≤ (u.m0 + u.step*n : Nat) by omega)
    (show 0 ≤ pi100 by decide)
  have small := Int.mul_le_mul_of_nonneg_left (show ((u.m0 + u.step*n : Nat) : Int) ≤ (u.m1 - 1 : Nat) by omega)
    (show 0 ≤ pi100 by decide)
  have farH : (u.far : Int) + u.far ≤ u.half := by
    have e : u.half = 2^22*2^(178-u.a) := by
      unfold Tiny.half; rw [← Nat.pow_add]; congr 1; omega
    unfold Tiny.far; rw [e]; omega
  generalize pi100*(u.m0 + u.step*n : Nat) = Q at *
  generalize pi100*(u.m0 : Int) = Q0 at *
  generalize pi100*(u.m1 - 1 : Nat) = Q1 at *
  have P0 : Q0*2^77 ≤ Q*2^77 := by omega
  have P1 : Q*2^77 ≤ Q1*2^77 := by omega
  generalize Q*2^77 = P at *
  generalize Q0*2^77 = L at *
  generalize Q1*2^77 = T at *
  have vpos : 0 < (val r.hi + val r.lo)*2^51 := by omega
  have mag : (val r.hi + val r.lo)*2^51 = (((val r.hi + val r.lo).natAbs*2^(51+8*0) : Nat) : Int) := by
    have : 0 < val r.hi + val r.lo := by omega
    rw [Int.natCast_mul, show ((val r.hi + val r.lo).natAbs : Int) = val r.hi + val r.lo by omega]
    congr 1
  rw [mag] at ap near vpos
  have hh : ((2^(200+8*0-u.a) : Nat) : Int) = u.half := rfl
  have d0 : ((2^(120+8*0) : Nat) : Int) = 2^120 := by decide +kernel
  unfold Around
  by_cases low : u.low = true
  · rw [ite_eq_left low] at kind
    have h2 : ((2^(201+8*0-u.a) : Nat) : Int) = 2*u.half := by
      unfold Tiny.half
      rw [show 201+8*0-u.a = 200-u.a+1 by omega, Nat.pow_succ]; push_cast; omega
    unfold Tiny.offset at ap
    rw [ite_eq_left low] at ap
    constructor
    all_goals
      refine right_low (v := (val r.hi + val r.lo).natAbs) (a := u.a) (by rw [Nat.pow_zero, Nat.mul_one] at y ⊢; exact y)
        (by omega) (by omega) fun z => ?_
      have := ap z
      dsimp only
      rw [h2, d0]
      unfold Apart at this
      generalize z*(2*(u.half:Int)) = Z at *
      omega
  · rw [ite_eq_right low] at kind
    unfold Tiny.offset at ap
    rw [ite_eq_right low] at ap
    have agree (z : Int) (hz : z % 2 = 1) (P' : Int) (a : P - u.room ≤ P') (b : P' ≤ P + u.room) :
        Agree P' (((val r.hi + val r.lo).natAbs*2^(51+8*0) : Nat) : Int) ((2^(200+8*0-u.a) : Nat) : Int)
          ((2^(120+8*0) : Nat) : Int) z := by
      have := ap (z/2)
      rw [show z/2*(2*(u.half:Int)) + u.half = z*u.half by
        have : z = 2*(z/2)+1 := by omega
        generalize z/2 = k at *
        subst this; grind] at this
      unfold Agree
      rw [hh, d0]
      unfold Apart at this
      generalize z*(u.half:Int) = Z at *
      omega
    have edge (P' : Int) (a : P - u.room ≤ P') (b : P' ≤ P + u.room) :
        (2^25-1)*(u.half:Int) + 2*2^120 < 2*P' ∧ P' < (2^25+1)*(u.half:Int) :=
      edges_of bottom top P0 P1 a b (by exact_mod_cast (by omega : 2^120 < u.far))
    have edgeV : (2^25-1)*(u.half:Int) <
        2*(((val r.hi + val r.lo).natAbs*2^(51+8*0) : Nat) : Int) := by
      exact edge_of bottom P0 near
    have go (P' : Int) (a : P - u.room ≤ P') (b : P' ≤ P + u.room) : Right P' 0 0 K y' := by
      refine right_normal (v := (val r.hi + val r.lo).natAbs) (a := u.a)
        (by rw [Nat.pow_zero, Nat.mul_one] at y ⊢; exact y)
        (by omega) (by omega) (fun z hz => agree z hz P' a b) ?_ ?_ ?_
      · rw [hh, d0]; exact (edge P' a b).1
      · rw [hh]; exact edgeV
      · rw [hh]; exact (edge P' a b).2
    exact ⟨go _ (Int.le_refl _) (by omega), go _ (by omega) (Int.le_refl _)⟩

/-- **The tiny branch**: `tinyOf` rounds everything close to `π*|x|` correctly. -/
theorem tiny_right {ax : W} (pos : 0 < ax.toNat) (lt : ax.toNat < 0x33000000) :
    ∃ M K : Nat, 2^23 ≤ M ∧ M < 2^24 ∧ 26 ≤ K ∧ K ≤ 149 ∧ value F.n ax.toNat*2^K = M*2^126 ∧
      Around (pi100*M*2^77) (roomOf M) K (tinyOf ax) := by
  obtain ⟨M, K, m1, m2, k1, k2, w, hk, v⟩ := split_spec pos lt
  refine ⟨M, K, m1, m2, k1, k2, v, ?_⟩
  -- Subnormal results come from multiples of 4.
  have four (h : 128 ≤ K) : M % 4 = 0 := by
    have : value F.n ax.toNat*2^(K-126) = M := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^126 by decide)
      rw [Nat.mul_assoc, ← Nat.pow_add, show K-126+126 = K by omega, v]
    rw [← this, show K-126 = K-128+2 by omega, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ _
  have go (u : Tiny) (hu : u ∈ tinies) (n : Nat) (e : u.m0 + u.step*n = M) (hi : M < u.m1)
      (kind : if u.low then 151 ≤ K + u.a else K + u.a ≤ 150) (room : u.room = roomOf M) :
      Around (pi100*M*2^77) (roomOf M) K (tinyOf ax) := by
    rw [← room, ← e]
    exact around_of hu (by rw [e]; exact hi) (by rw [e]; exact w) hk k2 kind
  unfold tinies at go
  have c : cross = 10680708 := rfl
  by_cases side : M < cross
  · have rm : roomOf M = 2^154 := ite_eq_left side
    by_cases low : 128 ≤ K
    · have := four low
      refine go _ (.tail _ (.tail _ (.head _))) ((M-2^23)/4) ?_ (by dsimp only; omega) ?_ rm.symm
      · dsimp only; omega
      · simp only [↓reduceIte]; omega
    · refine go _ (.head _) (M-2^23) ?_ (by dsimp only; omega) ?_ rm.symm
      · dsimp only; omega
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have rm : roomOf M = 2^155 := ite_eq_right side
    by_cases low : 129 ≤ K
    · have := four (by omega)
      refine go _ (.tail _ (.tail _ (.tail _ (.head _)))) ((M-cross)/4) ?_ (by dsimp only; omega) ?_ rm.symm
      · dsimp only; omega
      · simp only [↓reduceIte]; omega
    · refine go _ (.tail _ (.head _)) (M-cross) ?_ (by dsimp only; omega) ?_ rm.symm
      · dsimp only; omega
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega

end AsIf.Sincos
