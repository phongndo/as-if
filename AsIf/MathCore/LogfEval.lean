import AsIf.MathCore.LogfExact

/-!
Run a program of macros on integers. A register is its value in units of `2^-149`, so nothing is
packed or unpacked, and an exact residual costs no rounding. The kernel does this about eight times
faster than operations on words.
-/

namespace AsIf.LogTools
open Real32 MathCore Program EFT EFT.Lane Grid

set_option exponentiation.threshold 500

/-- `x/2^s` rounded to 24 bits, as a number. -/
def near (s x : Nat) : Nat :=
  let t := max s (x.log2 - 23)
  nearestShift x t * 2^(t-s)

theorem near_eq {s x : Nat} (h : x < 2^(s+250)) :
    round F (2^s) x < 0x7f800000 ∧ value F.n (round F (2^s) x) = near s x := by
  rw [roundTo_eq]
  unfold roundTo near
  have spec := nearestShift_spec x (max s (x.log2 - 23))
  dsimp only at spec ⊢
  have top : x < 2^(max s (x.log2 - 23) + 24) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have low : s < max s (x.log2 - 23) → 2^(max s (x.log2 - 23) + 23) ≤ x := fun h => by
    have : x ≠ 0 := by rintro rfl; simp at h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le this)
  have st : s ≤ max s (x.log2 - 23) := Nat.le_max_left _ _
  have up : max s (x.log2 - 23) < s + 227 := by
    by_cases z : x = 0
    · subst z; simp
    · have := (Nat.log2_lt z).mpr h
      omega
  generalize max s (x.log2 - 23) = t at *
  generalize nearestShift x t = m at *
  have T0 : 0 < 2^t := Nat.pow_pos (by decide)
  rw [Nat.pow_add] at top low
  have m24 : m ≤ 2^24 := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right (2^t) (show 2^24+1 ≤ m from lt)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have m23 : s < t → 2^23 ≤ m := fun h => by
    have := low h
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right (2^t) (show m+1 ≤ 2^23 from lt)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  clear spec top low h
  have small : m + (t-s)*2^23 < 0x7f800000 := by omega
  rw [Nat.min_eq_right (by omega)]
  refine ⟨small, ?_⟩
  by_cases e0 : t = s
  · rw [e0, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    by_cases eq : m = 2^24
    · subst eq; decide +kernel
    · exact value_low (by omega)
  · have big := m23 (by omega)
    generalize t - s = e at *
    rw [value_fields (by omega)]
    by_cases eq : m = 2^24
    · subst eq
      rw [show (2^24 + e*2^23) % 2^23 = 0 by omega, show (2^24 + e*2^23)/2^23 - 1 = e+1 by omega,
        Nat.pow_succ 2 e]
      generalize 2^e = E
      omega
    · rw [show (m + e*2^23) % 2^23 = m - 2^23 by omega, show (m + e*2^23)/2^23 - 1 = e by omega,
        show 2^23 + (m - 2^23) = m by omega]

/-- The same with a sign. -/
def nearI (s : Nat) (x : Int) : Int := if x < 0 then -(near s x.natAbs : Int) else near s x.natAbs

theorem rn_eq {x v : Int} (h : RN F x v) (small : x.natAbs < 2^250) : v = nearI 0 x := by
  have e := (near_eq (s := 0) (by simpa using small)).2
  have m := h.mag
  have p := h.pos
  have n := h.neg
  rw [Nat.pow_zero] at e
  unfold nearI
  split <;> omega

theorem rounded_eq {x v : Int} (h : EFT.Product.Rounded F x v) (small : x.natAbs < 2^399) : v = nearI 149 x := by
  have e := (near_eq (s := 149) small).2
  have m := h.mag
  rw [show EFT.Product.scale F = 2^149 from rfl] at m
  have p := h.pos
  have n := h.neg
  unfold nearI
  split <;> omega

/-- `near` with every number evaluated once. A number out of range gives `false`. -/
noncomputable def nearFast (s x : Nat) (f : Nat → Bool) : Bool :=
  Nat.blt x (Nat.pow 2 (s+250)) && forceNat (Nat.sub (length x) 23) fun t =>
  forceNat (cond (Nat.ble s t) t s) fun t => forceNat (Nat.pow 2 t) fun d =>
  forceNat (Nat.div x d) fun q => forceNat (Nat.mul 2 (Nat.mod x d)) fun r =>
  forceNat (Nat.mul (cond (Nat.blt d r || (Nat.beq r d && Nat.beq (Nat.mod q 2) 1)) (Nat.succ q) q)
    (Nat.pow 2 (Nat.sub t s))) f

theorem nearFast_eq {s x : Nat} {f : Nat → Bool} (h : nearFast s x f = true) :
    x < 2^(s+250) ∧ f (near s x) = true := by
  simp only [nearFast, forceNat_eq, length_eq, Bool.and_eq_true] at h
  refine ⟨Nat.blt_eq.mp h.1, ?_⟩
  have h := h.2
  have big : (cond (Nat.ble s (x.log2.sub 23)) (x.log2.sub 23) s) = max s (x.log2 - 23) := by
    change (cond (Nat.ble s (x.log2 - 23)) (x.log2 - 23) s) = _
    rw [Nat.max_def]
    by_cases h : s ≤ x.log2 - 23
    · rw [Nat.ble_eq_true_of_le h, ite_eq_left h]; rfl
    · rw [Bool.eq_false_iff.mpr fun e => h (Nat.ble_eq.mp e), ite_eq_right h]; rfl
  rw [big] at h
  unfold near nearestShift
  dsimp only
  generalize max s (x.log2 - 23) = t at *
  have b : (Nat.blt (2^t) (2*(x%2^t)) || (Nat.beq (2*(x%2^t)) (2^t) && Nat.beq (x/2^t%2) 1)) =
      decide (2^t < 2*(x%2^t) ∨ 2*(x%2^t) = 2^t ∧ x/2^t%2 = 1) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq]
  change f ((cond (Nat.blt (2^t) (2*(x%2^t)) || (Nat.beq (2*(x%2^t)) (2^t) && Nat.beq (x/2^t%2) 1))
    (x/2^t+1) (x/2^t)) * 2^(t-s)) = true at h
  rw [b, Bool.cond_decide] at h
  exact h

noncomputable def nearIFast (s : Nat) (x : Int) (f : Int → Bool) : Bool :=
  match x with
  | .ofNat n => forceNat n fun n => nearFast s n fun m => f (.ofNat m)
  | .negSucc n => forceNat (Nat.succ n) fun n => nearFast s n fun m => forceInt (Int.neg (.ofNat m)) f

theorem nearIFast_eq {s : Nat} {x : Int} {f : Int → Bool} (h : nearIFast s x f = true) :
    x.natAbs < 2^(s+250) ∧ f (nearI s x) = true := by
  cases x with
  | ofNat n =>
    simp only [nearIFast, forceNat_eq] at h
    have := nearFast_eq h
    refine ⟨this.1, ?_⟩
    rw [nearI, ite_eq_right (by simp)]
    exact this.2
  | negSucc n =>
    simp only [nearIFast, forceNat_eq, forceInt_eq] at h
    have := nearFast_eq h
    refine ⟨this.1, ?_⟩
    rw [nearI, ite_eq_left (Int.negSucc_lt_zero n)]
    exact this.2

/-! Programs. -/

/-- A macro with its constants as integers. -/
inductive Inst
  | const (v : Int)
  | neg (a : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | fused (a b c : Nat)
  | twoSum (a b : Nat)
  | fast (a b : Nat)
  | prod (a b : Nat)
  | none
deriving DecidableEq

def compile : Macro → Inst
  | .op (.const w) => .const (val w)
  | .op (.neg a) => .neg a
  | .op (.add a b) => .add a b
  | .op (.sub a b) => .sub a b
  | .op (.mul a b) => .mul a b
  | .op (.fused a b c) => .fused a b c
  | .op (.twoSum a b) => .twoSum a b
  | .fast a b => .fast a b
  | .prod a b => .prod a b
  | _ => .none

/-- The number of registers of a macro. -/
def Macro.width (m : Macro) : Nat := ((m.ops 0).map MathCore.width).sum

/-- Operands come before register `n`, and constants are finite. -/
def Macro.good (n : Nat) : Macro → Bool
  | .op (.const w) => Nat.blt (w.toNat % F.sign) F.inf
  | .op o => ready n o
  | .fast a b | .prod a b => Nat.blt a n && Nat.blt b n

def allGood : List Macro → Nat → Bool
  | [], _ => true
  | m::p, n => m.good n && allGood p (n + m.width)

/-- `r.getD i 0`. The kernel is much faster on plain recursors than on compiled recursion. -/
noncomputable def nth (r : List Int) : Nat → Int :=
  List.rec (fun _ => 0) (fun v _ ih i => Nat.rec v (fun i _ => ih i) i) r

theorem nth_eq (r : List Int) (i : Nat) : nth r i = r.getD i 0 := by
  induction r generalizing i with
  | nil => rfl
  | cons v r ih => cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, ← ih]; rfl

/-- Register `a` of `n`. The newest register comes first. -/
noncomputable def at_ (r : List Int) (n a : Nat) : Int := nth r (Nat.sub (Nat.sub n 1) a)

noncomputable def stepI (i : Inst) (r : List Int) (n : Nat) (go : List Int → Nat → Bool) : Bool :=
  Inst.rec (motive := fun _ => Bool)
    (fun v => go (v::r) (Nat.add n 1))
    (fun a => forceInt (Int.neg (at_ r n a)) fun v => go (v::r) (Nat.add n 1))
    (fun a b => forceInt (at_ r n a) fun a => forceInt (at_ r n b) fun b =>
      nearIFast 0 (Int.add a b) fun v => go (v::r) (Nat.add n 1))
    (fun a b => forceInt (at_ r n a) fun a => forceInt (at_ r n b) fun b =>
      nearIFast 0 (Int.sub a b) fun v => go (v::r) (Nat.add n 1))
    (fun a b => forceInt (at_ r n a) fun a => forceInt (at_ r n b) fun b =>
      nearIFast 149 (Int.mul a b) fun v => go (v::r) (Nat.add n 1))
    (fun a b c => forceInt (at_ r n a) fun a => forceInt (at_ r n b) fun b => forceInt (at_ r n c) fun c =>
      nearIFast 149 (Int.add (Int.mul a b) (Int.mul c (.ofNat (2^149)))) fun v => go (v::r) (Nat.add n 1))
    (fun a b => forceInt (at_ r n a) fun a => forceInt (at_ r n b) fun b =>
      and (Nat.ble a.natAbs (2^240)) (and (Nat.ble b.natAbs (2^240))
        (forceInt (Int.add a b) fun x => nearIFast 0 x fun s =>
          forceInt (Int.sub x s) fun e => go (e::s::r) (Nat.add n 2))))
    (fun a b => forceInt (at_ r n a) fun a => forceInt (at_ r n b) fun b =>
      and (Nat.ble b.natAbs a.natAbs)
        (nearIFast 0 (Int.add a b) fun s => forceInt (Int.sub s a) fun v =>
          forceInt (Int.sub b v) fun e => go (e::v::s::r) (Nat.add n 3)))
    (fun a b => forceInt (at_ r n a) fun a => forceInt (at_ r n b) fun b =>
      forceInt (Int.mul a b) fun x => and (Nat.beq (Nat.mod x.natAbs (2^149)) 0)
        (nearIFast 149 x fun s => forceInt (Int.neg s) fun m =>
          forceInt (Int.sub (Int.ediv x (.ofNat (2^149))) s) fun e => go (e::m::s::r) (Nat.add n 3)))
    false i

noncomputable def evalI (p : List Inst) : List Int → Nat → (List Int → Bool) → Bool :=
  List.rec (motive := fun _ => List Int → Nat → (List Int → Bool) → Bool) (fun r _ f => f r)
    (fun i _ ih r n f => stepI i r n fun r n => ih r n f) p

/-- The integers are the values of the words. -/
def Values (r : List Int) (ws : List W) : Prop :=
  r.length = ws.length ∧ ∀ i < ws.length, finite (get ws i) ∧ at_ r ws.length i = val (get ws i)

theorem Values.push {r : List Int} {ws : List W} (h : Values r ws) {w : W} (f : finite w) {v : Int}
    (e : v = val w) : Values (v::r) (ws ++ [w]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi ⊢
  by_cases lt : i < ws.length
  · rw [get_old lt]
    refine ⟨(h.2 i lt).1, ?_⟩
    rw [← (h.2 i lt).2]
    change nth (v::r) (ws.length + 1 - 1 - i) = nth r (ws.length - 1 - i)
    rw [show ws.length + 1 - 1 - i = (ws.length - 1 - i) + 1 by omega]
    rfl
  · obtain rfl : i = ws.length := by omega
    rw [get_new]
    refine ⟨f, ?_⟩
    change nth (v::r) (ws.length + 1 - 1 - ws.length) = _
    rw [show ws.length + 1 - 1 - ws.length = 0 by omega, ← e]
    rfl

/-! The integers that the evaluator computes. -/

theorem add_near {a b : W} (ha : finite a) (hb : finite b) {x : Int} (e : x = val a + val b)
    (small : x.natAbs < 2^(0+250)) : finite (add a b) ∧ RN F (val a + val b) (val (add a b)) ∧
      nearI 0 x = val (add a b) := by
  subst e
  have r := add_result ha hb
  have n := (near_eq small).1
  have f : finite (add a b) := r.iff.mpr (by unfold Overflow; rw [F_inf]; exact Nat.ne_of_lt n)
  exact ⟨f, r.spec f, (rn_eq (r.spec f) (by simpa using small)).symm⟩

theorem sub_near {a b : W} (ha : finite a) (hb : finite b) {x : Int} (e : x = val a - val b)
    (small : x.natAbs < 2^(0+250)) : finite (sub a b) ∧ nearI 0 x = val (sub a b) := by
  have := add_near ha (finite_neg hb) (x := x) (by rw [neg_val, e]; rfl) small
  exact ⟨this.1, this.2.2⟩

theorem mul_near {a b : W} (ha : finite a) (hb : finite b) {x : Int} (e : x = val a * val b)
    (small : x.natAbs < 2^(149+250)) : finite (mul a b) ∧ nearI 149 x = val (mul a b) := by
  subst e
  have r := mul_result ha hb
  have f := r.iff.mpr (near_eq small).1
  exact ⟨f, (rounded_eq (r.spec f) small).symm⟩

theorem fused_near {a b c : W} (ha : finite a) (hb : finite b) (hc : finite c) {x : Int}
    (e : x = val a * val b + val c * ((2^149 : Nat) : Int)) (small : x.natAbs < 2^(149+250)) :
    finite (fused a b c) ∧ nearI 149 x = val (fused a b c) := by
  subst e
  have r := fused_result ha hb hc
  have f := r.iff.mpr (near_eq small).1
  exact ⟨f, (rounded_eq (r.spec f) small).symm⟩

theorem residual_near {a b : W} (ha : finite a) (hb : finite b) (la : (val a).natAbs ≤ 2^240)
    (lb : (val b).natAbs ≤ 2^240) : finite (residual a b) ∧
      val a + val b - val (add a b) = val (residual a b) := by
  have cast {z : Int} {K : Nat} (h : z.natAbs ≤ K) : -(K:Rat) ≤ z ∧ (z:Rat) ≤ K := by
    have a1 : -(K:Int) ≤ z := by omega
    have a2 : z ≤ K := by omega
    have c1 := Rat.intCast_le_intCast.mpr a1
    rw [Rat.intCast_neg, Rat.intCast_natCast] at c1
    exact ⟨c1, by exact_mod_cast a2⟩
  have bound {w : W} (h : (val w).natAbs ≤ 2^240) : -2^98 ≤ rv w ∧ rv w ≤ 2^98 := by
    have p : (0:Rat) < 2^149 := by decide +kernel
    have k : ((2^240 : Nat) : Rat) ≤ 2^98*2^149 := by decide +kernel
    have c := cast h
    generalize ((2^240 : Nat) : Rat) = K at *
    unfold rv
    constructor <;> refine Rat.le_of_mul_le_mul_right ?_ p <;> grind
  obtain ⟨f, e⟩ := residual_exact ha hb (bound la) (bound lb)
  refine ⟨f, ?_⟩
  unfold rv at e
  have : ((val (residual a b) : Int) : Rat) = ((val a + val b - val (add a b) : Int) : Rat) := by
    push_cast; grind
  exact (Rat.intCast_inj.mp this).symm

theorem fast_near {a b : W} (ha : finite a) (hb : finite b) (order : (val b).natAbs ≤ (val a).natAbs)
    (s : RN F (val a + val b) (val (add a b))) (fs : finite (add a b)) :
    (finite (sub (add a b) a) ∧ val (sub (add a b) a) = val (add a b) - val a) ∧
      finite (sub b (sub (add a b) a)) ∧
      val (sub b (sub (add a b) a)) = val b - (val (add a b) - val a) := by
  have d := (sub_result fs ha).exact (s.difference (fits ha) (fits hb) order)
  refine ⟨d, ?_⟩
  have e := sub_result hb d.1
  rw [d.2] at e
  have r := s.residual (fits ha) (fits hb)
  rw [show val a + val b - val (add a b) = val b - (val (add a b) - val a) by omega] at r
  exact e.exact r

theorem prod_near {a b : W} (ha : finite a) (hb : finite b) (hp : finite (mul a b))
    (d : (val a * val b).natAbs % 2^149 = 0) : finite (prodError a b) ∧
      val a * val b / ((2^149 : Nat) : Int) - val (mul a b) = val (prodError a b) := by
  have r := product_result ha hb hp
  have dvd : ((2^149 : Nat) : Int) ∣ val a * val b := by
    apply Int.ofNat_dvd_left.mpr; exact Nat.dvd_of_mod_eq_zero d
  have eq := r.exact.mpr dvd
  refine ⟨r.low, ?_⟩
  change val a * val b = ((2^149 : Nat) : Int)*_ at eq
  rw [eq, Int.mul_ediv_cancel_left _ (by decide)]
  omega

theorem evalI_sound (p : List Macro) {r : List Int} {ws : List W} {f : List Int → Bool}
    (good : allGood p ws.length = true) (v : Values r ws)
    (h : evalI (p.map compile) r ws.length f = true) :
    ∃ r', Values r' (run (expand ws.length p) ws) ∧ f r' = true := by
  induction p generalizing r ws with
  | nil => exact ⟨r, v, h⟩
  | cons m p ih =>
    rw [allGood, Bool.and_eq_true] at good
    obtain ⟨ok, good⟩ := good
    have reg {i : Nat} (hi : Nat.blt i ws.length = true) := v.2 i (Nat.blt_eq.mp hi)
    rw [expand, run_append]
    have go {r' : List Int} {ws' : List W} (e : run (m.ops ws.length) ws = ws') (v' : Values r' ws')
        (len : ws'.length = ws.length + m.width)
        (h : evalI (p.map compile) r' (ws.length + m.width) f = true) :
        ∃ r', Values r' (run (expand (ws.length + ((m.ops ws.length).map width).sum) p)
          (run (m.ops ws.length) ws)) ∧ f r' = true := by
      have w : ((m.ops ws.length).map width).sum = m.width := by cases m <;> rfl
      rw [w, e, ← len]
      rw [← len] at h good
      exact ih good v' h
    -- One new register.
    have one {o : Op} {w : W} {x : Int} (e : exec ws o = [w]) (fw : finite w) (hx : x = val w)
        (wd : (Macro.op o).width = 1) (hm : m = .op o)
        (h' : evalI (p.map compile) (x::r) (ws.length + 1) f = true) :
        ∃ r', Values r' (run (expand (ws.length + ((m.ops ws.length).map width).sum) p)
          (run (m.ops ws.length) ws)) ∧ f r' = true := by
      subst hm
      exact go (ws' := ws ++ [w]) (by simp only [Macro.ops, run, e]) (v.push fw hx)
        (by rw [wd]; simp) (by rw [wd]; exact h')
    rw [List.map_cons] at h
    change stepI (compile m) r ws.length (fun r n => evalI (p.map compile) r n f) = true at h
    cases m with
    | op o =>
      cases o with
      | const w => exact one rfl (Nat.blt_eq.mp ok) rfl rfl rfl h
      | neg a =>
        have ra := reg ok
        simp only [compile, stepI, forceInt_eq] at h
        exact one rfl (finite_neg ra.1) (by rw [neg_val, ← ra.2]; rfl) rfl rfl h
      | add a b =>
        simp only [Macro.good, ready, Bool.and_eq_true] at ok
        have ra := reg ok.1; have rb := reg ok.2
        simp only [compile, stepI, forceInt_eq] at h
        obtain ⟨sm, h⟩ := nearIFast_eq h
        have k := add_near ra.1 rb.1 (by rw [← ra.2, ← rb.2]; rfl) sm
        exact one rfl k.1 k.2.2 rfl rfl h
      | sub a b =>
        simp only [Macro.good, ready, Bool.and_eq_true] at ok
        have ra := reg ok.1; have rb := reg ok.2
        simp only [compile, stepI, forceInt_eq] at h
        obtain ⟨sm, h⟩ := nearIFast_eq h
        have k := sub_near ra.1 rb.1 (by rw [← ra.2, ← rb.2]; rfl) sm
        exact one rfl k.1 k.2 rfl rfl h
      | mul a b =>
        simp only [Macro.good, ready, Bool.and_eq_true] at ok
        have ra := reg ok.1; have rb := reg ok.2
        simp only [compile, stepI, forceInt_eq] at h
        obtain ⟨sm, h⟩ := nearIFast_eq h
        have k := mul_near ra.1 rb.1 (by rw [← ra.2, ← rb.2]; rfl) sm
        exact one rfl k.1 k.2 rfl rfl h
      | fused a b c =>
        simp only [Macro.good, ready, Bool.and_eq_true] at ok
        have ra := reg ok.1.1; have rb := reg ok.1.2; have rc := reg ok.2
        simp only [compile, stepI, forceInt_eq] at h
        obtain ⟨sm, h⟩ := nearIFast_eq h
        have k := fused_near ra.1 rb.1 rc.1 (by rw [← ra.2, ← rb.2, ← rc.2]; rfl) sm
        exact one rfl k.1 k.2 rfl rfl h
      | twoSum a b =>
        simp only [Macro.good, ready, Bool.and_eq_true] at ok
        have ra := reg ok.1; have rb := reg ok.2
        simp only [compile, stepI, forceInt_eq, Bool.and_eq_true, Nat.ble_eq] at h
        obtain ⟨la, lb, h⟩ := h
        obtain ⟨sm, h⟩ := nearIFast_eq h
        have ex : Int.add (at_ r ws.length a) (at_ r ws.length b) = val (get ws a) + val (get ws b) := by
          rw [← ra.2, ← rb.2]; rfl
        rw [ra.2] at la; rw [rb.2] at lb
        have k := add_near ra.1 rb.1 ex sm
        have q := residual_near ra.1 rb.1 la lb
        rw [k.2.2, ex] at h
        refine go (ws' := (ws ++ [add (get ws a) (get ws b)]) ++ [residual (get ws a) (get ws b)])
          (by simp [Macro.ops, run, exec]) ((v.push k.1 rfl).push q.1 q.2) (by simp; rfl) h
      | div a b => simp [compile, stepI] at h
      | twoProd a b => simp [compile, stepI] at h
  
    | fast a b =>
      simp only [Macro.good, Bool.and_eq_true] at ok
      have ra := reg ok.1; have rb := reg ok.2
      simp only [compile, stepI, forceInt_eq, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨order, h⟩ := h
      obtain ⟨sm, h⟩ := nearIFast_eq h
      have ex : Int.add (at_ r ws.length a) (at_ r ws.length b) = val (get ws a) + val (get ws b) := by
        rw [← ra.2, ← rb.2]; rfl
      rw [ra.2, rb.2] at order
      have k := add_near ra.1 rb.1 ex sm
      have q := fast_near ra.1 rb.1 order k.2.1 k.1
      rw [k.2.2, ra.2, rb.2] at h
      have la := Nat.blt_eq.mp ok.1
      have lb := Nat.blt_eq.mp ok.2
      refine go (ws' := ((ws ++ [add (get ws a) (get ws b)]) ++ [sub (add (get ws a) (get ws b)) (get ws a)]) ++
        [sub (get ws b) (sub (add (get ws a) (get ws b)) (get ws a))]) ?_
        (((v.push k.1 rfl).push q.1.1 q.1.2.symm).push q.2.1 q.2.2.symm) (by simp; rfl) h
      have l1 : ws.length + 1 = (ws ++ [add (get ws a) (get ws b)]).length := by simp
      simp only [Macro.ops, run, exec, get_new]
      rw [l1, get_new, get_old (i := a) (by omega), get_old (i := b) (by simp; omega), get_old lb]
    | prod a b =>
      simp only [Macro.good, Bool.and_eq_true] at ok
      have ra := reg ok.1; have rb := reg ok.2
      simp only [compile, stepI, forceInt_eq, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨dvd, h⟩ := h
      obtain ⟨sm, h⟩ := nearIFast_eq h
      have ex : Int.mul (at_ r ws.length a) (at_ r ws.length b) = val (get ws a) * val (get ws b) := by
        rw [← ra.2, ← rb.2]; rfl
      rw [ex] at dvd
      have k := mul_near ra.1 rb.1 ex sm
      have q := prod_near ra.1 rb.1 k.1 dvd
      rw [k.2, ex] at h
      have la := Nat.blt_eq.mp ok.1
      have lb := Nat.blt_eq.mp ok.2
      refine go (ws' := ((ws ++ [mul (get ws a) (get ws b)]) ++ [neg (mul (get ws a) (get ws b))]) ++
        [prodError (get ws a) (get ws b)]) ?_
        (((v.push k.1 rfl).push (finite_neg k.1) (by rw [neg_val]; rfl)).push q.1 q.2) (by simp; rfl) h
      have l1 : ws.length + 1 = (ws ++ [mul (get ws a) (get ws b)]).length := by simp
      simp only [Macro.ops, run, exec, get_new]
      rw [l1, get_new, get_old (i := a) (by simp; omega), get_old (i := b) (by simp; omega),
        get_old la, get_old lb]
      rfl

end AsIf.LogTools
