import AsIf.GPU.PTX64.HeapLoop
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.MulLimb
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Math64.PowTie

/-!
The PTX text of `asif_m64_powf_tie` and `asif_m64_pow_tie` decides whether `x^y = z` as the source
functions do. Both allocate two arrays and give them back. Without memory the thread ends. The
invariants are those of the CPUs, and in addition both arrays are at multiples of 8.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls AsIf.Machine.Math64.PowTie
open AsIf.Math64.PowfNear (ctzll_spec)

set_option maxRecDepth 100000

namespace PowTie

abbrev hs : List HCallee := [Lib.asif_m64_limbs.hcallee HSpecs.asif_m64_limbs,
  Lib.asif_m64_mul_limb.hcallee HSpecs.asif_m64_mul_limb,
  Lib.asif_m64_free.hcallee HSpecs.asif_m64_free]

def words (l : List Nat) : List (Nat × Tag × Nat) := l.map fun r => (r, .word, 64)

/-- What does not change: the frame, with the word of `z`, and the way back. -/
abbrev kept : List (Nat × Val) := [(localEnd, .node localEnd), (goBack, .node back)]
abbrev saved : List (Nat × Val) := [(2^64-16, .node 24)]

/-- The arguments of 32 bits that the tests read: the exponent of `x`, the sign, the exponent of `y`
and that of `z`, which is in memory. -/
abbrev halves : List (Nat × Tag × Nat) := [(2, .half, 64), (8, .half, 64), (18, .half, 64)]
abbrev slots : List (Nat × Tag × Nat) := [(2^64-8, .half, 64)]

/-- What holds after the number of zeros of `x`, after that of `y`, before the arrays, and at the
three loops. -/
def heads (a b c d : Nat) : Heads := [
  (11, { vars := words [244] ++ halves, slots
         regs := (16, .node 16) :: (248, .const 64) :: (136, .node 0) :: kept, saved }),
  (20, { vars := words [244, 248] ++ halves, slots
         regs := (140, .node 16) :: (136, .node 0) :: kept, saved }),
  (a, { vars := words [252, 144, 181], regs := (132, .plus localEnd (2^64-16)) :: kept, saved }),
  (b, { vars := words [252, 144, 148, 208, 212], regs := (132, .plus localEnd (2^64-16)) :: kept,
        saved }),
  (c, { vars := words [256, 185, 208, 212], regs := (152, .node 24) :: kept, saved }),
  (d, { vars := words [260, 264, 208, 212], regs := kept, saved })]

namespace F

abbrev call : Call := Lib.asif_m64_powf_tie.call (Calls64.asif_m64_powf_tie Math64.regs)
abbrev Calls (X : HCtx) : Prop :=
  X.specs = specs (callees Lib.asif_m64_powf_tie.keep 0 [])
    (hcallees Lib.asif_m64_powf_tie.keep 0 hs)

def H : Heads := heads 60 75 91 106
def cfg : Cfg := Lib.asif_m64_powf_tie.hcfg [] hs Lib.asif_m64_powf_tie.keep noTable H.cut 10 call

machine_literal first := cfg.prog (Calls64.asif_m64_powf_tie Math64.regs).args 2000
machine_literal zerosX := run cfg 2000 11 (Head.state cfg (List.get H ⟨0, by decide⟩).2)
machine_literal zerosY := run cfg 2000 20 (Head.state cfg (List.get H ⟨1, by decide⟩).2)
machine_literal prog1 := run cfg 2000 60 (Head.state cfg (List.get H ⟨2, by decide⟩).2)
machine_literal prog2 := run cfg 2000 75 (Head.state cfg (List.get H ⟨3, by decide⟩).2)
machine_literal prog3 := run cfg 2000 91 (Head.state cfg (List.get H ⟨4, by decide⟩).2)
machine_literal prog4 := run cfg 2000 106 (Head.state cfg (List.get H ⟨5, by decide⟩).2)

noncomputable def body (off : Nat) : Prog :=
  cond (Nat.beq off 11) zerosX <| cond (Nat.beq off 20) zerosY <| cond (Nat.beq off 60) prog1 <|
    cond (Nat.beq off 75) prog2 <| cond (Nat.beq off 91) prog3 prog4

theorem goes : ∀ d ∈ H, run cfg 2000 d.1 (d.2.state cfg) = body d.1 ∧
    (body d.1).all (Exit.goes cfg H call) = true :=
  List.forall_mem_cons.2 ⟨⟨zerosX.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨zerosY.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog1.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog2.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog3.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog4.eq, by decide +kernel⟩, fun _ m => nomatch m⟩⟩⟩⟩⟩⟩

end F

namespace D

abbrev call : Call := Lib.asif_m64_pow_tie.call (Calls64.asif_m64_pow_tie Math64.regs)
abbrev Calls (X : HCtx) : Prop :=
  X.specs = specs (callees Lib.asif_m64_pow_tie.keep 0 [])
    (hcallees Lib.asif_m64_pow_tie.keep 0 hs)

def H : Heads := heads 62 77 93 108
def cfg : Cfg := Lib.asif_m64_pow_tie.hcfg [] hs Lib.asif_m64_pow_tie.keep noTable H.cut 10 call

machine_literal first := cfg.prog (Calls64.asif_m64_pow_tie Math64.regs).args 2000
machine_literal zerosX := run cfg 2000 11 (Head.state cfg (List.get H ⟨0, by decide⟩).2)
machine_literal zerosY := run cfg 2000 20 (Head.state cfg (List.get H ⟨1, by decide⟩).2)
machine_literal prog1 := run cfg 2000 62 (Head.state cfg (List.get H ⟨2, by decide⟩).2)
machine_literal prog2 := run cfg 2000 77 (Head.state cfg (List.get H ⟨3, by decide⟩).2)
machine_literal prog3 := run cfg 2000 93 (Head.state cfg (List.get H ⟨4, by decide⟩).2)
machine_literal prog4 := run cfg 2000 108 (Head.state cfg (List.get H ⟨5, by decide⟩).2)

noncomputable def body (off : Nat) : Prog :=
  cond (Nat.beq off 11) zerosX <| cond (Nat.beq off 20) zerosY <| cond (Nat.beq off 62) prog1 <|
    cond (Nat.beq off 77) prog2 <| cond (Nat.beq off 93) prog3 prog4

theorem goes : ∀ d ∈ H, run cfg 2000 d.1 (d.2.state cfg) = body d.1 ∧
    (body d.1).all (Exit.goes cfg H call) = true :=
  List.forall_mem_cons.2 ⟨⟨zerosX.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨zerosY.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog1.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog2.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog3.eq, by decide +kernel⟩,
    List.forall_mem_cons.2 ⟨⟨prog4.eq, by decide +kernel⟩, fun _ m => nomatch m⟩⟩⟩⟩⟩⟩

end D

/-! ### The number of zeros -/

/-- `popc.b64` of the text. -/
def ones (v : W64) : W :=
  (List.range 62).foldl (fun s i => s + (lo (v >>> (i + 1)) &&& 1#32)) (lo v &&& 1#32) +
    bit (BitVec.slt v 0#64)

/-- The bits below the lowest one of `x`. -/
theorem below_one {x : W64} (h : x ≠ 0#64) :
    ~~~x &&& x - 1#64 = BitVec.ofNat 64 (2^(ctzll x).toNat - 1) := by
  obtain ⟨lt, s, o⟩ := ctzll_spec h
  generalize (ctzll x).toNat = t at *
  generalize (x >>> t).toNat = m at *
  have p := Nat.two_pow_pos t
  obtain ⟨k, rfl⟩ : ∃ k, m = 2*k + 1 := ⟨m/2, by omega⟩
  have e : (x - 1#64).toNat = 2^t * (2*k) + (2^t - 1) := by
    have := x.isLt
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2*k)] at s
    generalize 2^t * (2*k) = q at *
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, ← BitVec.testBit_toNat x,
    ← BitVec.testBit_toNat (x - _), e, s, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and,
    Bool.true_and]
  by_cases l : i < t
  · rw [ite_eq_left l, decide_eq_true l, decide_eq_false (by omega)]
    rfl
  · rw [ite_eq_right l, decide_eq_false l, decide_eq_true (by omega)]
    cases i - t with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero, decide_eq_false (p := 2*k % 2 = 1) (by omega)]
      exact Bool.and_false _
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (2*k + 1)/2 = k by omega,
        show 2*k/2 = k by omega]
      cases k.testBit j <;> rfl

theorem ones_below : ∀ t < 64, ones (BitVec.ofNat 64 (2^t - 1)) = BitVec.ofNat 32 t := by
  decide +kernel

theorem zeros {x : W64} (h : x ≠ 0#64) : ones (~~~x &&& x - 1#64) = ctzll x := by
  rw [below_one h, ones_below _ (ctzll_spec h).1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ### The tests before the arrays -/

/-- What the counts of zeros leave: `t` for `x`, `s` for `y`, and the low words of the exponents and
of the sign. -/
def Zeros : List W64 → List W64 → Prop
  | [xm, xe, i, _, ye, _, ze], [t, xe', i', ye', ze'] => t = up (ctzll xm) ∧
      lo xe' = lo xe ∧ lo i' = lo i ∧ lo ye' = lo ye ∧ lo ze' = lo ze
  | [xm, xe, i, ym, ye, _, ze], [t, s, xe', i', ye', ze'] => t = up (ctzll xm) ∧
      s = up (ctzll ym) ∧ lo xe' = lo xe ∧ lo i' = lo i ∧ lo ye' = lo ye ∧ lo ze' = lo ze
  | _, _ => False

/-- The bits below the lowest one of `x` or `y` are counted, if it is not zero. -/
theorem counted {x : W64} {P Q : Prop} (h : x ≠ 0#64)
    (g : up (ones (~~~x &&& x - 1#64)) = up (ctzll x) → Q) : if* x == 0#64 then P else Q :=
  ⟨fun e => absurd (beq_iff_eq.1 e) h, fun _ => g (congrArg up (zeros h))⟩

theorem below_64 {c : W} (h : c.toNat < 64) : BitVec.ult c 64#32 = true := decide_eq_true h

/-- The shifts of `y` in the text, for an exponent in the range of the tests. -/
theorem shifts {y : Sbinary} (e0 : -10 ≤ (y.e + ctzll y.m).toInt)
    (e1 : (y.e + ctzll y.m).toInt ≤ 10) :
    BitVec.ult (cond (BitVec.slt (y.e + ctzll y.m) 0#32) 0#32 (y.e + ctzll y.m)) 64#32 = true ∧
      0#32 - cond (BitVec.slt (y.e + ctzll y.m) 0#32) (y.e + ctzll y.m) 0#32 = roots y ∧
      BitVec.ult (roots y) 64#32 = true := by
  refine ⟨below_64 ?_, ?_, below_64 (few_roots e0 e1 (k := 0) (by decide)).1⟩
  · generalize y.e + ctzll y.m = e at *
    have t := BitVec.toInt_eq_toNat_cond e
    have := e.isLt
    rw [BitVec.slt_eq_decide, show (0#32).toInt = 0 from rfl]
    by_cases p : e.toInt < 0
    · rw [decide_eq_true p, Bool.cond_true]; decide
    · rw [decide_eq_false p, Bool.cond_false]
      split at t <;> omega
  · rw [← roots_eq]
    cases BitVec.slt (y.e + ctzll y.m) 0#32
    · exact BitVec.sub_self 0#32
    · rfl

/-- The last three tests of the text in one. -/
theorem all_three {i s u : Bool} {G H : Prop} (h : if* i then
    if* s then G else if* u then H else G else G) : if* !i || (s || !u) then G else H := by
  cases i
  · exact ⟨fun _ => h.2 rfl, nofun⟩
  · have h := h.1 rfl
    cases s
    · have h := h.2 rfl
      cases u
      · exact ⟨fun _ => h.2 rfl, nofun⟩
      · exact ⟨nofun, fun _ => h.1 rfl⟩
    · exact ⟨fun _ => h.1 rfl, nofun⟩

theorem either {b : Bool} {G G' H H' : Prop} (h : if* b then G else H) (g : G → G')
    (k : H → H') : if* b then G' else H' := ⟨fun e => g (h.1 e), fun e => k (h.2 e)⟩

section
variable {J : List W64 → Nat → List W64 → Prop}

theorem F.first_goal : ∀ X args regs ret, X.rom = noTable → X.fn = (callees [] 0 []).fn →
    X.pre = (callees [] 0 []).need → args.length = F.call.args.length →
    AsIf.GPU.PTX64.Specs.asif_m64_powf_tie.pre args →
    F.first.wp X (Meets F.cfg F.H X.base F.call AsIf.GPU.PTX64.Specs.asif_m64_powf_tie.f args
        fun off vs => off = 11 ∧ Zeros args vs) (Defs.start regs ret F.call.args args) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze]
  exact counted (Math64.TieArgs.x0 hp) fun e => ⟨rfl, e, rfl, rfl, rfl, rfl⟩

theorem D.first_goal : ∀ X args regs ret, X.rom = noTable → X.fn = (callees [] 0 []).fn →
    X.pre = (callees [] 0 []).need → args.length = D.call.args.length →
    AsIf.GPU.PTX64.Specs.asif_m64_pow_tie.pre args →
    D.first.wp X (Meets D.cfg D.H X.base D.call AsIf.GPU.PTX64.Specs.asif_m64_pow_tie.f args
        fun off vs => off = 11 ∧ Zeros args vs) (Defs.start regs ret D.call.args args) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze]
  exact counted (Math64.TieArgs.x0 hp) fun e => ⟨rfl, e, rfl, rfl, rfl, rfl⟩

theorem F.zerosX_goal : ∀ X args regs ret, X.rom = noTable → X.fn = (callees [] 0 []).fn →
    X.pre = (callees [] 0 []).need → args.length = F.call.args.length →
    AsIf.GPU.PTX64.Specs.asif_m64_powf_tie.pre args → ∀ vs : List W64, vs.length = 5 →
    Zeros args vs →
    F.zerosX.wp X (Meets F.cfg F.H X.base F.call AsIf.GPU.PTX64.Specs.asif_m64_powf_tie.f args
        fun off vs => off = 20 ∧ Zeros args vs)
      ((Defs.start regs ret F.call.args args).loop 128 vs) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze] [t, xe', i', ye', ze']
  exact counted (Math64.TieArgs.y0 hp) fun e => ⟨rfl, inv.1, e, inv.2⟩

theorem D.zerosX_goal : ∀ X args regs ret, X.rom = noTable → X.fn = (callees [] 0 []).fn →
    X.pre = (callees [] 0 []).need → args.length = D.call.args.length →
    AsIf.GPU.PTX64.Specs.asif_m64_pow_tie.pre args → ∀ vs : List W64, vs.length = 5 →
    Zeros args vs →
    D.zerosX.wp X (Meets D.cfg D.H X.base D.call AsIf.GPU.PTX64.Specs.asif_m64_pow_tie.f args
        fun off vs => off = 20 ∧ Zeros args vs)
      ((Defs.start regs ret D.call.args args).loop 128 vs) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze] [t, xe', i', ye', ze']
  exact counted (Math64.TieArgs.y0 hp) fun e => ⟨rfl, inv.1, e, inv.2⟩

theorem F.zerosY_goal
    (hJ : ∀ xm xe i ym ye zm ze n a r,
      asif_m64_powf_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ = equal 8 a zm n r.toNat →
      r.toNat ≤ 5 → n.toNat ≤ 34 → J [xm, xe, i, ym, ye, zm, ze] 60 [n, a, up r]) :
    ∀ X args regs ret, X.rom = noTable → X.fn = (callees [] 0 []).fn →
    X.pre = (callees [] 0 []).need → args.length = F.call.args.length →
    AsIf.GPU.PTX64.Specs.asif_m64_powf_tie.pre args → ∀ vs : List W64, vs.length = 6 →
    Zeros args vs →
    F.zerosY.wp X (Meets F.cfg F.H X.base F.call AsIf.GPU.PTX64.Specs.asif_m64_powf_tie.f args
      (J args)) ((Defs.start regs ret F.call.args args).loop 128 vs) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze] [t, s, xe', i', ye', ze']
  have hp : Math64.TieArgs 24 (2^10) ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ := hp
  obtain ⟨rfl, rfl, hx, hi, hy, hz⟩ := inv
  have lx := (ctzll_spec hp.x0).1
  have ly := (ctzll_spec hp.y0).1
  have hJ := hJ xm xe i ym ye zm ze
  have hR := powf_tie_eq ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ (lo i)
  dsimp only at lx ly
  dsimp only [Math64.powf_tie]
  simp only [Machine.lo_up, Machine.toNat_up, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, hx, hi, hy,
    hz, below_64 lx, below_64 ly, Bool.cond_true]
  generalize asif_m64_powf_tie _ _ _ _ = R at hJ hR ⊢
  rw [(out_x86 _).2, branch_not]
  refine ⟨fun h1 => Math64.PowTie.word ?_, fun h1 => ?_⟩
  · rw [hR, h1]; rfl
  · have ⟨e0, e1⟩ := (out_iff (by decide) (by decide)).1 h1
    have e0 := Int.le_trans (by decide : (-10 : Int) ≤ _) e0
    have e1 := Int.le_trans e1 (by decide : _ ≤ (10 : Int))
    have ⟨r1, r2⟩ := few_roots (y := ⟨ym, lo ye⟩) e0 e1 (k := 3) (by decide)
    have deep := deep_eq (y := ⟨ym, lo ye⟩) e0 e1 3 (by decide)
    have ⟨s1, s2, s3⟩ := shifts (y := ⟨ym, lo ye⟩) e0 e1
    dsimp only at s1 s2
    rw [s1, s2, s3, Bool.cond_true, Bool.cond_true, odd_eq (y := ⟨ym, lo ye⟩) e1]
    refine either (rest_goal (L := 8) (most := 16) (deep := 3#32) (x := ⟨xm, lo xe⟩)
      (z := ⟨zm, lo ze⟩) (r := roots ⟨ym, lo ye⟩) r1 (by decide) ?_ (BitVec.mul_comm ..) rfl
      deep.symm rfl fun eq s le => hJ _ _ _ eq (r2 (deep.trans s)) (Nat.le_trans le (by decide)))
      (fun h => either h id all_three) id
    rw [hR, h1]; rfl

theorem D.zerosY_goal
    (hJ : ∀ xm xe i ym ye zm ze n a r,
      asif_m64_pow_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ = equal 32 a zm n r.toNat →
      r.toNat ≤ 5 → n.toNat ≤ 34 → J [xm, xe, i, ym, ye, zm, ze] 62 [n, a, up r]) :
    ∀ X args regs ret, X.rom = noTable → X.fn = (callees [] 0 []).fn →
    X.pre = (callees [] 0 []).need → args.length = D.call.args.length →
    AsIf.GPU.PTX64.Specs.asif_m64_pow_tie.pre args → ∀ vs : List W64, vs.length = 6 →
    Zeros args vs →
    D.zerosY.wp X (Meets D.cfg D.H X.base D.call AsIf.GPU.PTX64.Specs.asif_m64_pow_tie.f args
      (J args)) ((Defs.start regs ret D.call.args args).loop 128 vs) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze] [t, s, xe', i', ye', ze']
  have hp : Math64.TieArgs 53 (2^12) ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ := hp
  obtain ⟨rfl, rfl, hx, hi, hy, hz⟩ := inv
  have lx := (ctzll_spec hp.x0).1
  have ly := (ctzll_spec hp.y0).1
  have hJ := hJ xm xe i ym ye zm ze
  have hR := pow_tie_eq ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ (lo i)
  dsimp only at lx ly
  dsimp only [Math64.pow_tie]
  simp only [Machine.lo_up, Machine.toNat_up, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, hx, hi, hy,
    hz, below_64 lx, below_64 ly, Bool.cond_true]
  generalize asif_m64_pow_tie _ _ _ _ = R at hJ hR ⊢
  rw [(out_x86 _).1, branch_not]
  refine ⟨fun h1 => Math64.PowTie.word ?_, fun h1 => ?_⟩
  · rw [hR, h1]; rfl
  · have ⟨e0, e1⟩ := (out_iff (by decide) (by decide)).1 h1
    have e0 := Int.le_trans (by decide : (-10 : Int) ≤ _) e0
    have e1 := Int.le_trans e1 (by decide : _ ≤ (10 : Int))
    have ⟨r1, r2⟩ := few_roots (y := ⟨ym, lo ye⟩) e0 e1 (k := 5) (by decide)
    have deep := deep_eq (y := ⟨ym, lo ye⟩) e0 e1 5 (by decide)
    have ⟨s1, s2, s3⟩ := shifts (y := ⟨ym, lo ye⟩) e0 e1
    dsimp only at s1 s2
    rw [s1, s2, s3, Bool.cond_true, Bool.cond_true, odd_eq (y := ⟨ym, lo ye⟩) e1,
      ult_succ (m := 0x433) _ (by decide), branch_not]
    refine ⟨fun h2 => Math64.PowTie.word ?_, fun h2 => ?_⟩
    · rw [hR, h1, h2]; rfl
    · refine either (rest_goal (L := 32) (most := 34) (deep := 5#32) (x := ⟨xm, lo xe⟩)
        (z := ⟨zm, lo ze⟩) (r := roots ⟨ym, lo ye⟩) r1 (by decide) ?_ (BitVec.mul_comm ..) rfl
        deep.symm rfl fun eq s le => hJ _ _ _ eq (r2 (deep.trans s)) le)
        (fun h => either h id all_three) id
      rw [hR, h1, h2]; rfl

end

/-! ### The loops -/

/-- The two arrays are at multiples of 8. -/
def Eight : List W64 → Prop
  | [_, _, u, w] | [_, _, _, u, w] => u.toNat % 8 = 0 ∧ w.toNat % 8 = 0
  | _ => True

/-- The invariant at the two heads of the tests, and at the offsets `a`, `b`, `c` and that of the
last loop as on the CPUs. -/
def Inv (L a b c : Nat) (f : Sbinary → W → Sbinary → Sbinary → W) (args : List W64) (h : Heap)
    (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  cond (Nat.beq off 11 || Nat.beq off 20) (Zeros args vs ∧ K = h)
    (Math64.PowTie.Inv L 8 a b c (result f args) (args.getD 5 0#64) h off vs K ∧ Eight vs)

def left (a b c : Nat) (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Nat :=
  cond (Nat.beq off 11) 4000 <| cond (Nat.beq off 20) 3000 <|
    Math64.PowTie.left a b c args h off vs K

theorem zext_few {r : W64} (h : r.toNat ≤ 5) : (Un.zext 32).eval r = r := by
  apply BitVec.eq_of_toNat_eq
  show ((r.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- `k >> r` is zero below `2^r`. The text tests the amount. -/
theorem shifted {k r : W64} (l : r.toNat ≤ 5) :
    (Bi.eq.eval (Tr.sel.eval (Bi.ult.eval r 64#64) (Bi.shr.eval k r) 0#64) 0#64 == 0#64) =
      decide (2^r.toNat ≤ k.toNat) := by
  rw [← shifted_arm l]
  have u : BitVec.ult r 64#64 = true := decide_eq_true (Nat.lt_of_le_of_lt l (by decide))
  show (Bi.eq.eval (cond (bit64 (BitVec.ult r 64#64) == 0#64) 0#64 (Bi.shr.eval k r)) 0#64 ==
    0#64) = _
  rw [u]
  rfl

/-- `selp` with a test for zero. -/
theorem selected (d : W64) :
    Tr.sel.eval (Bi.eq.eval d 0#64) 1#64 0#64 = up (bit (d == 0#64)) := by
  show cond (bit64 (d == 0#64) == 0#64) 0#64 1#64 = _
  cases d == 0#64 <;> rfl

/-! The pieces of the two functions differ in the names, the number `n` of limbs and the number `m`
of bytes. `e` says what the calls do, and `p` is the invariant. -/

local macro "tie_start" n:num e:ident p:ident a:ident z:ident : tactic => `(tactic| (
  repeat wp_step
  refine Prog.heap1 $e rfl [BitVec.ofNat 64 $n] rfl ⟨trivial, trivial⟩ fun u K1 p1 => ?_
  refine Prog.heap1 $e rfl [BitVec.ofNat 64 $n] rfl ⟨trivial, trivial⟩ fun w K2 p2 => ?_
  rw [($p).2.2.2] at p1
  have t := Two.make (L := $n) rfl (by decide) p1.1 p2.1
  have u8 : u.toNat % 8 = 0 := p1.2.1
  have w8 : w.toNat % 8 = 0 := p2.2.1
  have ⟨a1, t⟩ := t.one_u (by decide) $a
  ptx_gate u8
  refine Prog.put_at _ 1#64 rfl rfl a1 ?_
  have ⟨a2, t⟩ := t.one_w (by decide) $z
  ptx_gate w8
  refine Prog.put_at _ 1#64 rfl rfl a2 ?_
  repeat wp_step
  wp_branch
  all_goals
    rename_i b
    tie_head words
    rw [zext_few ($p).2.1]
  · exact ⟨⟨($p).none (Limb.zero_iff.1 b) t, u8, w8⟩, (by decide : 564 - 1 < 2000)⟩
  · exact ⟨⟨($p).some (Limb.zero_not.1 b) t, u8, w8⟩,
      Nat.add_lt_add_left (Nat.lt_of_le_of_lt ($p).2.2.1 (by decide : 34 < 1000)) 1000⟩))

local macro "tie_first" n:num e:ident p:ident u8:ident w8:ident u:ident a:ident : tactic =>
  `(tactic| (
  have few := ($p).choose_spec.2.1
  have ⟨p1, p⟩ := ($p).step (n := BitVec.ofNat 64 $n) rfl
  refine Prog.heap1 $e rfl [$u, BitVec.ofNat 64 $n, $a] rfl ⟨p1, $u8, trivial⟩ fun v K1 q1 => ?_
  have ⟨p2, p3⟩ := p v K1 q1
  repeat wp_step
  wp_branch
  all_goals
    rename_i b
    try repeat wp_step
    tie_head words
    simp only [eq_no, less_one, last_step, beq_eq_false_iff_ne, beq_iff_eq, Bool.not_eq_true',
      Bool.not_eq_false'] at b
  · rw [zext_few few]
    exact ⟨⟨p2 b, $u8, $w8⟩,
      Nat.lt_of_lt_of_le (by decide : 564 - 1 < 1000) (Nat.le_add_right ..)⟩
  · rw [less_one]
    exact ⟨⟨(p3 b).1, $u8, $w8⟩, Nat.add_lt_add_left (p3 b).2 1000⟩))

local macro "tie_second" n:num e:ident p:ident u8:ident w8:ident w:ident z:ident : tactic =>
  `(tactic| (
  have ⟨few, small⟩ := ($p).few
  have ⟨p1, p⟩ := ($p).step (n := BitVec.ofNat 64 $n) rfl (by decide)
  refine Prog.heap1 $e rfl [$w, BitVec.ofNat 64 $n, $z] rfl ⟨p1, $w8, trivial⟩ fun v K1 q1 => ?_
  have ⟨p2, p3⟩ := p v K1 q1
  repeat wp_step
  wp_branch
  all_goals
    rename_i b
    tie_head words
    rw [shifted few] at b
  · have b := p2 (Nat.not_le.1 (of_decide_eq_false b))
    exact ⟨⟨b.1, $u8, $w8⟩, b.2⟩
  · exact ⟨⟨p3 8 (of_decide_eq_true b), $u8, $w8⟩, Nat.lt_sub_of_add_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left small 300) (by decide : 300 + 32 < 564))⟩))

local macro "tie_third" m:num e:ident p:ident u8:ident w8:ident r:term:max j:ident u:ident w:ident :
    tactic => `(tactic| (
  obtain ⟨t, ht, lt, lu, lw, ru, rw, next, last, f1, f2⟩ := ($p).step
  have hu := add_at ht lu
  have hw := add_at ht lw
  ptx_gate (at8 $u8 hu)
  refine Prog.peek_at _ ?_ ru fun x hx => ?_
  · wp_vals
    exact hu
  ptx_gate (at8 $w8 hw)
  refine Prog.peek_at _ ?_ rw fun y hy => ?_
  · wp_vals
    exact hw
  repeat wp_step
  have ⟨c, c'⟩ := up_to (k := $j) (t := 8) (n := $m) (by decide) (by decide) (by omega)
  wp_branch
  · rename_i b
    refine Prog.heap0 $e rfl [$u] rfl ⟨f1, trivial⟩ fun K1 q1 => ?_
    have ⟨f3, f4⟩ := f2 K1 q1
    refine Prog.heap0 $e rfl [$w] rfl ⟨f3, trivial⟩ fun K2 q2 => ?_
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[up $r], rfl, ⟨⟨?_, Sym.up_lt _⟩, trivial⟩, rfl, f4 K2 q2⟩
    wp_ends
    wp_vals
    rw [eq_no, Bool.not_eq_false', beq_iff_eq] at b
    have b := c'.1 b
    have l := last (by omega)
    rw [BitVec.xor_comm, BitVec.or_comm] at l
    rw [l]
    exact congrArg lo (selected _)
  · rename_i b
    tie_head words
    rw [eq_no, Bool.not_eq_true', beq_eq_false_iff_ne] at b
    have ne : ¬(($j).toNat + 8 = $m) := fun q => b (c'.2 q)
    have n := next ($j + 8#64) (by omega) (by omega)
    rw [BitVec.xor_comm, BitVec.or_comm] at n
    exact ⟨⟨n, $u8, $w8⟩, (by omega : 300 - ($j + 8#64).toNat < 300 - ($j).toNat)⟩))

section
variable {xm xe i ym ye zm ze ret : W64} {h K : Heap} {regs : Defs} {X : HCtx}
variable {n m a r k j d u w : W64} {R : W}

abbrev F.Kept := Inv 8 60 75 91 asif_m64_powf_tie
abbrev F.Left := left 60 75 91

/-- The goal at a head where the measure is `n`. -/
abbrev F.Goal (B : W64) (args : List W64) (h : Heap) (n : Nat) : Post :=
  MeetsH F.cfg F.H B F.call (AsIf.GPU.PTX64.Specs.asif_m64_powf_tie.heap.post args h)
    fun off vs K => F.Kept args h off vs K ∧ F.Left args h off vs K < n

theorem F.goal1 (e : F.Calls X)
    (p : InvA 8 (result asif_m64_powf_tie [xm, xe, i, ym, ye, zm, ze]) zm h [n, a, r] K) :
    F.prog1.wpH X (F.Goal X.base [xm, xe, i, ym, ye, zm, ze] h 2000) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [n, a, r]) := by
  unfold F.prog1
  tie_start 8 e p a zm

theorem F.goal2 (e : F.Calls X)
    (u8 : u.toNat % 8 = 0) (w8 : w.toNat % 8 = 0)
    (p : InvB 8 (result asif_m64_powf_tie [xm, xe, i, ym, ye, zm, ze]) zm h [m, a, r, u, w] K) :
    F.prog2.wpH X (F.Goal X.base [xm, xe, i, ym, ye, zm, ze] h (1000 + m.toNat)) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [m, a, r, u, w]) := by
  unfold F.prog2
  tie_first 8 e p u8 w8 u a

theorem F.goal3 (e : F.Calls X)
    (u8 : u.toNat % 8 = 0) (w8 : w.toNat % 8 = 0)
    (p : InvC 8 (result asif_m64_powf_tie [xm, xe, i, ym, ye, zm, ze]) zm h [k, r, u, w] K) :
    F.prog3.wpH X (F.Goal X.base [xm, xe, i, ym, ye, zm, ze] h (564 - k.toNat)) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [k, r, u, w]) := by
  unfold F.prog3
  tie_second 8 e p u8 w8 w zm

theorem F.goal4 (e : F.Calls X)
    (u8 : u.toNat % 8 = 0) (w8 : w.toNat % 8 = 0)
    (p : InvD 8 8 (result asif_m64_powf_tie [xm, xe, i, ym, ye, zm, ze]) h [j, d, u, w] K) :
    F.prog4.wpH X (F.Goal X.base [xm, xe, i, ym, ye, zm, ze] h (300 - j.toNat)) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [j, d, u, w]) := by
  unfold F.prog4
  tie_third 64 e p u8 w8 (result asif_m64_powf_tie [xm, xe, i, ym, ye, zm, ze])
    j u w

abbrev D.Kept := Inv 32 62 77 93 asif_m64_pow_tie
abbrev D.Left := left 62 77 93

/-- The goal at a head where the measure is `n`. -/
abbrev D.Goal (B : W64) (args : List W64) (h : Heap) (n : Nat) : Post :=
  MeetsH D.cfg D.H B D.call (AsIf.GPU.PTX64.Specs.asif_m64_pow_tie.heap.post args h)
    fun off vs K => D.Kept args h off vs K ∧ D.Left args h off vs K < n

theorem D.goal1 (e : D.Calls X)
    (p : InvA 32 (result asif_m64_pow_tie [xm, xe, i, ym, ye, zm, ze]) zm h [n, a, r] K) :
    D.prog1.wpH X (D.Goal X.base [xm, xe, i, ym, ye, zm, ze] h 2000) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [n, a, r]) := by
  unfold D.prog1
  tie_start 32 e p a zm

theorem D.goal2 (e : D.Calls X)
    (u8 : u.toNat % 8 = 0) (w8 : w.toNat % 8 = 0)
    (p : InvB 32 (result asif_m64_pow_tie [xm, xe, i, ym, ye, zm, ze]) zm h [m, a, r, u, w] K) :
    D.prog2.wpH X (D.Goal X.base [xm, xe, i, ym, ye, zm, ze] h (1000 + m.toNat)) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [m, a, r, u, w]) := by
  unfold D.prog2
  tie_first 32 e p u8 w8 u a

theorem D.goal3 (e : D.Calls X)
    (u8 : u.toNat % 8 = 0) (w8 : w.toNat % 8 = 0)
    (p : InvC 32 (result asif_m64_pow_tie [xm, xe, i, ym, ye, zm, ze]) zm h [k, r, u, w] K) :
    D.prog3.wpH X (D.Goal X.base [xm, xe, i, ym, ye, zm, ze] h (564 - k.toNat)) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [k, r, u, w]) := by
  unfold D.prog3
  tie_second 32 e p u8 w8 w zm

theorem D.goal4 (e : D.Calls X)
    (u8 : u.toNat % 8 = 0) (w8 : w.toNat % 8 = 0)
    (p : InvD 32 8 (result asif_m64_pow_tie [xm, xe, i, ym, ye, zm, ze]) h [j, d, u, w] K) :
    D.prog4.wpH X (D.Goal X.base [xm, xe, i, ym, ye, zm, ze] h (300 - j.toNat)) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [j, d, u, w]) := by
  unfold D.prog4
  tie_third 256 e p u8 w8 (result asif_m64_pow_tie [xm, xe, i, ym, ye, zm, ze])
    j u w

/-- What the tests leave, for every heap. -/
def F.Open (args : List W64) (off : Nat) (vs : List W64) : Prop :=
  ∀ K, F.Kept args K off vs K ∧ F.Left args K off vs K < 3000

theorem F.opened (xm xe i ym ye zm ze n a : W64) (r : W)
    (eq : asif_m64_powf_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ = equal 8 a zm n r.toNat)
    (few : r.toNat ≤ 5) (le : n.toNat ≤ 34) :
    F.Open [xm, xe, i, ym, ye, zm, ze] 60 [n, a, up r] := fun K =>
  have p : InvA 8 (result asif_m64_powf_tie [xm, xe, i, ym, ye, zm, ze]) zm K [n, a, up r] K := by
    refine ⟨?_, ?_, le, rfl⟩
    · rw [Machine.toNat_up]; exact eq
    · rw [Machine.toNat_up]; exact few
  ⟨⟨p, trivial⟩, (by decide : 2000 < 3000)⟩

/-- What the tests leave, for every heap. -/
def D.Open (args : List W64) (off : Nat) (vs : List W64) : Prop :=
  ∀ K, D.Kept args K off vs K ∧ D.Left args K off vs K < 3000

theorem D.opened (xm xe i ym ye zm ze n a : W64) (r : W)
    (eq : asif_m64_pow_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ = equal 32 a zm n r.toNat)
    (few : r.toNat ≤ 5) (le : n.toNat ≤ 34) :
    D.Open [xm, xe, i, ym, ye, zm, ze] 62 [n, a, up r] := fun K =>
  have p : InvA 32 (result asif_m64_pow_tie [xm, xe, i, ym, ye, zm, ze]) zm K [n, a, up r] K := by
    refine ⟨?_, ?_, le, rfl⟩
    · rw [Machine.toNat_up]; exact eq
    · rw [Machine.toNat_up]; exact few
  ⟨⟨p, trivial⟩, (by decide : 2000 < 3000)⟩

end

end PowTie

open PowTie in
attribute [local irreducible] Prog.wp Prog.wpH in
/-- **The PTX text of `asif_m64_powf_tie` is right.** -/
theorem powf_tie {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_powf_tie Specs.asif_m64_powf_tie := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := hs) (H := F.H) (q := F.body)
    Nat.lt_wfRel.wf F.Kept F.Left F.first.eq (by decide +kernel) F.goes (by decide +kernel)
    .nil (.cons (h.find _ Lib.asif_m64_limbs.mem) (limbs h y)
      (.cons (h.find _ Lib.asif_m64_mul_limb.mem) mul_limb
        (.cons (h.find _ Lib.asif_m64_free.mem) (free h y) .nil))) rfl ?_ ?_
  · intro X K args regs ret _ hr e hl hp
    exact no_heap (fun off vs (q : off = 11 ∧ Zeros args vs) => by
      obtain ⟨rfl, q⟩ := q
      exact ⟨q, rfl⟩) (F.first_goal X.toCtx args regs ret hr (congrArg Sym.Specs.fn e)
        (congrArg Sym.Specs.pre e) hl hp)
  · intro X h K args regs ret _ hr e hl hp d hd vs hv p
    have hf := congrArg Sym.Specs.fn e
    have hq := congrArg Sym.Specs.pre e
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨p, rfl⟩ := p
      exact no_heap (fun off vs (q : off = 20 ∧ Zeros args vs) => by
        obtain ⟨rfl, q⟩ := q
        exact ⟨⟨q, rfl⟩, (by decide : 3000 < 4000)⟩)
        (F.zerosX_goal X.toCtx args regs ret hr hf hq hl hp vs hv p)
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨p, rfl⟩ := p
      have m : 3000 = F.Left args K 20 vs K := rfl
      exact no_heap (J := F.Open args) (fun off vs q => ⟨(q K).1, Nat.lt_of_lt_of_eq (q K).2 m⟩)
        (F.zerosY_goal F.opened X.toCtx args regs ret hr hf hq hl hp vs hv p)
    match args, hl with
    | [xm, xe, i, ym, ye, zm, ze], _ => ?_
    rcases List.mem_cons.1 hd with rfl | hd
    · match vs, hv, p with
      | [n, a, r], _, p => exact F.goal1 e p.1
    rcases List.mem_cons.1 hd with rfl | hd
    · match vs, hv, p with
      | [m, a, r, u, w], _, p => exact F.goal2 e p.2.1 p.2.2 p.1
    rcases List.mem_cons.1 hd with rfl | hd
    · match vs, hv, p with
      | [k, r, u, w], _, p => exact F.goal3 e p.2.1 p.2.2 p.1
    · cases List.mem_singleton.1 hd
      match vs, hv, p with
      | [j, d, u, w], _, p => exact F.goal4 e p.2.1 p.2.2 p.1

open PowTie in
attribute [local irreducible] Prog.wp Prog.wpH in
/-- **The PTX text of `asif_m64_pow_tie` is right.** -/
theorem pow_tie {W : World} (h : HasMath64 W) (y : System W) :
    Fulfils W Lib.asif_m64_pow_tie Specs.asif_m64_pow_tie := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := hs) (H := D.H) (q := D.body)
    Nat.lt_wfRel.wf D.Kept D.Left D.first.eq (by decide +kernel) D.goes (by decide +kernel)
    .nil (.cons (h.find _ Lib.asif_m64_limbs.mem) (limbs h y)
      (.cons (h.find _ Lib.asif_m64_mul_limb.mem) mul_limb
        (.cons (h.find _ Lib.asif_m64_free.mem) (free h y) .nil))) rfl ?_ ?_
  · intro X K args regs ret _ hr e hl hp
    exact no_heap (fun off vs (q : off = 11 ∧ Zeros args vs) => by
      obtain ⟨rfl, q⟩ := q
      exact ⟨q, rfl⟩) (D.first_goal X.toCtx args regs ret hr (congrArg Sym.Specs.fn e)
        (congrArg Sym.Specs.pre e) hl hp)
  · intro X h K args regs ret _ hr e hl hp d hd vs hv p
    have hf := congrArg Sym.Specs.fn e
    have hq := congrArg Sym.Specs.pre e
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨p, rfl⟩ := p
      exact no_heap (fun off vs (q : off = 20 ∧ Zeros args vs) => by
        obtain ⟨rfl, q⟩ := q
        exact ⟨⟨q, rfl⟩, (by decide : 3000 < 4000)⟩)
        (D.zerosX_goal X.toCtx args regs ret hr hf hq hl hp vs hv p)
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨p, rfl⟩ := p
      have m : 3000 = D.Left args K 20 vs K := rfl
      exact no_heap (J := D.Open args) (fun off vs q => ⟨(q K).1, Nat.lt_of_lt_of_eq (q K).2 m⟩)
        (D.zerosY_goal D.opened X.toCtx args regs ret hr hf hq hl hp vs hv p)
    match args, hl with
    | [xm, xe, i, ym, ye, zm, ze], _ => ?_
    rcases List.mem_cons.1 hd with rfl | hd
    · match vs, hv, p with
      | [n, a, r], _, p => exact D.goal1 e p.1
    rcases List.mem_cons.1 hd with rfl | hd
    · match vs, hv, p with
      | [m, a, r, u, w], _, p => exact D.goal2 e p.2.1 p.2.2 p.1
    rcases List.mem_cons.1 hd with rfl | hd
    · match vs, hv, p with
      | [k, r, u, w], _, p => exact D.goal3 e p.2.1 p.2.2 p.1
    · cases List.mem_singleton.1 hd
      match vs, hv, p with
      | [j, d, u, w], _, p => exact D.goal4 e p.2.1 p.2.2 p.1

end AsIf.GPU.PTX64.Machine64
