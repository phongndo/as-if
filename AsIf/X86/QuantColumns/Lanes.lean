import AsIf.X86.QuantColumns.Layout
import AsIf.X86.QuantColumns.Lin

/-!
The blocks of the tiles with a symbol for each register.

The instructions of a tile work on each lane alone, and no load follows a store. `sym` runs one of
them on symbols: a vector register holds an expression `E` for its lane, and an integer register a
sum of start values or a word that was loaded. `run_sound` says that the block gives what the
symbols say, and that it is safe if each access in the list may be made. The kernel then evaluates
`symRun`, so no statement for each instruction is needed.
-/

namespace AsIf.X86.QuantColumns

open AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-! ## Symbols -/

/-- One lane of a vector register. `start` is `-(word << 3)`, the start value of a dot product, and
`const` is the constant of 16 bytes at an offset of the function. -/
inductive E where
  | lane (z : ZReg)
  | zero
  | load (a : Lin)
  | spread (a : Lin)
  | start (a : Lin)
  | const (c : Int)
  | half (a : E) (n : Nat)
  | both (a b : E)
  | dp (a b c : E)
  | sum (a b : E)
  | mul (a b : E)
  | plus (a b : E)
  | fma (a b c : E)
  | cvt (a : E)
  deriving DecidableEq, Repr

def E.eval (s : Machine) (i : Fin 16) : E → DWord
  | .lane z => s.zmm z i
  | .zero => 0#32
  | .load a => readD s.mem ((a.eval s).toNat + 4*i.val)
  | .spread a => readD s.mem (a.eval s).toNat
  | .start a => -(readD s.mem (a.eval s).toNat <<< 3)
  | .const c => readD s.mem ((ripAddr s c).toNat + 4*(i.val % 4))
  | .half a n => a.eval s i >>> n
  | .both a b => a.eval s i &&& b.eval s i
  | .dp a b c => dpbusdLane (a.eval s i) (b.eval s i) (c.eval s i)
  | .sum a b => a.eval s i + b.eval s i
  | .mul a b => mul32 (a.eval s i) (b.eval s i)
  | .plus a b => add32 (a.eval s i) (b.eval s i)
  | .fma a b c => fmadd32 (a.eval s i) (b.eval s i) (c.eval s i)
  | .cvt a => cvtdq2ps .rn (a.eval s i)

/-- An integer register: a sum, or a word from memory on its way to `E.start`. -/
inductive G where
  | lin (l : Lin)
  | word (a : Lin)
  | eight (a : Lin)
  | start (a : Lin)
  deriving DecidableEq, Repr

def G.eval (s : Machine) : G → QWord
  | .lin l => l.eval s
  | .word a => (readD s.mem (a.eval s).toNat).setWidth 64
  | .eight a => (readD s.mem (a.eval s).toNat <<< 3).setWidth 64
  | .start a => (-(readD s.mem (a.eval s).toNat <<< 3)).setWidth 64

/-- A read of 64 bytes with an aligned address, of 4 bytes, or of a constant, or a store of 16
words. -/
inductive Acc where
  | wide (a : Lin)
  | word (a : Lin)
  | const (c : Int)
  | out (a : Lin)
  deriving DecidableEq, Repr

def Acc.Ok (p : Permissions) (s : Machine) : Acc → Prop
  | .wide a => p.read (a.eval s).toNat 64 ∧ (a.eval s).toNat % 64 = 0
  | .word a => p.read (a.eval s).toNat 4
  | .const c => p.read (ripAddr s c).toNat 16
  | .out a => ∀ i : Fin 16, p.write ((a.eval s).toNat + 4*i.val) 4

/-- The memory after stores of 16 lanes, the first of the list first. -/
def stored (s : Machine) (w : List (Lin × E)) : Memory :=
  w.foldl (fun m x => writeZMM m (x.1.eval s).toNat fun i => x.2.eval s i) s.mem

/-- `w` lists the stores up to here, and `zf` is the value that the zero flag compares with zero, if
it is known. -/
structure Sym where
  z : ZReg → E
  g : Reg → G
  zf : Option Lin
  w : List (Lin × E)

namespace Sym

/-- At the start each register holds itself. -/
def init : Sym := ⟨.lane, fun r => .lin (.unit r), none, []⟩

def setZ (σ : Sym) (d : ZReg) (e : E) : Sym := { σ with z := fun i => if i = d then e else σ.z i }
def setG (σ : Sym) (d : Reg) (v : G) (f : Option Lin) : Sym :=
  { σ with g := fun r => if r = d then v else σ.g r, zf := f }

def value (σ : Sym) (r : Reg) : Option Lin :=
  match σ.g r with
  | .lin l => some l
  | _ => none

def addr (σ : Sym) (a : Addr) : Option Lin :=
  match a.base, a.index with
  | some b, none => (σ.value b).map (·.shift a.disp)
  | some b, some (r, n) =>
    match σ.value b, σ.value r with
    | some x, some y => some ((x.add (y.times n)).shift a.disp)
    | _, _ => none
  | none, some (r, n) => (σ.value r).map fun y => (y.times n).shift a.disp
  | none, none => none

/-- The address of a load, which must not follow a store. -/
def load (σ : Sym) (a : Addr) : Option Lin := if σ.w = [] then σ.addr a else none

/-- A source operand, with what it reads. -/
def src (σ : Sym) : VecSrc → Option (E × List Acc)
  | .reg z => some (σ.z z, [])
  | .bcst32 a => (σ.load a).map fun l => (.spread l, [.word l])
  | _ => none

/-- An operation on lanes with an unmasked result. -/
def lanes (σ : Sym) (d : ZReg) (k : KReg) (b : VecSrc) (f : E → E) : Option (Sym × List Acc) :=
  if k = 0 then (σ.src b).map fun x => (σ.setZ d (f x.1), x.2) else none

end Sym

/-- One instruction on symbols. -/
def sym (σ : Sym) : Instr → Option (Sym × List Acc)
  | .nop => some (σ, [])
  | .vmovaLoad d a => (σ.load a).map fun l => (σ.setZ d (.load l), [.wide l])
  | .load32 d a => (σ.load a).map fun l => (σ.setG d (.word l) σ.zf, [.word l])
  | .shlImm32 d n =>
    match σ.g d with
    | .word l => if n = 3 then some (σ.setG d (.eight l) none, []) else none
    | _ => none
  | .neg32 d =>
    match σ.g d with
    | .eight l => some (σ.setG d (.start l) none, [])
    | _ => none
  | .vpbcast32GPR d k _ r =>
    match σ.g r with
    | .start l => if k = 0 then some (σ.setZ d (.start l), []) else none
    | _ => none
  | .vpsrl32 d a n => some (σ.setZ d (.half (σ.z a) n), [])
  | .vxor128 d a b => if a = b then some (σ.setZ d .zero, []) else none
  | .vint64 op d k _ a (.reg b) =>
    if op = .band ∧ k = 0 then some (σ.setZ d (.both (σ.z a) (σ.z b)), []) else none
  | .vint32 op d k _ a b => if op = .add then σ.lanes d k b (.sum (σ.z a)) else none
  | .vpdpbusd d k _ a b => σ.lanes d k b (.dp (σ.z d) (σ.z a))
  | .vfp32 op d k _ a b =>
    if op = .mul then σ.lanes d k b (.mul (σ.z a))
    else if op = .add then σ.lanes d k b (.plus (σ.z a)) else none
  | .vfma32 f d k _ a b =>
    if f = .fmadd231 then σ.lanes d k b (fun x => .fma (σ.z a) x (σ.z d)) else none
  | .vcvtdq2ps m d k _ a => if m = .rn then σ.lanes d k a .cvt else none
  | .addImm64 d c => (σ.value d).map fun l => (σ.setG d (.lin (l.shift c.toInt)) none, [])
  | .dec64 d => (σ.value d).map fun l =>
      (σ.setG d (.lin (l.shift (-1))) (some (l.shift (-1))), [])
  | .lea d a => (σ.addr a).map fun l => (σ.setG d (.lin l) σ.zf, [])
  | .vbcst128Rip d c => if σ.w = [] then some (σ.setZ d (.const c), [.const c]) else none
  | .movImm32 d c => some (σ.setG d (.lin ⟨[], c.toNat⟩) σ.zf, [])
  | .xor32 d a => if d = a then some (σ.setG d (.lin ⟨[], 0⟩) none, []) else none
  | .mov64 d a => (σ.value a).map fun l => (σ.setG d (.lin l) σ.zf, [])
  | .shlImm64 d n =>
    if n % 64 = 0 then none
    else (σ.value d).map fun l => (σ.setG d (.lin (l.times (2^(n % 64)))) none, [])
  | .add64 d a =>
    match σ.value d, σ.value a with
    | some x, some y => some (σ.setG d (.lin (x.add y)) none, [])
    | _, _ => none
  | .vmovStore32 a k z =>
    if k = 0 then (σ.addr a).map fun l => ({ σ with w := σ.w ++ [(l, σ.z z)] }, [.out l]) else none
  | _ => none

/-- A block on symbols, with all its accesses. -/
def symRun (σ : Sym) : List Instr → Option (Sym × List Acc)
  | [] => some (σ, [])
  | op :: ops =>
    match sym σ op with
    | none => none
    | some (τ, a) => (symRun τ ops).map fun x => (x.1, a ++ x.2)

/-! ## The symbols say what the machine does -/

/-- The state `s` is what the symbols say, with the start values of `o`. -/
structure Rep (o : Machine) (σ : Sym) (s : Machine) : Prop where
  z : ∀ z i, s.zmm z i = (σ.z z).eval o i
  g : ∀ r, s.reg r = (σ.g r).eval o
  mem : s.mem = stored o σ.w
  mxcsr : s.mxcsr = o.mxcsr
  rip : s.rip = o.rip
  zf : ∀ l, σ.zf = some l → s.zf = (l.eval o == 0)

theorem Rep.init (o : Machine) : Rep o .init o :=
  ⟨fun _ _ => rfl, fun r => (Lin.eval_unit o r).symm, rfl, rfl, rfl, nofun⟩

theorem mask_zero (km : KReg → KVal) (z : Bool) (old res : ZVal) (i : Fin 16) :
    applyMask32 km 0 z old res i = res i := rfl

/-- `VPANDQ` on lanes of 32 bits. -/
theorem and_lane (a b : ZVal) (i : Fin 16) :
    ZVal.ofQWord (fun j => a.toQWord j &&& b.toQWord j) i = a i &&& b i := by
  have key : (fun j => a.toQWord j &&& b.toQWord j) = ZVal.toQWord fun i => a i &&& b i := by
    funext j
    apply BitVec.eq_of_toNat_eq
    simp only [ZVal.toQWord, BitVec.toNat_and, BitVec.toNat_ofNat]
    generalize a ⟨2*j.val, by omega⟩ = x0, a ⟨2*j.val+1, by omega⟩ = x1,
      b ⟨2*j.val, by omega⟩ = y0, b ⟨2*j.val+1, by omega⟩ = y1
    have hx0 := x0.isLt
    have hx1 := x1.isLt
    have hy0 := y0.isLt
    have hy1 := y1.isLt
    have h0 : x0.toNat &&& y0.toNat < 2^32 := Nat.and_lt_two_pow _ hy0
    have h1 : x1.toNat &&& y1.toNat < 2^32 := Nat.and_lt_two_pow _ hy1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have e := Nat.div_add_mod ((x0.toNat + 2^32*x1.toNat) &&& (y0.toNat + 2^32*y1.toNat)) (2^32)
    rw [Nat.and_div_two_pow, Nat.and_mod_two_pow,
      show (x0.toNat + 2^32*x1.toNat) / 2^32 = x1.toNat by omega,
      show (y0.toNat + 2^32*y1.toNat) / 2^32 = y1.toNat by omega,
      show (x0.toNat + 2^32*x1.toNat) % 2^32 = x0.toNat by omega,
      show (y0.toNat + 2^32*y1.toNat) % 2^32 = y0.toNat by omega] at e
    omega
  rw [key, ZVal.ofQWord_toQWord]

namespace Rep

variable {o s : Machine} {σ : Sym}

theorem setZ (R : Rep o σ s) (d : ZReg) {v : ZVal} {e : E} (h : ∀ i, v i = e.eval o i) :
    Rep o (σ.setZ d e) (s.putZMM d v) := by
  refine ⟨fun z i => ?_, R.g, R.mem, R.mxcsr, R.rip, R.zf⟩
  show (if z = d then v else s.zmm z) i = (if z = d then e else σ.z z).eval o i
  split
  · exact h i
  · exact R.z z i

theorem setG (R : Rep o σ s) (d : Reg) {v : QWord} {e : G} (h : v = e.eval o) :
    Rep o (σ.setG d e σ.zf) (s.putGPR d v) := by
  refine ⟨R.z, fun r => ?_, R.mem, R.mxcsr, R.rip, R.zf⟩
  show (if r = d then v else s.reg r) = (if r = d then e else σ.g r).eval o
  split
  · exact h
  · exact R.g r

theorem setF (R : Rep o σ s) (d : Reg) {v : QWord} {e : G} {f : Option Lin} (h : v = e.eval o)
    {cf zf sf of pf : Bool} (hf : ∀ l, f = some l → zf = (l.eval o == 0)) :
    Rep o (σ.setG d e f) ((s.putGPR d v).putFlags cf zf sf of pf) :=
  have T := R.setG d h
  ⟨T.z, T.g, R.mem, R.mxcsr, R.rip, hf⟩

theorem value (R : Rep o σ s) {r : Reg} {l : Lin} (h : σ.value r = some l) :
    s.reg r = l.eval o := by
  have e := R.g r
  unfold Sym.value at h
  split at h
  · next x hx => cases h; rw [e, hx]; rfl
  · cases h

theorem addr (R : Rep o σ s) {a : Addr} {l : Lin} (h : σ.addr a = some l) :
    evalAddr s a = l.eval o := by
  obtain ⟨b, x, d⟩ := a
  unfold Sym.addr at h
  dsimp only at h
  split at h
  · next r =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    show s.reg r + 0#64 + BitVec.ofInt 64 d = _
    rw [R.value hm, Lin.eval_shift, BitVec.add_zero]
  · next r q n =>
    split at h
    · next u v hu hv =>
      cases h
      show s.reg r + s.reg q * BitVec.ofNat 64 n + BitVec.ofInt 64 d = _
      rw [R.value hu, R.value hv, Lin.eval_shift, Lin.eval_add, Lin.eval_times]
    · cases h
  · next r n =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
    show 0#64 + s.reg r * BitVec.ofNat 64 n + BitVec.ofInt 64 d = _
    rw [R.value hm, Lin.eval_shift, Lin.eval_times, BitVec.zero_add]
  · cases h

theorem load (R : Rep o σ s) {a : Addr} {l : Lin} (h : σ.load a = some l) :
    evalAddr s a = l.eval o ∧ s.mem = o.mem := by
  unfold Sym.load at h
  split at h
  · next hw => exact ⟨R.addr h, by rw [R.mem, hw]; rfl⟩
  · cases h

/-- A source operand, and the permission for it. -/
theorem src (R : Rep o σ s) {b : VecSrc} {x : E × List Acc} (h : σ.src b = some x)
    (p : Permissions) :
    (∀ i, evalVecSrc s b i = x.1.eval o i) ∧ ((∀ a ∈ x.2, a.Ok p o) → AllowedSrc p s b) := by
  cases b with
  | reg z => cases h; exact ⟨fun i => R.z z i, fun _ => trivial⟩
  | bcst32 a =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨fun i => ?_, fun g => ?_⟩
    · show readD s.mem (evalAddr s a).toNat = readD o.mem (l.eval o).toNat
      rw [(R.load hl).1, (R.load hl).2]
    · show p.read (evalAddr s a).toNat 4
      rw [(R.load hl).1]
      exact g _ List.mem_cons_self
  | mem | bcst64 => cases h

theorem lanes (R : Rep o σ s) {d : ZReg} {k : KReg} {b : VecSrc} {f : E → E} {y : Sym × List Acc}
    (h : σ.lanes d k b f = some y) (p : Permissions) {z : Bool} {old res : ZVal}
    (hr : ∀ i x, (∀ i, evalVecSrc s b i = E.eval o i x) → res i = (f x).eval o i) :
    Rep o y.1 (s.putZMM d (applyMask32 s.k k z old res)) ∧
      ((∀ a ∈ y.2, a.Ok p o) → AllowedSrc p s b) := by
  unfold Sym.lanes at h
  split at h
  · next hk =>
    subst hk
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨R.setZ d fun i => hr i x.1 (R.src hx p).1, (R.src hx p).2⟩
  · cases h

end Rep

theorem low_word (x : DWord) : (x.setWidth 64).setWidth 32 = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- One instruction: the new state is what the symbols say, and the reads allow it. -/
theorem sym_sound {o s : Machine} {σ : Sym} (R : Rep o σ s) (p : Permissions) {op : Instr}
    {y : Sym × List Acc} (h : sym σ op = some y) :
    Rep o y.1 (step s op) ∧ ((∀ a ∈ y.2, a.Ok p o) → Allowed p s op) := by
  unfold sym at h
  split at h
  · cases h; exact ⟨R, fun _ => trivial⟩
  · next d a =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨R.setZ d fun i => ?_, fun g => ?_⟩
    · show readD s.mem ((evalAddr s a).toNat + 4*i.val) = readD o.mem ((l.eval o).toNat + 4*i.val)
      rw [(R.load hl).1, (R.load hl).2]
    · show p.read (evalAddr s a).toNat 64 ∧ (evalAddr s a).toNat % 64 = 0
      rw [(R.load hl).1]
      exact g _ List.mem_cons_self
  · next d a =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨R.setG d ?_, fun g => ?_⟩
    · show (readD s.mem (evalAddr s a).toNat).setWidth 64 = _
      rw [(R.load hl).1, (R.load hl).2]; rfl
    · show p.read (evalAddr s a).toNat 4
      rw [(R.load hl).1]
      exact g _ List.mem_cons_self
  · next d n =>
    have e := R.g d
    split at h
    · next l hl =>
      split at h
      · next hn =>
        subst hn; cases h
        rw [hl] at e
        refine ⟨R.setF d ?_ nofun, fun _ => trivial⟩
        rw [e]
        show ((((readD o.mem (l.eval o).toNat).setWidth 64).setWidth 32) <<< 3).setWidth 64 = _
        rw [low_word]; rfl
      · cases h
    · cases h
  · next d =>
    have e := R.g d
    split at h
    · next l hl =>
      cases h
      rw [hl] at e
      refine ⟨R.setF d ?_ nofun, fun _ => trivial⟩
      rw [e]
      show (-(((readD o.mem (l.eval o).toNat <<< 3).setWidth 64).setWidth 32)).setWidth 64 = _
      rw [low_word]; rfl
    · cases h
  · next d k z r =>
    have e := R.g r
    split at h
    · next l hl =>
      split at h
      · next hk =>
        subst hk; cases h
        rw [hl] at e
        refine ⟨R.setZ d fun i => ?_, fun _ => trivial⟩
        rw [mask_zero]
        show (s.reg r).setWidth 32 = _
        rw [e]
        exact low_word _
      · cases h
    · cases h
  · next d a n =>
    cases h
    refine ⟨R.setZ d fun i => ?_, fun _ => trivial⟩
    show s.zmm a i >>> n = (σ.z a).eval o i >>> n
    rw [R.z]
  · next d a b =>
    split at h
    · next hab =>
      subst hab; cases h
      refine ⟨R.setZ d fun i => ?_, fun _ => trivial⟩
      show (if i.val < 4 then s.zmm a i ^^^ s.zmm a i else 0#32) = 0#32
      rw [BitVec.xor_self]; exact ite_self _
    · cases h
  · next op d k z a b =>
    split at h
    · next hk =>
      obtain ⟨rfl, rfl⟩ := hk
      cases h
      refine ⟨?_, fun _ => trivial⟩
      show Rep o _ (s.putZMM d (applyMask64 s.k 0 z (s.zmm d)
        (ZVal.ofQWord fun j => (s.zmm a).toQWord j &&& (s.zmm b).toQWord j)))
      refine R.setZ d fun i => ?_
      show ZVal.ofQWord (fun j => (ZVal.ofQWord fun j => (s.zmm a).toQWord j &&&
        (s.zmm b).toQWord j).toQWord j) i = (σ.z a).eval o i &&& (σ.z b).eval o i
      rw [ZVal.ofQWord_toQWord, and_lane, R.z, R.z]
    · cases h
  · next op d k z a b =>
    split at h
    · next hop =>
      subst hop
      exact R.lanes h p fun i x hx => congr (congrArg HAdd.hAdd (R.z a i)) (hx i)
    · cases h
  · next d k z a b =>
    refine R.lanes h p fun i x hx => ?_
    show dpbusdLane (s.zmm d i) (s.zmm a i) (evalVecSrc s b i) = _
    rw [R.z, R.z, hx]; rfl
  · next op d k z a b =>
    split at h
    · next hop =>
      subst hop
      refine R.lanes h p fun i x hx => ?_
      show mul32 (s.zmm a i) (evalVecSrc s b i) = _
      rw [R.z, hx]; rfl
    · split at h
      · next hop =>
        subst hop
        refine R.lanes h p fun i x hx => ?_
        show add32 (s.zmm a i) (evalVecSrc s b i) = _
        rw [R.z, hx]; rfl
      · cases h
  · next f d k z a b =>
    split at h
    · next hf =>
      subst hf
      refine R.lanes h p fun i x hx => ?_
      show fmadd32 (s.zmm a i) (evalVecSrc s b i) (s.zmm d i) = _
      rw [R.z, R.z, hx]; rfl
    · cases h
  · next m d k z a =>
    split at h
    · next hm =>
      subst hm
      refine R.lanes h p fun i x hx => ?_
      show cvtdq2ps .rn (evalVecSrc s a i) = _
      rw [hx]; rfl
    · cases h
  · next d c =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨R.setF d ?_ nofun, fun _ => trivial⟩
    show s.reg d + c = (l.shift c.toInt).eval o
    rw [R.value hl, Lin.eval_shift, BitVec.ofInt_toInt]
  · next d =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    have e : s.reg d - 1 = (l.shift (-1)).eval o := by
      rw [R.value hl, Lin.eval_shift, BitVec.sub_eq_add_neg]; rfl
    refine ⟨R.setF d e fun m hm => ?_, fun _ => trivial⟩
    cases hm
    rw [e]
  · next d a =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨R.setG d (R.addr hl), fun _ => trivial⟩
  · next d c =>
    split at h
    · next hw =>
      cases h
      have m : s.mem = o.mem := by rw [R.mem, hw]; rfl
      refine ⟨R.setZ d fun i => ?_, fun g => ?_⟩
      · show readD s.mem ((s.rip + BitVec.ofInt 64 c).toNat + 4*(i.val % 4)) = _
        rw [m, R.rip]; rfl
      · show p.read (s.rip + BitVec.ofInt 64 c).toNat 16
        rw [R.rip]
        exact g _ List.mem_cons_self
    · cases h
  · next d c =>
    cases h
    refine ⟨R.setG d ?_, fun _ => trivial⟩
    show c.setWidth 64 = 0#64 + BitVec.ofInt 64 (c.toNat : Int)
    rw [BitVec.ofInt_natCast, BitVec.zero_add, BitVec.ofNat_toNat]
  · next d a =>
    split at h
    · next hd =>
      subst hd; cases h
      refine ⟨R.setF d ?_ nofun, fun _ => trivial⟩
      show ((s.reg d).setWidth 32 ^^^ (s.reg d).setWidth 32).setWidth 64 = _
      rw [BitVec.xor_self]; rfl
    · cases h
  · next d a =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨R.setG d (R.value hl), fun _ => trivial⟩
  · next d n =>
    split at h
    · cases h
    · next hn =>
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨?_, fun _ => trivial⟩
      show Rep o _ (if n % 64 = 0 then s else _)
      rw [ite_eq_right hn]
      refine R.setF d ?_ nofun
      show s.reg d <<< (n % 64) = (l.times (2^(n % 64))).eval o
      rw [Lin.eval_times, ← R.value hl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.mul_mod_mod]
  · next d a =>
    split at h
    · next x y hx hy =>
      cases h
      refine ⟨R.setF d ?_ nofun, fun _ => trivial⟩
      show s.reg d + s.reg a = _
      rw [R.value hx, R.value hy]
      exact (Lin.eval_add o x y).symm
    · cases h
  · next a k z =>
    split at h
    · next hk =>
      subst hk
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨⟨R.z, R.g, ?_, R.mxcsr, R.rip, R.zf⟩, fun g i _ => ?_⟩
      · show writeZMMMasked32 s.mem (evalAddr s a).toNat s.k 0 (s.zmm z) = stored o (σ.w ++ _)
        rw [show writeZMMMasked32 s.mem (evalAddr s a).toNat s.k 0 (s.zmm z) =
          writeZMM s.mem (evalAddr s a).toNat (s.zmm z) from writeZMMMasked32_k0 .., R.addr hl,
          R.mem, funext (R.z z), stored, stored, List.foldl_append]
        rfl
      · show p.write ((evalAddr s a).toNat + 4*i.val) 4
        rw [R.addr hl]
        exact g _ List.mem_cons_self i
    · cases h
  · cases h

/-- A block. -/
theorem run_sound {o : Machine} (p : Permissions) : ∀ {ops : List Instr} {s : Machine} {σ : Sym}
    {y : Sym × List Acc}, Rep o σ s → symRun σ ops = some y →
    Rep o y.1 (eval s ops) ∧ ((∀ a ∈ y.2, a.Ok p o) → Safe p s ops)
  | [], _, _, _, R, h => by cases h; exact ⟨R, fun _ => trivial⟩
  | op :: ops, s, σ, y, R, h => by
    unfold symRun at h
    split at h
    · cases h
    · next τ a ha =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      have T := sym_sound R p ha
      have U := run_sound p T.1 hx
      exact ⟨U.1, fun g => ⟨T.2 fun b hb => g b (List.mem_append_left _ hb),
        U.2 fun b hb => g b (List.mem_append_right _ hb)⟩⟩

/-- What the kernel finds for a block. -/
def Found (ops : List Instr) (P : Sym × List Acc → Prop) : Prop :=
  ∃ y, symRun .init ops = some y ∧ P y

theorem found {ops : List Instr} {P : Sym × List Acc → Prop} [DecidablePred P]
    (h : (symRun .init ops).any (fun y => decide (P y)) = true) : Found ops P := by
  unfold Found
  cases e : symRun .init ops with
  | none => rw [e] at h; cases h
  | some y => rw [e] at h; exact ⟨y, rfl, of_decide_eq_true h⟩

end AsIf.X86.QuantColumns
