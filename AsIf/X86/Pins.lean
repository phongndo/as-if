import AsIf.X86.Lanes

/-!
The two Q8_0 scale loads in the Clang 23 x86-64 row loop of
`kernels/x86_64/nv_q8_direct.h` (-O3 -march=znver5 -ffp-contract=off).

This is a dataflow slice. Its bytes concatenate the selected instructions
in order, with no claim about intervening instructions or the whole loop.
The observation records two-byte read addresses and the final contents of
YMM10 and YMM11 (including VEX upper clearing). It excludes scratch values,
MXCSR status, traps and timing. Ordinary accessible, nonwrapping reads are
required for interpreting the natural addresses as machine addresses.

The arithmetic parameters are total lane functions on all bit patterns.
They may implement any fixed rounding mode and handling of exceptional
values. The result requires nontrapping execution with no dependence on
other lanes or accrued status. The two executions may set different flags.
-/

namespace AsIf.X86.Pins

/-- Replace one lane, retaining all other lanes of the merge source. -/
def overwrite {I A : Type} [DecidableEq I] (k : I) (x : A) (old : I → A) : I → A :=
  fun i => if i = k then x else old i

/-- A merge source can be chosen arbitrarily for every inserted value
exactly when the continuation depends only on the overwritten lane.
The continuation can include shuffles, upper clearing and the observer. -/
theorem substitute_iff {I A B : Type} [DecidableEq I] (k : I) (use : (I → A) → B) :
    (∀ x a b, use (overwrite k x a) = use (overwrite k x b)) ↔
      ∀ a b, a k = b k → use a = use b := by
  have self (a : I → A) : overwrite k (a k) a = a := by
    funext i
    by_cases h : i = k <;> simp [overwrite, h]
  constructor
  · intro h a b eq
    have e := h (a k) a b
    rw [self a, eq, self b] at e
    exact e
  · intro h x a b
    exact h _ _ (by simp [overwrite])

structure Arithmetic where
  widen : Word → DWord
  mul : DWord → DWord → DWord

def xmm (a : Zmm) : Zmm := fun i => if i < 8 then a i else 0

def pinsrw (a : Zmm) (x : Word) (imm : Byte) : Zmm :=
  xmm (overwrite (imm.toNat % 8) x a)

def unpcklwd (a b : Zmm) : Zmm :=
  xmm fun i => (if i % 2 = 0 then a else b) (i / 2)

def cvtph2ps (f : Arithmetic) (a : Zmm) : Zmm :=
  Zmm.ofDwords fun i => if i < 4 then f.widen (a i) else 0

def mulps (f : Arithmetic) (a b : Zmm) : Zmm :=
  Zmm.ofDwords fun i => if i < 4 then f.mul (a.dword i) (b.dword i) else 0

def movshdup (a : Zmm) : Zmm :=
  Zmm.ofDwords fun i => if i < 4 then a.dword (2 * (i / 2) + 1) else 0

def splat (x : DWord) : Zmm := Zmm.ofDwords fun i => if i < 8 then x else 0

def broadcastss (a : Zmm) : Zmm := splat (a.dword 0)

/-- Consumer of the two insertions. All four widened lanes participate in
the packed multiplication. The two broadcasts select different products. -/
def broadcasts (f : Arithmetic) (factor a b : Zmm) : Zmm × Zmm :=
  let p := mulps f (cvtph2ps f (unpcklwd a b)) factor
  (broadcastss p, broadcastss (movshdup p))

theorem live (f : Arithmetic) (factor a b : Zmm) :
    broadcasts f factor a b =
      (splat (f.mul (f.widen (a 0)) (factor.dword 0)),
       splat (f.mul (f.widen (b 0)) (factor.dword 1))) := by
  simp only [broadcasts, broadcastss, mulps, cvtph2ps, movshdup, Zmm.dword_of]
  rfl

/-- The two merge operands may change independently. Neither has to be
zero, nor need they be the same register or have related bit patterns. -/
theorem substitute (f : Arithmetic) (factor a b c d : Zmm) (x y : Word) :
    broadcasts f factor (pinsrw a x 0) (pinsrw b y 0) =
      broadcasts f factor (pinsrw c x 0) (pinsrw d y 0) := by
  have left := (substitute_iff 0 (fun u => broadcasts f factor (xmm u) (pinsrw b y 0))).mpr
    (by intro u v h; rw [live, live]; simp [xmm, h])
  have right := (substitute_iff 0 (fun u => broadcasts f factor (pinsrw c x 0) (xmm u))).mpr
    (by intro u v h; rw [live, live]; simp [xmm, h])
  exact (left x a c).trans (right y b d)

/-- The discarded converter inputs still contain data. Even changing only
word 1 of a merge operand can change a packed FP input. -/
theorem discarded (a b : Zmm) (x y : Word) :
    let v := unpcklwd (pinsrw a x 0) (pinsrw b y 0)
    v 2 = a 1 ∧ v 3 = b 1 := ⟨rfl, rfl⟩

theorem upper_word (v : Zmm) (i : Nat) :
    (v (2*i+1)).toNat = (v.dword i).toNat / 65536 := by
  have lo := (v (2*i)).isLt
  have hi := (v (2*i+1)).isLt
  simp only [Zmm.dword, BitVec.toNat_ofNat]
  omega

/-- Clearing the sign bit is reduction modulo 2^15 or 2^31 respectively.
The threshold is exact for either sign, including equality (half infinity). -/
theorem upper_finite_iff (v : Zmm) :
    (v 1).toNat % 0x8000 < 0x7c00 ↔ (v.dword 0).toNat % 0x80000000 < 0x7c000000 := by
  have h : (v 1).toNat = (v.dword 0).toNat / 65536 := upper_word v 0
  omega

theorem discarded_finite_iff (a : Zmm) (x y : Word) :
    let v := unpcklwd (pinsrw a x 0) (pinsrw a y 0)
    ((v 2).toNat % 0x8000 < 0x7c00 ∧ (v 3).toNat % 0x8000 < 0x7c00) ↔
      (a.dword 0).toNat % 0x80000000 < 0x7c000000 := by
  rw [← upper_finite_iff]
  exact and_self_iff

/-- Moving the first insertion to lane 1 exposes the old low word.
This is observable exactly when the scaled words differ. -/
theorem wrong_immediate (f : Arithmetic) (factor a b : Zmm) (x y : Word) :
    broadcasts f factor (pinsrw a x 1) (pinsrw b y 0) =
      broadcasts f factor (pinsrw a x 0) (pinsrw b y 0) ↔
    f.mul (f.widen (a 0)) (factor.dword 0) = f.mul (f.widen x) (factor.dword 0) := by
  rw [live, live]
  constructor
  · intro he
    have low := congrArg (fun p : Zmm × Zmm => p.1.dword 0) he
    simp only [splat, Zmm.dword_of] at low
    exact low
  · intro h
    exact congrArg (fun w => (splat w, splat (f.mul (f.widen y) (factor.dword 1)))) h

/-! ## Selected long-mode VEX forms

The partial decoder accepts only the widths and operand forms below.
VEX.X is unextended, W=0. The SIB has scale 1 and both base and index,
with no displacement or a nonnegative byte displacement. A disp8 is
unscaled here. Unused vvvv fields must be encoded as 1111.
-/

inductive Op where
  | insert (d merge base index : Reg) (disp : Nat) (imm : Byte)
  | unpack (d a b : Reg)
  | widen (d a : Reg)
  | mul (d a b : Reg)
  | broadcast (d a : Reg)
  | duplicate (d a : Reg)
  deriving DecidableEq, Repr

private def ext (p : Byte) (bit : Nat) (field : Reg) : Reg :=
  ⟨8 * (1 - p.toNat / 2^bit % 2) + field.val % 8, by omega⟩

private def vvvv (p : Byte) : Reg := ⟨15 - p.toNat / 8 % 16, by omega⟩

private def vex3 (p q opcode m : Byte) (tail : Code) : Option (Op × Code) := do
  guard (p.toNat / 64 % 2 = 1 ∧ q.toNat < 128)
  let d := ext p 7 (regField m)
  let a := vvvv q
  let map := p.toNat % 32
  if m.toNat < 192 then
    guard (map = 1 ∧ q.toNat % 8 = 1 ∧ opcode.toNat = 0xc4 ∧ rmField m = 4)
    let sib :: t := tail | none
    guard (sib.toNat < 64 ∧ regField sib ≠ rsp)
    let base := ext p 5 (rmField sib)
    let index := regField sib
    match m.toNat / 64, t with
    | 0, imm :: rest =>
      guard (rmField sib ≠ rbp)
      return (.insert d a base index 0 imm, rest)
    | 1, off :: imm :: rest =>
      guard (off.toNat < 128)
      return (.insert d a base index off.toNat imm, rest)
    | _, _ => none
  else
    let b := ext p 5 (rmField m)
    match map, q.toNat % 8, opcode.toNat with
    | 1, 1, 0x61 => return (.unpack d a b, tail)
    | 2, 1, 0x13 => guard (a = 0); return (.widen d b, tail)
    | 2, 5, 0x18 => guard (a = 0); return (.broadcast d b, tail)
    | 1, 2, 0x16 => guard (a = 0); return (.duplicate d b, tail)
    | _, _, _ => none

def nextOp : Code → Option (Op × Code)
  | [] => none
  | h :: t => do
    match h.toNat, t with
    | 0xc4, p :: q :: opcode :: m :: tail => vex3 p q opcode m tail
    | 0xc5, p :: opcode :: m :: tail =>
      guard (p.toNat % 8 = 0 ∧ opcode.toNat = 0x59 ∧ m.toNat ≥ 192)
      return (.mul (ext p 7 (regField m)) (vvvv p) (rmField m), tail)
    | _, _ => none

private def decodeAux : Nat → Code → Option (List Op)
  | _, [] => some []
  | 0, _ => none
  | n+1, bytes => do
    let (op, rest) ← nextOp bytes
    return op :: (← decodeAux n rest)

def decode (bytes : Code) : Option (List Op) := decodeAux bytes.length bytes

/-- Both edits only change the byte containing inverted vvvv. -/
def bytes (p : Byte) : Code :=
  [0xc4, 0x41, p,    0xc4, 0x1c, 0x19, 0x00,
   0xc4, 0x41, p,    0xc4, 0x64, 0x19, 0x22, 0x00,
   0xc4, 0x41, 0x21, 0x61, 0xdc,
   0xc4, 0x42, 0x79, 0x13, 0xdb,
   0xc5, 0x20, 0x59, 0xdb,
   0xc4, 0x42, 0x7d, 0x18, 0xd3,
   0xc4, 0x41, 0x7a, 0x16, 0xdb,
   0xc4, 0x42, 0x7d, 0x18, 0xdb]

def ops (a b : Reg) : List Op :=
  [.insert 11 a 9 rbx 0 0, .insert 12 b 9 rbx 34 0,
   .unpack 11 11 12, .widen 11 11, .mul 11 11 3,
   .broadcast 10 11, .duplicate 11 11, .broadcast 11 11]

theorem decoded :
    decode (bytes 0x79) = some (ops 0 0) ∧ decode (bytes 0x69) = some (ops 2 2) := by
  decide +kernel

/-! ## Read addresses and observable results -/

abbrev Bank := Reg → Zmm

def put (z : Bank) (d : Reg) (v : Zmm) : Bank := fun i => if i = d then v else z i

def address (s : Core) (base index : Reg) (disp : Nat) : Nat :=
  (s.reg base).toNat + (s.reg index).toNat + disp

def read16 (s : Core) (addr : Nat) : Word := BitVec.ofNat 16 (readLE s.mem addr 2)

def readAddress (s : Core) : Op → Option Nat
  | .insert _ _ base index disp _ => some (address s base index disp)
  | _ => none

def step (f : Arithmetic) (s : Core) (z : Bank) : Op → Bank
  | .insert d a base index disp imm =>
    put z d (pinsrw (z a) (read16 s (address s base index disp)) imm)
  | .unpack d a b => put z d (unpcklwd (z a) (z b))
  | .widen d a => put z d (cvtph2ps f (z a))
  | .mul d a b => put z d (mulps f (z a) (z b))
  | .broadcast d a => put z d (broadcastss (z a))
  | .duplicate d a => put z d (movshdup (z a))

def observe (f : Arithmetic) (s : Core) (z : Bank) (program : List Op) :
    List Nat × Zmm × Zmm :=
  let out := program.foldl (step f s) z
  (program.filterMap (readAddress s), out 10, out 11)

def run (f : Arithmetic) (s : Core) (z : Bank) (code : Code) :=
  (decode code).map (observe f s z)

/-- This also handles aliasing. A second merge source naming XMM11
reads the result of the first insertion. -/
theorem result (f : Arithmetic) (s : Core) (z : Bank) (a b : Reg) :
    let p := (s.reg 9).toNat + (s.reg rbx).toNat
    observe f s z (ops a b) =
      ([p, p + 34], splat (f.mul (f.widen (read16 s p)) ((z 3).dword 0)),
                     splat (f.mul (f.widen (read16 s (p + 34))) ((z 3).dword 1))) := by
  let p := (s.reg 9).toNat + (s.reg rbx).toNat
  let u := pinsrw (z a) (read16 s p) 0
  let v := pinsrw (put z 11 u b) (read16 s (p + 34)) 0
  exact congrArg (fun pair => ([p, p + 34], pair)) (live f (z 3) u v)

/-- The two concrete byte strings both decode and produce the same pair
of broadcasts. No hypothesis is needed about the contents of XMM0 or XMM2. -/
theorem equivalent (f : Arithmetic) (s : Core) (z : Bank) :
    let p := (s.reg 9).toNat + (s.reg rbx).toNat
    run f s z (bytes 0x79) = run f s z (bytes 0x69) ∧
    run f s z (bytes 0x69) = some
      ([p, p + 34], splat (f.mul (f.widen (read16 s p)) ((z 3).dword 0)),
                     splat (f.mul (f.widen (read16 s (p + 34))) ((z 3).dword 1))) := by
  let p := (s.reg 9).toNat + (s.reg rbx).toNat
  simp only [run, decoded.1, decoded.2, Option.map_some]
  constructor
  · exact congrArg (fun pair => some ([p, p + 34], pair))
      (substitute f (z 3) (z 0) (z 0) (z 2) (z 2) (read16 s p) (read16 s (p + 34)))
  · exact congrArg some (result f s z 2 2)

end AsIf.X86.Pins
