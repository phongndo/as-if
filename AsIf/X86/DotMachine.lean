import AsIf.X86.Dot

/-!
Unmasked EVEX operations for BF16 products and reductions. Register
indices 0..31 name 512-bit vectors, each with 16 binary32 lanes. The
decoder never uses a larger register or lane. Narrow destinations zero
the rest of the vector. Memory accesses use `base + rax + disp` and
require an explicit, nonwrapping read permission. There are no stores.

The decoder accepts four kinds of floating-point instruction. VDPBF16PS ignores
MXCSR. VADDPS, VADDPD and VCVTPD2PS carry embedded round-to-nearest with
exceptions suppressed, and VCVTPS2PD carries exception suppression. The rounding
control in MXCSR therefore has no effect. DAZ and FTZ still apply to the last
four, so the theorems that use them assume both clear with a field named
`gradual`. All four rounding controls are covered.
-/

namespace AsIf.X86.Dot

abbrev Bank := Nat → Vec

def Bank.put (z : Bank) (d : Nat) (v : Vec) : Bank :=
  fun i => if i = d then v else z i

def toDouble (x : Vec) (i : Nat) : QWord :=
  BitVec.ofNat 64 ((x (2*i)).toNat + 2^32 * (x (2*i+1)).toNat)

def ofDouble (x : Nat → QWord) : Vec := fun i =>
  let v := (x (i/2)).toNat
  BitVec.ofNat 32 (if i % 2 = 0 then v else v / 2^32)

theorem double_lane (x : Nat → QWord) (i : Nat) : toDouble (ofDouble x) i = x i := by
  rw [← BitVec.toNat_inj]
  simp only [toDouble, ofDouble, BitVec.toNat_ofNat,
    show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
    ite_eq_left (show 2*i%2 = 0 by omega),
    ite_eq_right (show ¬ (2*i+1)%2 = 0 by omega)]
  have : (x i).toNat < 2^64 := (x i).isLt
  omega

def select (imm slot : Nat) := imm / 4^slot % 4

/-- VSHUFF32x4: select four 128-bit blocks from the two sources. -/
def blocks (imm : Nat) (a b : Vec) : Vec := fun i =>
  (if i < 8 then a else b) (4 * select imm (i/4) + i%4)

/-- VSHUFPS: select four words independently inside each 128-bit block. -/
def words (imm : Nat) (a b : Vec) : Vec := fun i =>
  (if i%4 < 2 then a else b) (4 * (i/4) + select imm (i%4))

def first8 (v : Vec) : Vec := fun i => if i < 8 then v i else 0

inductive Op where
  | lea (d base : Reg) -- [base + 2*rdx]
  | clear              -- xor eax, eax
  | advance (delta : QWord) -- add rax, imm32
  | sub (delta : QWord)     -- sub rdx, imm8
  | zero (d : Nat)     -- vxorps with identical sources
  | load (d : Nat) (base : Reg) (disp : Nat)
  | dot (d a b : Nat)
  | shuf4 (d a b imm : Nat)
  | shuf (d a b imm : Nat)
  | plus (d a b : Nat)
  | extract (d a imm : Nat)
  | widen (d a : Nat)
  | plusD (d a b : Nat)
  | narrow (d a : Nat)
  deriving DecidableEq, Repr

structure State extends Core where
  z : Bank

def addr (s : Core) (base : Reg) (disp : Nat) :=
  (s.reg base).toNat + (s.reg rax).toNat + disp

def State.put (s : State) (d : Nat) (v : Vec) := { s with z := s.z.put d v }

def loaded (s : Core) (base : Reg) (disp : Nat) : Vec := fun i =>
  if i < 16 then readD s.mem (addr s base disp + 4*i) else 0

def step (f : Arithmetic) (s : State) : Op → State
  | .lea d base => { s with toCore := s.write d (s.reg base + 2 * s.reg rdx) }
  | .clear => { s with toCore := { s.write rax 0 with cf := false, zf := true } }
  | .advance delta =>
    let y := s.reg rax + delta
    { s with toCore := { s.write rax y with
        cf := decide ((s.reg rax).toNat + delta.toNat ≥ 2^64), zf := y == 0 } }
  | .sub delta =>
    let y := s.reg rdx - delta
    { s with toCore := { s.write rdx y with
        cf := decide ((s.reg rdx).toNat < delta.toNat), zf := y == 0 } }
  | .zero d => s.put d (fun _ => 0)
  | .load d base disp => s.put d (loaded s.toCore base disp)
  | .dot d a b => s.put d fun i => f.dp (s.z d i) (s.z a i) (s.z b i)
  | .shuf4 d a b imm => s.put d (blocks imm (s.z a) (s.z b))
  | .shuf d a b imm => s.put d (words imm (s.z a) (s.z b))
  | .plus d a b => s.put d fun i => f.add (s.z a i) (s.z b i)
  | .extract d a imm => s.put d (first8 fun i => s.z a (8 * (imm%2) + i))
  | .widen d a => s.put d (ofDouble fun i => f.ext (s.z a i))
  | .plusD d a b => s.put d (ofDouble fun i => f.addD (toDouble (s.z a) i) (toDouble (s.z b) i))
  | .narrow d a => s.put d (first8 fun i => f.trunc (toDouble (s.z a) i))

def eval (f : Arithmetic) (s : State) (ops : List Op) := ops.foldl (step f) s

theorem eval_append (f : Arithmetic) (s : State) (xs ys : List Op) :
    eval f s (xs ++ ys) = eval f (eval f s xs) ys := List.foldl_append

structure Permissions where
  read : Nat → Nat → Prop
  stack : Nat → Prop

def Allowed (p : Permissions) (s : State) : Op → Prop
  | .load _ base disp => p.read (addr s.toCore base disp) 64
  | _ => True

def Safe (f : Arithmetic) (p : Permissions) (s : State) : List Op → Prop
  | [] => True
  | op :: ops => Allowed p s op ∧ Safe f p (step f s op) ops

theorem safe_append (f : Arithmetic) (p : Permissions) (s : State) (xs ys : List Op) :
    Safe f p s (xs ++ ys) ↔ Safe f p s xs ∧ Safe f p (eval f s xs) ys := by
  induction xs generalizing s with
  | nil => simp [Safe, eval]
  | cons x xs ih => simp only [List.cons_append, Safe, ih, and_assoc, eval, List.foldl_cons]

end AsIf.X86.Dot
