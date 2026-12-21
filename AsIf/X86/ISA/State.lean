import AsIf.X86.Core

/-!
Unified architectural state for long-mode x86-64 numerical programming
(GPRs, 32×512-bit ZMM vectors, 8 opmask registers `k0..k7`, RFLAGS,
MXCSR, and byte-addressed memory with explicit read/write/stack permissions).

Intel SDM Vol. 1 & Vol. 2 (325383-093US):
- 16 general-purpose 64-bit registers (`RAX..R15`); 32-bit writes zero-extend.
- 32 vector registers (`ZMM0..ZMM31`), viewed as 16×32-bit or 8×64-bit lanes.
  128-bit and 256-bit VEX/EVEX writes zero the upper lanes.
- 8 opmask registers (`k0..k7`), 64 bits wide; `k0` as a writemask means
  unmasked (all lanes active).
- MXCSR control bits. `Machine.nearest` requires round to nearest and gradual
  underflow.
-/

namespace AsIf.X86.ISA

open AsIf.X86

abbrev ZReg := Fin 32
abbrev KReg := Fin 8
abbrev ZVal := Fin 16 → DWord
abbrev KVal := BitVec 64

def ZVal.zero : ZVal := fun _ => 0

def ZVal.broadcast32 (x : DWord) : ZVal := fun _ => x

def ZVal.toQWord (v : ZVal) (i : Fin 8) : QWord :=
  let lo := (v ⟨2 * i.val, by omega⟩).toNat
  let hi := (v ⟨2 * i.val + 1, by omega⟩).toNat
  BitVec.ofNat 64 (lo + 2 ^ 32 * hi)

def ZVal.ofQWord (f : Fin 8 → QWord) : ZVal := fun i =>
  let q := (f ⟨i.val / 2, by omega⟩).toNat
  BitVec.ofNat 32 (if i.val % 2 = 0 then q else q / 2 ^ 32)

def ZVal.broadcast64 (x : QWord) : ZVal := ZVal.ofQWord (fun _ => x)

theorem ZVal.toQWord_ofQWord (f : Fin 8 → QWord) (i : Fin 8) :
    (ZVal.ofQWord f).toQWord i = f i := by
  apply BitVec.eq_of_toNat_eq
  have hi : (⟨2 * i.val / 2, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
  have hi1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
  simp only [toQWord, ofQWord, BitVec.toNat_ofNat, hi, hi1,
    show 2 * i.val % 2 = 0 by omega,
    show (2 * i.val + 1) % 2 = 1 by omega,
    ↓reduceIte, show ¬ (1 = 0) by decide]
  have hlt : (f i).toNat < 2 ^ 64 := (f i).isLt
  omega

theorem ZVal.ofQWord_toQWord (v : ZVal) : ZVal.ofQWord v.toQWord = v := by
  funext i
  apply BitVec.eq_of_toNat_eq
  simp only [ofQWord, toQWord, BitVec.toNat_ofNat]
  by_cases he : i.val % 2 = 0
  · simp only [he, ↓reduceIte]
    have hidx : (⟨2 * (i.val / 2), by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
    rw [hidx]
    have hlo : (v i).toNat < 2 ^ 32 := (v i).isLt
    have hhi : (v ⟨2 * (i.val / 2) + 1, by omega⟩).toNat < 2 ^ 32 :=
      (v ⟨2 * (i.val / 2) + 1, by omega⟩).isLt
    omega
  · simp only [he, ↓reduceIte]
    have hidx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
    rw [hidx]
    have hlo : (v ⟨2 * (i.val / 2), by omega⟩).toNat < 2 ^ 32 :=
      (v ⟨2 * (i.val / 2), by omega⟩).isLt
    have hhi : (v i).toNat < 2 ^ 32 := (v i).isLt
    omega

/-- Mask bit `i` for writemask `k`: `k = 0` (`k0`) always enables every lane. -/
def maskActive (km : KReg → KVal) (k : KReg) (i : Nat) : Bool :=
  if k.val = 0 then true else (km k).getLsbD i

/-- Apply AVX-512 merging or zeroing masking on 16×32-bit lanes. -/
def applyMask32 (km : KReg → KVal) (k : KReg) (zeroing : Bool) (old res : ZVal) : ZVal :=
  fun i => if maskActive km k i.val then res i else if zeroing then 0 else old i

/-- Apply AVX-512 merging or zeroing masking on 8×64-bit lanes. -/
def applyMask64 (km : KReg → KVal) (k : KReg) (zeroing : Bool) (old res : ZVal) : ZVal :=
  ZVal.ofQWord fun i =>
    if maskActive km k i.val then res.toQWord i
    else if zeroing then 0 else old.toQWord i

/-- Little-endian memory reads and writes. -/
def readD (m : Memory) (a : Nat) : DWord := BitVec.ofNat 32 (readLE m a 4)
def readQ (m : Memory) (a : Nat) : QWord := BitVec.ofNat 64 (readLE m a 8)

def readZMM (m : Memory) (a : Nat) : ZVal := fun i => readD m (a + 4 * i.val)

def writeByte (m : Memory) (a : Nat) (b : Byte) : Memory :=
  fun x => if x = a then b else m x

def writeLE (m : Memory) (a : Nat) : Nat → Nat → Memory
  | 0, _ => m
  | n + 1, v => writeLE (writeByte m a (BitVec.ofNat 8 v)) (a + 1) n (v / 256)

def writeU16 (m : Memory) (a : Nat) (v : Word) : Memory := writeLE m a 2 v.toNat
def writeD (m : Memory) (a : Nat) (v : DWord) : Memory := writeLE m a 4 v.toNat
def writeQ (m : Memory) (a : Nat) (v : QWord) : Memory := writeLE m a 8 v.toNat

def writeZMM (m : Memory) (a : Nat) (v : ZVal) : Memory :=
  (List.finRange 16).foldl (fun mem i => writeD mem (a + 4 * i.val) (v i)) m

def writeYMM (m : Memory) (a : Nat) (v : ZVal) : Memory :=
  (List.finRange 8).foldl (fun mem i => writeD mem (a + 4 * i.val) (v ⟨i.val, by omega⟩)) m

def writeZMMMasked32 (m : Memory) (a : Nat) (km : KReg → KVal) (k : KReg) (v : ZVal) : Memory :=
  (List.finRange 16).foldl (fun mem i =>
    if maskActive km k i.val then writeD mem (a + 4 * i.val) (v i) else mem) m

def writeZMMMasked64 (m : Memory) (a : Nat) (km : KReg → KVal) (k : KReg) (v : ZVal) : Memory :=
  (List.finRange 8).foldl (fun mem i =>
    if maskActive km k i.val then writeQ mem (a + 8 * i.val) (v.toQWord i) else mem) m

theorem readLE_writeByte_ne {m : Memory} {a x : Nat} {b : Byte} {n : Nat}
    (h : a < x ∨ x + n ≤ a) : readLE (writeByte m a b) x n = readLE m x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [readLE, writeByte, show x ≠ a by omega, ↓reduceIte]
    rw [ih (by omega)]

theorem readLE_writeLE_disjoint {m : Memory} {a x k n v : Nat}
    (h : a + k ≤ x ∨ x + n ≤ a) :
    readLE (writeLE m a k v) x n = readLE m x n := by
  induction k generalizing m a v with
  | zero => rfl
  | succ k ih =>
    simp only [writeLE]
    rw [ih (by omega), readLE_writeByte_ne (by omega)]

theorem writeByte_comm {m : Memory} {a b : Nat} {u v : Byte} (ne : a ≠ b) :
    writeByte (writeByte m a u) b v = writeByte (writeByte m b v) a u := by
  funext x
  simp only [writeByte]
  by_cases h1 : x = b <;> by_cases h2 : x = a <;> simp [h1, h2]
  · exact absurd (h2.symm.trans h1) ne
  · exact fun h => absurd h.symm ne
  · exact fun h => absurd h ne

theorem writeLE_ne {m : Memory} {a x n v : Nat} (h : x < a ∨ a + n ≤ x) :
    writeLE m a n v x = m x := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    simp only [writeLE]
    rw [ih (by omega), writeByte, ite_eq_right (by omega)]

theorem readLE_writeLE_same (m : Memory) (a n v : Nat) :
    readLE (writeLE m a n v) a n = v % 2 ^ (8 * n) := by
  induction n generalizing m a v with
  | zero => simp [readLE, Nat.mod_one]
  | succ n ih =>
    simp only [writeLE, readLE]
    rw [writeLE_ne (by omega), show writeByte m a (BitVec.ofNat 8 v) a = BitVec.ofNat 8 v by simp [writeByte]]
    rw [ih, BitVec.toNat_ofNat]
    have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.mod_mul]

theorem readD_writeD_same (m : Memory) (a : Nat) (v : DWord) :
    readD (writeD m a v) a = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [readD, writeD, BitVec.toNat_ofNat, readLE_writeLE_same]
  have := v.isLt
  omega

theorem readQ_writeQ_same (m : Memory) (a : Nat) (v : QWord) :
    readQ (writeQ m a v) a = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [readQ, writeQ, BitVec.toNat_ofNat, readLE_writeLE_same]
  have := v.isLt
  omega

theorem readU16_writeU16_same (m : Memory) (a : Nat) (v : Word) :
    BitVec.ofNat 16 (readLE (writeU16 m a v) a 2) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [writeU16, BitVec.toNat_ofNat, readLE_writeLE_same]
  have := v.isLt
  omega

theorem writeYMM_ne {m : Memory} {a x : Nat} {v : ZVal} (h : x < a ∨ a + 32 ≤ x) :
    writeYMM m a v x = m x := by
  have hfold : ∀ (l : List (Fin 8)) (mem : Memory), mem x = m x →
      (l.foldl (fun acc i => writeD acc (a + 4 * i.val) (v ⟨i.val, by omega⟩)) mem) x = m x := by
    intro l
    induction l with
    | nil => intro mem hm; exact hm
    | cons i is ih =>
      intro mem hm
      simp only [List.foldl_cons]
      apply ih
      rw [writeD, writeLE_ne (by omega), hm]
  exact hfold (List.finRange 8) m rfl

theorem readLE_writeYMM_disjoint {m : Memory} {a x n : Nat} {v : ZVal}
    (h : a + 32 ≤ x ∨ x + n ≤ a) :
    readLE (writeYMM m a v) x n = readLE m x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [readLE]
    rw [writeYMM_ne (by omega : x < a ∨ a + 32 ≤ x), ih (by omega)]

theorem readD_writeYMM (m : Memory) (a : Nat) (v : ZVal) (j : Fin 8) :
    readD (writeYMM m a v) (a + 4 * j.val) = v ⟨j.val, by omega⟩ := by
  have hfold : ∀ (l : List (Fin 8)) (mem : Memory),
      l.Nodup →
      (∀ k ∈ l, k ≠ j → readD mem (a + 4 * j.val) = readD mem (a + 4 * j.val)) →
      j ∈ l →
      readD (l.foldl (fun acc i => writeD acc (a + 4 * i.val) (v ⟨i.val, by omega⟩)) mem)
        (a + 4 * j.val) = v ⟨j.val, by omega⟩ := by
    intro l
    induction l with
    | nil => intro _ _ _ hmem; cases hmem
    | cons i is ih =>
      intro mem hnd _ hmem
      simp only [List.foldl_cons]
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · -- `i = j`, and `j ∉ is`, so subsequent writes are disjoint from `a + 4*j`
        have hkeep : ∀ (ls : List (Fin 8)) (mm : Memory),
            j ∉ ls →
            readD (ls.foldl (fun acc k => writeD acc (a + 4 * k.val) (v ⟨k.val, by omega⟩)) mm)
              (a + 4 * j.val) = readD mm (a + 4 * j.val) := by
          intro ls
          induction ls with
          | nil => intro _ _; rfl
          | cons k ks ihk =>
            intro mm hnot
            simp only [List.foldl_cons]
            rw [ihk _ (fun h => hnot (List.mem_cons_of_mem _ h))]
            have hne : k.val ≠ j.val := fun h => hnot (by rw [← Fin.ext h]; exact List.mem_cons_self)
            simp only [readD, writeD]
            rw [readLE_writeLE_disjoint (by omega)]
        rw [hkeep is _ hnd.1, readD_writeD_same]
      · exact ih _ hnd.2 (fun _ _ _ => rfl) hmem'
  exact hfold (List.finRange 8) m (List.nodup_finRange 8) (fun _ _ _ => rfl) (List.mem_finRange j)

theorem writeZMM_ne {m : Memory} {a x : Nat} {v : ZVal} (h : x < a ∨ a + 64 ≤ x) :
    writeZMM m a v x = m x := by
  have hfold : ∀ (l : List (Fin 16)) (mem : Memory), mem x = m x →
      (l.foldl (fun acc i => writeD acc (a + 4 * i.val) (v i)) mem) x = m x := by
    intro l
    induction l with
    | nil => intro mem hm; exact hm
    | cons i is ih =>
      intro mem hm
      simp only [List.foldl_cons]
      apply ih
      rw [writeD, writeLE_ne (by omega), hm]
  exact hfold (List.finRange 16) m rfl

theorem readLE_writeZMM_disjoint {m : Memory} {a x n : Nat} {v : ZVal}
    (h : a + 64 ≤ x ∨ x + n ≤ a) :
    readLE (writeZMM m a v) x n = readLE m x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [readLE]
    rw [writeZMM_ne (by omega : x < a ∨ a + 64 ≤ x), ih (by omega)]

theorem readD_writeZMM (m : Memory) (a : Nat) (v : ZVal) (j : Fin 16) :
    readD (writeZMM m a v) (a + 4 * j.val) = v j := by
  have hfold : ∀ (l : List (Fin 16)) (mem : Memory),
      l.Nodup → j ∈ l →
      readD (l.foldl (fun acc i => writeD acc (a + 4 * i.val) (v i)) mem)
        (a + 4 * j.val) = v j := by
    intro l
    induction l with
    | nil => intro _ _ hmem; cases hmem
    | cons i is ih =>
      intro mem hnd hmem
      simp only [List.foldl_cons]
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hkeep : ∀ (ls : List (Fin 16)) (mm : Memory),
            j ∉ ls →
            readD (ls.foldl (fun acc k => writeD acc (a + 4 * k.val) (v k)) mm)
              (a + 4 * j.val) = readD mm (a + 4 * j.val) := by
          intro ls
          induction ls with
          | nil => intro _ _; rfl
          | cons k ks ihk =>
            intro mm hnot
            simp only [List.foldl_cons]
            rw [ihk _ (fun h => hnot (List.mem_cons_of_mem _ h))]
            have hne : k.val ≠ j.val := fun h => hnot (by rw [← Fin.ext h]; exact List.mem_cons_self)
            simp only [readD, writeD]
            rw [readLE_writeLE_disjoint (by omega)]
        rw [hkeep is _ hnd.1, readD_writeD_same]
      · exact ih _ hnd.2 hmem'
  exact hfold (List.finRange 16) m (List.nodup_finRange 16) (List.mem_finRange j)

theorem writeZMMMasked32_k0 (m : Memory) (a : Nat) (km : KReg → KVal) (v : ZVal) :
    writeZMMMasked32 m a km ⟨0, by decide⟩ v = writeZMM m a v := by
  unfold writeZMMMasked32 writeZMM
  simp [maskActive]

/-- Full architectural state of the unified x86-64 numerical ISA model.
The arithmetic in `FloatOps` rounds to nearest and keeps subnormals, so a
state exists only while MXCSR selects that mode: DAZ (bit 6), RC (bits
13 and 14) and FTZ (bit 15) are clear. No modeled instruction writes MXCSR.
Hardware sets the sticky exception bits 5:0, which the model does not track. The
model also assumes that exceptions are masked. -/
structure Machine extends Core where
  nearest : mxcsr &&& 0xe040 = 0
  zmm : ZReg → ZVal
  k : KReg → KVal
  sf : Bool
  of : Bool
  pf : Bool

/-- Pop the return address into RIP. -/
def Machine.ret (s : Machine) : Machine :=
  { s with toCore := s.toCore.ret }

def Machine.putGPR (s : Machine) (r : Reg) (v : QWord) : Machine :=
  { s with toCore := s.toCore.write r v }

def Machine.putGPR32 (s : Machine) (r : Reg) (v : DWord) : Machine :=
  { s with toCore := s.toCore.write32 r v }

def Machine.putZMM (s : Machine) (z : ZReg) (v : ZVal) : Machine :=
  { s with zmm := fun i => if i = z then v else s.zmm i }

def Machine.putK (s : Machine) (r : KReg) (v : KVal) : Machine :=
  { s with k := fun i => if i = r then v else s.k i }

def Machine.putMem (s : Machine) (m : Memory) : Machine :=
  { s with toCore := { s.toCore with mem := m } }

def Machine.putFlags (s : Machine) (cf zf sf of pf : Bool) : Machine :=
  { s with toCore := { s.toCore with cf := cf, zf := zf }, sf := sf, of := of, pf := pf }

/-- `VZEROUPPER`: zeros bits 511:128 of ZMM0..ZMM15, preserves ZMM16..ZMM31. -/
def Machine.vzeroupper (s : Machine) : Machine :=
  { s with zmm := fun z =>
      if z.val < 16 then fun i => if i.val < 4 then s.zmm z i else 0
      else s.zmm z }

/-- Permissions governing valid memory accesses. -/
structure Permissions where
  read : Nat → Nat → Prop
  write : Nat → Nat → Prop
  stack : Nat → Prop

/-- Even parity of the low 8 bits (x86 PF). -/
def parity8 (x : Nat) : Bool :=
  let b := x % 256
  let p := (b % 2) + (b / 2 % 2) + (b / 4 % 2) + (b / 8 % 2) +
           (b / 16 % 2) + (b / 32 % 2) + (b / 64 % 2) + (b / 128 % 2)
  p % 2 == 0

/-! ### Reusable Machine State Frame Lemmas -/

@[simp] theorem putGPR_reg (s : Machine) (d r : Reg) (v : QWord) :
    (s.putGPR d v).reg r = if r = d then v else s.reg r := rfl
@[simp] theorem putGPR_mem (s : Machine) (d : Reg) (v : QWord) : (s.putGPR d v).mem = s.mem := rfl
@[simp] theorem putGPR_mxcsr (s : Machine) (d : Reg) (v : QWord) : (s.putGPR d v).mxcsr = s.mxcsr := rfl
@[simp] theorem putGPR_zmm (s : Machine) (d : Reg) (v : QWord) (z : ZReg) : (s.putGPR d v).zmm z = s.zmm z := rfl
@[simp] theorem putGPR_k (s : Machine) (d : Reg) (v : QWord) (r : KReg) : (s.putGPR d v).k r = s.k r := rfl

@[simp] theorem putGPR32_reg (s : Machine) (d r : Reg) (v : DWord) :
    (s.putGPR32 d v).reg r = if r = d then v.setWidth 64 else s.reg r := rfl
@[simp] theorem putGPR32_mem (s : Machine) (d : Reg) (v : DWord) : (s.putGPR32 d v).mem = s.mem := rfl
@[simp] theorem putGPR32_mxcsr (s : Machine) (d : Reg) (v : DWord) : (s.putGPR32 d v).mxcsr = s.mxcsr := rfl
@[simp] theorem putGPR32_zmm (s : Machine) (d : Reg) (v : DWord) (z : ZReg) : (s.putGPR32 d v).zmm z = s.zmm z := rfl
@[simp] theorem putGPR32_k (s : Machine) (d : Reg) (v : DWord) (r : KReg) : (s.putGPR32 d v).k r = s.k r := rfl

@[simp] theorem putZMM_reg (s : Machine) (d : ZReg) (v : ZVal) (r : Reg) : (s.putZMM d v).reg r = s.reg r := rfl
@[simp] theorem putZMM_mem (s : Machine) (d : ZReg) (v : ZVal) : (s.putZMM d v).mem = s.mem := rfl
@[simp] theorem putZMM_mxcsr (s : Machine) (d : ZReg) (v : ZVal) : (s.putZMM d v).mxcsr = s.mxcsr := rfl
@[simp] theorem putZMM_zmm (s : Machine) (d z : ZReg) (v : ZVal) :
    (s.putZMM d v).zmm z = if z = d then v else s.zmm z := rfl
@[simp] theorem putZMM_k (s : Machine) (d : ZReg) (v : ZVal) (r : KReg) : (s.putZMM d v).k r = s.k r := rfl

@[simp] theorem putK_reg (s : Machine) (d : KReg) (v : KVal) (r : Reg) : (s.putK d v).reg r = s.reg r := rfl
@[simp] theorem putK_mem (s : Machine) (d : KReg) (v : KVal) : (s.putK d v).mem = s.mem := rfl
@[simp] theorem putK_mxcsr (s : Machine) (d : KReg) (v : KVal) : (s.putK d v).mxcsr = s.mxcsr := rfl
@[simp] theorem putK_zmm (s : Machine) (d : KReg) (v : KVal) (z : ZReg) : (s.putK d v).zmm z = s.zmm z := rfl
@[simp] theorem putK_k (s : Machine) (d r : KReg) (v : KVal) :
    (s.putK d v).k r = if r = d then v else s.k r := rfl

@[simp] theorem putMem_reg (s : Machine) (m : Memory) (r : Reg) : (s.putMem m).reg r = s.reg r := rfl
@[simp] theorem putMem_mem (s : Machine) (m : Memory) : (s.putMem m).mem = m := rfl
@[simp] theorem putMem_mxcsr (s : Machine) (m : Memory) : (s.putMem m).mxcsr = s.mxcsr := rfl
@[simp] theorem putMem_zmm (s : Machine) (m : Memory) (z : ZReg) : (s.putMem m).zmm z = s.zmm z := rfl
@[simp] theorem putMem_k (s : Machine) (m : Memory) (r : KReg) : (s.putMem m).k r = s.k r := rfl

@[simp] theorem vzeroupper_reg (s : Machine) (r : Reg) : s.vzeroupper.reg r = s.reg r := rfl
@[simp] theorem vzeroupper_mem (s : Machine) : s.vzeroupper.mem = s.mem := rfl
@[simp] theorem vzeroupper_mxcsr (s : Machine) : s.vzeroupper.mxcsr = s.mxcsr := rfl
@[simp] theorem vzeroupper_k (s : Machine) (r : KReg) : s.vzeroupper.k r = s.k r := rfl

@[simp] theorem putFlags_reg (s : Machine) (cf zf sf of pf : Bool) (r : Reg) :
    (s.putFlags cf zf sf of pf).reg r = s.reg r := rfl
@[simp] theorem putFlags_mem (s : Machine) (cf zf sf of pf : Bool) :
    (s.putFlags cf zf sf of pf).mem = s.mem := rfl
@[simp] theorem putFlags_mxcsr (s : Machine) (cf zf sf of pf : Bool) :
    (s.putFlags cf zf sf of pf).mxcsr = s.mxcsr := rfl
@[simp] theorem putFlags_zmm (s : Machine) (cf zf sf of pf : Bool) (z : ZReg) :
    (s.putFlags cf zf sf of pf).zmm z = s.zmm z := rfl
@[simp] theorem putFlags_k (s : Machine) (cf zf sf of pf : Bool) (r : KReg) :
    (s.putFlags cf zf sf of pf).k r = s.k r := rfl
@[simp] theorem putFlags_cf (s : Machine) (cf zf sf of pf : Bool) :
    (s.putFlags cf zf sf of pf).cf = cf := rfl
@[simp] theorem putFlags_zf (s : Machine) (cf zf sf of pf : Bool) :
    (s.putFlags cf zf sf of pf).zf = zf := rfl

end AsIf.X86.ISA
