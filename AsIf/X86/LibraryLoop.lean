import AsIf.X86.LibraryCode

/-!
System V arguments for the compiled row dot. EDI counts individual
BF16 elements, RSI points to a binary32 result, RCX and R9 point to
the two input rows. The other arguments are unused on this path.
The signed loop comparison looks ahead a further 64 elements. Bound
that value as well as the addresses of the four memory operands.
-/

namespace AsIf.X86.Library

def count (s : State) := (s.low rdi).toNat
def left (s : State) := (s.reg rcx).toNat
def right (s : State) := (s.reg 9).toNat
def dst (s : State) := (s.reg rsi).toNat
def slot (s : State) := (s.reg rsp).toNat
def spill (s : State) := (s.reg rsp - 8).toNat
def pushed (s : State) := storeLE s.mem (spill s) (s.reg rbp).toNat 8

def output (f : Arithmetic) (s : State) (n : Nat) :=
  Dot.row f (Dot.source s.mem (left s)) (Dot.source s.mem (right s)) n

structure Args (s : State) (n : Nat) : Prop where
  length : count s = 64*n
  positive : 0 < n
  bound : count s + 64 < 2^31
  leftEnd : left s + 2*count s < 2^64
  rightEnd : right s + 2*count s < 2^64
  dstEnd : dst s + 4 < 2^64
  room : 8 ≤ slot s
  slotEnd : slot s + 8 < 2^64
  leftDisjoint : left s + 2*count s ≤ spill s ∨ slot s ≤ left s
  rightDisjoint : right s + 2*count s ≤ spill s ∨ slot s ≤ right s
  dstDisjoint : dst s + 4 ≤ spill s ∨ slot s + 8 ≤ dst s
  /-- Round to nearest, DAZ and FTZ clear, all exceptions masked. -/
  controls : s.mxcsr &&& 0xffffffc0 = 0x1f80

def permissions (s : State) : Permissions where
  read a k :=
    (left s ≤ a ∧ a+k ≤ left s + 2*count s) ∨
    (right s ≤ a ∧ a+k ≤ right s + 2*count s) ∨
    (a = spill s ∧ k = 8)
  write a k := (a = spill s ∧ k = 8) ∨ (a = dst s ∧ k = 4)
  stack a := a = slot s

def saved (s : State) :=
  (s.reg rbx, s.reg 12, s.reg 13, s.reg 14, s.reg 15, s.mxcsr)

structure AtStep (f : Arithmetic) (s t : State) (j : Nat) : Prop where
  keep : saved t = saved s
  sp : t.reg rsp = s.reg rsp - 8
  mem : t.mem = pushed s
  a : left t = left s
  b : right t = right s
  out : dst t = dst s
  k : count t = count s
  offset : (t.low rax).toNat = 64*j
  accum : ∀ p, p < 2 → ∀ i, i < 16 → t.z (1-p) i =
    Dot.chain f (Dot.source s.mem (left s)) (Dot.source s.mem (right s)) p j i

variable {f : Arithmetic} {s t : State} {n j : Nat}

theorem Args.stack (h : Args s n) : spill s + 8 = slot s := by
  have le : 8 ≤ s.reg rsp := by rw [BitVec.le_def]; exact h.room
  rw [spill, BitVec.toNat_sub_of_le le]
  change slot s - 8 + 8 = slot s
  exact Nat.sub_add_cancel h.room

theorem start (f : Arithmetic) (s : State) :
    AtStep f s (eval f (compare32 (eval f s setup) large) init) 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro p hp i _
  have : p = 0 ∨ p = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem enter (h : Args s n) (f : Arithmetic) : taken (eval f s setup) large = true := by
  have := h.bound
  have := h.length
  have := h.positive
  change decide ((64 : DWord).toInt ≤ (s.low rdi).toInt) = true
  rw [decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (x := s.low rdi) (by
    change 2*count s < 2^32; omega)]
  change (64 : Int) ≤ ↑(count s)
  omega

private def index (t : State) := (t.low rax).signExtend 64

private theorem idx (h : Args s n) (w : AtStep f s t j) (hj : j < n) :
    (index t).toNat = 64*j := by
  have := h.bound
  have := h.length
  have msb : (t.low rax).msb = false := by
    rw [BitVec.msb_eq_decide, w.offset, decide_eq_false_iff_not]; omega
  rw [index, BitVec.signExtend_eq_setWidth_of_msb_false msb,
    BitVec.toNat_setWidth_of_le (by decide), w.offset]

private def input (t : State) (b : Reg) (d : Nat) : Vec :=
  keep 16 (Dot.source t.mem ((t.reg b).toNat + 2*(index t).toNat + d))

private theorem body_lane (f : Arithmetic) (t : State) (p : Nat) (hp : p < 2) (i : Nat) :
    (eval f t body).z (1-p) i =
      f.dp (t.z (1-p) i) (input t rcx (64*p) i) (input t 9 (64*p) i) := by
  have : p = 0 ∨ p = 1 := by omega
  rcases this with rfl|rfl <;> rfl

theorem body_safe (h : Args s n) (w : AtStep f s t j) (hj : j < n) :
    Safe f (permissions s) t body := by
  have := h.length
  have a (d : Nat) (le : d ≤ 64) :
      (permissions s).read (left t + 2*(index t).toNat + d) 64 := by
    left
    rw [w.a, idx h w hj]
    omega
  have b (d : Nat) (le : d ≤ 64) :
      (permissions s).read (right t + 2*(index t).toNat + d) 64 := by
    right; left
    rw [w.b, idx h w hj]
    omega
  simp only [body, Safe, Allowed, and_true, true_and]
  exact ⟨a 0 (by decide), a 64 (by decide), b 0 (by decide), b 64 (by decide)⟩

private theorem input_eq (h : Args s n) (w : AtStep f s t j) (hj : j < n)
    {a p i : Nat} (hp : p < 2) (hi : i < 16) {r : Reg} (base : (t.reg r).toNat = a)
    (sep : a + 2*count s ≤ spill s ∨ slot s ≤ a) :
    input t r (64*p) i = Dot.source s.mem a (32*j+16*p+i) := by
  have := h.stack
  have := h.length
  rw [input, keep, ite_eq_left hi, w.mem, base, idx h w hj]
  unfold Dot.source readD
  rw [show a + 2*(64*j) + 64*p + 4*i = a + 4*(32*j + 16*p + i) by omega]
  congr 1
  apply readLE_agree
  intro x lo up
  exact storeLE_frame _ _ _ _ _ (by omega)

theorem progress (h : Args s n) (w : AtStep f s t j) (hj : j < n) :
    AtStep f s (compare32 (eval f t body) more) (j+1) := by
  refine ⟨w.keep, w.sp, w.mem, w.a, w.b, w.out, w.k, ?_, ?_⟩
  · have := h.length
    have := h.bound
    change ((((index t + 64).setWidth 32).setWidth 64).setWidth 32).toNat = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.toNat_setWidth,
      BitVec.toNat_add, idx h w hj]
    change (64*j + 64) % 2^64 % 2^32 = _
    omega
  · intro p hp i hi
    change (eval f t body).z (1-p) i = _
    rw [body_lane f t p hp, w.accum p hp i hi, Dot.chain,
      input_eq h w hj hp hi w.a h.leftDisjoint, input_eq h w hj hp hi w.b h.rightDisjoint]

theorem continue_iff (h : Args s n) (w : AtStep f s t j) (hj : j < n) :
    taken (eval f t body) more = true ↔ j+1 < n := by
  have := h.length
  have := h.bound
  have look : ((eval f t body).low rdx).toNat = 64*j + 128 := by
    change (((((index t).setWidth 32 - 0xffffff80).setWidth 64).setWidth 32) : DWord).toNat = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg,
      BitVec.toNat_add, BitVec.toNat_setWidth, idx h w hj]
    change (64*j % 2^32 + 128) % 2^32 = _
    omega
  have len : ((eval f t body).low rdi).toNat = 64*n := w.k.trans h.length
  change decide (((eval f t body).low rdx).toInt ≤ ((eval f t body).low rdi).toInt) = true ↔ _
  rw [decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by omega),
    BitVec.toInt_eq_toNat_of_lt (by omega), look, len]
  omega

end AsIf.X86.Library
