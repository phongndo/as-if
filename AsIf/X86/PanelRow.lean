import AsIf.X86.DotProduct

/-!
One step of the direct-row reference in the same address space as the
tiled product. ggml saves RBP at RSP-8. Previous row calls may have
overwritten that slot and part of C. Neither can affect an input load.
-/

namespace AsIf.X86.Dot.Panel

structure Shared (d : Shape) (s : State) (r : Nat := 4) (c : Nat := 2) : Prop
    extends Args d s r c where
  bound : count s + 64 < 2^31
  room : 8 ≤ Library.slot s
  leftSpill : baseA s d.m ≤ Library.spill s ∨ Library.slot s ≤ (s.reg rdi).toNat
  rightSpill : baseB s d.n ≤ Library.spill s ∨ Library.slot s ≤ (s.reg rsi).toNat
  outSpill : limit d ≤ Library.spill s ∨ Library.slot s + 8 ≤ d.dst
  controls : s.mxcsr &&& 0xffffffc0 = 0x1f80

/-- The library caller supplies the actual two row addresses and the
output address in the SysV registers read by this path. -/
def direct (s : State) (d : Shape) (i j : Nat) (m : Memory) : State :=
  let c := (s.write rdi (s.reg rdx)).write rsi (BitVec.ofNat 64 (address d i j))
  let b := (c.write rcx (BitVec.ofNat 64 (baseA s i))).write 9 (BitVec.ofNat 64 (baseB s j))
  { s with toCore := { b with mem := m } }

def OffSpill (s : State) (a : Nat) := a < Library.spill s ∨ Library.slot s ≤ a

def Agree (s : State) (a b : Memory) := ∀ p, OffSpill s p → a p = b p

def Kept (s : State) (d : Shape) (m : Memory) :=
  ∀ a, OffSpill s a → Outside d a → m a = s.mem a

variable {s : State} {d : Shape} {m m' : Memory} {i j r c : Nat}

theorem Shared.spill (h : Shared d s r c) : Library.spill s + 8 = Library.slot s := by
  have room := h.room
  unfold Library.spill Library.slot at *
  rw [BitVec.toNat_sub_of_le (by exact BitVec.le_def.mpr room)]
  exact Nat.sub_add_cancel room

private theorem fit (s : State) (hi : i < d.m) (hj : j < d.n) :
    baseA s i + 2*count s ≤ baseA s d.m ∧ baseB s j + 2*count s ≤ baseB s d.n := by
  have a := Nat.mul_le_mul_left (2*count s) (show i+1 ≤ d.m from hi)
  have b := Nat.mul_le_mul_left (2*count s) (show j+1 ≤ d.n from hj)
  rw [Nat.mul_succ] at a b
  unfold baseA baseB
  omega

private theorem direct_ptr (h : Shared d s r c) (hi : i < d.m) (hj : j < d.n) (m : Memory) :
    Library.left (direct s d i j m) = baseA s i ∧
    Library.right (direct s d i j m) = baseB s j ∧
    Library.dst (direct s d i j m) = address d i j := by
  have := fit s hi hj
  have := bounded hi hj
  have := h.leftEnd
  have := h.rightEnd
  have := h.outEnd
  change (BitVec.ofNat 64 (baseA s i)).toNat = _ ∧
    (BitVec.ofNat 64 (baseB s j)).toNat = _ ∧ (BitVec.ofNat 64 (address d i j)).toNat = _
  simp only [BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

theorem direct_args (h : Shared d s r c) (hi : i < d.m) (hj : j < d.n) (m : Memory) :
    Library.Args (direct s d i j m) d.steps := by
  have len : Library.count (direct s d i j m) = count s := by
    change ((s.reg rdx).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := h.bound; unfold count at *; omega)
  obtain ⟨a,b,c⟩ := direct_ptr h hi hj m
  obtain ⟨l,r⟩ := fit s hi hj
  have ⟨lo,up⟩ := bounded hi hj
  refine ⟨len.trans h.size, h.nonempty, by rw [len]; exact h.bound,
    ?_, ?_, ?_, h.room, h.slotEnd, ?_, ?_, ?_, h.controls⟩
  · rw [a, len]; exact Nat.lt_of_le_of_lt l h.leftEnd
  · rw [b, len]; exact Nat.lt_of_le_of_lt r h.rightEnd
  · rw [c]; exact Nat.lt_of_le_of_lt up h.outEnd
  · rw [a, len]
    exact h.leftSpill.imp (fun e => Nat.le_trans l e) (fun e => Nat.le_trans e (Nat.le_add_right ..))
  · rw [b, len]
    exact h.rightSpill.imp (fun e => Nat.le_trans r e) (fun e => Nat.le_trans e (Nat.le_add_right ..))
  · rw [c]
    exact h.outSpill.imp (fun e => Nat.le_trans up e) (fun e => Nat.le_trans e lo)

private theorem preserved (h : Shared d s r c) (keep : Kept s d m)
    {base addr last : Nat} (lo : base ≤ addr) (hi : addr + 2*count s ≤ last)
    (out : last ≤ d.dst ∨ limit d ≤ base)
    (stack : last ≤ Library.spill s ∨ Library.slot s ≤ base) :
    ∀ l, l < 32*d.steps → source m addr l = source s.mem addr l := by
  have := h.size
  intro l hl
  unfold source readD
  apply congrArg (BitVec.ofNat 32)
  apply readLE_agree
  intro a lower upper
  exact keep a (by unfold OffSpill; omega) (by unfold Outside; omega)

theorem direct_value (h : Shared d s r c) (keep : Kept s d m)
    (hi : i < d.m) (hj : j < d.n) (f : Arithmetic) :
    Library.output f (direct s d i j m) d.steps = cell f s d i j := by
  obtain ⟨a,b,_⟩ := direct_ptr h hi hj m
  rw [Library.output, a, b]
  obtain ⟨l,r⟩ := fit s hi hj
  exact row_congr f (preserved h keep (Nat.le_add_right ..) l h.left h.leftSpill)
    (preserved h keep (Nat.le_add_right ..) r h.right h.rightSpill)

theorem store_same (a x k p : Nat) (e : m p = m' p) :
    storeLE m a x k p = storeLE m' a x k p := by
  induction k generalizing a x with
  | zero => exact e
  | succ k ih => simp only [storeLE, ih]

theorem direct_store (h : Shared d s r c) (keep : Kept s d m)
    (hi : i < d.m) (hj : j < d.n) {f : Arithmetic} {u : State}
    (post : Library.Post f (direct s d i j m) u d.steps) (eq : Agree s m' m) :
    Agree s (storeLE m' (address d i j) (cell f s d i j).toNat 4) u.mem ∧ Kept s d u.mem := by
  have ptr := (direct_ptr h hi hj m).2.2
  constructor
  · intro a off
    rw [post.mem, Library.stored, ptr, direct_value h keep hi hj]
    apply store_same
    change m' a = storeLE m (Library.spill s) (s.reg rbp).toNat 8 a
    rw [storeLE_frame _ _ _ _ _ (show a < Library.spill s ∨ Library.spill s + 8 ≤ a by
      rw [h.spill]; exact off)]
    exact eq a off
  · intro a off outside
    have sep : a < address d i j ∨ address d i j+4 ≤ a := by
      have := bounded hi hj
      unfold Outside at outside
      omega
    rw [post.frame a (by rw [ptr]; exact sep) (show a < Library.spill s ∨ Library.spill s+8 ≤ a by
      rw [h.spill]; exact off)]
    exact keep a off outside

end AsIf.X86.Dot.Panel
