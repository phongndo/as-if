/-!
When can one byte permute replace a masked byte shuffle?

VPSHUFB indexes a 16-byte table local to each 128-bit lane and can
return zero on the high control bit. VPERMB indexes the entire vector
from the low four, five or six bits. The raw control bytes are free to
vary independently. We allow a different compile-time table if needed.

This is a word-level specification of unpredicated, defined inputs.
LLVM refinement, feature selection, decoding and performance are
separate questions.
-/

namespace AsIf.X86.ByteLookup
abbrev Byte := BitVec 8

structure Width where
  n : Nat
  ok : n = 16 ∨ n = 32 ∨ n = 64

abbrev Bytes (w : Width) := Fin w.n → Byte

variable {w : Width}

def lo (x : Byte) : Fin 16 := ⟨x.toNat % 16, by omega⟩

def probe (r : Fin 16) (hi : Bool) : Byte :=
  BitVec.ofNat 8 (r.val + if hi then 128 else 0)

def localIndex (i : Fin w.n) (r : Fin 16) : Fin w.n :=
  ⟨16 * (i.val / 16) + r.val, by have := w.ok; omega⟩

def index (w : Width) (x : Byte) : Fin w.n :=
  ⟨x.toNat % w.n, Nat.mod_lt _ (by have := w.ok; omega)⟩

def first (w : Width) : Fin w.n := ⟨0, by have := w.ok; omega⟩

def shuffle (t : Bytes w) (i : Fin w.n) (ctrl : Byte) : Byte :=
  if ctrl[7] then 0 else t (localIndex i (lo ctrl))

def permute (p x : Bytes w) : Bytes w := fun i => p (index w (x i))

/-- Bitwise operations with a defined literal on the control operand. -/
inductive Op where
  | keep (m : Byte)
  | flip (m : Byte)
  | set (m : Byte)

def Op.apply (o : Op) (v : Byte) : Byte :=
  match o with
  | .keep m => v &&& m
  | .flip m => v ^^^ m
  | .set m => v ||| m

abbrev Program (w : Width) := Fin w.n → List Op

def evaluate (ops : List Op) (x : Byte) : Byte :=
  ops.foldl (fun acc o => o.apply acc) x

def result (t : Bytes w) (c : Program w) (i : Fin w.n) (x : Byte) : Byte :=
  shuffle t i (evaluate (c i) x)

def Implements (t : Bytes w) (c : Program w) (p : Bytes w) : Prop :=
  ∀ x : Bytes w, permute p x = fun i => result t c i (x i)

/-- A 16-entry candidate, repeated up to four times. -/
def entry (t : Bytes w) (c : Program w) (r : Fin 16) : Byte :=
  result t c (first w) (probe r false)

def table (t : Bytes w) (c : Program w) : Bytes w :=
  fun j => entry t c ⟨j.val % 16, by omega⟩

/-- Compare every position at both high bits, once per low nibble. -/
def Passes (t : Bytes w) (c : Program w) : Prop :=
  ∀ i r hi, result t c i (probe r hi) = entry t c r

private def project (x : Byte) := x &&& 0x8f

private theorem op_project (o : Op) (x : Byte) :
    project (o.apply (project x)) = project (o.apply x) := by
  ext j h
  cases o <;> simp only [Op.apply, project, BitVec.getElem_and, BitVec.getElem_xor,
    BitVec.getElem_or]
  all_goals cases (0x8f : Byte)[j] <;> simp

private theorem restrict (ops : List Op) (x y : Byte) (h : project x = project y) :
    project (evaluate ops x) = project (evaluate ops y) := by
  induction ops generalizing x y with
  | nil => exact h
  | cons o ops ih =>
    apply ih (o.apply x) (o.apply y)
    rw [← op_project o x, ← op_project o y, h]

private theorem projection : ∀ x : Byte, probe (lo x) x[7] = project x ∧
    (project x)[7] = x[7] ∧ lo (project x) = lo x := by decide

private theorem projected (t : Bytes w) (i : Fin w.n) (x : Byte) :
    shuffle t i (project x) = shuffle t i x := by
  rw [shuffle, shuffle, (projection x).2.1, (projection x).2.2]

theorem compress (t : Bytes w) (c : Program w) (i : Fin w.n) (x : Byte) :
    result t c i (probe (lo x) x[7]) = result t c i x := by
  have h : project (probe (lo x) x[7]) = project x := by
    rw [(projection x).1]
    unfold project
    rw [BitVec.and_assoc, BitVec.and_self]
  rw [result, result, ← projected t i (evaluate _ (probe _ _)), restrict (c i) _ _ h, projected]

private theorem reduces (x : Byte) : (index w x).val % 16 = (lo x).val := by
  change x.toNat % w.n % 16 = x.toNat % 16
  have := w.ok
  rcases w.ok with e|e|e <;> rw [e] <;> omega

private theorem same_index (r : Fin 16) (hi : Bool) :
    index w (probe r hi) = index w (probe r false) := by
  apply Fin.ext
  change (probe r hi).toNat % w.n = (probe r false).toNat % w.n
  simp only [probe, BitVec.toNat_ofNat]
  rcases w.ok with e|e|e <;> rw [e] <;> cases hi <;> simp <;> omega

theorem necessary {t p : Bytes w} {c : Program w} (h : Implements t c p) :
    Passes t c := by
  intro i r hi
  have left := congrFun (h (fun _ => probe r hi)) i
  have right := congrFun (h (fun _ => probe r false)) (first w)
  simp only [permute, same_index r hi] at left
  exact left.symm.trans right

theorem sufficient {t : Bytes w} {c : Program w} (h : Passes t c) :
    Implements t c (table t c) := by
  intro x
  funext i
  have idx : (⟨(index w (x i)).val % 16, by omega⟩ : Fin 16) = lo (x i) :=
    Fin.ext (reduces _)
  rw [permute, table, idx, ← h i (lo (x i)) (x i)[7], compress]

theorem unique {t p : Bytes w} {c : Program w} (h : Implements t c p) :
    p = table t c := by
  have g := sufficient (necessary h)
  funext i
  let x : Bytes w := fun _ => BitVec.ofNat 8 i.val
  have eq : index w (x i) = i := by
    apply Fin.ext
    have := w.ok
    change (BitVec.ofNat 8 i.val).toNat % w.n = i.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.val < 2^8 by omega), Nat.mod_eq_of_lt i.isLt]
  have same := congrFun ((h x).trans (g x).symm) i
  rwa [permute, permute, eq] at same

theorem exists_iff (t : Bytes w) (c : Program w) :
    (∃ p, Implements t c p) ↔ Passes t c :=
  ⟨fun ⟨_, h⟩ => necessary h, fun h => ⟨_, sufficient h⟩⟩

theorem reuse_iff (t : Bytes w) (c : Program w) :
    Implements t c t ↔ Passes t c ∧ t = table t c := by
  constructor
  · exact fun h => ⟨necessary h, unique h⟩
  · rintro ⟨h, eq⟩
    exact (congrArg (Implements t c) eq).mpr (sufficient h)

def Repeats (t : Bytes w) : Prop :=
  ∀ i j : Fin w.n, i.val % 16 = j.val % 16 → t i = t j

def nibble (w : Width) : Program w := fun _ => [.keep 15]

private theorem nibble_bits : ∀ x : Byte, (x &&& 15)[7] = false ∧
    lo (x &&& 15) = lo x := by decide

private theorem masked (t : Bytes w) (i : Fin w.n) (x : Byte) :
    result t (nibble w) i x = t (localIndex i (lo x)) := by
  change shuffle t i (x &&& 15) = _
  rw [shuffle, (nibble_bits x).1, (nibble_bits x).2]
  rfl

private theorem at_probe : ∀ r : Fin 16,
    lo (probe r false) = r ∧ (probe r false)[7] = false ∧ (probe r true)[7] = true := by decide

private def residue (i : Fin w.n) : Fin 16 := ⟨i.val % 16, by omega⟩

private theorem returns (i : Fin w.n) :
    localIndex i (lo (probe (residue i) false)) = i := by
  rw [(at_probe _).1]
  apply Fin.ext
  change 16 * (i.val / 16) + i.val % 16 = i.val
  omega

/-- The nibble idiom. The literal can be reused exactly when the lanes repeat.
No replacement table can rescue a violation at even a single byte. -/
theorem nibble_iff (t p : Bytes w) :
    Implements t (nibble w) p ↔ Repeats t ∧ p = t := by
  have h : Repeats t → Implements t (nibble w) t := by
    intro rep x
    funext i
    rw [permute, masked]
    apply rep
    rw [reduces]
    change _ = (16 * (i.val / 16) + (lo (x i)).val) % 16
    omega
  constructor
  · intro imp
    have m := necessary imp
    have common (i : Fin w.n) : t i = entry t (nibble w) (residue i) := by
      have eq := m i (residue i) false
      rwa [masked, returns] at eq
    have rep : Repeats t := by
      intro i j eq
      have r : residue i = residue j := Fin.ext eq
      rw [common i, common j, r]
    exact ⟨rep, (unique imp).trans (unique (h rep)).symm⟩
  · rintro ⟨rep, rfl⟩
    exact h rep

/-- A raw control (no AND) retains observable zeroing. -/
theorem unmasked_iff (t : Bytes w) :
    (∃ p, Implements t (fun _ => []) p) ↔ ∀ i, t i = 0 := by
  constructor
  · rintro ⟨p, imp⟩ i
    have m := necessary imp
    have eq := (m i (residue i) false).trans (m i (residue i) true).symm
    change shuffle t i (probe (residue i) false) = shuffle t i (probe (residue i) true) at eq
    rw [shuffle, (at_probe _).2.1, returns, shuffle, (at_probe _).2.2] at eq
    exact eq
  · intro zero
    refine ⟨t, ?_⟩
    intro x
    funext i
    simp [permute, result, shuffle, zero]

end AsIf.X86.ByteLookup
