import AsIf.X86.LibraryDecode

/-!
Reached basic blocks of the pinned `ggml_vec_dot_bf16`. `Image` is a
decidable-by-reduction certificate about *bytes*. The ELF test checks
each field on the whole symbol, including the jump over the scalar tail.
Neither the tail nor the k < 64 path needs to be supported by the decoder.
-/

namespace AsIf.X86.Library

def setup : List Op := [.pushBP, .copy rbp rsp]
def init : List Op := [.zero 0, .clear rax, .zero 1, .nop]
def body : List Op :=
  [.signed rdx rax, .load 2 rcx 0, .load 3 rcx 64, .lea rax rdx 64,
    .pair 1 2 9 0, .pair 0 3 9 64, .sub rdx 0xffffff80]

def tree (d : Nat) : List Op :=
  [.extract 2 d 8 1, .plus d d 2 16, .extract 2 d 4 1, .plus d d 2 4,
    .shufD 2 d d 1, .plus d d 2 4, .odds 2 d, .addS d d 2]

def reduce : List Op :=
  tree 1 ++ [.zero 2, .widenS 1 1 1, .addD 1 1 2] ++
  tree 0 ++ [.widenS 0 0 0, .addD 0 1 0]

def finish : List Op :=
  [.narrowS 0 0 0, .store rsi 0, .popBP, .clear rax, .clear rcx,
    .clear rdi, .clear rdx, .clear rsi, .clear 8, .clear 9, .clear 10, .upper]

def large : Test := ⟨rdi, .imm 64, .ge⟩
def more : Test := ⟨rdx, .reg rdi, .le⟩
def complete : Test := ⟨rax, .reg rdi, .ge⟩

structure Image (bytes : Code) : Prop where
  entry : decodeAt bytes 0 = some (setup, .branch large 0x15 9)
  first : decodeAt bytes 0x15 = some (init ++ body, .branch more 0x20 0x4b)
  again : decodeAt bytes 0x20 = some (body, .branch more 0x20 0x4b)
  last : decodeAt bytes 0x4b = some (reduce, .branch complete 0x245 0xb7)
  done : decodeAt bytes 0x245 = some (finish, .ret)

private def vectorOnly : Op → Bool
  | .zero .. | .extract .. | .plus .. | .shufD .. | .odds .. | .addS ..
  | .widenS .. | .addD .. => true
  | _ => false

private theorem sameCore (ops : List Op) (h : ops.all vectorOnly = true)
    (f : Arithmetic) (s : State) (p : Permissions) :
    (eval f s ops).toCore = s.toCore ∧ Safe f p s ops := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, trivial⟩
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨k, safe⟩ := ih h.2 (step f s op)
    refine ⟨k.trans ?_, ?_, safe⟩
    · cases op <;> first | rfl | simp_all [vectorOnly]
    · cases op <;> simp_all [Allowed, vectorOnly]

theorem reduce_core (f : Arithmetic) (t : State) (p : Permissions) :
    (eval f t reduce).toCore = t.toCore ∧ Safe f p t reduce :=
  sameCore reduce (by decide) f t p

/-- Just the numerical result, before the store. Each VEX/EVEX register
write is evaluated with its actual lane count and upper-zero behavior. -/
theorem reduced (f : Arithmetic) (t : State) :
    f.trunc (Dot.toDouble ((eval f t reduce).z 0) 0) =
      Dot.finish f (Dot.reduce f.add (t.z 1)) (Dot.reduce f.add (t.z 0)) := by
  let x := eval f t (tree 1 ++ [.zero 2, .widenS 1 1 1])
  let y := eval f x [.addD 1 1 2]
  let z := eval f y (tree 0 ++ [.widenS 0 0 0])
  have a : Dot.toDouble (x.z 1) 0 = f.ext (Dot.reduce f.add (t.z 1)) :=
    laneD _ _
  have b : Dot.toDouble (z.z 0) 0 = f.ext (Dot.reduce f.add (t.z 0)) :=
    laneD _ _
  have c : Dot.toDouble (z.z 1) 0 = f.addD (Dot.toDouble (x.z 1) 0) 0 :=
    laneD _ _
  have d : Dot.toDouble ((eval f t reduce).z 0) 0 =
      f.addD (Dot.toDouble (z.z 1) 0) (Dot.toDouble (z.z 0) 0) :=
    laneD _ _
  rw [d, c, a, b, Dot.finish]

end AsIf.X86.Library
