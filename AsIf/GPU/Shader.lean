import AsIf.GPU.SPIRV

namespace AsIf.GPU.SPIRV

/-- All 239 assembled little-endian words, including the generator and ID bound. -/
def image : List Nat :=
  [0x07230203, 0x00010300, 0x00070000, 41, 0,
   0x00020011, 1,
   0x0003000e, 0, 1,
   0x0006000f, 5, 1, 0x6e69616d, 0, 2,
   0x00060010, 1, 17, 64, 1, 1,
   0x00040047, 2, 11, 28,
   0x00040047, 3, 6, 4,
   0x00050048, 4, 0, 35, 0,
   0x00030047, 4, 2,
   0x00040047, 5, 34, 0,
   0x00040047, 5, 33, 0,
   0x00030047, 5, 24,
   0x00040047, 6, 34, 0,
   0x00040047, 6, 33, 1,
   0x00030047, 6, 25,
   0x00020013, 7,
   0x00030021, 8, 7,
   0x00020014, 9,
   0x00040015, 10, 32, 0,
   0x00040017, 11, 10, 3,
   0x00040020, 12, 1, 11,
   0x0004003b, 12, 2, 1,
   0x0003001d, 3, 10,
   0x0003001e, 4, 3,
   0x00040020, 13, 12, 4,
   0x00040020, 14, 12, 10,
   0x0004003b, 13, 5, 12,
   0x0004003b, 13, 6, 12,
   0x0004002b, 10, 15, 0,
   0x0004002b, 10, 16, 1,
   0x0004002b, 10, 17, 16,
   0x0004002b, 10, 18, 64,
   0x0004002b, 10, 19, 0x7fff,
   0x0004002b, 10, 20, 0x7fffffff,
   0x0004002b, 10, 21, 0x7f800000,
   0x00050036, 7, 1, 0, 8,
   0x000200f8, 22,
   0x0004003d, 11, 23, 2,
   0x00050051, 10, 24, 23, 0,
   0x00050044, 10, 25, 5, 0,
   0x000500b0, 9, 26, 24, 25,
   0x000300f7, 27, 0,
   0x000400fa, 26, 28, 27,
   0x000200f8, 28,
   0x00060041, 14, 29, 5, 15, 24,
   0x0004003d, 10, 30, 29,
   0x000500c2, 10, 31, 30, 17,
   0x000500c7, 10, 32, 31, 16,
   0x00050080, 10, 33, 30, 19,
   0x00050080, 10, 34, 33, 32,
   0x000500c2, 10, 35, 34, 17,
   0x000500c7, 10, 36, 30, 20,
   0x000500ac, 9, 37, 36, 21,
   0x000500c5, 10, 38, 31, 18,
   0x000600a9, 10, 39, 37, 38, 35,
   0x00060041, 14, 40, 6, 15, 24,
   0x0003003e, 40, 39,
   0x000200f9, 27,
   0x000200f8, 27,
   0x000100fd,
   0x00010038]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decoded : decode image = some program := by decide +kernel

theorem invocation {d : Layout} (h : Valid d) : Exact d (invoke image d) :=
  exact_of_decode h decoded

theorem dispatch {d : Layout} (h : Valid d) (m : X86.Memory) {xs : List Nat}
    (perm : xs.Perm (plan d)) :
    RaceFree d (invoke image d) ∧
    ∃ t, run ⟨m, invoke image d⟩ xs = some t ∧ Post d m t :=
  ⟨race_free h (invocation h), any_order h (invocation h) m perm⟩

def binary (bytes : List X86.Byte) (d : Layout) : Nat → Task :=
  match wordsLE bytes with
  | some words => invoke words d
  | none => fun _ => .fault

theorem loaded {bytes : List X86.Byte} (e : wordsLE bytes = some image)
    {d : Layout} (h : Valid d) (m : X86.Memory) {xs : List Nat} (perm : xs.Perm (plan d)) :
    RaceFree d (binary bytes d) ∧
    ∃ t, run ⟨m, binary bytes d⟩ xs = some t ∧ Post d m t := by
  rw [binary, e]
  exact dispatch h m perm

end AsIf.GPU.SPIRV
