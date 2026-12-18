import AsIf.X86.DotMerge
import AsIf.X86.LibraryRow

/-!
The second 4-by-2 object uses the original setup, loop and packed
reduction tree. Check its own decoding, including the branch targets.
Only the final merge uses the x86-specific arithmetic theorem.
-/

namespace AsIf.X86.Dot.Narrow

def bytes : Code :=
  Dot.bytes.take 0x268 ++
  [0x62,0xf3,0x7d,0x48,0x1b,0xc1,0x01,
   0x62,0xf1,0x6c,0x48,0x57,0xd2,
   0x62,0xf1,0x7c,0x18,0x58,0xc2,
   0x62,0xf1,0x7c,0x18,0x58,0xc1,
   0x62,0xf3,0x7d,0x48,0x1b,0xc0,0x00,0xc3]

def suffix : List Op :=
  [.extract 1 0 1, .zero 2, .plus 0 0 2, .plus 0 0 1, .extract 0 0 0]

theorem length : bytes.length = 649 := by decide +kernel
theorem entry : decodeAt bytes 0 = some (setup ++ body, .jnz 0x72 0x13c) := by decide +kernel
theorem again : decodeAt bytes 0x72 = some (body, .jnz 0x72 0x13c) := by decide +kernel
theorem last : decodeAt bytes 0x13c = some (tree ++ suffix, .ret) := by decide +kernel

theorem lane (s : State) (i : Nat) (hi : i < 8) :
    (eval x86 s suffix).z 0 i = finish x86 (s.z 0 i) (s.z 0 (8+i)) := by
  rw [Merge.correct]
  change first8 (fun j => x86.add (x86.add (s.z 0 (0+j)) 0)
    (first8 (fun l => s.z 0 (8+l)) (0+j))) i = _
  simp only [Nat.zero_add, first8, hi, ↓reduceIte]

theorem merge_eq (s : State) : (eval x86 s suffix).z 0 = (eval x86 s merge).z 0 := by
  funext i
  by_cases hi : i < 8
  · rw [lane s i hi, merge_lane x86 s hi]
  let u := eval x86 s (suffix.take 4)
  let v := eval x86 s (merge.take 6)
  change first8 (fun j => u.z 0 (0+j)) i =
    first8 (fun j => x86.trunc (toDouble (v.z 0) j)) i
  simp only [first8, hi, ↓reduceIte]

theorem image : TileImage x86 bytes suffix :=
  ⟨entry, again, last, by decide, by decide, merge_eq⟩

theorem correct {s : State} {n : Nat} (h : Args s n) :
    ∃ t, Run x86 (permissions s) bytes 0 s t ∧ Post x86 s t n :=
  image.correct h

theorem result {s t : State} {n : Nat} (h : Args s n)
    (run : Run x86 (permissions s) bytes 0 s t) : Post x86 s t n := by
  obtain ⟨_, other, post⟩ := correct h
  rw [run.unique other]
  exact post

/-- The comparison is with the compiled ggml row, including its wide
merge. Only the returned lane and stored word must agree across calls. -/
theorem equivalent {code : Code} (libImage : Library.Image code) {tile lib : State} {n i : Nat}
    (ht : Args tile n) (hl : Library.Args lib n) (hi : i < 8)
    (same : Library.SameInputs tile lib n i) :
    ∃ u v, Run x86 (permissions tile) bytes 0 tile u ∧
      Library.Run x86 (Library.permissions lib) code 0 lib v ∧
      Post x86 tile u n ∧ Library.Post x86 lib v n ∧
      u.z 0 i = readD v.mem (Library.dst lib) :=
  Library.equivalent_image libImage image ht hl hi same

end AsIf.X86.Dot.Narrow
