import AsIf.GPU.Comparison

/-!
The pinned Mesa 26.3.1 x86-64 `radv_shader_binary_legacy` header
and code region. Read the fixed ABI fields and sizes; no search for an
instruction pattern. This projection ignores post-code debug strings
and unused configuration bits. Use only on local exports, offline.
-/
namespace AsIf.GPU.AMD

open X86 (Byte Memory)

/-- Select the executed part of a record with the observed ABI.
The first 664 bytes cover the base header (including padding),
lengths of the next six sections and no statistics. The 152-byte code
section includes five S_CODE_END padding dwords outside `exec_size`. -/
def fragment (bytes : List Byte) : Option (List Byte) := do
  guard (bytes.length = 816)
  let w ← wordsLE (bytes.take 664)
  -- Type, register counts, spills and scratch allocation.
  guard (w.take 7 = [0, 108, 8, 0, 0, 0, 0] ∧ w[10]? = some 0)
  -- WGP_MODE, MEM_ORDERED, RSRC1/2/3, workgroup size, set mask, COMPUTE_USER_DATA_0.
  guard (bytes.extract 44 46 = [1, 0] ∧ w.extract 12 15 = [0x202c0001, 0x86, 0] ∧
         w[16]? = some 64 ∧ w[21]? = some 1 ∧ w[22]? = some 0xb900)
  -- Descriptor set 0 uses s2, ring offsets use s0:s1, just set 0 enabled.
  guard (bytes.extract 112 114 = [2, 1] ∧ bytes.extract 180 182 = [0, 2] ∧ w[60]? = some 1)
  -- Wave size, compute stage, block dimensions, uses_block_id and uses_thread_id.
  guard (bytes[325]? = some 64 ∧ bytes[327]? = some 5 ∧
         w.extract 118 121 = [64, 1, 1] ∧ bytes.extract 484 490 = [1, 0, 0, 1, 0, 0])
  let some total := w[158]? | none
  let [code, exec, ir, dis, stats, dbg] := w.drop 160 | none
  guard (code = 152 ∧ exec = 132 ∧ stats = 0 ∧ dbg = 0 ∧
         total = 664 + stats + code + ir + dis + dbg)
  let region := bytes.drop (664 + stats)
  guard (wordsLE (region.drop exec) = some (List.replicate 5 0xbf9f0000))
  return region.take exec

def legacy (blob : List Byte) := fragment (blob.take 816)

/-- Debug data does not influence code extraction. -/
theorem extract {head code : List Byte} (len : head.length = 816)
    (ok : fragment head = some code) (tail : List Byte) :
    legacy (head ++ tail) = some code := by
  rw [legacy, ← len, List.take_left, ok]

def exported (blob data : List Byte) (low : Word) : Nat → Task :=
  match legacy blob with
  | some code => supplied code data low
  | none => fun _ => .fault

theorem equivalent {shader head code data : List Byte} {low : Word} {d : Layout} {t : Table}
    (ir : wordsLE shader = some SPIRV.image) (len : head.length = 816)
    (ok : fragment head = some code) (isa : wordsLE code = some image)
    (tab : readTable low data = some t) (h : Valid d) (b : Bound d t)
    (tail : List Byte) (m : Memory) {xs ys : List Nat}
    (p : xs.Perm (plan d)) (q : ys.Perm (plan d)) :
    RaceFree d (SPIRV.binary shader d) ∧ RaceFree d (exported (head ++ tail) data low) ∧
    ∃ s u, run ⟨m, SPIRV.binary shader d⟩ xs = some s ∧
      run ⟨m, exported (head ++ tail) data low⟩ ys = some u ∧
      Post d m s ∧ Post d m u ∧ s.mem = u.mem ∧
      ∀ a, t.base ≤ a → a < t.base+32 → u.mem a = m a := by
  rw [exported, extract len ok]
  exact matched ir isa tab h b m p q

end AsIf.GPU.AMD
