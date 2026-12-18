import AsIf.GPU.Legacy

/-!
Byte layout used by the Vulkan diagnostic. One allocation contains
two padded regions and the descriptor table. The input descriptor
exposes only the live elements. The output descriptor exposes the
whole second region, including the extra inactive group.
-/

namespace AsIf.GPU.AMD

open X86 (Byte Memory readD readLE)

def little (w : Word) : List Byte :=
  [BitVec.ofNat 8 w.toNat, BitVec.ofNat 8 (w.toNat / 256),
   BitVec.ofNat 8 (w.toNat / 65536), BitVec.ofNat 8 (w.toNat / 16777216)]

theorem little_cons (w : Word) (xs : List Byte) :
    wordsLE (little w ++ xs) = (wordsLE xs).map (w.toNat :: ·) := by
  have := w.isLt
  simp only [little, List.cons_append, List.nil_append, wordsLE,
    BitVec.toNat_ofNat]
  cases wordsLE xs <;> simp
  omega

def Descriptor.pack (r : Descriptor) : List Byte :=
  little r.lo ++ little r.hi ++ little r.bytes ++ little r.control

def Table.pack (t : Table) : List Byte := t.source.pack ++ t.destination.pack

theorem unpack (t : Table) : readTable t.low t.pack = some t := by
  have last (w : Word) : wordsLE (little w) = some [w.toNat] := by
    simpa [wordsLE] using little_cons w []
  simp [readTable, Table.pack, Descriptor.pack, List.append_assoc, little_cons, last]

structure Allocation where
  base : Nat
  stride : Nat

namespace Allocation

def device (a : Allocation) := a.base + 8*a.stride
def low (a : Allocation) := BitVec.ofNat 32 a.device

def launch (a : Allocation) (n : Nat) : Layout :=
  ⟨a.base, a.base + 4*a.stride, 4*n, 4*a.stride, (n+63)/64 + 1⟩

def descriptors (a : Allocation) (n : Nat) := table (a.launch n) a.low

structure Fits (a : Allocation) : Prop where
  aligned : a.base % 256 = 0
  groups : a.stride % 64 = 0
  size : 4*a.stride < 2^31
  high : 0x800000000000 ≤ a.base
  room : a.device + 32 ≤ 0x800100000000

variable {a : Allocation} {n : Nat}

theorem valid (h : Fits a) (hn : 0 < n) (room : n + 64 ≤ a.stride) :
    Valid (a.launch n) ∧ (a.launch n).count = n ∧
    n + 64 ≤ (a.launch n).threads ∧ (a.launch n).threads ≤ a.stride := by
  rcases h with ⟨align, groups, size, high, addr⟩
  unfold device at addr
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> simp only [launch, Layout.threads, Layout.count] <;> omega
  all_goals simp only [launch, Layout.threads, Layout.count] <;> omega

theorem bound (h : Fits a) (room : n + 64 ≤ a.stride) :
    (a.descriptors n).base = a.device ∧ Bound (a.launch n) (a.descriptors n) := by
  rcases h with ⟨align, groups, size, high, addr⟩
  unfold device at addr
  have lo : a.low.toNat + 0x800000000000 = a.device := by
    rw [low, BitVec.toNat_ofNat, device]
    omega
  have base : (a.descriptors n).base = a.device := by
    change 0x800000000000 + a.low.toNat = _
    rw [Nat.add_comm, lo]
  refine ⟨base, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [base, device]; omega
  · change a.low.toNat + 32 ≤ _
    unfold device at lo
    omega
  · rw [base]; simp only [device, launch]; omega
  · rw [base]; simp only [device, launch]; omega

/-- The native invocation here uses the descriptor slots in the initial
memory. They still decode to the same table after *every* schedule prefix.
All bytes of both final memories agree for independent data schedules. -/
theorem submitted {shader head code : List Byte}
    (ir : wordsLE shader = some SPIRV.image) (len : head.length = 816)
    (ok : fragment head = some code) (isa : wordsLE code = some image)
    (h : Fits a) (hn : 0 < n) (room : n + 64 ≤ a.stride)
    (tail : List Byte) {m : Memory} (init : slots m a.low = (a.descriptors n).pack)
    {xs ys : List Nat} (p : xs.Perm (plan (a.launch n))) (q : ys.Perm (plan (a.launch n))) :
    let d := a.launch n
    let native := exported (head ++ tail) (slots m a.low) a.low
    RaceFree d (SPIRV.binary shader d) ∧ RaceFree d native ∧
    (∀ i j, (i ++ j).Perm (plan d) → ∃ s, run ⟨m, native⟩ i = some s ∧
      readTable a.low (slots s.mem a.low) = some (a.descriptors n)) ∧
    ∃ s u, run ⟨m, SPIRV.binary shader d⟩ xs = some s ∧
      run ⟨m, native⟩ ys = some u ∧ Post d m s ∧ Post d m u ∧ s.mem = u.mem := by
  have tab : readTable a.low (slots m a.low) = some (a.descriptors n) := by
    rw [init]
    exact unpack _
  have v := (valid h hn room).1
  have b := (bound h room).2
  obtain ⟨left, right, s, u, rs, ru, post, post', eq, _⟩ :=
    equivalent ir len ok isa tab v b tail m p q
  refine ⟨left, right, ?_, s, u, rs, ru, post, post', eq⟩
  intro i j perm
  obtain ⟨t, run, _, same⟩ := stable isa tab v b (m := m) rfl perm
  exact ⟨t, by simp only [exported, extract len ok]; exact run, same⟩

end Allocation

namespace Sweep

def width := 2^20
def chunk (x : Word) := x.toNat / width
def offset (x : Word) := x.toNat % width

/-- The full sweep has no omitted or repeated encodings. The additions
fit the uint32_t used by the host even on its final iteration. -/
theorem cover (x : Word) :
    chunk x < 4096 ∧ offset x < width ∧
    ∀ k i : Nat, k < 4096 → i < width →
      k*width+i < 2^32 ∧ (BitVec.ofNat 32 (k*width+i) = x ↔ k = chunk x ∧ i = offset x) := by
  have := x.isLt
  unfold chunk offset width
  refine ⟨by omega, by omega, ?_⟩
  intro k i hk hi
  have lim : k*2^20+i < 2^32 := by omega
  refine ⟨lim, ?_⟩
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim]
  omega

theorem observed (a : Allocation) (x : Word) {m : Memory} {s : State}
    (init : ∀ i, i < width → readD m ((a.launch width).input i) =
      BitVec.ofNat 32 (chunk x*width+i))
    (post : Post (a.launch width) m s) :
    readLE s.mem ((a.launch width).output (offset x)) 4 = BF16.spec x := by
  obtain ⟨hc, hi, eq⟩ := cover x
  have count : (a.launch width).count = width := by
    simp only [Layout.count, Allocation.launch]
    omega
  rw [post.values _ (count.symm ▸ hi), answer, init _ hi, (eq _ _ hc hi).2.mpr ⟨rfl, rfl⟩]

end Sweep
end AsIf.GPU.AMD
