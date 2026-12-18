import AsIf.GPU.AMDWave
import AsIf.GPU.Shader

namespace AsIf.GPU

open X86 (Byte Memory readLE)

private theorem read_eq {m u : Memory} {a n p : Nat}
    (same : readLE m a n = readLE u a n) (lo : a ≤ p) (hi : p < a+n) : m p = u p := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [readLE, readLE] at same
    have := (m a).isLt
    have := (u a).isLt
    by_cases eq : a = p
    · subst p
      apply BitVec.eq_of_toNat_eq
      omega
    · exact ih (a := a+1) (by omega) (by omega) (by omega)

/-- All output bytes, even the two high zero bytes of each dword, are
determined by the postcondition. Every other byte retains its old value. -/
theorem Post.unique {d : Layout} {m : Memory} {s t : State}
    (l : Post d m s) (r : Post d m t) : s.mem = t.mem := by
  funext p
  by_cases outside : p < d.dst ∨ d.dst + 4*d.count ≤ p
  · rw [l.frame p outside, r.frame p outside]
  · let i := (p-d.dst)/4
    have hi : i < d.count := by unfold i; omega
    apply read_eq ((l.values i hi).trans (r.values i hi).symm)
    · unfold Layout.output i; omega
    · unfold Layout.output i; omega

namespace AMD

def readTable (low : Word) (data : List Byte) : Option Table := do
  let [a,b,c,d,e,f,g,h] ← wordsLE data | none
  let w := BitVec.ofNat 32
  return ⟨low, ⟨w a, w b, w c, w d⟩, ⟨w e, w f, w g, w h⟩⟩

/-- The shader reads these bytes via scalar memory, independently of
the data loads in `Task`. The `Bound` obligations ensure that neither
descriptor can be overwritten by any of the global stores. -/
def supplied (code data : List Byte) (low : Word) : Nat → Task :=
  match readTable low data with
  | some t => binary code t
  | none => fun _ => .fault

/-- Read both descriptor slots from the same byte memory used for
input and output buffers. Addresses are projected to 48 bits. -/
def slots (m : Memory) (low : Word) : List Byte :=
  (List.range 32).map fun i => m (0x800000000000 + low.toNat + i)

theorem exact_bytes {bytes data : List Byte} {low : Word} {d : Layout} {t : Table}
    (code : wordsLE bytes = some image) (tab : readTable low data = some t)
    (h : Valid d) (b : Bound d t) : Exact d (supplied bytes data low) := by
  rw [supplied, tab]
  change Exact d (binary bytes t)
  rw [binary, code]
  exact invocation h b

theorem table_frame {d : Layout} {t : Table} {m : Memory} {s : State}
    (h : Valid d) (b : Bound d t) (post : Post d m s) :
    ∀ p, t.base ≤ p → p < t.base+32 → s.mem p = m p := by
  intro p lo hi
  apply post.frame
  have := b.output
  have := h.fits
  unfold Layout.count
  omega

/-- Any individual wave may consult the table at a different point in
the data-memory interleaving. Splitting the two scalar fetches across
different prefixes makes no difference to any of the 32 bytes. -/
theorem stable {bytes data : List Byte} {low : Word} {d : Layout} {t : Table}
    (code : wordsLE bytes = some image) (tab : readTable low data = some t)
    (h : Valid d) (b : Bound d t) {m : Memory} (initial : slots m low = data)
    {xs ys : List Nat} (perm : (xs ++ ys).Perm (plan d)) :
    ∃ s, run ⟨m, supplied bytes data low⟩ xs = some s ∧
      slots s.mem low = data ∧ readTable low (slots s.mem low) = some t := by
  obtain ⟨s, run, frame⟩ := prefix_frame h (exact_bytes code tab h b) m perm
  have addr : t.low = low := by
    unfold readTable at tab
    cases hw : wordsLE data <;> simp [hw] at tab
    split at tab <;> cases tab
    rfl
  have stored : slots s.mem low = data := by
    rw [← initial]
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    apply frame
    have out := b.output
    have := h.fits
    unfold Table.base at out
    rw [addr] at out
    unfold Layout.count
    omega
  exact ⟨s, run, stored, by rw [stored]; exact tab⟩

end AMD

/-- Independent projections, independent interleavings, identical final
byte memories. Neither proof depends on a compiler-correctness premise. -/
theorem matched {shader code descriptors : List Byte} {low : Word} {d : Layout} {t : AMD.Table}
    (ir : wordsLE shader = some SPIRV.image)
    (native : wordsLE code = some AMD.image)
    (tab : AMD.readTable low descriptors = some t)
    (h : Valid d) (b : AMD.Bound d t) (m : Memory)
    {xs ys : List Nat} (first : xs.Perm (plan d)) (second : ys.Perm (plan d)) :
    RaceFree d (SPIRV.binary shader d) ∧ RaceFree d (AMD.supplied code descriptors low) ∧
    ∃ s u, run ⟨m, SPIRV.binary shader d⟩ xs = some s ∧
      run ⟨m, AMD.supplied code descriptors low⟩ ys = some u ∧
      Post d m s ∧ Post d m u ∧ s.mem = u.mem ∧
      ∀ p, t.base ≤ p → p < t.base+32 → u.mem p = m p := by
  obtain ⟨rf, s, left, l⟩ := SPIRV.loaded ir h m first
  have e := AMD.exact_bytes native tab h b
  obtain ⟨u, right, r⟩ := any_order h e m second
  exact ⟨rf, race_free h e, s, u, left, right, l, r, l.unique r, AMD.table_frame h b r⟩

end AsIf.GPU
