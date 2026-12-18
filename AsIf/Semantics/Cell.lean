import AsIf.Semantics.Sequence

/-!
Fix every coordinate in a serialized cache except one FP16 word. The
offset used by the intervention experiment is derived from the encoder.
In particular switching between keys and values skips a whole plane.
-/

namespace AsIf.Causal.Sequence

structure Slot (k n : Nat) where
  layers : Data k
  later : Data k
  positions : List (Entry k)
  rest : List (Entry k)
  other : Row k
  front : List Half
  back : List Half
  width : front.length + (back.length + 1) = k
  count : positions.length + (rest.length + 1) = n
  prior : Fits layers n
  next : Fits later n

namespace Slot
variable {k n : Nat} (s : Slot k n)

def depth := s.layers.length + (s.later.length + 1)
def fill (x : Half) : Row k := ⟨s.front ++ x :: s.back, by simp [s.width]⟩
def here (value : Bool) (x : Half) : Entry k :=
  if value then (s.other, s.fill x) else (s.fill x, s.other)
def data (value : Bool) (x : Half) : Data k :=
  s.layers ++ (s.positions ++ s.here value x :: s.rest) :: s.later

theorem length (value : Bool) (x : Half) : (s.data value x).length = s.depth := by
  simp [data, depth]

theorem fits (value : Bool) (x : Half) : Fits (s.data value x) n := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact s.prior _ h
  rcases List.mem_cons.mp h with rfl | h
  · simp [s.count]
  · exact s.next _ h

def offset (value : Bool) :=
  32 + 12*n + (if value then s.depth else 0)*(12+n*(2*k)) +
  s.layers.length*(12+n*(2*k)) + 12 + s.positions.length*(2*k) + 2*s.front.length

private def before (f : Entry k → Row k) : Bytes :=
  (plane s.layers f).flatMap tensor ++ tensorHeader k ++
  (s.positions.map f).flatMap row ++ s.front.flatMap put

private def after (f : Entry k → Row k) : Bytes :=
  s.back.flatMap put ++ (s.rest.map f).flatMap row ++ (plane s.later f).flatMap tensor

private theorem before_size (f : Entry k → Row k) :
    (s.before f).length =
      s.layers.length*(12+n*(2*k)) + 12 + s.positions.length*(2*k) + 2*s.front.length := by
  have head : (tensorHeader k).length = 12 := rfl
  have part : ((s.positions.map f).flatMap row).length = s.positions.length*(2*k) := by
    rw [List.length_flatMap]
    simp only [row_size, List.map_const', List.sum_replicate_nat, List.length_map]
  have first : (s.front.flatMap put).length = 2*s.front.length := by
    simp [List.length_flatMap, put, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  simp only [before, List.length_append, plane_size s.prior, head, part, first]

private theorem focus (f : Entry k → Row k) (v : Bool) (x : Half)
    (h : f (s.here v x) = s.fill x) :
    (plane (s.data v x) f).flatMap tensor = s.before f ++ put x ++ s.after f := by
  simp only [plane, data, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
    h, tensor, before, after, row, fill, List.append_assoc]

private theorem fixed (f : Entry k → Row k) (v : Bool)
    (h : ∀ x, f (s.here v x) = s.other) (x : Half) :
    plane (s.data v x) f = plane (s.data v 0) f := by
  simp only [plane, data, List.map_append, List.map_cons, h]

/-- A single contiguous two-byte field, with the very same prefix and
suffix for every replacement, even across the key/value reordering. -/
theorem field (value : Bool) :
    ∃ a b : Bytes, a.length = s.offset value ∧
      ∀ x, encode n (s.data value x) = a ++ put x ++ b := by
  cases value with
  | false =>
    refine ⟨header s.depth n ++ s.before Prod.fst,
      s.after Prod.fst ++ (plane (s.data false 0) Prod.snd).flatMap tensor, ?_, ?_⟩
    · simp [offset, header_size, before_size, Nat.add_assoc]
    · intro x
      rw [encode, length, focus s Prod.fst false x rfl, fixed s Prod.snd false (fun _ => rfl) x]
      simp only [List.append_assoc]
  | true =>
    refine ⟨header s.depth n ++ (plane (s.data true 0) Prod.fst).flatMap tensor ++
      s.before Prod.snd, s.after Prod.snd, ?_, ?_⟩
    · simp only [List.length_append, header_size, plane_size (s.fits true 0), length,
        before_size, offset, ↓reduceIte, Nat.add_assoc]
    · intro x
      rw [encode, length, focus s Prod.snd true x rfl, fixed s Prod.fst true (fun _ => rfl) x]
      simp only [List.append_assoc]

def write (bs : Bytes) (i : Nat) (x : Half) : Bytes := bs.take i ++ put x ++ bs.drop (i+2)

theorem replace (value : Bool) (x y : Half) :
    write (encode n (s.data value x)) (s.offset value) y = encode n (s.data value y) := by
  obtain ⟨a,b,len,eq⟩ := s.field value
  have size : (a ++ put x).length = s.offset value + 2 := by
    rw [List.length_append, len]; rfl
  rw [eq x, eq y, write, List.drop_left' size, List.append_assoc a, List.take_left' len]

theorem readback (value : Bool) (x y : Half) :
    decode k s.depth n (write (encode n (s.data value x)) (s.offset value) y) =
      some (s.data value y) := by
  rw [replace]
  simpa only [length] using roundtrip _ (s.fits value y)

/-- The specific experiment toggles only the low bit of byte 5476. -/
theorem key (q : Slot 192 2) (layer : q.layers.length = 6)
    (position : q.positions.length = 1) (column : q.front.length = 172) (side : Bool) :
    let original : Half := if side then 0xc4da else 0xc4db
    let other : Half := if side then 0xc4db else 0xc4da
    let bs := encode 2 (q.data false original)
    decode 192 q.depth 2 (bs.modify 5476 (· ^^^ 1)) = some (q.data false other) := by
  have off : q.offset false = 5476 := by simp [offset, layer, position, column]
  obtain ⟨a,b,len,eq⟩ := q.field false
  have hl := len.trans off
  have low (u v : BitVec 8) :
      (a ++ [u,v] ++ b).modify 5476 (· ^^^ 1) = a ++ [u ^^^ 1,v] ++ b := by
    rw [List.append_assoc, List.append_assoc, ← hl]
    generalize a = t
    induction t with
    | nil => rfl
    | cons c t ih => exact congrArg (List.cons c) ih
  dsimp only
  cases side
  · rw [eq]
    change decode _ _ _ ((a ++ [0xdb,0xc4] ++ b).modify 5476 (· ^^^ 1)) = _
    rw [low]
    change decode _ _ _ (a ++ put 0xc4da ++ b) = _
    rw [← eq]
    simpa [length] using roundtrip _ (q.fits false 0xc4da)
  · rw [eq]
    change decode _ _ _ ((a ++ [0xda,0xc4] ++ b).modify 5476 (· ^^^ 1)) = _
    rw [low]
    change decode _ _ _ (a ++ put 0xc4db ++ b) = _
    rw [← eq]
    simpa [length] using roundtrip _ (q.fits false 0xc4db)

end Slot
end AsIf.Causal.Sequence
