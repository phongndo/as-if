import AsIf.Semantics.Sequence

/-!
Cropping a well-formed snapshot can be done by copying a prefix of
each of the 2d arrays. The header must be rebuilt, because it includes
the position records. No FP16 conversion or per-element parsing is
needed. The caller knows the dimensions and the cutoff.
-/
namespace AsIf.Causal.Sequence

variable {X R : Type} {k d n p : Nat}

def slices (pitch kept : Nat) : Nat → Bytes → Bytes
  | 0, _ => []
  | i+1, bs => bs.take kept ++ slices pitch kept i (bs.drop pitch)

def crop (k d n p : Nat) (bs : Bytes) : Bytes :=
  header d p ++ slices (12+n*(2*k)) (12+p*(2*k)) (d+d) (bs.drop (32+12*n))

def prefixData (xs : Data k) (p : Nat) : Data k := xs.map (List.take p)

private theorem tensor_prefix (rs : List (Row k)) (ok : p ≤ rs.length) (rest : Bytes) :
    (tensor rs ++ rest).take (12+p*(2*k)) = tensor (rs.take p) := by
  have len := tensor_size (rs.take p)
  rw [List.length_take, Nat.min_eq_left ok] at len
  have split : tensor rs = tensor (rs.take p) ++ (rs.drop p).flatMap row := by
    unfold tensor
    rw [List.append_assoc, ← List.flatMap_append, List.take_append_drop]
  rw [split, List.append_assoc, ← len, List.take_left]

private theorem copy_plane (xs : Data k) (ok : p ≤ n) (h : Fits xs n)
    (f : Entry k → Row k) (extra : Nat) (bs : Bytes) :
    slices (12+n*(2*k)) (12+p*(2*k)) (xs.length+extra)
      ((plane xs f).flatMap tensor ++ bs) =
      (plane (prefixData xs p) f).flatMap tensor ++
        slices (12+n*(2*k)) (12+p*(2*k)) extra bs := by
  induction xs with
  | nil => simp [prefixData, plane]
  | cons l ls ih =>
    have len : (l.map f).length = n := by rw [List.length_map, h l (by simp)]
    have size := tensor_size (l.map f)
    rw [len] at size
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp only [prefixData, plane, List.map_cons, List.flatMap_cons, List.append_assoc,
      List.length_cons, List.map_take] at tail ⊢
    rw [Nat.succ_add ls.length extra, slices, tensor_prefix (l.map f) (by omega), ← size,
      List.drop_left, size, tail]

theorem crop_encode (xs : Data k) (h : Fits xs n) (ok : p ≤ n) :
    crop k xs.length n p (encode n xs) = encode p (prefixData xs p) := by
  have len : (prefixData xs p).length = xs.length := List.length_map _
  have last := copy_plane xs ok h Prod.snd 0 []
  simp only [List.append_nil, Nat.add_zero, slices] at last
  rw [crop, encode, List.append_assoc, ← header_size xs.length n, List.drop_left,
    copy_plane xs ok h, last, encode, len, List.append_assoc]

/-- Check once with the decoder. Cropping any number of live positions
then decoding recovers just those entries in each layer. -/
theorem crop_decode {bs : Bytes} {xs : Data k} (parsed : decode k d n bs = some xs)
    (ok : p ≤ n) : decode k d p (crop k d n p bs) = some (prefixData xs p) := by
  obtain ⟨len, h, eq⟩ := Sequence.exact parsed
  subst d bs
  rw [crop_encode xs h ok, ← show (prefixData xs p).length = xs.length from List.length_map _]
  apply roundtrip
  intro l hl
  obtain ⟨rs, hr, rfl⟩ := List.mem_map.mp hl
  rw [List.length_take, h rs hr, Nat.min_eq_left ok]

theorem crop_trim (net : Network X (Entry k)) (h : Fits (Retained.save net) n) (ok : p ≤ n) :
    crop k net.length n p (encode n (Retained.save net)) =
      encode p (Retained.save (trim (n-p) net)) := by
  have len : (Retained.save net).length = net.length := List.length_map _
  rw [← len, crop_encode _ h ok]
  apply congrArg
  simp only [prefixData, Retained.save, trim, List.map_map]
  apply List.map_congr_left
  intro l hl
  have eq := h _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  change l.cache.length = n at eq
  change l.cache.take p = l.cache.take (l.cache.length - (n-p))
  rw [show l.cache.length - (n-p) = p by omega]

/-- Compare a checkpoint of the full proposal to a checkpoint taken
after rollback. This also covers full acceptance and immediate stop. -/
theorem crop_verify (m : Model X R) (policy : Policy R) (net : Network X (Entry k))
    (prev : R) (ts : List Nat) (h : Fits (Retained.save net) n) :
    let full := (m.evaluate net ts).1
    let (live, b) := m.verify policy net prev ts
    crop k net.length (n+ts.length) (n+b.rows.length)
      (encode (n+ts.length) (Retained.save full)) =
        encode (n+b.rows.length) (Retained.save live) := by
  have shape := extend net (ts.map m.embed) h
  rw [List.length_map] at shape
  have le := (policy.kept_prefix prev (m.evaluate net ts).2).length_le
  rw [Model.evaluate_length] at le
  have len := congrArg List.length (Retained.after m net ts)
  simp only [Retained.clear, List.length_map] at len
  have eq := crop_trim (m.evaluate net ts).1 shape (Nat.add_le_add_left le n)
  rw [len, Nat.add_sub_add_left] at eq
  exact eq

end AsIf.Causal.Sequence
