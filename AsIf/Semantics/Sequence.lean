import AsIf.Semantics.Retained

/-!
Single-sequence, untransposed FP16 cache records. Positions are 0 through
n-1 in sequence 0. The wire order is all key arrays then all value arrays;
the model keeps key/value pairs together in each layer. No score row is
part of the encoding. The number of layers, positions and row width are
parameters of the reader, not inferred from untrusted length fields.
-/

namespace AsIf.Causal.Sequence

abbrev Bytes := List (BitVec 8)
abbrev Half := BitVec 16
abbrev Row (k : Nat) := {xs : List Half // xs.length = k}
abbrev Entry (k : Nat) := Row k × Row k
abbrev Data (k : Nat) := List (List (Entry k))

def u32 (x : Nat) : Bytes :=
  [BitVec.ofNat 8 x, BitVec.ofNat 8 (x/256), BitVec.ofNat 8 (x/65536),
    BitVec.ofNat 8 (x/16777216)]

def header (d n : Nat) : Bytes :=
  u32 0xaf143cd8 ++ u32 0 ++ u32 1 ++ u32 n ++
  (List.range n).flatMap (fun i => u32 i ++ u32 1 ++ u32 0) ++
  u32 0 ++ u32 d ++ u32 0 ++ u32 0

def tensorHeader (k : Nat) : Bytes := u32 1 ++ u32 (2*k) ++ u32 (2*k/2^32)

def put (v : Half) : Bytes := [BitVec.ofNat 8 v.toNat, BitVec.ofNat 8 (v.toNat/256)]

variable {k d n : Nat} {X R α : Type}

def row (r : Row k) := r.val.flatMap put
def tensor (rs : List (Row k)) := tensorHeader k ++ rs.flatMap row
def plane (xs : Data k) (f : Entry k → Row k) := xs.map (List.map f)

def encode (n : Nat) (xs : Data k) :=
  header xs.length n ++ (plane xs Prod.fst).flatMap tensor ++ (plane xs Prod.snd).flatMap tensor

abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

def consume (want input : Bytes) : Option Bytes :=
  if input.take want.length = want then some (input.drop want.length) else none

def many (read : Parser α) : Nat → Parser (List α)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (x,bs) ← read bs
    let (xs,bs) ← many read n bs
    return (x::xs,bs)

def get : Parser Half
  | lo::hi::bs => some (BitVec.ofNat 16 (lo.toNat+256*hi.toNat),bs)
  | _ => none

def readRow (k : Nat) : Parser (Row k) := fun bs => do
  let (xs,bs) ← many get k bs
  if h : xs.length = k then some (⟨xs,h⟩,bs) else none

def readTensor (k n : Nat) : Parser (List (Row k)) := fun bs => do
  let bs ← consume (tensorHeader k) bs
  many (readRow k) n bs

def decode (k d n : Nat) (bs : Bytes) : Option (Data k) := do
  let bs ← consume (header d n) bs
  let (keys,bs) ← many (readTensor k n) d bs
  let (values,bs) ← many (readTensor k n) d bs
  if bs.isEmpty then some (keys.zipWith (List.zipWith Prod.mk) values) else none

theorem skip (xs ys : Bytes) : consume xs (xs ++ ys) = some ys := by
  simp [consume]

theorem unpack (x : Half) (bs : Bytes) : get (put x ++ bs) = some (x, bs) := by
  have bound := x.isLt
  have eq : BitVec.ofNat 16 (x.toNat%256 + 256*(x.toNat/256%256)) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.toNat/256) (by omega),
        Nat.mod_add_div, Nat.mod_eq_of_lt bound]
  simp only [put, List.cons_append, List.nil_append, get, BitVec.toNat_ofNat]
  exact congrArg (fun y => some (y,bs)) eq

theorem series {write : α → Bytes} {read : Parser α} (xs : List α) (bs : Bytes)
    (h : ∀ x ∈ xs, ∀ tail, read (write x ++ tail) = some (x, tail)) :
    many read xs.length (xs.flatMap write ++ bs) = some (xs,bs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, many, h x (by simp)]
    simp [ih (fun y hy => h y (by simp [hy]))]

theorem one (r : Row k) (tail : Bytes) : readRow k (row r ++ tail) = some (r,tail) := by
  obtain ⟨xs, rfl⟩ := r
  have inv := series (write := put) (read := get) xs tail (fun x _ => unpack x)
  simp [row, readRow, inv]

theorem array (rs : List (Row k)) (h : rs.length = n) (bs : Bytes) :
    readTensor k n (tensor rs ++ bs) = some (rs,bs) := by
  subst n
  have inv := series (write := row) (read := readRow k) rs bs (fun r _ => one r)
  simp [tensor, readTensor, List.append_assoc, skip, inv]

def Fits (xs : Data k) (n : Nat) := ∀ l ∈ xs, l.length = n

theorem side (xs : Data k) (h : Fits xs n) (f : Entry k → Row k) (bs : Bytes) :
    many (readTensor k n) xs.length ((plane xs f).flatMap tensor ++ bs) =
      some (plane xs f,bs) := by
  have len : xs.length = (plane xs f).length := by simp [plane]
  rw [len]
  apply series
  intro l hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
  exact array _ (by simp [h t ht])

theorem pair (xs : Data k) :
    (plane xs Prod.fst).zipWith (List.zipWith Prod.mk) (plane xs Prod.snd) = xs := by
  have zip (l : List (Entry k)) :
      (l.map Prod.fst).zipWith Prod.mk (l.map Prod.snd) = l := by
    induction l <;> simp_all
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    change List.zipWith Prod.mk (t.map Prod.fst) (t.map Prod.snd) ::
      (plane ts Prod.fst).zipWith (List.zipWith Prod.mk) (plane ts Prod.snd) = _
    rw [zip, ih]

theorem roundtrip (xs : Data k) (h : Fits xs n) : decode k xs.length n (encode n xs) = some xs := by
  have last := side xs h Prod.snd []
  rw [List.append_nil] at last
  simp [encode, decode, List.append_assoc, skip, side xs h, last, pair]

theorem injective {xs ys : Data k} (hx : Fits xs n) (hy : Fits ys n)
    (layers : xs.length = ys.length) (same : encode n xs = encode n ys) : xs = ys := by
  have eq := roundtrip xs hx
  rw [same, layers, roundtrip ys hy] at eq
  exact (Option.some.inj eq).symm

private theorem consumed {head bs tail : Bytes} (h : consume head bs = some tail) :
    head ++ tail = bs := by
  unfold consume at h
  split at h
  · rename_i eq
    rw [← Option.some.inj h]
    exact (congrArg (· ++ bs.drop head.length) eq.symm).trans (List.take_append_drop ..)
  · contradiction

private theorem parsed {write : α → Bytes} {read : Parser α} {xs : List α} {input tail : Bytes}
    {ok : α → Prop}
    (sound : ∀ x bs rest, read bs = some (x,rest) → ok x ∧ write x ++ rest = bs)
    (h : many read n input = some (xs,tail)) :
    xs.length = n ∧ (∀ x ∈ xs, ok x) ∧ xs.flatMap write ++ tail = input := by
  induction n generalizing input xs with
  | zero =>
    simp [many] at h
    simp [h.1, h.2]
  | succ n ih =>
    cases hr : read input with
    | none => simp [many, hr] at h
    | some pair =>
      obtain ⟨x,rest⟩ := pair
      cases hs : many read n rest with
      | none => simp [many, hr, hs] at h
      | some pair =>
        obtain ⟨ys,bs⟩ := pair
        simp [many, hr, hs] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨hx, eq⟩ := sound _ _ _ hr
        have ⟨len, valid, back⟩ := ih hs
        exact ⟨by simp [len], List.forall_mem_cons.mpr ⟨hx, valid⟩, by simp [back, eq]⟩

private theorem parsedHalf (v : Half) (bs tail : Bytes) (h : get bs = some (v,tail)) :
    True ∧ put v ++ tail = bs := by
  match bs with
  | [] | [_] => contradiction
  | lo::hi::rest =>
    simp [get] at h
    obtain ⟨rfl,rfl⟩ := h
    have l := lo.isLt
    have r := hi.isLt
    refine ⟨trivial, ?_⟩
    simp only [put, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    constructor <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;> omega

private theorem parsedRow (v : Row k) (bs tail : Bytes) (h : readRow k bs = some (v,tail)) :
    True ∧ row v ++ tail = bs := by
  cases hr : many get k bs with
  | none => simp [readRow, hr] at h
  | some pair =>
    obtain ⟨xs,rest⟩ := pair
    have ⟨len, _, back⟩ := parsed parsedHalf hr
    simp [readRow, hr, len] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨trivial, back⟩

private theorem parsedTensor (v : List (Row k)) (bs tail : Bytes)
    (h : readTensor k n bs = some (v,tail)) : v.length = n ∧ tensor v ++ tail = bs := by
  cases hc : consume (tensorHeader k) bs with
  | none => simp [readTensor, hc] at h
  | some rest =>
    have hm : many (readRow k) n rest = some (v,tail) := by simpa [readTensor, hc] using h
    have ⟨len, _, back⟩ := parsed parsedRow hm
    exact ⟨len, by rw [tensor, List.append_assoc, back, consumed hc]⟩

private theorem join {ks vs : List (List (Row k))} (len : ks.length = vs.length)
    (keys : ∀ x ∈ ks, x.length = n) (vals : ∀ x ∈ vs, x.length = n) :
    let xs := ks.zipWith (List.zipWith Prod.mk) vs
    xs.length = ks.length ∧ Fits xs n ∧ plane xs Prod.fst = ks ∧ plane xs Prod.snd = vs := by
  induction ks generalizing vs with
  | nil => cases vs <;> simp_all [plane, Fits]
  | cons x ks ih =>
    cases vs with
    | nil => contradiction
    | cons y vs =>
      have a := keys x (by simp)
      have b := vals y (by simp)
      have eq := a.trans b.symm
      have ⟨l,f,e,g⟩ := ih (vs := vs) (by simpa using len)
        (fun z hz => keys _ (by simp [hz])) (fun z hz => vals _ (by simp [hz]))
      dsimp only
      rw [List.zipWith_cons_cons, ← List.zip_eq_zipWith]
      refine ⟨by rw [List.length_cons, l]; rfl, List.forall_mem_cons.mpr ⟨?_, f⟩, ?_, ?_⟩
      · simp [a,b]
      · change (x.zip y).map Prod.fst :: plane _ Prod.fst = x :: ks
        rw [List.map_fst_zip (Nat.le_of_eq eq), e]
      · change (x.zip y).map Prod.snd :: plane _ Prod.snd = y :: vs
        rw [List.map_snd_zip (Nat.le_of_eq eq.symm), g]

/-- Also check the converse: a successful parse consumes every byte
and recovers a rectangular set of caches of the requested dimensions. -/
theorem exact {bs : Bytes} {xs : Data k} (h : decode k d n bs = some xs) :
    xs.length = d ∧ Fits xs n ∧ encode n xs = bs := by
  cases hc : consume (header d n) bs with
  | none => simp [decode, hc] at h
  | some rest =>
    cases hk : many (readTensor k n) d rest with
    | none => simp [decode, hc, hk] at h
    | some pair =>
      obtain ⟨ks,more⟩ := pair
      cases hv : many (readTensor k n) d more with
      | none => simp [decode, hc, hk, hv] at h
      | some pair =>
        obtain ⟨vs,tail⟩ := pair
        cases tail with
        | cons => simp [decode, hc, hk, hv] at h
        | nil =>
          simp [decode, hc, hk, hv] at h
          subst xs
          have ⟨lk,kok,bk⟩ := parsed (parsedTensor (n := n)) hk
          have ⟨lv,vok,bv⟩ := parsed (parsedTensor (n := n)) hv
          have ⟨dl,ok,a,b⟩ := join (lk.trans lv.symm) kok vok
          rw [List.append_nil] at bv
          refine ⟨dl.trans lk,ok,?_⟩
          rw [encode, dl, lk, a, b, List.append_assoc, bv, bk, consumed hc]

theorem row_size (v : Row k) : (row v).length = 2*k := by
  simp [row, List.length_flatMap, put, List.map_const', List.sum_replicate_nat,
        v.property, Nat.mul_comm]

theorem tensor_size (vs : List (Row k)) : (tensor vs).length = 12+vs.length*(2*k) := by
  rw [tensor, List.length_append, List.length_flatMap]
  simp only [row_size, List.map_const', List.sum_replicate_nat]
  rfl

theorem plane_size {xs : Data k} (h : Fits xs n) (f : Entry k → Row k) :
    ((plane xs f).flatMap tensor).length = xs.length*(12+n*(2*k)) := by
  induction xs with
  | nil => simp [plane]
  | cons l ls ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    change (tensor (l.map f) ++ (plane ls f).flatMap tensor).length = _
    rw [List.length_append, tail, tensor_size, List.length_map, h l (by simp), List.length_cons,
        Nat.succ_mul ls.length, Nat.add_comm]

theorem header_size (d n : Nat) : (header d n).length = 32+12*n := by
  simp [header, u32, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  omega

theorem size (xs : Data k) (h : Fits xs n) :
    (encode n xs).length = 32 + 12*n + 2*xs.length*(12+n*(2*k)) := by
  rw [encode, List.length_append, List.length_append, header_size,
      plane_size h, plane_size h, Nat.mul_assoc]
  omega

theorem size30 (xs : Data 192) (h : Fits xs n) (hd : xs.length = 30) :
    (encode n xs).length = 752 + 23052*n := by
  rw [size xs h, hd]
  omega

/-- If the chosen ID agrees, checking just the wire record suffices for
the next and all later greedy steps in the common deterministic reader. -/
theorem decision (m : Model X R) (p : Policy R) {u v : Network X (Entry k)}
    (same : Retained.clear u = Retained.clear v)
    (hu : Fits (Retained.save u) n) (hv : Fits (Retained.save v) n)
    (bytes : encode n (Retained.save u) = encode n (Retained.save v))
    {a b : R} (first : p.choose a = p.choose b) (f g : List Nat → List Nat)
    (budget : Nat) (h j : List Nat) :
    m.speculate p f budget budget h u a = m.speculate p g budget budget j v b := by
  have len := congrArg List.length same
  simp only [Retained.clear, List.length_map] at len
  have eq := injective hu hv (by simp [Retained.save, len]) bytes
  exact Retained.decision m p same eq first f g budget h j

theorem extend (net : Network X (Entry k)) (xs : List X) (h : Fits (Retained.save net) n) :
    Fits (Retained.save (batch net xs).1) (n+xs.length) := by
  induction net generalizing xs with
  | nil => simp [Fits, Retained.save, batch]
  | cons l ls ih =>
    have prev := h l.cache (by simp [Retained.save])
    have tail := ih (l.batch xs).2 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Layer.length] at tail
    intro t ht
    change t ∈ (l.batch xs).1.cache :: Retained.save (batch ls (l.batch xs).2).1 at ht
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [Layer.batch, prev]
    · exact tail t ht

def handoff (reader : Network X (Entry k)) (depth pos : Nat)
    (writer : Network X (Entry k)) :=
  (decode k depth pos (encode pos (Retained.save writer))).bind (Retained.restore reader)

theorem handoff_batch (m : Model X R) (writer reader : Network X (Entry k)) (xs : List Nat)
    (same : Retained.clear writer = Retained.clear reader) (h : Fits (Retained.save writer) n) :
    handoff reader writer.length (n+xs.length) (m.evaluate writer xs).1 =
      some (m.evaluate writer xs).1 := by
  have shape := extend writer (xs.map m.embed) h
  rw [List.length_map] at shape
  have len := congrArg List.length (Retained.after m writer xs)
  simp only [Retained.clear, List.length_map] at len
  have eq := roundtrip (Retained.save (m.evaluate writer xs).1) shape
  rw [show (Retained.save (m.evaluate writer xs).1).length = writer.length by
        simp [Retained.save, len]] at eq
  rw [handoff, eq, Option.bind_some]
  exact Retained.restored ((Retained.after m writer xs).trans same)

/-- Read only the byte record into a compatible decoder. Concatenating
the outputs on either side of the transfer gives precisely the serial
rows and final network, including any earlier live prefix. -/
theorem transfer (m : Model X R) (writer reader : Network X (Entry k)) (xs ys : List Nat)
    (same : Retained.clear writer = Retained.clear reader) (h : Fits (Retained.save writer) n) :
    let first := m.evaluate writer xs
    let bs := encode (n+xs.length) (Retained.save first.1)
    ((decode k writer.length (n+xs.length) bs).bind (Retained.restore reader)).map
      (fun live => Model.addRows first.2 (m.evaluate live ys)) = some (m.teacher writer (xs++ys)) := by
  have back := handoff_batch m writer reader xs same h
  unfold handoff at back
  dsimp only
  rw [back, Option.map_some, Retained.teacher_append m writer xs ys]
  simp only [Model.evaluate_teacher]

end AsIf.Causal.Sequence
