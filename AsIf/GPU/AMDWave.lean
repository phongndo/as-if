import AsIf.GPU.AMDLane

namespace AsIf.GPU.AMD

private def original (t : Table) (g : Nat) : Scalar :=
  let v := BitVec.ofNat 32 g
  ⟨put (put (initial t g).s.reg 0 v) 3 0xffff8000, none⟩

private def reserve (s : Scalar) (i : Nat) (r : Descriptor) : Scalar :=
  ⟨fun j => if i ≤ j ∧ j < i+4 then none else s.reg j, some (i, r)⟩

private theorem base0 (t : Table) (g : Nat) :
    issue t (original t g) 4 2 0 = some (reserve (original t g) 4 t.source) := by
  simp [issue, original, initial, put, guard, reserve]

private def ready (t : Table) (g : Nat) : Scalar :=
  let r := waitS (reserve (original t g) 4 t.source)
  ⟨put r.reg 1 (t.source.bytes >>> 2), none⟩

private theorem base16 (t : Table) (g : Nat) :
    issue t (ready t g) 0 2 16 = some (reserve (ready t g) 0 t.destination) := by
  simp [issue, ready, original, initial, put, guard, reserve, waitS, put4]

def index (g : Nat) (l : Lane) : Word :=
  (BitVec.ofNat 32 g <<< 6) + BitVec.ofNat 32 l.val

def tested (t : Table) (g : Nat) : Wave :=
  ⟨ready t g, index g,
   fun l => decide ((t.source.bytes >>> 2).toNat > (index g l).toNat)⟩

/-- Symbolic execution through the first scalar wait, the shift of
NUM_RECORDS and the predicating comparison. -/
theorem entered (t : Table) (g : Nat) :
    enter t program.entry (initial t g) = some (tested t g) := by
  change (do
    let s ← issue t (original t g) 4 2 0
    enter t [.vshlAdd 0 0 6 0, .swait, .sshr 1 6 2, .cmpx 1 0]
      { initial t g with s }) = _
  rw [base0]
  rfl

variable {d : Layout} {t : Table} {g i : Nat}

theorem index_eq (g : Nat) (l : Lane) :
    index g l = BitVec.ofNat 32 (g*64 + l.val) := by
  apply BitVec.eq_of_toNat_eq
  simp only [index, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

theorem mask_eq (h : Valid d) (b : Bound d t) (hg : g < d.groups) (l : Lane) :
    (tested t g).exec l = decide (g*64 + l.val < d.count) := by
  have grid := h.grid
  unfold Layout.threads at grid
  have size : d.srcBytes < 2^32 := by have := h.fits; have := h.offsets; omega
  have fit : g*64 + l.val < 2^32 := by omega
  simp only [tested, b.source, raw, index_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size,
    Nat.mod_eq_of_lt fit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, gt_iff_lt]
  rfl

theorem taken (h : Valid d) (b : Bound d t) (hg : g < d.groups) :
    anyActive (tested t g) = true ↔ g*64 < d.count := by
  rw [anyActive, List.any_eq_true]
  constructor
  · rintro ⟨l, _, yes⟩
    rw [mask_eq h b hg, decide_eq_true_eq] at yes
    omega
  · intro lo
    exact ⟨0, List.mem_finRange _, by rw [mask_eq h b hg, decide_eq_true_eq]; exact lo⟩

private def input (t : Table) (g : Nat) (x : Word) : Thread :=
  ⟨ready t g, put (fun _ => none) 0 x, none, none⟩

private def effects (t : Table) (off : Word) : Task :=
  loadAt (address t.source off) fun x =>
    storeAt (address t.destination off) (some (result x)) .done

set_option maxRecDepth 4096 in
private theorem evaluated (t : Table) (g : Nat) (x : Word) (p : Bool) :
    body t p program.body (input t g x) = if p then effects t (x <<< 2) else .done := by
  change (match issue t (ready t g) 0 2 16 with
    | none => Task.fault
    | some s => body t p program.body.tail { input t g x with s }) = _
  rw [base16]
  cases p <;> rfl

theorem offset_eq (i : Nat) :
    BitVec.ofNat 32 i <<< 2 = BitVec.ofNat 32 (4*i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem enabled (h : Valid d) (b : Bound d t) (hi : i < d.count) :
    effects t (BitVec.ofNat 32 i <<< 2) = fetch d i := by
  have src : 4*i+4 ≤ d.srcBytes := by unfold Layout.count at hi; omega
  have dst := Nat.le_trans src h.fits
  rw [offset_eq]
  simp only [effects, b.source, b.destination,
    address_raw h.srcEnd (Nat.lt_of_le_of_lt h.fits h.offsets) src,
    address_raw h.dstEnd h.offsets dst, result_eq, fetch]
  rfl

theorem exact_of_decode (h : Valid d) (b : Bound d t) {words : List Nat}
    (cert : decode words = some program) : Exact d (invoke words t) := by
  intro i hi
  obtain ⟨hg, _, sum⟩ := global_id d i hi
  have id : i/64*64 + (lane i).val = i := sum
  rw [invoke, cert]
  change execute program t (i/64) (lane i) = _
  rw [execute, entered]
  change (if anyActive (tested t (i/64)) then
      body t ((tested t (i/64)).exec (lane i)) program.body (input t (i/64) (index (i/64) (lane i)))
    else Task.done) = _
  rw [evaluated, mask_eq h b hg, index_eq, id, ideal]
  by_cases inside : i < d.count
  · have yes := (taken h b hg).mpr (by omega)
    simp only [yes, inside, decide_true, ↓reduceIte]
    exact enabled h b inside
  · simp [inside]

theorem invocation (h : Valid d) (b : Bound d t) : Exact d (invoke image t) :=
  exact_of_decode h b decoded

theorem dispatch (h : Valid d) (b : Bound d t) (m : X86.Memory) {xs : List Nat}
    (perm : xs.Perm (plan d)) :
    RaceFree d (invoke image t) ∧
    ∃ u, run ⟨m, invoke image t⟩ xs = some u ∧ Post d m u := by
  exact ⟨race_free h (invocation h b), any_order h (invocation h b) m perm⟩

end AsIf.GPU.AMD
