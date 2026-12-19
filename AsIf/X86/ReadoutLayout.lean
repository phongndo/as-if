import AsIf.X86.Readout

/-!
Construct a byte memory and an execution for each chosen method. The
bounds here suffice for the examples; they are not preconditions on
the general equivalence proof. Each region has its own base. The two
buffers hold arbitrary pairs of BF16 words, including all NaN payloads.
-/

namespace AsIf.X86.Dot.Readout

open Fixed.Product.Workers (Snapshot team writes Concurrent)

variable {m n z h v : Nat} {X : Type}

def encode (u : Vec) : Memory := fun i =>
  storeLE (fun _ => 0) (4*(i/4)) (u (i/4)).toNat 4 i

theorem read (u : Vec) (i : Nat) : readD (encode u) (4*i) = u i := by
  have eq : readLE (encode u) (4*i) 4 =
      readLE (storeLE (fun _ => 0) (4*i) (u i).toNat 4) (4*i) 4 := by
    apply readLE_agree
    intro a lo hi
    simp only [encode, show a/4 = i by omega]
  rw [readD, eq, readLE_storeLE _ _ _ _ (u i).isLt]
  simp

def flat (pitch : Nat) (u : Fin m → Vec) : Vec :=
  fun i => if p : i/pitch < m then u ⟨i/pitch,p⟩ (i%pitch) else 0

theorem flat_eq (u : Fin m → Vec) (i : Fin m) {pitch j : Nat} (hj : j < pitch) :
    flat pitch u (pitch*i.val+j) = u i j := by
  simp [flat, Nat.mul_add_div (show 0 < pitch by omega), Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj, i.isLt]

def data (a : Matrix m) (x : Fin n → Vec) : Vec := fun i =>
  if i < 2^33 then flat (32*a.steps) a.weight (i-2^32) else flat (32*a.steps) x (i-2^33)

def place (a : Matrix m) (x : Fin n → Vec) : State where
  reg r := BitVec.ofNat 64 (match r.val with
    | 2 => 64*a.steps
    | 4 => 2^37
    | 6 => 2^35
    | 7 => 2^34
    | _ => 0)
  z := fun _ _ => 0
  cf := false
  zf := false
  mxcsr := 0x1f80
  rip := 0
  mem := encode (data a x)

def dst := 3*2^34

structure Fits (a : Matrix m) (n : Nat) : Prop where
  rows : 0 < m
  cols : 0 < n
  len : 0 < a.steps
  maxRows : m ≤ 65536
  maxCols : n ≤ 65536
  maxSteps : a.steps ≤ 1024

variable {a : Matrix m} {q : Method}

theorem pitch (fit : Fits a n) (x : Fin n → Vec) : count (place a x) = 64*a.steps := by
  change (BitVec.ofNat 64 (64*a.steps)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := fit.maxSteps; omega)]

theorem loaded (fit : Fits a n) (x : Fin n → Vec) : Inputs a x (place a x) := by
  have offsets (i j : Nat) :
      2*(64*a.steps)*i + 4*j = 4*(32*a.steps*i+j) := by
    rw [Nat.left_distrib, ← Nat.mul_assoc 4, ← Nat.mul_assoc 4, ← Nat.mul_assoc 2]
  constructor
  · intro i j hj
    have hi := Nat.mul_le_mul fit.maxSteps (Nat.le_trans (Nat.le_of_lt i.isLt) fit.maxRows)
    have := fit.maxSteps
    have bound : 2^32 + (32*a.steps*i.val+j) < 2^33 := by
      rw [Nat.mul_assoc 32]; omega
    rw [source, baseA, pitch fit, Nat.add_assoc, offsets]
    change readD (encode (data a x)) (4*2^32 + _) = _
    rw [← Nat.left_distrib, read, data, ite_eq_left bound, Nat.add_sub_cancel_left, flat_eq _ _ hj]
  · intro i j hj
    rw [source, baseB, pitch fit, Nat.add_assoc, offsets]
    change readD (encode (data a x)) (4*2^33 + _) = _
    rw [← Nat.left_distrib, read, data, ite_eq_right (by omega), Nat.add_sub_cancel_left, flat_eq _ _ hj]

theorem args (fit : Fits a n) (x : Fin n → Vec) {r c : Nat} (hr : m % r = 0) (hc : c ≤ n) :
    Panel.Shared (shape a n dst) (place a x) r c := by
  have left := Nat.mul_le_mul fit.maxSteps fit.maxRows
  have right := Nat.mul_le_mul fit.maxSteps fit.maxCols
  have out := Nat.mul_le_mul fit.maxRows fit.maxCols
  have ha : baseA (place a x) m = 2^34+128*(a.steps*m) := by
    rw [baseA, pitch fit, ← Nat.mul_assoc 2, Nat.mul_assoc]
    rfl
  have hb : baseB (place a x) n = 2^35+128*(a.steps*n) := by
    rw [baseB, pitch fit, ← Nat.mul_assoc 2, Nat.mul_assoc]
    rfl
  have spill : Library.spill (place a x) = 2^37-8 := by
    change (BitVec.ofNat 64 (2^37) - 8).toNat = 2^37-8
    decide
  have h := fit.maxSteps
  refine ⟨⟨fit.rows, hr, hc, pitch fit x, fit.len, ?_, ?_, ?_, ?_, .inl ?_, .inl ?_,
    .inr ?_, by change (0x1f80 : DWord) &&& 0x8040 = 0; decide⟩, ?_, ?_, .inl ?_, .inl ?_, .inl ?_,
    by change (0x1f80 : DWord) &&& 0xffffffc0 = 0x1f80; decide⟩
  · change baseA _ m < _; rw [ha]; omega
  · change baseB _ n < _; rw [hb]; omega
  · change dst + 4*(m*n) < _; unfold dst; omega
  · exact (by decide : 2^37+8 < 2^64)
  · change baseA _ m ≤ dst; rw [ha]; unfold dst; omega
  · change baseB _ n ≤ dst; rw [hb]; unfold dst; omega
  · change dst + 4*(m*n) ≤ 2^37; unfold dst; omega
  · rw [pitch fit]; omega
  · exact (by decide : 8 ≤ 2^37)
  · rw [spill]; change baseA _ m ≤ _; rw [ha]; omega
  · rw [spill]; change baseB _ n ≤ _; rw [hb]; omega
  · rw [spill]; change dst + 4*(m*n) ≤ _; unfold dst; omega

def Supports (a : Matrix m) (n : Nat) : Method → Prop
  | .rows code => Library.Image code
  | .tiles code l p w =>
      (∃ g, Fixed.Image l code g) ∧ m % l.m = 0 ∧ l.n ≤ n ∧
      64*a.steps = l.k ∧ 0 < p ∧ 0 < w

theorem available (fit : Fits a n) (use : Supports a n q) (x : Fin n → Vec) :
    ∃ y, Product a x q y := by
  cases q with
  | rows code =>
    have h := args fit x (r := 1) (c := 1) (Nat.mod_one _) fit.cols
    obtain ⟨out, run, _⟩ := Panel.any_order (ggml := code) use h (.refl _) x86
    exact ⟨_, .rows (loaded fit x) use h (.refl _) run⟩
  | tiles code l p w =>
    obtain ⟨⟨g, cert⟩, hr, hc, size, hp, hw⟩ := use
    have h := (args fit x hr hc).toArgs
    have len := (pitch fit x).trans size
    have ready : ∀ t ∈ team (shape a n dst) l p w,
        Snapshot (shape a n dst) l (place a x) ((fun _ => place a x) t) :=
      fun _ _ => Snapshot.initial h
    have valid := Fixed.Product.Workers.team_valid hp cert.shape (shape a n dst) w
    obtain ⟨result, done⟩ := Fixed.Product.Workers.complete cert h len ready valid
    have run := (Fixed.Product.Workers.independent (result := result) cert h len ready valid
      (fun _ hx => hx) (fun _ _ => 0)).mpr done
    exact ⟨_, .tiles (loaded fit x) cert h len hp hw ready (.refl _) run⟩

structure Head.Ready (a : Head X z h v) (n : Nat) (plan : Methods) : Prop where
  up : Fits a.up n ∧ Supports a.up n plan.up
  branch : Fits a.branch n ∧ Supports a.branch n plan.branch
  down : Fits a.down n ∧ Supports a.down n plan.down
  output : Fits a.output n ∧ Supports a.output n plan.output

theorem Head.available {a : Head X z h v} {plan : Methods}
    (valid : a.Ready n plan) (r : Fin n → X) : ∃ out, a.Run r plan out := by
  obtain ⟨u, hu⟩ := Readout.available valid.up.1 valid.up.2 (a.prepare ∘ r)
  obtain ⟨g, hg⟩ := Readout.available valid.branch.1 valid.branch.2 (a.prepare ∘ r)
  obtain ⟨d, hd⟩ := Readout.available valid.down.1 valid.down.2 (fun j => a.gate (u j) (g j))
  obtain ⟨out, ho⟩ := Readout.available valid.output.1 valid.output.2 (fun j => a.finish (r j) (d j))
  exact ⟨out, u, g, d, hu, hg, hd, ho⟩

theorem Head.equivalent {a : Head X z h v} {plan other : Methods} {k : Nat}
    (full : a.Ready n plan) (picked : a.Ready k other)
    (r : Fin n → X) (ix : Fin k → Fin n) :
    (∃ out part, a.Run r plan out ∧ a.Run (r ∘ ix) other part) ∧
    ∀ out part, a.Run r plan out → a.Run (r ∘ ix) other part → part = out ∘ ix := by
  obtain ⟨out, u⟩ := Head.available full r
  obtain ⟨part, v⟩ := Head.available picked (r ∘ ix)
  exact ⟨⟨_, _, u, v⟩, fun _ _ => Head.gather ix⟩

end AsIf.X86.Dot.Readout
