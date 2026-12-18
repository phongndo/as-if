import AsIf.Optimizations.NMS

/-!
Implementation details of the packed NMS scans. In the current panel
the forward scan jumps straight to the lowest set bit of a live mask.
Only *later* panels get a suppression word in memory. In the reverse
scan the compacted prefix shares storage with the unexamined suffix.
-/

namespace AsIf.NMS.Panel

variable {w : Nat} {α : Type}

def active (w n : Nat) := BitVec.ofNat w (2^(min n w)-1)

theorem active_lane {j : Nat} (hj : j < w) (n : Nat) :
    (active w n).getLsbD j = decide (j < n) := by
  rw [active, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [Nat.lt_min, hj]

private theorem carry (x : BitVec w) (h : x ≠ 0#w) {j : Nat} (hj : j ≤ w) :
    BitVec.carry j x (BitVec.allOnes w) false = decide (x.ctz.toNat < j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have lt : j < w := hj
    rw [BitVec.carry_succ, BitVec.getLsbD_allOnes, decide_eq_true lt, ih (by omega)]
    rcases Nat.lt_trichotomy j x.ctz.toNat with before|same|after
    · rw [BitVec.getLsbD_false_of_lt_ctz before]
      simp [show ¬ x.ctz.toNat < j by omega, show ¬ x.ctz.toNat < j+1 by omega]
    · subst j
      simp [BitVec.getLsbD_true_ctz_of_ne_zero h]
    · simp [after, show x.ctz.toNat < j+1 by omega]

/-- The bit trick `x & (x-1)` removes exactly the selected lane. -/
theorem clear {x : BitVec w} (h : x ≠ 0#w) {j : Nat} (hj : j < w) :
    (x &&& (x-1#w)).getLsbD j = (decide (x.ctz.toNat < j) && x.getLsbD j) := by
  rw [BitVec.getLsbD_and, BitVec.sub_eq_add_neg, BitVec.neg_one_eq_allOnes,
    BitVec.getLsbD_add hj, carry x h (by omega), BitVec.getLsbD_allOnes, decide_eq_true hj]
  cases decide (x.ctz.toNat < j) <;> cases x.getLsbD j <;> rfl

theorem first {x : BitVec w} (h : x ≠ 0#w) : x.ctz.toNat < w := by
  have := BitVec.ctz_lt_iff_ne_zero.mpr h
  simpa [BitVec.lt_def] using this

variable (test : α → α → Bool) (order : Nat → α)

def initial (n g : Nat) (flags : Flags w) :=
  active w (n-g*w) &&& ~~~(flags g)

def hits (i g w : Nat) := mask w fun l => test (order i) (order (g*w+l))

def later (i n g : Nat) (flags : Flags w) : Flags w := fun j =>
  if g < j ∧ j*w < n then flags j ||| hits test order i j w else flags j

def walk (n : Nat) : Nat → Nat → BitVec w → Flags w → List α
  | 0, _, _, _ => []
  | fuel+1, g, live, flags =>
    if live = 0#w then
      if (g+1)*w < n then walk n fuel (g+1) (initial n (g+1) flags) flags
      else []
    else
      let i := g*w + live.ctz.toNat
      let next := live &&& (live-1#w) &&& ~~~(hits test order i g w)
      order i :: walk n fuel g next (later test order i n g flags)

private theorem skip (p : Flags w) {i j n : Nat} (lo : i ≤ j) (hi : j ≤ n)
    (dead : ∀ k, i ≤ k → k < j → marked p k = true) :
    packed test order i (n-i) p = packed test order j (n-j) p := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases same : i = j+1
    · rw [same]
    rw [ih (by omega) (by omega) (fun k hk lt => dead k hk (by omega)),
      show n-j = (n-(j+1))+1 by omega, packed, dead j (by omega) (by omega), ite_eq_left rfl]

def Live (n g i : Nat) (x : BitVec w) (p : Flags w) : Prop :=
  ∀ l, l < w → (x.getLsbD l = true ↔
    i ≤ g*w+l ∧ g*w+l < n ∧ marked p (g*w+l) = false)

theorem start {n g : Nat} {p flags : Flags w} (eq : flags g = p g) :
    Live n g (g*w) (initial n g flags) p := by
  intro l hl
  have hw : 0 < w := by omega
  have div : (g*w+l)/w = g := by
    rw [Nat.mul_comm g, Nat.mul_add_div hw, Nat.div_eq_of_lt hl, Nat.add_zero]
  have mod : (g*w+l)%w = l := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  simp only [initial, BitVec.getLsbD_and, active_lane hl, BitVec.getLsbD_not, hl, decide_true,
    Bool.true_and, marked, div, mod, eq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  rw [show l < n-g*w ↔ g*w+l < n by omega, and_iff_right (Nat.le_add_right (g*w) l)]

private theorem dead_before {n g i k : Nat} {x : BitVec w} {p : Flags w}
    (lo : g*w ≤ i) (cur : Live n g i x p) (hk : i ≤ k) (kn : k < n)
    (kw : k < g*w+w) (zero : x.getLsbD (k-g*w) = false) : marked p k = true := by
  have h := cur (k-g*w) (by omega)
  rw [Nat.add_sub_of_le (by omega), zero] at h
  cases e : marked p k <;> simp [e, hk, kn] at h ⊢

/-- `p` is the simple packed model's flags. The current word in physical
memory is stale: only `live` describes the remainder of that group. -/
theorem walk_eq (hw : 0 < w) (n fuel g i : Nat) (live : BitVec w) (flags p : Flags w)
    (lo : g*w ≤ i) (bound : i ≤ g*w+w) (hi : i ≤ n)
    (enough : 2*n < fuel+i+g) (cur : Live n g i live p)
    (rest : ∀ j, g < j → flags j = p j) :
    walk test order n fuel g live flags = packed test order i (n-i) p := by
  induction fuel generalizing g i live flags p with
  | zero => have := Nat.le_trans (Nat.le_mul_of_pos_right g hw) lo; omega
  | succ fuel ih =>
    rw [walk]
    split
    · rename_i zero
      have dead (k) (hk : i ≤ k) (kn : k < n) (kw : k < g*w+w) :=
        dead_before lo cur hk kn kw (by rw [zero, BitVec.getLsbD_zero])
      split
      · rename_i more
        have eq : (g+1)*w = g*w+w := Nat.succ_mul g w
        rw [skip test order p (j := (g+1)*w) (by omega) (by omega)
          (fun k hk lt => dead k hk (by omega) (by omega))]
        exact ih _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (start (rest _ (by omega))) (fun j lt => rest j (by omega))
      · rename_i done
        rw [Nat.succ_mul] at done
        rw [skip test order p hi (Nat.le_refl n) (fun k hk lt => dead k hk lt (by omega)),
          Nat.sub_self, packed]
    · rename_i nz
      let a := g*w+live.ctz.toNat
      have hw' := first nz
      obtain ⟨low, high, alive⟩ := (cur _ hw').mp (BitVec.getLsbD_true_ctz_of_ne_zero nz)
      change i ≤ a at low
      change a < n at high
      change marked p a = false at alive
      have prev (k) (hk : i ≤ k) (lt : k < a) : marked p k = true :=
        dead_before lo cur hk (by omega) (by omega)
          (BitVec.getLsbD_false_of_lt_ctz (by omega))
      rw [skip test order p low (Nat.le_of_lt high) prev, show n-a = (n-(a+1))+1 by omega,
        packed, alive, ite_eq_right (by decide), show a+(n-(a+1))+1 = n by omega]
      dsimp only
      congr 1
      apply ih <;> try omega
      · intro l hl
        rw [BitVec.getLsbD_and, clear nz hl, BitVec.getLsbD_not, hits, lane _ hl]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, cur _ hl]
        by_cases after : a < g*w+l ∧ g*w+l < n
        · rw [paint_future hw _ _ after.1 after.2]
          simp only [Bool.or_eq_false_iff]
          grind
        · omega
      · intro j lt
        have div : a/w = g := by
          rw [show a = w*g+live.ctz.toNat by rw [Nat.mul_comm w],
            Nat.mul_add_div hw, Nat.div_eq_of_lt hw', Nat.add_zero]
        simp [paint, later, hits, div, lt, Nat.le_of_lt lt, rest j lt]
        rfl

def forward (w n : Nat) :=
  walk test order n (2*n+1) 0 (initial n 0 (fun _ => 0#w)) (fun _ => 0#w)

theorem forward_eq (hw : 0 < w) (n : Nat) :
    forward test order w n = packed test order 0 n (fun _ => 0#w) := by
  have cur := start (n := n) (g := 0) (p := fun _ => 0#w) (flags := fun _ => 0#w) rfl
  rw [Nat.zero_mul] at cur
  simpa [forward] using walk_eq test order hw n (2*n+1) 0 0 _ _ (fun _ => 0#w)
    (by simp) (by simp) (by omega) (by omega) cur (fun _ _ => rfl)

section Reverse
variable {β : Type} (load : α → β) (hit : β → β → Bool)

/-- The first `count` places hold survivors. The high lanes of the
last group can contain arbitrary old or unprocessed entries. -/
def probe (w : Nat) (buf : Nat → β) (p : β → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, k, count =>
    if k < count then
      let bits := mask w fun l => p (buf (k+l))
      if bits &&& active w (count-k) ≠ 0#w then true
      else probe w buf p fuel (k+w) count
    else false

theorem probe_eq (w : Nat) (buf : Nat → β) (p : β → Bool) (fuel k count : Nat)
    (xs : List α) (len : xs.length = count-k)
    (valid : ∀ l, ∀ hl : l < xs.length, buf (k+l) = load xs[l]) :
    probe w buf p fuel k count = search w (fun a => p (load a)) fuel xs := by
  induction fuel generalizing k xs with
  | zero => rfl
  | succ fuel ih =>
    rw [probe, search]
    by_cases lt : k < count
    · have nempty : xs.isEmpty = false := by
        cases xs <;> simp_all only [List.length_nil, List.isEmpty_cons] <;> omega
      have eq : mask w (fun l => p (buf (k+l))) &&& active w (count-k) =
          chunk w (fun a => p (load a)) xs := by
        apply BitVec.eq_of_getLsbD_eq
        intro l hl
        rw [BitVec.getLsbD_and, active_lane hl, chunk, lane _ hl, lane _ hl, ← len]
        split
        · rename_i h
          rw [valid l h, decide_eq_true h, Bool.and_true]
        · rename_i h
          rw [decide_eq_false h, Bool.and_false]
      simp only [ite_eq_left lt, nempty, Bool.false_eq_true, ite_false, eq]
      split
      · rfl
      apply ih
      · rw [List.length_drop]; omega
      intro l hl
      rw [List.getElem_drop, Nat.add_assoc, valid]
    · have empty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [empty, lt]

/-- `buf` holds packed boxes. Read the next box before inserting a
survivor and keep indexing the separate immutable ID array. -/
def compact (w : Nat) : Nat → Nat → Nat → (Nat → β) → List α
  | 0, _, _, _ => []
  | fuel+1, i, count, buf =>
    let b := buf i
    if probe w buf (fun a => hit a b) count 0 count then
      compact w fuel (i+1) count buf
    else
      let next := fun j => if j = count then b else buf j
      order i :: compact w fuel (i+1) (count+1) next

theorem compact_eq (w n i : Nat) (kept : List α) (buf : Nat → β)
    (space : kept.length ≤ i)
    (front : ∀ l, ∀ hl : l < kept.length, buf l = load kept[l])
    (back : ∀ j, i ≤ j → j < i+n → buf j = load (order j)) :
    compact order hit w n i kept.length buf =
      backwards w (fun a b => hit (load a) (load b)) ((List.range' i n).map order) kept := by
  induction n generalizing i kept buf with
  | zero => rfl
  | succ n ih =>
    rw [compact, List.range'_succ, List.map_cons, backwards]
    dsimp only
    rw [back i (by omega) (by omega), probe_eq load _ _ _ _ _ _ kept (by simp)
      (by simpa using front)]
    split
    · apply ih _ _ _ (by omega) front
      exact fun j lo hi => back j (by omega) (by omega)
    congr 1
    have len : (kept ++ [order i]).length = kept.length+1 := by simp
    rw [← len]
    apply ih _ _ _ (by omega)
    · intro l hl
      split
      · rename_i eq
        subst l
        simp
      · rw [List.getElem_append_left (by omega), front]
    · intro j lo hi
      rw [ite_eq_right (by omega), back j (by omega) (by omega)]

def reverse (w n : Nat) := compact order hit w n 0 0 (fun j => load (order j))

theorem reverse_eq (w n : Nat) :
    reverse order load hit w n =
      backwards w (fun a b => hit (load a) (load b)) ((List.range n).map order) [] := by
  rw [List.range_eq_range']
  exact compact_eq order load hit w n 0 [] _ (by simp) (by simp) (fun _ _ _ => rfl)

end Reverse
end AsIf.NMS.Panel
