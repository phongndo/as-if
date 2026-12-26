import AsIf.X86.BF16Row

/-!
The BF16 row switches permanently to repair at the first failed pair.
Record decoded block entries and the masks used for a short final store.
The counts describe the path in `Packed.Run`. They say nothing about
speculation, cache traffic or elapsed time.
-/

namespace AsIf.X86.BF16Row

open Packed BF16Lanes

/-- A block entry records its offset in `bytes` and the remaining word
count. The terminal block at 0xe9 additionally records k3 and k4 just
after its `maskOps` prefix. -/
inductive Visit where
  | block (pc remaining : Nat)
  | masked (remaining : Nat) (lo hi : Mask)

def lastVisit (pc : Nat) (s : State) : Visit :=
  if pc = 0xe9 then
    .masked (count s) ((eval s maskOps).k 3) ((eval s maskOps).k 4)
  else .block pc (count s)

/-- `ReachesRet` for the row image, retaining each decoded block. -/
inductive Trace (p : Permissions) : Nat → State → State → List Visit → Prop
  | jump {pc s ops cc yes no t rest} :
    decodeAt bytes pc = some (ops, .branch cc yes no) →
    Safe p s ops →
    Trace p (if taken (eval s ops) cc then yes else no) (eval s ops) t rest →
    Trace p pc s t (.block pc (count s) :: rest)
  | done {pc s ops} :
    decodeAt bytes pc = some (ops, .ret) →
    Safe p s ops → p.stack ((eval s ops).reg rsp).toNat →
    Trace p pc s (eval s ops) [lastVisit pc s]

def Logged (s t : State) (visits : List Visit) : Prop :=
  ∃ u, Trace (permissions s) 0 s u visits ∧ t = { u with toCore := u.ret }

variable {p : Permissions} {pc n k : Nat} {s t : State} {visits : List Visit}

theorem Trace.erase (h : Trace p pc s t visits) : ReachesRet p bytes pc s t := by
  induction h with
  | jump dec safe _ ih => exact .jump dec safe ih
  | done dec safe stack => exact .done dec safe stack

theorem Logged.run (h : Logged s t visits) : Run (permissions s) bytes s t := by
  obtain ⟨u, log, ret⟩ := h
  exact ⟨u, log.erase, ret⟩

private theorem record (h : ReachesRet p bytes pc s t) : ∃ v, Trace p pc s t v := by
  induction h with
  | jump dec safe _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .jump dec safe rest⟩
  | done dec safe stack => exact ⟨_, .done dec safe stack⟩

theorem logged_of_run (h : Run (permissions s) bytes s t) : ∃ v, Logged s t v := by
  obtain ⟨u, run, ret⟩ := h
  obtain ⟨v, trace⟩ := record run
  exact ⟨v, u, trace, ret⟩

private theorem branch_log {ops cc yes no}
    (dec : decodeAt bytes pc = some (ops, .branch cc yes no))
    (h : Trace p pc s t visits) :
    ∃ rest, visits = .block pc (count s) :: rest ∧
      Trace p (if taken (eval s ops) cc then yes else no) (eval s ops) t rest := by
  cases h with
  | jump d _ more =>
    rw [dec] at d
    cases d
    exact ⟨_, rfl, more⟩
  | done d _ _ => rw [dec] at d; cases d

private theorem return_log {ops} (dec : decodeAt bytes pc = some (ops, .ret))
    (h : Trace p pc s t visits) : visits = [lastVisit pc s] := by
  cases h with
  | jump d _ _ => rw [dec] at d; cases d
  | done _ _ _ => rfl

/-! ## The repair suffix -/

def ending (n : Nat) : List Visit :=
  if n = 0 then [.block 0x138 0] else [.masked n (Mask.low n) (Mask.shrD (Mask.low n) 16)]

def groups : Nat → Nat → List Visit
  | 0, _ => []
  | q+1, n => .block 0x94 n :: groups q (n-32)

theorem groups_length (q n : Nat) : (groups q n).length = q := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih => simp only [groups, List.length_cons, ih]

/-- `n / 32` full repair groups, plus a masked group precisely for a
nonzero remainder. With no full group the second zero test is skipped. -/
def repairs (n : Nat) : List Visit :=
  .block 0x64 n ::
    if n = 0 then ending 0 else
      .block 0x6d n ::
        if n < 32 then ending n else
          groups (n/32) n ++ (.block 0xe4 (n%32) :: ending (n%32))

private theorem finished (h : Trace p 0x138 s t visits) (eq : count s = 0) :
    visits = ending 0 := by
  rw [return_log finish h]
  change [Visit.block 0x138 (count s)] = [Visit.block 0x138 0]
  rw [eq]

private theorem masked (h : Trace p 0xe9 s t visits) (eq : count s = n)
    (pos : n ≠ 0) (lt : n < 32) : visits = ending n := by
  rw [return_log tail h]
  change [Visit.masked (count s) ((eval s maskOps).k 3) ((eval s maskOps).k 4)] = _
  rw [eq, maskLow s eq lt, maskHigh s eq lt, ending, ite_eq_right pos]

private theorem zero_flag (eq : count s = n) :
    taken (eval s [.test rdx rdx]) .zero = true ↔ n = 0 := by
  change ((s.reg rdx &&& s.reg rdx) == 0) = true ↔ _
  rw [BitVec.and_self, beq_iff_eq, BitVec.toNat_eq]
  exact eq ▸ Iff.rfl

private theorem last_test (eq : count s = n) (lt : n < 32)
    (h : Trace p 0xe4 s t visits) : visits = .block 0xe4 n :: ending n := by
  obtain ⟨rest, log, next⟩ := branch_log tailTest h
  rw [log, eq]
  simp only [zero_flag eq] at next
  split at next
  · rename_i empty
    rw [finished next (eq.trans empty), empty]
  · rw [masked next eq (by assumption) lt]

private theorem full_log (h : Trace p 0x94 s t visits) (eq : count s = n) (hn : 32 ≤ n) :
    visits = groups (n/32) n ++ (.block 0xe4 (n%32) :: ending (n%32)) := by
  induction n using Nat.strongRecOn generalizing s visits with
  | ind n ih =>
    obtain ⟨rest, log, next⟩ := branch_log full h
    have rem : count (eval s fullOps) = n-32 := by
      change (s.reg rdx - 32).toNat = _
      have le : (32 : QWord) ≤ s.reg rdx := by
        rw [BitVec.le_def]
        change 32 ≤ count s
        omega
      rw [BitVec.toNat_sub_of_le le]
      change count s - 32 = _
      rw [eq]
    have flag : taken (eval s fullOps) .aboveEq = true ↔ 32 ≤ n-32 := by
      change (!decide (count (eval s fullOps) < 32)) = true ↔ _
      simp [rem]
    rw [log, eq, show n/32 = (n-32)/32 + 1 by omega, groups, List.cons_append]
    simp only [flag] at next
    split at next
    · rw [show n%32 = (n-32)%32 by omega, ih (n-32) (by omega) next rem (by assumption)]
    · rw [show (n-32)/32 = 0 by omega, groups, List.nil_append,
        show n%32 = n-32 by omega, last_test rem (by omega) next]

private theorem repair_log (h : Trace p 0x64 s t visits) (eq : count s = n) :
    visits = repairs n := by
  obtain ⟨rest, log, next⟩ := branch_log exactTest h
  rw [log, eq, repairs]
  simp only [zero_flag eq] at next
  by_cases empty : n = 0
  · rw [ite_eq_left empty] at next ⊢
    rw [finished next (eq.trans empty)]
  · rw [ite_eq_right empty] at next ⊢
    obtain ⟨after, init, more⟩ := branch_log initLift next
    change Trace p (if decide (count s < 32) then 0xe9 else 0x94)
      (eval (eval s [.test rdx rdx]) setupLift) t after at more
    simp only [eq, decide_eq_true_eq] at more
    change rest = .block 0x6d (count s) :: after at init
    rw [init, eq]
    by_cases short : n < 32
    · rw [ite_eq_left short] at more ⊢
      rw [masked more eq empty short]
    · rw [ite_eq_right short] at more ⊢
      rw [full_log more eq (by omega)]

/-! ## The first failed 64-word probe -/

def clear (s : State) (i : Nat) : Prop :=
  (neBF16 (readD s.mem (src s + 4*i))).toNat % 0x8000 ≠ 0

def prefixClear (s : State) (n : Nat) : Prop := ∀ i, i < n → clear s i

/-- The first k pairs are clear. Either there is no further pair or
the next one has a signed zero in its hardware output. -/
def Cut (s : State) (n k : Nat) : Prop :=
  64*k ≤ n ∧ prefixClear s (64*k) ∧
    (64*(k+1) ≤ n → ¬ prefixClear s (64*(k+1)))

theorem Cut.unique {j : Nat} (a : Cut s n k) (b : Cut s n j) : k = j := by
  obtain ⟨ka, yes, stop⟩ := a
  obtain ⟨jb, good, last⟩ := b
  rcases Nat.lt_trichotomy k j with lt | eq | gt
  · exact False.elim (stop (by omega) (fun i hi => good i (by omega)))
  · exact eq
  · exact False.elim (last (by omega) (fun i hi => yes i (by omega)))

private theorem short_cut (s : State) (hn : ¬ 64 ≤ n) : Cut s n 0 :=
  ⟨by omega, fun i h => False.elim (Nat.not_lt_zero i h), fun h => False.elim (hn h)⟩

private theorem lane_clear (m : Memory) (a i : Nat) (hi : i < 32) :
    probe (direct m a) i = false ↔ (neBF16 (readD m (a+4*i))).toNat % 0x8000 ≠ 0 := by
  exact Bool.eq_false_iff.trans (not_congr (probe_word m a i hi))

private theorem flag_iff (r : s.z 0 = Zmm.bcW 0x7fff) :
    (eval s probeOps).zf = true ↔ prefixClear s 64 := by
  change Mask.orZeroD (Zmm.testNW (direct s.mem (src s+128)) (s.z 0))
    (Zmm.testNW (direct s.mem (src s)) (s.z 0)) = true ↔ _
  rw [r, Mask.orZero_iff]
  constructor
  · intro ok i hi
    by_cases low : i < 32
    · exact (lane_clear s.mem (src s) i low).mp (ok i low).2
    · have j : i-32 < 32 := by omega
      have good := (lane_clear s.mem (src s+128) _ j).mp (ok _ j).1
      rw [show src s + 128 + 4*(i-32) = src s + 4*i by omega] at good
      exact good
  · intro ok i hi
    refine ⟨(lane_clear s.mem (src s+128) i hi).mpr ?_,
      (lane_clear s.mem (src s) i hi).mpr (ok i (by omega))⟩
    rw [show src s + 128 + 4*i = src s + 4*(32+i) by omega]
    exact ok (32+i) (by omega)

/-- The stores of a successful pair leave every remaining input word
unchanged, including for in-place packing. -/
private theorem prepend_cut {u : State} (a : Advance s u 64) (w : Within p s n)
    (hn : 64 ≤ n) (ok : prefixClear s 64) (c : Cut u (n-64) k) :
    Cut s n (k+1) := by
  have same (i : Nat) (hi : i < n-64) : clear u i ↔ clear s (64+i) := by
    have sep := w.aliasing
    simp only [clear, readD, a.fromEq, show src s + 4*64 + 4*i = src s + 4*(64+i) by omega]
    rw [readLE_agree (m := u.mem) (t := s.mem) (by
      intro j lo up
      exact a.writes.frame j (by omega))]
  obtain ⟨size, yes, stop⟩ := c
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    by_cases low : i < 64
    · exact ok i low
    · rw [show i = 64+(i-64) by omega]
      exact (same (i-64) (by omega)).mp (yes _ (by omega))
  · intro bound all
    apply stop (by omega)
    intro i hi
    exact (same i (by omega)).mpr (all _ (by omega))

/-- Each successful probe visits its commit block. A failed probe goes
straight to the repair suffix. The first probe also initializes zmm0. -/
def probes : Nat → Nat → Nat → List Visit
  | 0, pc, n => if 64 ≤ n then [.block pc n] else []
  | k+1, pc, n => .block pc n :: .block 0x3f n :: probes k 0x11 (n-64)

theorem probes_length (k pc n : Nat) :
    (probes k pc n).length = 2*k + if 64 ≤ n-64*k then 1 else 0 := by
  induction k generalizing pc n with
  | zero => simp only [probes, Nat.mul_zero, Nat.sub_zero, Nat.zero_add]; split <;> rfl
  | succ k ih =>
    rw [probes, List.length_cons, List.length_cons, ih,
      show n-64-64*k = n-64*(k+1) by omega]
    omega

def path (n k : Nat) : List Visit :=
  .block 0 n :: (probes k 6 n ++ repairs (n-64*k))

private theorem probe_log {start : State} {ops : List Op}
    (w : Within p s n) (hn : 64 ≤ n) (r : s.z 0 = Zmm.bcW 0x7fff)
    (dec : decodeAt bytes pc = some (ops, .branch .nonzero 0x64 0x3f))
    (setup : eval start ops = eval s probeOps) (len : count start = n)
    (h : Trace p pc start t visits) :
    ∃ k, Cut s n k ∧ visits = probes k pc n ++ repairs (n-64*k) := by
  induction n using Nat.strongRecOn generalizing s start pc ops visits with
  | ind n ih =>
    obtain ⟨rest, log, next⟩ := branch_log dec h
    rw [setup] at next
    rw [len] at log
    let u := eval s probeOps
    have wt : Within p u n :=
      (Advance.same (s := s) (t := u) rfl rfl rfl rfl rfl).within w (Nat.zero_le n)
    change Trace p (if !u.zf then 0x64 else 0x3f) u t rest at next
    by_cases hz : u.zf = true
    · rw [ite_eq_right (show ¬ (!u.zf) = true by simp [hz])] at next
      have a : Advance u (eval u commitOps) 64 := commitAdvance w hn r hz
      have rem := a.within wt hn
      obtain ⟨after, committed, more⟩ := branch_log commit next
      rw [wt.eq] at committed
      have flag : taken (eval u commitOps) .aboveEq = true ↔ 64 ≤ n-64 := by
        change (!decide (count (eval u commitOps) < 64)) = true ↔ _
        simp [rem.eq]
      simp only [flag] at more
      have suffix : ∃ j, Cut (eval u commitOps) (n-64) j ∧
          after = probes j 0x11 (n-64) ++ repairs (n-64-64*j) := by
        split at more
        · exact ih (n-64) (by omega) rem (by assumption) r again rfl rem.eq more
        · rename_i short
          refine ⟨0, short_cut _ short, ?_⟩
          simp only [probes, ite_eq_right short, List.nil_append, Nat.mul_zero, Nat.sub_zero]
          exact repair_log more rem.eq
      obtain ⟨j, cut, tailPath⟩ := suffix
      refine ⟨j+1, prepend_cut (s := u) a wt hn ((flag_iff r).mp hz) cut, ?_⟩
      rw [log, committed, tailPath, probes, List.cons_append, List.cons_append,
        show n-64*(j+1) = n-64-64*j by omega]
    · have bad : ¬ prefixClear s 64 := fun ok => hz ((flag_iff r).mpr ok)
      rw [ite_eq_left (show (!u.zf) = true by simpa using hz)] at next
      refine ⟨0, ⟨by omega, fun i h => False.elim (Nat.not_lt_zero i h), fun _ => bad⟩, ?_⟩
      simp only [log, repair_log next wt.eq, probes, ite_eq_left hn, List.cons_append,
        List.nil_append, Nat.mul_zero, Nat.sub_zero]

/-- Every recorded run has this shape, with the cutoff determined by
the initial memory. Short rows make no probes. -/
theorem Logged.classify (h : Logged s t visits) (args : Args s) :
    ∃ k, Cut s (count s) k ∧ visits = path (count s) k := by
  obtain ⟨u, trace, _⟩ := h
  obtain ⟨rest, log, next⟩ := branch_log entry trace
  let start := eval s [.cmp rdx 64]
  change Trace (permissions s) (if decide (count s < 64) then 0x64 else 6) start u rest at next
  simp only [decide_eq_true_eq] at next
  split at next
  · rename_i short
    have lt := Nat.not_le.mpr short
    refine ⟨0, short_cut s lt, ?_⟩
    have tailPath := repair_log next (show count start = count s from rfl)
    simp only [path, log, tailPath, probes, ite_eq_right lt, List.nil_append, Nat.mul_zero, Nat.sub_zero]
  · let ready := eval start setupProbe
    have w : Within (permissions s) ready (count s) :=
      (Advance.same (s := s) (t := ready) rfl rfl rfl rfl rfl).within args.within (Nat.zero_le _)
    obtain ⟨j, cut, suffix⟩ :=
      probe_log (start := start) w (by omega) rfl first rfl rfl next
    exact ⟨j, cut, by rw [log, suffix, path]⟩

/-- Exact control for a specified input and cutoff, including the
post-RET state. Together with `correct` this gives an inhabited trace. -/
theorem logged_iff (args : Args s) (cut : Cut s (count s) k) :
    Logged s t visits ↔ Run (permissions s) bytes s t ∧ visits = path (count s) k := by
  constructor
  · intro log
    obtain ⟨_, other, eq⟩ := log.classify args
    rw [other.unique cut] at eq
    exact ⟨log.run, eq⟩
  · rintro ⟨run, rfl⟩
    obtain ⟨_, log⟩ := logged_of_run run
    obtain ⟨_, other, eq⟩ := log.classify args
    rw [other.unique cut] at eq
    rwa [← eq]

theorem execution (args : Args s) :
    ∃ k t, Cut s (count s) k ∧ Logged s t (path (count s) k) ∧
      Returns s.toCore t.toCore ∧ Writes s.mem t.mem (dst s) (count s)
        (fun i => BF16.spec (readD s.mem (src s + 4*i))) := by
  obtain ⟨u, run, result⟩ := correct s args
  obtain ⟨_, log⟩ := logged_of_run run
  obtain ⟨j, cut, eq⟩ := log.classify args
  exact ⟨j, u, cut, eq ▸ log, result⟩

theorem Cut.suffix (cut : Cut s n k) :
    (n-64*k)/32 = n/32 - 2*k ∧ (n-64*k)%32 = n%32 := by
  have := cut.1
  omega

/-! ## A single exceptional word in 4096 words -/

def Single (s : State) (j : Nat) : Prop :=
  readD s.mem (src s + 4*j) = 0x00010000 ∧ ∀ i, i < 4096 → i ≠ j → clear s i

theorem Single.cut {j : Nat} (single : Single s j) (hj : j < 4096) :
    Cut s 4096 (j/64) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    exact single.2 i (by omega) (by omega)
  · intro _ good
    have ok := good j (by omega)
    rw [clear, single.1] at ok
    exact ok (by decide +kernel)

/-- In-place example. Every other input is the smallest positive
binary32 normal. Byte two selects the exceptional word. -/
private def sampleByte (j a : Nat) : Byte :=
  if a%4 = 2 then if a/4 = j then 1 else 128 else 0

def sampleRow (j : Nat) : State where
  reg r := if r = rdx then 4096 else if r = rsp then 0x4008 else 0
  cf := false
  zf := false
  mem := sampleByte j
  rip := 0
  mxcsr := 0x1f80
  z := fun _ _ => 0
  k := fun _ _ => false

theorem sample_read (j i : Nat) :
    readD (sampleRow j).mem (src (sampleRow j) + 4*i) =
      if i = j then 0x00010000 else 0x00800000 := by
  change readD (sampleByte j) (0 + 4*i) = _
  simp only [readD, readLE, Nat.zero_add, sampleByte,
    ite_eq_right (show 4*i%4 ≠ 2 by omega), ite_eq_right (show (4*i+1)%4 ≠ 2 by omega),
    ite_eq_left (show (4*i+1+1)%4 = 2 by omega), ite_eq_right (show (4*i+1+1+1)%4 ≠ 2 by omega),
    show (4*i+1+1)/4 = i by omega]
  split <;> rfl

theorem sample_execution (j : Nat) (hj : j < 4096) :
    ∃ t, Logged (sampleRow j) t (path 4096 (j/64)) := by
  have args : Args (sampleRow j) := by
    have a : src (sampleRow j) = 0 := rfl
    have b : dst (sampleRow j) = 0 := rfl
    have c : count (sampleRow j) = 4096 := rfl
    have d : slot (sampleRow j) = 0x4008 := rfl
    constructor <;> omega
  have one : Single (sampleRow j) j := by
    constructor
    · rw [sample_read, ite_eq_left rfl]
    · intro i _ ne
      rw [clear, sample_read, ite_eq_right ne]
      decide +kernel
  obtain ⟨_, t, cut, log, _⟩ := execution args
  rw [cut.unique (one.cut hj)] at log
  exact ⟨t, log⟩

/-- Concrete path template for k < 64 committed pairs, one failed
probe, q full repairs and no active tail. -/
def singlePath (k q : Nat) : List Visit :=
  let n := 4096-64*k
  .block 0 4096 :: (probes k 6 4096 ++
    (.block 0x64 n :: .block 0x6d n :: (groups q n ++ [.block 0xe4 0, .block 0x138 0])))

theorem early : ∃ t, Logged (sampleRow 0) t (singlePath 0 128) :=
  sample_execution 0 (by decide)

theorem late : ∃ t, Logged (sampleRow 4032) t (singlePath 63 2) :=
  sample_execution 4032 (by decide)

end AsIf.X86.BF16Row
