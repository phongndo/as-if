import AsIf.Machine.Lines.UniformPulse

/-!
# What an odd reflected box filter forgets

The input row is nonempty. The window is centered and can wrap through
both ends many times. Each reflected occurrence counts separately.
The difference of two rows is invisible exactly when its reflected
extension has period gcd(length, size) and sums to zero over one period.

Binary inputs matter for injectivity at period three. The counts argument
itself uses integer differences. The last section connects these counts
to the rounded words of the modeled uniform line for sizes 1, 3, 5 and 7.
-/

namespace AsIfReal.ReflectedCounts

open AsIf.Optimizations.LineBatch AsIf.Machine.Lines UniformPulse

variable {n g : Nat} {f : Int → Int}

/-- A period need not be the smallest period. -/
def Period (f : Int → Int) (p : Nat) : Prop := ∀ i : Int, f (i + p) = f i

def total (f : Int → Int) (i : Int) : Nat → Int
  | 0 => 0
  | k+1 => total f i k + f (i + k)

def Lost (g : Nat) (f : Int → Int) : Prop := Period f g ∧ total f 0 g = 0

private theorem Period.mul (h : Period f n) (k : Nat) : Period f (n*k) := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [Nat.mul_succ, Int.natCast_add, ← Int.add_assoc, h, ih]

theorem Period.reduce (h : Period f n) (i : Int) : f i = f (i % n) := by
  have split := Int.emod_add_mul_ediv i n
  by_cases pos : 0 ≤ i / n
  · have e := h.mul (i / n).toNat (i % n)
    rwa [Int.natCast_mul, Int.toNat_of_nonneg pos, split] at e
  · have e := h.mul (-(i / n)).toNat i
    rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.mul_neg,
      show i + -(n * (i / n)) = i % n by omega] at e
    exact e.symm

private theorem Period.gcd {m : Nat} (a : Period f n) (b : Period f m) :
    Period f (Nat.gcd n m) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases z : n = 0
    · subst n; simpa using b
    rw [Nat.gcd_rec]
    refine ih (m % n) (Nat.mod_lt m (by omega)) ?_ a
    intro i
    rw [← a.mul (m / n) (i + ↑(m % n)), Int.add_assoc, ← Int.natCast_add,
      Nat.mod_add_div, b]

private theorem head (f : Int → Int) (i : Int) (k : Nat) :
    total f i (k+1) = f i + total f (i+1) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih, total, show i + ↑(k+1) = i+1+k by omega]
    omega

private theorem translate (p : Period f n) (i : Int) (k : Nat) :
    total f (i + n) k = total f i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total, total, ih, show i + n + k = i + k + n by omega, p]

private theorem copies (p : Period f g) (k : Nat) :
    total f 0 (g*k) = k * total f 0 g := by
  have append (a b : Nat) : total f 0 (a+b) = total f 0 a + total f (0+a) b := by
    induction b with
    | zero => simp [total]
    | succ b ih =>
      rw [Nat.add_succ, total, ih, total, show (0:Int) + ↑(a+b) = 0+a+b by omega]
      omega
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ, append, translate (p.mul k), ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- Sliding a zero window by one gives the window width as a period.
For odd width w, subtract r periods of length 2n from n periods of length w. -/
private theorem kernel {r : Nat} (p : Period f (2*n)) :
    (∀ i, total f i (2*r+1) = 0) ↔ Lost (Nat.gcd n (2*r+1)) f := by
  let w := 2*r+1
  let d := Nat.gcd n w
  obtain ⟨k, hk⟩ : d ∣ w := Nat.gcd_dvd_right n w
  have scale (h : Period f d) : total f 0 w = k * total f 0 d :=
    (congrArg (total f 0) hk).trans (copies h k)
  constructor
  · intro zero
    have pw : Period f w := by
      intro i
      have eq := head f i w
      rw [total, zero, zero] at eq
      omega
    have pn : Period f n := by
      intro i
      rw [← p.mul r (i + n), Int.add_assoc, ← Int.natCast_add,
        show n + 2*n*r = w*n by
          rw [show w = 2*r+1 from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm, Nat.add_comm],
        pw.mul n]
    have pd := pn.gcd pw
    have eq := (scale pd).symm.trans (zero 0)
    have nz : k ≠ 0 := by rintro rfl; simp [w] at hk
    exact ⟨pd, (Int.mul_eq_zero.mp eq).resolve_left (by omega)⟩
  · rintro ⟨pd, small⟩ i
    have pw : Period f w := by rw [hk]; exact pd.mul k
    have flat : Period (fun j => total f j w) 1 := by
      intro j
      have eq := head f j w
      rw [total, pw] at eq
      change total f (j+1) w = total f j w
      omega
    have e := flat.reduce i
    change total f i w = 0
    rw [e, Int.natCast_one, Int.emod_one, scale pd, small, Int.mul_zero]

/-! ## From one finite row to all integer centers -/

def Symmetric (f : Int → Int) : Prop := ∀ i, f (-1-i) = f i

private theorem residue (hn : 0 < n) (i : Int) : (-1-i) % n = (n:Int)-1-i%n := by
  have lo := Int.emod_nonneg i (by omega : (n : Int) ≠ 0)
  have hi := Int.emod_lt_of_pos i (by omega : (0 : Int) < n)
  have eq := Int.emod_add_mul_ediv i n
  rw [show -1-i = (n:Int)-1-i%n + (n:Int)*(-1-i/n) by
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem index (hn : 0 < n) (i : Int) :
    ((sourceIndex hn i).val : Int) =
      if n ≤ i % ↑(2*n) then ↑(2*n) - i % ↑(2*n) - 1 else i % ↑(2*n) := by
  change ((repeated (2*n) n 1 i).toNat : Int) = _
  rw [Int.toNat_of_nonneg (repeated_nonneg (by omega) _ _ (by decide)),
    repeated_emod (by omega)]
  rw [Int.natCast_mul]
  rfl

private theorem fold (hn : 0 < n) (p : Period f (2*n)) (s : Symmetric f) (i : Int) :
    f (sourceIndex hn i).val = f i := by
  rw [index, p.reduce i]
  split
  · rw [show (↑(2*n) : Int) - i % ↑(2*n) - 1 = -1 - i % ↑(2*n) + ↑(2*n) by omega, p, s]
  · rfl

def signal (hn : 0 < n) (x : Fin n → Bool) (i : Int) : Int :=
  (x (sourceIndex hn i)).toNat

def difference (hn : 0 < n) (x y : Fin n → Bool) (i : Int) : Int :=
  signal hn x i - signal hn y i

def counts (hn : 0 < n) (r : Nat) (x : Fin n → Bool) (i : Fin n) : Int :=
  total (signal hn x) ((i.val : Int) - r) (2*r+1)

variable (hn : 0 < n) (x y : Fin n → Bool)

private theorem period_diff : Period (difference hn x y) (2*n) := by
  intro i
  have eq : sourceIndex hn (i + ↑(2*n)) = sourceIndex hn i := by
    apply Fin.ext
    have h := index hn (i + ↑(2*n))
    rw [Int.add_emod_right] at h
    have := index hn i
    omega
  simp only [difference, signal, eq]

theorem reverse_diff : Symmetric (difference hn x y) := by
  intro i
  have eq : sourceIndex hn (-1-i) = sourceIndex hn i := by
    apply Fin.ext
    have a := index hn (-1-i)
    have b := index hn i
    rw [residue (by omega)] at a
    split at a <;> split at b <;> omega
  simp only [difference, signal, eq]

private theorem reverse_total (s : Symmetric f) (i : Int) (k : Nat) :
    total f (-i-k) k = total f i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [head, show -i-↑(k+1)+1 = -i-k by omega, ih,
      show -i-↑(k+1) = -1-(i+k) by omega, s, total, Int.add_comm]

/-- Equality of every count is equivalent to a zero-mean periodic
difference, including for windows longer than the original row. -/
theorem counts_eq_iff (r : Nat) (x y : Fin n → Bool) :
    counts hn r x = counts hn r y ↔ Lost (Nat.gcd n (2*r+1)) (difference hn x y) := by
  let f := difference hn x y
  let w := 2*r+1
  let centers (i : Int) := total f (i-r) w
  have pc : Period centers (2*n) := fun i => by
    unfold centers
    rw [show i + ↑(2*n) - r = i - r + ↑(2*n) by omega, translate (period_diff hn x y)]
  have sc : Symmetric centers := fun i => by
    unfold centers
    rw [show -1-i-r = -(i-r)-w by unfold w; omega, reverse_total (reverse_diff hn x y)]
  have sub (j : Int) (k : Nat) :
      total f j k = total (signal hn x) j k - total (signal hn y) j k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [total, total, total, ih]
      unfold f difference
      omega
  have same (i : Fin n) : counts hn r x i = counts hn r y i ↔ centers i.val = 0 := by
    unfold counts centers w
    rw [sub]
    omega
  rw [← kernel (period_diff hn x y)]
  constructor
  · intro h j
    have z := (same (sourceIndex hn (j+r))).mp (congrFun h _)
    rw [fold hn pc sc] at z
    unfold centers at z
    rwa [Int.add_sub_cancel] at z
  · exact fun h => funext fun i => (same i).mpr (h _)

/-! ## When are the counts injective? -/

/-- The outside two residues agree by reflection. In a block of three
the middle difference is too small to cancel two equal nonzero ones. -/
private theorem small (pos : 0 < g) (short : g ≤ 3) (s : Symmetric f)
    (mid : -1 ≤ f 1 ∧ f 1 ≤ 1) (lost : Lost g f) (i : Int) : f i = 0 := by
  obtain ⟨p, z⟩ := lost
  have edge : f ((g:Int)-1) = f 0 := by
    rw [show (g:Int)-1 = -1-0+g by omega, p, s]
  have done : f 0 = 0 ∧ (1 < g → f 1 = 0) ∧ (2 < g → f 2 = 0) := by
    rcases show g = 1 ∨ g = 2 ∨ g = 3 by omega with rfl | rfl | rfl
    · change 0 + f 0 = 0 at z
      omega
    · change 0 + f 0 + f 1 = 0 at z
      change f 1 = f 0 at edge
      omega
    · change 0 + f 0 + f 1 + f 2 = 0 at z
      change f 2 = f 0 at edge
      omega
  rw [p.reduce i]
  have lo := Int.emod_nonneg i (by omega : (g:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos i (by omega : (0:Int) < g)
  rcases show i%g = 0 ∨ i%g = 1 ∨ i%g = 2 by omega with h | h | h <;> rw [h] <;> omega

/-- Swap the two outermost pairs of residues. All other bits stay zero. -/
def stripe (g : Nat) (i : Int) : Int :=
  let j := i % g
  if j = 0 ∨ j = (g:Int)-1 then 1 else if j = 1 ∨ j = (g:Int)-2 then -1 else 0

private theorem stripe_sum (wide : 4 ≤ g) : total (stripe g) 0 g = 0 := by
  have partials (k : Nat) (le : k ≤ g) : total (stripe g) 0 k =
      if k = 1 then 1 else if k+1 = g then -1 else 0 := by
    induction k with
    | zero => rw [total, ite_eq_right (by omega), ite_eq_right (by omega)]
    | succ k ih =>
      rw [total, ih (by omega)]
      simp only [stripe, Int.zero_add, Int.emod_eq_of_lt
        (show (0:Int) ≤ k by omega) (show (k:Int) < g by omega)]
      repeat' first | omega | split
  rw [partials g (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Place ones at residues 0 and g−1 in one row and 1 and g−2 in the other.
Each residue pattern survives reflection when the block divides the row. -/
theorem swap_pairs (divides : g ∣ n) (wide : 4 ≤ g) :
    let x (i : Fin n) := decide (stripe g i.val = 1)
    let y (i : Fin n) := decide (stripe g i.val = -1)
    x ≠ y ∧ Lost g (difference hn x y) := by
  intro x y
  have p : Period (stripe g) g := fun i => by simp only [stripe, Int.add_emod_right]
  have long : Period (stripe g) (2*n) := by
    obtain ⟨k, eq⟩ := divides
    rw [eq, Nat.mul_left_comm]
    exact p.mul (2*k)
  have s : Symmetric (stripe g) := by
    intro i
    simp only [stripe, residue (show 0 < g by omega)]
    repeat' first | omega | split
  have eq : difference hn x y = stripe g := by
    funext i
    simp only [difference, signal, x, y, fold hn long s]
    unfold stripe
    dsimp only
    split
    · decide
    · split <;> decide
  refine ⟨?_, by rw [eq]; exact ⟨p, stripe_sum wide⟩⟩
  intro same
  have at_zero := congrFun same ⟨0,hn⟩
  simp [x, y, stripe] at at_zero

/-- This applies to every odd size and every positive length. -/
theorem counts_injective (r : Nat) :
    Function.Injective (counts hn r) ↔ Nat.gcd n (2*r+1) ≤ 3 := by
  constructor
  · intro inj
    apply Nat.le_of_not_lt
    intro large
    obtain ⟨ne, lost⟩ := swap_pairs hn (Nat.gcd_dvd_left n (2*r+1)) (by omega)
    exact ne (inj ((counts_eq_iff hn r _ _).mpr lost))
  · intro short x y eq
    have mid : -1 ≤ difference hn x y 1 ∧ difference hn x y 1 ≤ 1 := by
      unfold difference signal
      cases x (sourceIndex hn 1) <;> cases y (sourceIndex hn 1) <;> decide
    have pos : 0 < Nat.gcd n (2*r+1) := by
      obtain ⟨k, eq⟩ := Nat.gcd_dvd_left n (2*r+1)
      exact Nat.pos_of_ne_zero fun z => by rw [z, Nat.zero_mul] at eq; omega
    funext i
    have z := small pos short (reverse_diff hn x y) mid ((counts_eq_iff hn r x y).mp eq) i.val
    have at_i : sourceIndex hn i.val = i := by
      apply Fin.ext
      change (repeated (2*n) n 1 i.val).toNat = i.val
      rw [repeated_mid 1 (by omega) _ (by omega) (by omega), Int.toNat_natCast]
    simp only [difference, signal, at_i] at z
    cases a : x i <;> cases b : y i <;> simp [a, b] at z ⊢

/-! ## Binary32 inputs, binary64 rolling arithmetic and binary32 stores -/

open AsIf.Math64

def words (x : Fin n → Bool) (i : Fin n) : BitVec 32 :=
  if x i then 0x3f800000#32 else 0#32

private theorem binary (i : Fin n) : Binary (f2d (words x i)) := by
  unfold words
  cases x i
  · exact .inl (by decide +kernel)
  · exact .inr (by decide +kernel)

private theorem count_signal (r i k : Nat) :
    (count (row hn r f2d (words x)) i k : Int) = total (signal hn x) ((i:Int)-r) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count, Int.natCast_add, ih, total, show (i:Int)-r+k = (i:Int)+k-r by omega]
    apply congrArg (total (signal hn x) ((i:Int)-r) k + ·)
    change ((if row hn r f2d (words x) ((i:Int)+k) = 0#64 then 0 else 1 : Nat) : Int) =
      signal hn x ((i:Int)+k-r)
    unfold row words signal
    cases x (sourceIndex hn ((i:Int)+k-r)) <;> decide +kernel

/-- The two roundings separate all counts at each of these sizes. -/
private theorem distinct {r : Nat} (short : r ≤ 3) {a b : Nat} (ha : a ≤ 2*r+1) (hb : b ≤ 2*r+1) :
    d2f (mean (2*r+1) a) = d2f (mean (2*r+1) b) ↔ a = b := by
  have table : ∀ j : Fin 4, ∀ i k : Fin (2*j.val+2),
      d2f (mean (2*j.val+1) i) = d2f (mean (2*j.val+1) k) → i.val = k.val := by
    decide +kernel
  exact ⟨table ⟨r, by omega⟩ ⟨a, by dsimp; omega⟩ ⟨b, by dsimp; omega⟩,
    fun eq => by rw [eq]⟩

variable (r width : Nat) (out out' : Int → W64) (value : W64)

def filtered (x : Fin n → Bool) :=
  (uniform steps width (before := r) (after := r) (size := 2*r+1) (by omega) hn out out').onWords
    f2d d2f .reflect value (words x)

/-- With binary input words, rounding loses no further information.
Both scratch arrays and the padding value are arbitrary. -/
theorem onWords_eq_iff (short : r ≤ 3) (x y : Fin n → Bool) :
    filtered hn r width out out' value x = filtered hn r width out out' value y ↔
      counts hn r x = counts hn r y := by
  have read (z : Fin n → Bool) (i : Fin n) : filtered hn r width out out' value z i =
      d2f (mean (2*r+1) (count (row hn r f2d (words z)) i (2*r+1))) :=
    onWords_count steps_doubles width (before := r) (after := r) (size := 2*r+1)
      (by omega) hn (by omega) out out' value f2d d2f (words z) (binary z) i
  have slot (i : Fin n) : filtered hn r width out out' value x i =
      filtered hn r width out out' value y i ↔ counts hn r x i = counts hn r y i := by
    unfold counts
    rw [read, read, ← count_signal, ← count_signal, Int.ofNat_inj]
    exact distinct short (count_le ..) (count_le ..)
  exact ⟨fun h => funext fun i => (slot i).mp (congrFun h i),
    fun h => funext fun i => (slot i).mpr (congrFun h i)⟩

theorem onWords_injective (short : r ≤ 3) :
    Function.Injective (filtered hn r width out out' value) ↔ Nat.gcd n (2*r+1) ≤ 3 := by
  rw [← counts_injective hn r]
  exact ⟨fun h _ _ e => h ((onWords_eq_iff hn r width out out' value short _ _).mpr e),
    fun h _ _ e => h ((onWords_eq_iff hn r width out out' value short _ _).mp e)⟩

end AsIfReal.ReflectedCounts
