import AsIf.MathCore.Exp2Points
import AsIf.MathCore.SincosNear

/-!
The inputs that the sweeps skip. The kernel runs the arithmetic on each of them: the unrounded
result lies between the same midpoints as the polynomial, except for the hard cases that the C
functions look up in a table.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane Real32 Model Poly

/-! ### The core on concrete words -/

theorem step_words_check : all (fun n => stepFast (ofIndex n) fun s t =>
    decide (s = stepHi n) && decide (t = stepLo n)) = true := by decide +kernel
theorem step_words_zero : stepFast 0x80000000#32 (fun s t =>
    decide (s = stepHi 0) && decide (t = stepLo 0)) = true := by decide +kernel

theorem step_eq {h k : W} {n : Int} (ix : Index h k n) : step k = ⟨stepHi n, stepLo n⟩ := by
  have c := all_spec step_words_check ix.bound
  have v := all_spec step_check ix.bound
  simp only [Bool.and_eq_true, decide_eq_true_eq] at v
  have zero : ofIndex 0 = 0#32 := by decide +kernel
  have ok : (step k).hi = stepHi n ∧ (step k).lo = stepLo n := by
    by_cases z : n = 0
    · subst z
      rcases zero_word (show val k = 0 by rw [ix.value]; decide +kernel) with e | e
      · rw [zero] at c
        rw [e]; simpa only [stepFast_eq, Bool.and_eq_true, decide_eq_true_eq] using c
      · rw [e]; simpa only [stepFast_eq, Bool.and_eq_true, decide_eq_true_eq] using step_words_zero
    · rw [word_eq ix.fin ((finite_iff _).mpr v.2) (by rw [ix.value, v.1.2]) (by rw [ix.value]; omega)]
      simpa only [stepFast_eq, Bool.and_eq_true, decide_eq_true_eq] using c
  rw [← ok.1, ← ok.2]

/-- The index next to `x`, in units of `2^-160`. -/
def cellOf (x : Int) : Int := (2*x + turn)/(2*turn)

/-- Evaluate two words before `f` uses them. -/
noncomputable def force2 (f : W → W → Bool) (a b : W) : Bool :=
  forceWord a fun a => forceWord b fun b => f a b

theorem force2_eq (f : W → W → Bool) (a b : W) : force2 f a b = f a b := by
  simp only [force2, forceWord_eq]

noncomputable def corePoint (cos : Bool) (h l : W) (f : W → W → Bool) : Bool :=
  forceInt (val h * 2^11) fun x => forceInt (cellOf x) fun n =>
  decide (x.natAbs ≤ 51*2^154) && decide ((x - n*turn).natAbs < turn.toNat - halfCell) &&
  force2 (fun jh jl => runFast 13 15 addOps [jl, jh, l, h] 4 <| force2 fun dh dl =>
  runFast 7 9 squareOps [dl, dh] 2 <| force2 fun qh ql =>
  runFast 61 63 sinOps [ql, qh, dl, dh] 4 <| force2 fun sh sl =>
  runFast 52 54 cosOps [ql, qh] 2 <| force2 fun ch cl =>
  force2 (fun Sh Sl => force2 (fun Ch Cl => runFast 33 35 combineOps (cond cos
    [cl, ch, sl, sh, fneg Sl, fneg Sh, Cl, Ch] [cl, ch, sl, sh, Cl, Ch, Sl, Sh]) 8 (force2 f))
      (cosHi n) (cosLo n)) (sinHi n) (sinLo n)) (stepHi n) (stepLo n)

/-- The sine or the cosine. -/
def pick (cos : Bool) (p : DF × DF) : DF := cond cos p.2 p.1

theorem fast1 {i j : Nat} (p : List Op) {x0 : W} (f : W → W → Bool)
    (ok : ordered p 1 = true) (hi : i < 1 + (p.map width).sum) (hj : j < 1 + (p.map width).sum) :
    runFast i j p [x0] 1 f = f (get (run p [x0]) i) (get (run p [x0]) j) :=
  runFast_eq p f (r := [x0]) rfl ok (by rw [run_length]; exact hi) (by rw [run_length]; exact hj)

theorem fast2 {i j : Nat} (p : List Op) {x0 x1 : W} (f : W → W → Bool)
    (ok : ordered p 2 = true) (hi : i < 2 + (p.map width).sum) (hj : j < 2 + (p.map width).sum) :
    runFast i j p [x1, x0] 2 f = f (get (run p [x0, x1]) i) (get (run p [x0, x1]) j) :=
  runFast_eq p f (r := [x1, x0]) rfl ok (by rw [run_length]; exact hi) (by rw [run_length]; exact hj)

theorem fast4 {i j : Nat} (p : List Op) {x0 x1 x2 x3 : W} (f : W → W → Bool)
    (ok : ordered p 4 = true) (hi : i < 4 + (p.map width).sum) (hj : j < 4 + (p.map width).sum) :
    runFast i j p [x3, x2, x1, x0] 4 f =
      f (get (run p [x0, x1, x2, x3]) i) (get (run p [x0, x1, x2, x3]) j) :=
  runFast_eq p f (r := [x3, x2, x1, x0]) rfl ok (by rw [run_length]; exact hi)
    (by rw [run_length]; exact hj)

theorem fast8 {i j : Nat} (p : List Op) {x0 x1 x2 x3 x4 x5 x6 x7 : W} (f : W → W → Bool)
    (ok : ordered p 8 = true) (hi : i < 8 + (p.map width).sum) (hj : j < 8 + (p.map width).sum) :
    runFast i j p [x7, x6, x5, x4, x3, x2, x1, x0] 8 f =
      f (get (run p [x0, x1, x2, x3, x4, x5, x6, x7]) i)
        (get (run p [x0, x1, x2, x3, x4, x5, x6, x7]) j) :=
  runFast_eq p f (r := [x7, x6, x5, x4, x3, x2, x1, x0]) rfl ok (by rw [run_length]; exact hi)
    (by rw [run_length]; exact hj)

theorem cell_unique {x n k : Int} (a : (x - n*turn).natAbs < turn.toNat - halfCell)
    (b : -(halfCell:Int) ≤ x - k*turn ∧ x - k*turn ≤ halfCell) : k = n := by
  have t : (turn.toNat : Int) = turn := by decide +kernel
  have p : (0:Int) < turn := by decide +kernel
  have small : halfCell ≤ turn.toNat := by decide +kernel
  generalize turn.toNat = T at *
  generalize halfCell = H at *
  generalize turn = U at *
  subst t
  rcases Int.lt_trichotomy k n with lt | e | gt
  · have := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ n by omega) (Int.le_of_lt p)
    rw [Int.add_mul, Int.one_mul] at this
    generalize k*(T:Int) = A at *
    generalize n*(T:Int) = B at *
    omega
  · exact e
  · have := Int.mul_le_mul_of_nonneg_right (show n+1 ≤ k by omega) (Int.le_of_lt p)
    rw [Int.add_mul, Int.one_mul] at this
    generalize k*(T:Int) = A at *
    generalize n*(T:Int) = B at *
    omega

theorem corePoint_sound {cos : Bool} {h l : W} {f : W → W → Bool} (fh : finite h)
    (ok : corePoint cos h l f = true) :
    f (pick cos (asif_mc_sincos_reduced ⟨h, l⟩)).hi (pick cos (asif_mc_sincos_reduced ⟨h, l⟩)).lo =
      true := by
  unfold corePoint at ok
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨small, cell⟩, ok⟩ := ok
  obtain ⟨k, ix⟩ := nearest_spec fh (in_iff.mpr (by omega))
  have e := cell_unique cell (in_iff.mp ix.cell)
  rw [← e] at ok
  clear cell small e
  rw [core_eq]
  unfold core
  rw [step_eq ix, (entry_eq ix).1, (entry_eq ix).2]
  rw [force2_eq, fast4 addOps _ (by decide) (by decide) (by decide), force2_eq,
    fast2 squareOps _ (by decide) (by decide) (by decide), force2_eq,
    fast4 sinOps _ (by decide) (by decide) (by decide), force2_eq,
    fast2 cosOps _ (by decide) (by decide) (by decide), force2_eq, force2_eq, force2_eq] at ok
  dsimp only
  rw [add_run, square_run, sin_run, cos_run]
  generalize get (run addOps _) 13 = dh at *
  generalize get (run addOps _) 15 = dl at *
  generalize get (run squareOps _) 7 = qh at *
  generalize get (run squareOps _) 9 = ql at *
  generalize get (run sinOps _) 61 = sh at *
  generalize get (run sinOps _) 63 = sl at *
  generalize get (run cosOps _) 52 = ch at *
  generalize get (run cosOps _) 54 = cl at *
  cases cos with
  | false =>
    simp only [Bool.cond_false] at ok
    rw [fast8 combineOps _ (by decide) (by decide) (by decide), force2_eq] at ok
    simp only [pick, Bool.cond_false, combine_run]
    exact ok
  | true =>
    simp only [Bool.cond_true] at ok
    rw [fast8 combineOps _ (by decide) (by decide) (by decide), force2_eq] at ok
    simp only [pick, Bool.cond_true, negate, combine_run]
    exact ok

/-! ### One input -/

/-- The code of `m/2^g`. The check verifies it. -/
def codeOf : Nat → Nat → Nat → Nat
  | 0, g, m => (149-g)*2^23 + m
  | n+1, g, m => cond (Nat.blt m (2^23)) (codeOf n (g+1) (2*m)) ((149-g)*2^23 + m)

noncomputable def argPoint (three : Bool) (t : W) (f : W → W → Bool) : Bool :=
  cond three (runFast 15 17 argOps3 [t] 1 f) (runFast 7 9 argOps2 [t] 1 f)

theorem argPoint_eq (three : Bool) (t : W) (f : W → W → Bool) :
    argPoint three t f = f (argOf three t).hi (argOf three t).lo := by
  cases three with
  | false =>
    rw [(arg2_run t).1, argPoint, Bool.cond_false, fast1 argOps2 f (by decide) (by decide) (by decide)]
  | true =>
    rw [(arg3_run t).1, argPoint, Bool.cond_true, fast1 argOps3 f (by decide) (by decide) (by decide)]

/-- The magnitudes of `t` that need a table. -/
def hardWords : List Nat := [0x364d79e0, 0x375d7857, 0x386acaf6, 0x3cc90961, 0x3d273e15,
  0x3d80c8a4, 0x390d23e4, 0x398721a7]

/-- The comparison of one input with sign `s` with its two midpoints. -/
noncomputable def signPoint (three : Bool) (s : Int) (u : Run) (c : Nat) (P : Int) : Bool :=
  forceWord (BitVec.ofNat 32 (c + (if s = 1 then 0 else 2^31))) fun t =>
  argPoint three t <| force2 fun h l => corePoint u.cos h l fun a b =>
  forceInt ((if u.cos then 1 else s)*(val a + val b)*((2^(51+24*u.g) : Nat) : Int)) fun V =>
  Exp2.between P V ((2^(u.unit-u.h) : Nat) : Int) ((2^(120+24*u.g) : Nat) : Int)

/-- `t` is a multiple of `2^-25`. Other inputs are positive and need one variant only: three words
of `π` for the sine, two for the cosine. -/
def coarse (g m : Nat) : Bool := Nat.beq (m % 2^(g-25)) 0

/-- The last block of a run goes beyond `m1`, where nothing is claimed. -/
noncomputable def pointOk (u : Run) (n : Nat) : Bool :=
  forceNat (u.m0+n) fun m => Nat.ble u.m1 m || forceNat (codeOf 23 u.g m) fun c =>
  Nat.blt 0 m && Nat.beq (Grid.value F.n c) (m*2^(149-u.g)) && Nat.blt c 0x7f800000 &&
  (hardWords.contains c ||
    forceInt (eval (line u.cos u.g) (m:Nat)) fun P =>
    signPoint (!u.cos) 1 u c P && (!coarse u.g m || (signPoint (!u.cos) (-1) u c P &&
      signPoint u.cos 1 u c P && signPoint u.cos (-1) u c P)))

noncomputable def pointsOk (u : Run) : Bool := u.skip.all (pointOk u)

end AsIf.Sincos
