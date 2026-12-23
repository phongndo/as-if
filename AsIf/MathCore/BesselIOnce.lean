import AsIf.MathCore.ErfcfOnce

/-!
The pieces of the sweeps of `i0ef` and `i1ef` in cells of `2^k` inputs. The polynomial of a piece is moved to each cell,
cut to `d` coefficients and tested there in one step by `Cell.once`. `Piece.ok` can use four coefficients only, so its
blocks are shorter.
-/

namespace AsIf.BesselI
open Packed Poly Sweep EFT.Lane MathCore
open Erf (Piece Test between shift cutList_length mem_shift)
open Cell (moveI moveI_eq spec powers powers_eq once_sound)
open Arc (low low_eq loss cutList cut_near)
set_option exponentiation.threshold 6000

/-- The listed numbers from `a` to `a+n`, counted from `a`. -/
def skipIn (a n : Nat) : List Nat → List Nat
  | [] => []
  | x::l => cond (Nat.ble a x && Nat.blt x (a+n)) ((x-a)::skipIn a n l) (skipIn a n l)

theorem mem_skipIn {a n i : Nat} {l : List Nat} (h : i ∈ skipIn a n l) : a+i ∈ l := by
  induction l with
  | nil => simp [skipIn] at h
  | cons x l ih =>
    rw [skipIn] at h
    cases c : (Nat.ble a x && Nat.blt x (a+n)) with
    | false => rw [c, cond_f] at h; exact List.mem_cons_of_mem _ (ih h)
    | true =>
      rw [c, cond_t] at h
      rw [Bool.and_eq_true, Nat.ble_eq] at c
      rcases List.mem_cons.mp h with e | h
      · rw [e, show a+(x-a) = x by omega]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- For `i < n` the polynomial `q` at `a+i` is at least `D` from every odd multiple of `2^(r+t)`. The cell uses units
of `2^r`. -/
noncomputable def cellOnce (S : List Nat) (w k d t : Nat) (q : List Int) (r D a n : Nat) (l : List Nat) : Bool :=
  moveI (a:Int) q fun p => forceNat (2^r) fun M => forceNat (loss M n d p) fun R =>
  low M d p fun p => forceList (skipIn a n l) fun l => Cell.once S w k 0 t ((D+R)/M+1) n p l

theorem cellOnce_far {w k d t r D a n : Nat} {q : List Int} {l : List Nat} (d0 : 0 < d)
    (h : cellOnce (spec w (2^k) 0 d) w k d t q r D a n l = true) {i : Nat} (hi : i < n) (hs : a+i ∉ l) {z : Int}
    (hz : z % 2 = 1) : D ≤ (eval q ((a+i : Nat) : Int) - z*2^(r+t)).natAbs := by
  simp only [cellOnce, moveI_eq, forceNat_eq, low_eq, forceList_eq] at h
  have M0 : 0 < 2^r := Nat.pow_pos (by decide)
  have near := cut_near M0 d (move (a:Int) q) (Nat.le_of_lt hi)
  have far := once_sound (cutList_length _ _ _) d0 h hi (fun c => hs (mem_skipIn c)) hz
  rw [Nat.zero_add] at far
  rw [eval_move, show (i:Int)+(a:Int) = ((a+i : Nat) : Int) by push_cast; omega] at near
  have s : (2:Int)^(r+t) = ((2^r : Nat) : Int)*2^t := by push_cast; rw [← Int.pow_add]
  rw [s]
  generalize eval (cutList (2^r) d (move (a:Int) q)) (i:Int) = Q at *
  generalize eval q ((a+i : Nat) : Int) = P at *
  generalize loss (2^r) n d (move (a:Int) q) = R at *
  generalize 2^r = M at *
  generalize (2:Int)^t = T at *
  have f1 := Nat.lt_mul_div_succ (D+R) M0
  have f2 := Nat.mul_le_mul_left M far
  rw [show M * (Q - z*T).natAbs = (M*(Q - z*T) : Int).natAbs by rw [Int.natAbs_mul, Int.natAbs_natCast]] at f2
  rw [show (M:Int)*(Q - z*T) = M*Q - z*(M*T) by grind] at f2
  generalize M*((D+R)/M+1) = A at *
  generalize z*((M:Int)*T) = Y at *
  generalize (M:Int)*Q = Z at *
  omega

/-- All cells of `n` numbers. -/
noncomputable def cellsOnce (S : List Nat) (w k d t : Nat) (q : List Int) (r D n : Nat) (l : List Nat) : Bool :=
  forceNat ((n+2^k-1)/2^k) fun c => (List.range c).all fun j => forceNat (j*2^k) fun a =>
  forceNat (cond (Nat.ble (a+2^k) n) (2^k) (n-a)) fun m => cellOnce S w k d t q r D a m l

theorem cellsOnce_far {w k d t r D n : Nat} {q : List Int} {l : List Nat} (d0 : 0 < d)
    (h : cellsOnce (spec w (2^k) 0 d) w k d t q r D n l = true) {i : Nat} (hi : i < n) (hs : i ∉ l) {z : Int}
    (hz : z % 2 = 1) : D ≤ (eval q (i:Int) - z*2^(r+t)).natAbs := by
  simp only [cellsOnce, forceNat_eq, List.all_eq_true, List.mem_range] at h
  have B0 : 0 < 2^k := Nat.pow_pos (by decide)
  have e := Nat.div_add_mod i (2^k)
  have u := Nat.mod_lt i B0
  rw [Nat.mul_comm] at e
  have c : i/2^k < (n+2^k-1)/2^k := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le B0, Nat.succ_mul]; omega
  have p := h _ c
  have at' := cellOnce_far d0 p (i := i%2^k) (by
    cases b : Nat.ble (i/2^k*2^k+2^k) n with
    | true => rw [cond_t]; exact u
    | false =>
      rw [cond_f]
      omega) (by rwa [e]) hz
  rwa [e] at at'

/-- `Piece.ok`, by cells. -/
noncomputable def cellTest (S : List Nat) (w k d t : Nat) (L : List Int) (U : Nat) (o E : Int) (need : Nat) (u : Piece) : Bool :=
  Nat.beq (u.band.h + (-126-(E-u.j)).toNat) (24+u.j) && Nat.ble (u.j+28) U && Nat.blt 0 u.band.n &&
  Nat.blt (need*2^u.band.e) (u.band.D*2^(60+u.g)) && Nat.ble (need*2^(u.j+28)) (2^(60+u.g)) &&
  (Arc.evalI L ((u.band.lo:Int)-o) fun a => between U u.j a) &&
  (Arc.evalI L ((u.band.last:Int)-o) fun a => between U u.j a) &&
  Nat.ble u.band.e U && Nat.ble (u.band.h+t) u.band.e && Nat.blt 0 d && u.band.skip.all (Nat.ble u.band.lo ·) &&
  moveI ((u.band.lo:Int)-o) L fun p => forceNat (2^(U-u.band.e)) fun M =>
  forceNat (loss M u.band.n u.band.deg p) fun R => Nat.ble R (u.band.c*M) &&
  low M u.band.deg p fun q => forceNat (u.band.e-u.band.h-t) fun r => forceNat (u.band.D+u.band.c) fun D =>
  forceList (shift u.band.lo u.band.skip) fun l => cellsOnce S w k d t q r D u.band.n l

theorem cellTest_sound {w k d t : Nat} : Test.Sound (cellTest (spec w (2^k) 0 d) w k d t) := by
  intro L U o E need u h
  simp only [cellTest, Arc.evalI_eq, moveI_eq, forceNat_eq, low_eq, forceList_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g, j⟩, n0⟩, room⟩, small⟩, a⟩, b⟩, eU⟩, he⟩, d0⟩, above⟩, loss, h⟩ := h
  refine ⟨g, j, n0, room, small, a, b, eU, by omega, fun {m} lo hi hs z hz => ?_⟩
  have M0 : 0 < 2^(U-u.band.e) := Nat.pow_pos (by decide)
  have near := Nat.le_trans (cut_near M0 u.band.deg (move ((u.band.lo:Int)-o) L) (show m-u.band.lo ≤ u.band.n by omega)) loss
  have far := cellsOnce_far d0 h (show m-u.band.lo < u.band.n by omega)
    (fun c => hs (by have := mem_shift above c; rwa [show u.band.lo + (m-u.band.lo) = m by omega] at this)) hz
  rw [show u.band.e-u.band.h-t+t = u.band.e-u.band.h by omega] at far
  rw [eval_move, show ((m-u.band.lo : Nat) : Int)+((u.band.lo:Int)-o) = m-o by omega] at near
  have s : (2:Int)^(U-u.band.h) = ((2^(U-u.band.e) : Nat) : Int)*2^(u.band.e-u.band.h) := by
    push_cast; rw [← Int.pow_add]; congr 1; omega
  rw [s]
  generalize eval (cutList (2^(U-u.band.e)) u.band.deg (move ((u.band.lo:Int)-o) L)) ((m-u.band.lo : Nat) : Int) = q at *
  generalize eval L (m-o) = P at *
  generalize 2^(U-u.band.e) = M at *
  generalize (2:Int)^(u.band.e-u.band.h) = H at *
  have f2 := Nat.mul_le_mul_left M far
  rw [show M * (q - z*H).natAbs = (M*(q - z*H) : Int).natAbs by rw [Int.natAbs_mul, Int.natAbs_natCast]] at f2
  rw [show (M:Int)*(q - z*H) = M*q - z*(M*H) by grind, show M*(u.band.D+u.band.c) = u.band.D*M + u.band.c*M by grind] at f2
  generalize z*((M:Int)*H) = Y at *
  generalize (M:Int)*q = Z at *
  generalize u.band.D*M = A at *
  generalize u.band.c*M = B at *
  omega

/-- Supplies `cellTest` for cells of `2^k` inputs and `d` coefficients, in lanes of `w` bits. -/
noncomputable def cellLanes (w d k t : Nat) (f : Test → Bool) : Bool := powers w d k fun S => f (cellTest S w k d t)

theorem cellLanes_spec {w d k t : Nat} {f : Test → Bool} (h : cellLanes w d k t f = true) : ∃ ok : Test, ok.Sound ∧ f ok = true := by
  rw [cellLanes, powers_eq] at h
  exact ⟨_, cellTest_sound, h⟩

end AsIf.BesselI
