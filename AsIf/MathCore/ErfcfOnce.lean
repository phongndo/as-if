import AsIf.MathCore.ErffPoly
import AsIf.MathCore.ExpCell

/-!
A second test for the pieces of `ErffPoly`. `Piece.ok` moves the polynomial from block to block, which is slow for
short blocks and many coefficients. `Piece.once` tests up to `2^k` inputs in one step, in wider lanes. The packed
powers serve many pieces. `Piece.Fine` is what both tests prove.
-/

namespace AsIf.Erf
open Packed Poly Sweep EFT.Lane MathCore
open Cell (moveI moveI_eq forceInts forceInts_eq spec powers powers_eq once_sound)
open Arc (low low_eq loss cutList cut_near)
set_option exponentiation.threshold 6000

variable {α : Type}

theorem cutList_length (M n : Nat) (l : List Int) : (cutList M n l).length ≤ n := by
  induction n generalizing l with
  | zero => cases l <;> simp [cutList]
  | succ n ih =>
    cases l with
    | nil => simp [cutList]
    | cons c l => simpa [cutList] using ih l

/-- `Band.clear` for at most `2^k` inputs and `d` coefficients, in one step. `S` holds the packed powers. -/
noncomputable def Band.once (S : List Nat) (w k d : Nat) (L : List Int) (U : Nat) (o : Int) (u : Band) : Bool :=
  Nat.ble u.e U && Nat.ble u.h u.e && u.skip.all (Nat.ble u.lo ·) && Nat.blt 0 d && Nat.ble u.deg d &&
  moveI ((u.lo:Int)-o) L fun p => forceNat (2^(U-u.e)) fun M =>
  forceNat (loss M u.n u.deg p) fun R => Nat.ble R (u.c*M) &&
  low M u.deg p fun q => forceList (shift u.lo u.skip) fun l => Cell.once S w k 0 (u.e-u.h) (u.D+u.c) u.n q l

theorem Band.once_far {w k d : Nat} {L : List Int} {U : Nat} {o : Int} {u : Band}
    (h : u.once (spec w (2^k) 0 d) w k d L U o = true) {m : Nat} (lo : u.lo ≤ m) (hi : m < u.lo + u.n)
    (hs : m ∉ u.skip) {z : Int} (hz : z % 2 = 1) :
    u.D*2^(U-u.e) ≤ (eval L (m-o) - z*2^(U-u.h)).natAbs := by
  simp only [Band.once, moveI_eq, forceNat_eq, low_eq, forceList_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, above⟩, d0⟩, dd⟩, r, h⟩ := h
  have M0 : 0 < 2^(U-u.e) := Nat.pow_pos (by decide)
  have near := Nat.le_trans (cut_near M0 u.deg (move ((u.lo:Int)-o) L) (show m-u.lo ≤ u.n by omega)) r
  have far := once_sound (Nat.le_trans (cutList_length _ _ _) dd) d0 h (show m-u.lo < u.n by omega)
    (fun c => hs (by have := mem_shift above c; rwa [show u.lo + (m-u.lo) = m by omega] at this)) hz
  rw [Nat.zero_add] at far
  have at' : eval (move ((u.lo:Int)-o) L) ((m-u.lo : Nat) : Int) = eval L (m-o) := by
    rw [eval_move]; congr 1; omega
  rw [at'] at near
  have s1 : (2:Int)^(U-u.h) = ((2^(U-u.e) : Nat) : Int)*2^(u.e-u.h) := by
    push_cast; rw [← Int.pow_add]; congr 1; omega
  rw [s1]
  generalize eval (cutList (2^(U-u.e)) u.deg (move ((u.lo:Int)-o) L)) ((m-u.lo : Nat) : Int) = q at *
  generalize eval L (m-o) = P at *
  generalize 2^(U-u.e) = M at *
  generalize (2:Int)^(u.e-u.h) = H at *
  have f2 := Nat.mul_le_mul_left M far
  rw [show M * (q - z*H).natAbs = (M*(q - z*H) : Int).natAbs by
    rw [Int.natAbs_mul, Int.natAbs_natCast]] at f2
  have e3 : (M:Int)*(q - z*H) = M*q - z*(M*H) := by grind
  have e4 : M*(u.D+u.c) = u.D*M + u.c*M := by grind
  rw [e3, e4] at f2
  generalize z*((M:Int)*H) = Y at *
  generalize (M:Int)*q = Z at *
  generalize u.D*M = A at *
  generalize u.c*M = B at *
  omega

/-- What the tests of a piece prove. The polynomial `L` of `m-o` is in units of `2^-U`, and the function is `2^E`
times the polynomial. -/
structure Piece.Fine (L : List Int) (U : Nat) (o E : Int) (need : Nat) (u : Piece) : Prop where
  grid : u.band.h + (-126-(E-u.j)).toNat = 24+u.j
  deep : u.j+28 ≤ U
  some : 0 < u.band.n
  room : need*2^u.band.e < u.band.D*2^(60+u.g)
  small : need*2^(u.j+28) ≤ 2^(60+u.g)
  first : between U u.j (eval L ((u.band.lo:Int)-o)) = true
  final : between U u.j (eval L ((u.band.last:Int)-o)) = true
  unit : u.band.e ≤ U
  half : u.band.h ≤ u.band.e
  far : ∀ {m : Nat}, u.band.lo ≤ m → m < u.band.lo+u.band.n → m ∉ u.band.skip → ∀ {z : Int}, z % 2 = 1 →
    u.band.D*2^(U-u.band.e) ≤ (eval L (m-o) - z*2^(U-u.band.h)).natAbs

/-- `Piece.ok`, in one step. -/
noncomputable def Piece.once (S : List Nat) (w k d : Nat) (L : List Int) (U : Nat) (o E : Int) (need : Nat) (u : Piece) : Bool :=
  Nat.beq (u.band.h + (-126-(E-u.j)).toNat) (24+u.j) && Nat.ble (u.j+28) U && Nat.blt 0 u.band.n &&
  Nat.blt (need*2^u.band.e) (u.band.D*2^(60+u.g)) && Nat.ble (need*2^(u.j+28)) (2^(60+u.g)) &&
  (Arc.evalI L ((u.band.lo:Int)-o) fun a => between U u.j a) &&
  (Arc.evalI L ((u.band.last:Int)-o) fun a => between U u.j a) && u.band.once S w k d L U o

/-- A test of a piece. -/
abbrev Test := List Int → Nat → Int → Int → Nat → Piece → Bool
def Test.Sound (ok : Test) : Prop := ∀ {L U o E need u}, ok L U o E need u = true → u.Fine L U o E need

theorem ok_sound : Test.Sound fun L U o E need u => u.ok L U o E need := by
  intro L U o E need u h
  simp only [Piece.ok, Arc.evalI_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩ := h
  have size := k
  simp only [Band.clear, Bool.and_eq_true, Nat.ble_eq] at size
  exact ⟨a, b, c, d, e, f, g, size.1.1.1, by have := size.1.1.2; omega, fun lo hi hs _ hz => Band.clear_sound k lo hi hs hz⟩

theorem once_test {w k d : Nat} : Test.Sound (Piece.once (spec w (2^k) 0 d) w k d) := by
  intro L U o E need u h
  simp only [Piece.once, Arc.evalI_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, k⟩ := h
  have size := k
  simp only [Band.once, Bool.and_eq_true, Nat.ble_eq] at size
  exact ⟨a, b, c, d, e, f, g, size.1.1.1.1.1, size.1.1.1.1.2, fun lo hi hs _ hz => Band.once_far k lo hi hs hz⟩

/-- One step for a piece of at most `2^k` inputs, and blocks for a longer one or without lanes (`d = 0`). -/
noncomputable def Piece.fast (S : List Nat) (w k d : Nat) (L : List Int) (U : Nat) (o E : Int) (need : Nat) (u : Piece) : Bool :=
  cond (Nat.ble 1 d && Nat.ble u.band.n (2^k)) (u.once S w k d L U o E need) (u.ok L U o E need)

theorem fast_sound {w k d : Nat} : Test.Sound (Piece.fast (spec w (2^k) 0 d) w k d) := by
  intro L U o E need u h
  unfold Piece.fast at h
  cases c : Nat.ble 1 d && Nat.ble u.band.n (2^k) with
  | true => rw [c, Bool.cond_true] at h; exact once_test h
  | false => rw [c, Bool.cond_false] at h; exact ok_sound h

/-- Supplies `Piece.fast` for lanes of `w` bits, up to `2^k` inputs and `d` coefficients. -/
noncomputable def lanes (w d k : Nat) (f : Test → Bool) : Bool := powers w d k fun S => f (Piece.fast S w k d)

theorem lanes_spec {w d k : Nat} {f : Test → Bool} (h : lanes w d k f = true) : ∃ ok : Test, ok.Sound ∧ f ok = true := by
  rw [lanes, powers_eq] at h
  exact ⟨_, fast_sound, h⟩

end AsIf.Erf
