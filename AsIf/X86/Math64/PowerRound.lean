import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.PowerRound

/-! The rounding of a power in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64 AsIf.Machine.Math64.PowerRound

noncomputable abbrev PowerRound.nearCallees : Callees :=
  [Math64.ln_side Calls64.asif_m64_ln_side]
lift_program PowerNear (X64.cfg [Math64.regs Calls64.asif_m64_ln_side])
  Calls64.asif_m64_power_near 200

theorem power_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    X64.Fn E Ab (Math64.power_near Calls64.asif_m64_power_near) := by
  refine X64.fn_of PowerNear.prog_eq PowerNear.checks (l := PowerRound.nearCallees)
    (List.forall_mem_singleton.2 h) ?_
  machine_goal [c, y, mb, eb]
  extract_lets x1 x2 x3 x4 x5 w6 x7 w8
  have m : x2 + 1#64 = midM c := (midM_eq c).symm
  have k : x3 = clz64 (midM c) := congrArg clz64 m
  obtain ⟨z, e⟩ := mid_code c
  obtain ⟨f, g⟩ := exponent_field y
  have way := power_near_way (i := bit (BitVec.slt y 0#64)) (m := x5) (s := w6) (z := x7)
    (e := w8) hp (by rw [top64, lo_bit64]) (by rw [← f, ← fraction_or]) (by rw [← f, ← g])
    (by rw [z, ← k, ← m]) (by rw [e, ← k])
  exact ⟨way.1, (BitVec.add_comm ..).trans way.2⟩

noncomputable abbrev PowerRound.hardCallees : Callees :=
  [Math64.nearest Calls64.asif_m64_nearest, Math64.power_near Calls64.asif_m64_power_near]
lift_program PowerHard (X64.cfg [Math64.regs Calls64.asif_m64_nearest,
  Math64.regs Calls64.asif_m64_power_near]) Calls64.asif_m64_power_hard 200

theorem power_hard {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ PowerRound.hardCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.power_hard Calls64.asif_m64_power_hard) := by
  refine X64.fn_of PowerHard.prog_eq PowerHard.checks (l := PowerRound.hardCallees) h ?_
  machine_goal [a, b, k, y, mb, eb]
  obtain ⟨ha, hb, k0, k1, hm, en⟩ := hp
  refine ⟨Places.sum (p := ⟨a, b⟩) ⟨ha, hb⟩, ?_⟩
  extract_lets x1 x2 b3 x4 x5 x6 w7 x8 x9
  obtain ⟨p, q, r⟩ := fix_pre (u := dadd a b) (l := dsub b (dsub (dadd a b) a)) k0 k1
  have way := power_hard_way en
  have t : x4 = fixT (dadd a b) (dsub b (dsub (dadd a b) a)) := by
    have := to_fix_x x1
    rw [← cond_not, ← not_above] at this
    exact this
  have v : x5 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) := by
    unfold fixH
    rw [← t]
  have u : x6 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) - bit64 (BitVec.ult
      (fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61)
      0x480000000000#64) := by
    rw [← v, ← t, ← no_carry (x4 + dadd a b <<< 61)]
  have w : w7 = lo (dadd a b >>> 52) - 0x470#32 + lo k := by
    change lo k + lo (dadd a b >>> 52) - 0x470#32 = _
    generalize lo (dadd a b >>> 52) = d
    generalize lo k = e
    bv_omega
  have h8 : x8 = hardC a b (lo k) false := by
    change asif_m64_nearest (x6 ++ (x4 + x2 - 0x480000000000#64)) w7 = _
    rw [u, w, t]
    rfl
  have h9 : x9 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) + bit64 (carryOut
      (fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61)
      0x480000000000#64 false) := by
    rw [← v, ← t, carryOut_comm]
  have hd : asif_m64_nearest (x9 ++ (x4 + x2 + 0x480000000000#64)) w7 =
      hardC a b (lo k) true := by
    rw [h9, w, t]
    rfl
  rw [hd, h8, h9, u, w]
  exact ⟨⟨p, r⟩, ⟨q, r⟩, way.1, fun e => ⟨⟨hm, (way.2 e).1⟩, (way.2 e).2⟩⟩

noncomputable abbrev PowerRound.roundCallees : Callees :=
  [Math64.power_hard Calls64.asif_m64_power_hard]
lift_program PowerRound (X64.cfg [Math64.regs Calls64.asif_m64_power_hard])
  Calls64.asif_m64_power_round 200

theorem power_round {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ PowerRound.roundCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.power_round Calls64.asif_m64_power_round) := by
  refine X64.fn_of PowerRound.prog_eq PowerRound.checks (l := PowerRound.roundCallees) h ?_
  machine_goal [a, b, k, y, mb, eb]
  obtain ⟨ha, hb, k0, k1, hm, en⟩ := hp
  obtain ⟨n1, n2⟩ := Places.power_round (p := ⟨a, b⟩) ⟨ha, hb⟩
  have way := power_round_way en
  extract_lets x1 x2 x3
  have f : (x3 &&& 255#64 == 0#64) = !(dlt x1 x2 || dlt x2 x1) := by
    change ((_ &&& 0xffffffffffffff00#64 ||| bit64 _) &&& 255#64 == 0#64) = _
    rw [and_or_and _ _ _ _ (by decide), bit64_byte, bit64_beq_zero]
  have n1 : isNaN64 x1 = false := n1
  have n2 : isNaN64 x2 = false := n2
  have g : (BitVec.ult (lo k + 1021#32) 2044#32 &&
      (x3 &&& 255#64 == 0#64 && !(isNaN64 x1 || isNaN64 x2))) =
      (deq (roundU a b) (roundD a b) && BitVec.ult (lo k + 1021#32) 2044#32) := by
    rw [f, n1, n2, Bool.and_comm, show roundU a b = x1 from rfl,
      show roundD a b = x2 from rfl, deq_flags n1 n2, Bool.or_false, Bool.not_false,
      Bool.and_true]
  rw [g]
  exact ⟨fun h x l => ⟨n1, (BitVec.add_comm ..).trans (way.1 h x l)⟩,
    fun h => ⟨⟨ha, hb, k0, k1, hm, (way.2 h).1⟩, (way.2 h).2⟩⟩

end AsIf.X86.Machine64
