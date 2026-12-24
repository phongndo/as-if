import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.PowerRound

/-! The rounding of a power in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Range AsIf.Math64 AsIf.Machine.Math64.PowerRound

noncomputable abbrev PowerRound.nearCallees : Callees :=
  [Math64.ln_side Calls64.asif_m64_ln_side]
lift_program PowerNear (A64.cfg [Math64.regs Calls64.asif_m64_ln_side])
  Calls64.asif_m64_power_near 200

theorem power_near {E : Env} {Ab : State → Prop}
    (h : A64.Fn E Ab (Math64.ln_side Calls64.asif_m64_ln_side)) :
    A64.Fn E Ab (Math64.power_near Calls64.asif_m64_power_near) := by
  refine A64.fn_of PowerNear.prog_eq PowerNear.checks (l := PowerRound.nearCallees)
    (List.forall_mem_singleton.2 h) ?_
  machine_goal [c, y, mb, eb]
  extract_lets b1 x2 w3 x4 w5 x6
  have m : x4 = midM c := midM_or c
  obtain ⟨z, e⟩ := mid_code c
  obtain ⟨f, -⟩ := exponent_field y
  refine power_near_way (i := bit (BitVec.slt y 0#64)) (m := x2) (s := w3) (z := x6)
    (e := w5) hp (by rw [top64, lo_bit64]) (by rw [← f, ← fraction_or]) (by rw [← f])
    (by rw [z, ← m]) ?_
  rw [e, ← m]
  change (bif _ then _ else _) - _ + _ = _
  generalize lo (clz64 x4) = q
  generalize lo (c >>> 52) = b
  cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    bv_omega

noncomputable abbrev PowerRound.hardCallees : Callees :=
  [Math64.nearest Calls64.asif_m64_nearest, Math64.power_near Calls64.asif_m64_power_near]
lift_program PowerHard (A64.cfg [Math64.regs Calls64.asif_m64_nearest,
  Math64.regs Calls64.asif_m64_power_near]) Calls64.asif_m64_power_hard 200

theorem power_hard {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ PowerRound.hardCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.power_hard Calls64.asif_m64_power_hard) := by
  refine A64.fn_of PowerHard.prog_eq PowerHard.checks (l := PowerRound.hardCallees) h ?_
  machine_goal [a, b, k, y, mb, eb]
  obtain ⟨ha, hb, k0, k1, hm, en⟩ := hp
  refine ⟨Places.sum (p := ⟨a, b⟩) ⟨ha, hb⟩, ?_⟩
  extract_lets x1 x2 x3 x5 x7 x9
  intro u4 l
  extract_lets w6 x8
  obtain ⟨p, q, r⟩ := fix_pre (u := dadd a b) (l := dsub b (dsub (dadd a b) a)) k0 k1
  have way := power_hard_way en
  have t : x2 = fixT (dadd a b) (dsub b (dsub (dadd a b) a)) := to_fix_a x1
  have v : x5 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) := by
    unfold fixH
    rw [← t]
  have s : x3 = fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61 := by
    rw [← t]
  have w : w6 = lo (dadd a b >>> 52) - 0x470#32 + lo k := by
    change lo u4 + lo (dadd a b >>> 52) - 0x470#32 = _
    rw [l]
    generalize lo (dadd a b >>> 52) = d
    generalize lo k = e
    bv_omega
  have u : x7 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) - bit64 (BitVec.ult
      (fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61)
      0x480000000000#64) := by
    rw [← v, ← s]
  have h8 : x8 = hardC a b (lo k) false := by
    change asif_m64_nearest (x7 ++ (x3 - 0x480000000000#64)) w6 = _
    rw [u, w, s]
    rfl
  have h9 : x9 = fixH (dadd a b) (dsub b (dsub (dadd a b) a)) + bit64 (carryOut
      (fixT (dadd a b) (dsub b (dsub (dadd a b) a)) + dadd a b <<< 61)
      0x480000000000#64 false) := by
    rw [← v, ← s, ← carry_above]
  have hd : asif_m64_nearest (x9 ++ (x3 + 0x480000000000#64)) w6 =
      hardC a b (lo k) true := by
    rw [h9, w, s]
    rfl
  rw [hd, h8, h9, u, w]
  exact ⟨⟨p, r⟩, ⟨q, r⟩, way.1, fun e => ⟨⟨hm, (way.2 e).1⟩, (way.2 e).2⟩⟩

noncomputable abbrev PowerRound.roundCallees : Callees :=
  [Math64.power_hard Calls64.asif_m64_power_hard]
lift_program PowerRound (A64.cfg [Math64.regs Calls64.asif_m64_power_hard])
  Calls64.asif_m64_power_round 200

theorem power_round {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ PowerRound.roundCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.power_round Calls64.asif_m64_power_round) := by
  refine A64.fn_of PowerRound.prog_eq PowerRound.checks (l := PowerRound.roundCallees) h ?_
  machine_goal [a, b, k, y, mb, eb]
  obtain ⟨ha, hb, k0, k1, hm, en⟩ := hp
  obtain ⟨n1, -⟩ := Places.power_round (p := ⟨a, b⟩) ⟨ha, hb⟩
  have way := power_round_way en
  rw [Bool.and_eq_true, Bool.and_eq_false_iff] at way
  rw [above_range]
  refine ⟨fun h => ⟨fun g => ?_, fun g x l => ?_⟩, fun h => ?_⟩
  · have g := (Bool.not_eq_true' _).mp g
    exact ⟨⟨ha, hb, k0, k1, hm, (way.2 (.inr g)).1⟩, (way.2 (.inr g)).2⟩
  · exact ⟨n1, way.1 ⟨h, (Bool.not_eq_false' _).mp g⟩ x l⟩
  · exact ⟨⟨ha, hb, k0, k1, hm, (way.2 (.inl h)).1⟩, (way.2 (.inl h)).2⟩

end AsIf.AArch64.Machine64
