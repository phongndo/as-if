import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB304

/-! The point checks of the binade `2^(-3)` of `sinf` and `cosf`: 46 sines and 30 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB304
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3e06a538#32, 0x3e0641fb#32),
  (0x3e0da867#32, 0x3e0d34d8#32),
  (0x3e0f02b0#32, 0x3e0e8bca#32),
  (0x3e0f2a5d#32, 0x3e0eb315#32),
  (0x3e0f33f8#32, 0x3e0ebc97#32),
  (0x3e10ee5b#32, 0x3e10729c#32),
  (0x3e144bef#32, 0x3e13c75f#32),
  (0x3e147cc1#32, 0x3e13f7ad#32),
  (0x3e160b49#32, 0x3e1581fb#32),
  (0x3e16b3b0#32, 0x3e162893#32),
  (0x3e195c5a#32, 0x3e18c9c0#32),
  (0x3e196678#32, 0x3e18d3c0#32),
  (0x3e1a4731#32, 0x3e19b1f2#32),
  (0x3e1db723#32, 0x3e1d17b3#32),
  (0x3e24634a#32, 0x3e23aec4#32),
  (0x3e27082a#32, 0x3e264acb#32),
  (0x3e2a425a#32, 0x3e2979ce#32),
  (0x3e2d253f#32, 0x3e2c5255#32),
  (0x3e2de881#32, 0x3e2d12cb#32),
  (0x3e316f1b#32, 0x3e308c25#32),
  (0x3e3503f5#32, 0x3e3412fd#32),
  (0x3e36f7e5#32, 0x3e35ff0d#32),
  (0x3e387df3#32, 0x3e377ed9#32),
  (0x3e396c63#32, 0x3e386967#32),
  (0x3e3bf2af#32, 0x3e3ae4fe#32),
  (0x3e3eaa6c#32, 0x3e3d90e0#32),
  (0x3e3ecc86#32, 0x3e3db263#32),
  (0x3e454a18#32, 0x3e441236#32),
  (0x3e4640f4#32, 0x3e45047b#32),
  (0x3e5975e1#32, 0x3e57d462#32),
  (0x3e5c11ed#32, 0x3e5a613f#32),
  (0x3e5e3d24#32, 0x3e5c7f90#32),
  (0x3e62af43#32, 0x3e60d672#32),
  (0x3e62d69d#32, 0x3e60fcd6#32),
  (0x3e659fc6#32, 0x3e63b45b#32),
  (0x3e66c0b5#32, 0x3e64ce05#32),
  (0x3e68cd13#32, 0x3e66cd04#32),
  (0x3e698e28#32, 0x3e67891c#32),
  (0x3e6acc88#32, 0x3e68bf33#32),
  (0x3e6df985#32, 0x3e6bd69e#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3e6e1eb2#32, 0x3e6bfacb#32),
  (0x3e6eabdf#32, 0x3e6c8429#32),
  (0x3e6f4baa#32, 0x3e6d1fa0#32),
  (0x3e70a581#32, 0x3e6e7003#32),
  (0x3e74b637#32, 0x3e7263a2#32),
  (0x3e766601#32, 0x3e740711#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3e002e39#32, 0x3f7dff3a#32),
  (0x3e03ea0b#32, 0x3f7de0f5#32),
  (0x3e0e4199#32, 0x3f7d889e#32),
  (0x3e10ecfe#32, 0x3f7d70bc#32),
  (0x3e128c12#32, 0x3f7d6205#32),
  (0x3e12a3d6#32, 0x3f7d612b#32),
  (0x3e1633e6#32, 0x3f7d403d#32),
  (0x3e1cd385#32, 0x3f7d00ed#32),
  (0x3e1d1c47#32, 0x3f7cfe26#32),
  (0x3e1e4f92#32, 0x3f7cf25d#32),
  (0x3e1f5a61#32, 0x3f7ce80f#32),
  (0x3e2c2402#32, 0x3f7c642b#32),
  (0x3e2f2ff4#32, 0x3f7c4341#32),
  (0x3e30b2cc#32, 0x3f7c32b9#32),
  (0x3e33b640#32, 0x3f7c1154#32),
  (0x3e361608#32, 0x3f7bf69f#32),
  (0x3e3e4b3f#32, 0x3f7b97a3#32),
  (0x3e400ff7#32, 0x3f7b82a0#32),
  (0x3e4b6f69#32, 0x3f7af6f0#32),
  (0x3e4bf1a4#32, 0x3f7af082#32),
  (0x3e4ca423#32, 0x3f7ae7aa#32),
  (0x3e57afc0#32, 0x3f7a5799#32),
  (0x3e5b387e#32, 0x3f7a27ec#32),
  (0x3e5ea60f#32, 0x3f79f8f5#32),
  (0x3e5fa70e#32, 0x3f79eb10#32),
  (0x3e60c18d#32, 0x3f79dbba#32),
  (0x3e6adfc9#32, 0x3f794b9c#32),
  (0x3e6fe504#32, 0x3f7901ca#32),
  (0x3e710be1#32, 0x3f78f0a4#32),
  (0x3e7407ee#32, 0x3f78c3d1#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 304 0 L0 p0 = true := by decide

theorem cov0 : coverOk 124 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 304 1 L1 p1 = true := by decide

theorem cov1 : coverOk 124 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 304 2 L2 p2 = true := by decide

theorem cov2 : coverOk 124 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 304 3 L3 p3 = true := by decide

theorem cov3 : coverOk 124 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB304
