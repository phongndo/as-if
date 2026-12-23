import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB296

/-! The point checks of the binade `2^(-11)` of `sinf` and `cosf`: 151 sines and 32 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB296
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3a1285d6#32, 0x3a1285d6#32),
  (0x3a1285d7#32, 0x3a1285d7#32),
  (0x3a1285d8#32, 0x3a1285d8#32),
  (0x3a1285d9#32, 0x3a1285d9#32),
  (0x3a1285da#32, 0x3a1285da#32),
  (0x3a1285db#32, 0x3a1285db#32),
  (0x3a1285dc#32, 0x3a1285dc#32),
  (0x3a1285dd#32, 0x3a1285dd#32),
  (0x3a1285de#32, 0x3a1285de#32),
  (0x3a1285df#32, 0x3a1285df#32),
  (0x3a1285e0#32, 0x3a1285e0#32),
  (0x3a1285e1#32, 0x3a1285e1#32),
  (0x3a1285e2#32, 0x3a1285e2#32),
  (0x3a1285e3#32, 0x3a1285e3#32),
  (0x3a1285e4#32, 0x3a1285e4#32),
  (0x3a1285e5#32, 0x3a1285e5#32),
  (0x3a1285e6#32, 0x3a1285e6#32),
  (0x3a1285e7#32, 0x3a1285e7#32),
  (0x3a1285e8#32, 0x3a1285e8#32),
  (0x3a1285e9#32, 0x3a1285e9#32),
  (0x3a1285ea#32, 0x3a1285ea#32),
  (0x3a1285eb#32, 0x3a1285eb#32),
  (0x3a1285ec#32, 0x3a1285ec#32),
  (0x3a1285ed#32, 0x3a1285ed#32),
  (0x3a1285ee#32, 0x3a1285ee#32),
  (0x3a1285ef#32, 0x3a1285ef#32),
  (0x3a1285f0#32, 0x3a1285f0#32),
  (0x3a1285f1#32, 0x3a1285f1#32),
  (0x3a1285f2#32, 0x3a1285f2#32),
  (0x3a1285f3#32, 0x3a1285f3#32),
  (0x3a1285f4#32, 0x3a1285f4#32),
  (0x3a1285f5#32, 0x3a1285f5#32),
  (0x3a1285f6#32, 0x3a1285f6#32),
  (0x3a1285f7#32, 0x3a1285f7#32),
  (0x3a1285f8#32, 0x3a1285f8#32),
  (0x3a1285f9#32, 0x3a1285f9#32),
  (0x3a1285fa#32, 0x3a1285fa#32),
  (0x3a1285fb#32, 0x3a1285fb#32),
  (0x3a1285fc#32, 0x3a1285fc#32),
  (0x3a1285fd#32, 0x3a1285fd#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3a1285fe#32, 0x3a1285fe#32),
  (0x3a1285ff#32, 0x3a1285ff#32),
  (0x3a128600#32, 0x3a1285ff#32),
  (0x3a128601#32, 0x3a128600#32),
  (0x3a128602#32, 0x3a128601#32),
  (0x3a128603#32, 0x3a128602#32),
  (0x3a128604#32, 0x3a128603#32),
  (0x3a128605#32, 0x3a128604#32),
  (0x3a128606#32, 0x3a128605#32),
  (0x3a128607#32, 0x3a128606#32),
  (0x3a128608#32, 0x3a128607#32),
  (0x3a128609#32, 0x3a128608#32),
  (0x3a12860a#32, 0x3a128609#32),
  (0x3a12860b#32, 0x3a12860a#32),
  (0x3a12860c#32, 0x3a12860b#32),
  (0x3a12860d#32, 0x3a12860c#32),
  (0x3a12860e#32, 0x3a12860d#32),
  (0x3a12860f#32, 0x3a12860e#32),
  (0x3a128610#32, 0x3a12860f#32),
  (0x3a128611#32, 0x3a128610#32),
  (0x3a128612#32, 0x3a128611#32),
  (0x3a128613#32, 0x3a128612#32),
  (0x3a128614#32, 0x3a128613#32),
  (0x3a128615#32, 0x3a128614#32),
  (0x3a128616#32, 0x3a128615#32),
  (0x3a128617#32, 0x3a128616#32),
  (0x3a128618#32, 0x3a128617#32),
  (0x3a128619#32, 0x3a128618#32),
  (0x3a12861a#32, 0x3a128619#32),
  (0x3a12861b#32, 0x3a12861a#32),
  (0x3a12861c#32, 0x3a12861b#32),
  (0x3a12861d#32, 0x3a12861c#32),
  (0x3a12861e#32, 0x3a12861d#32),
  (0x3a12861f#32, 0x3a12861e#32),
  (0x3a128620#32, 0x3a12861f#32),
  (0x3a128621#32, 0x3a128620#32),
  (0x3a128622#32, 0x3a128621#32),
  (0x3a128623#32, 0x3a128622#32),
  (0x3a128624#32, 0x3a128623#32),
  (0x3a128625#32, 0x3a128624#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x3a128626#32, 0x3a128625#32),
  (0x3a128627#32, 0x3a128626#32),
  (0x3a128628#32, 0x3a128627#32),
  (0x3a5352b3#32, 0x3a5352b2#32),
  (0x3a5352b4#32, 0x3a5352b3#32),
  (0x3a5352b5#32, 0x3a5352b4#32),
  (0x3a5352b6#32, 0x3a5352b5#32),
  (0x3a5352b7#32, 0x3a5352b6#32),
  (0x3a5352b8#32, 0x3a5352b7#32),
  (0x3a5352b9#32, 0x3a5352b8#32),
  (0x3a5352ba#32, 0x3a5352b9#32),
  (0x3a5352bb#32, 0x3a5352ba#32),
  (0x3a5352bc#32, 0x3a5352bb#32),
  (0x3a5352bd#32, 0x3a5352bc#32),
  (0x3a5352be#32, 0x3a5352bd#32),
  (0x3a5352bf#32, 0x3a5352be#32),
  (0x3a5352c0#32, 0x3a5352bf#32),
  (0x3a5352c1#32, 0x3a5352c0#32),
  (0x3a5352c2#32, 0x3a5352c1#32),
  (0x3a5352c3#32, 0x3a5352c2#32),
  (0x3a5352c4#32, 0x3a5352c3#32),
  (0x3a5352c5#32, 0x3a5352c4#32),
  (0x3a5352c6#32, 0x3a5352c5#32),
  (0x3a5352c7#32, 0x3a5352c5#32),
  (0x3a5352c8#32, 0x3a5352c6#32),
  (0x3a5352c9#32, 0x3a5352c7#32),
  (0x3a5352ca#32, 0x3a5352c8#32),
  (0x3a5352cb#32, 0x3a5352c9#32),
  (0x3a5352cc#32, 0x3a5352ca#32),
  (0x3a5352cd#32, 0x3a5352cb#32),
  (0x3a5352ce#32, 0x3a5352cc#32),
  (0x3a5352cf#32, 0x3a5352cd#32),
  (0x3a5352d0#32, 0x3a5352ce#32),
  (0x3a5352d1#32, 0x3a5352cf#32),
  (0x3a5352d2#32, 0x3a5352d0#32),
  (0x3a5352d3#32, 0x3a5352d1#32),
  (0x3a5352d4#32, 0x3a5352d2#32),
  (0x3a5352d5#32, 0x3a5352d3#32),
  (0x3a5352d6#32, 0x3a5352d4#32),
  (0x3a5352d7#32, 0x3a5352d5#32)]

def sinB3 : List (BitVec 32 × BitVec 32) := [(0x3a5352d8#32, 0x3a5352d6#32),
  (0x3a5352d9#32, 0x3a5352d7#32),
  (0x3a5352da#32, 0x3a5352d8#32),
  (0x3a7a8d24#32, 0x3a7a8d22#32),
  (0x3a7a8d25#32, 0x3a7a8d23#32),
  (0x3a7a8d26#32, 0x3a7a8d24#32),
  (0x3a7a8d27#32, 0x3a7a8d25#32),
  (0x3a7a8d28#32, 0x3a7a8d26#32),
  (0x3a7a8d29#32, 0x3a7a8d27#32),
  (0x3a7a8d2a#32, 0x3a7a8d28#32),
  (0x3a7a8d2b#32, 0x3a7a8d29#32),
  (0x3a7a8d2c#32, 0x3a7a8d2a#32),
  (0x3a7a8d2d#32, 0x3a7a8d2b#32),
  (0x3a7a8d2e#32, 0x3a7a8d2c#32),
  (0x3a7a8d2f#32, 0x3a7a8d2d#32),
  (0x3a7a8d30#32, 0x3a7a8d2e#32),
  (0x3a7a8d31#32, 0x3a7a8d2f#32),
  (0x3a7a8d32#32, 0x3a7a8d2f#32),
  (0x3a7a8d33#32, 0x3a7a8d30#32),
  (0x3a7a8d34#32, 0x3a7a8d31#32),
  (0x3a7a8d35#32, 0x3a7a8d32#32),
  (0x3a7a8d36#32, 0x3a7a8d33#32),
  (0x3a7a8d37#32, 0x3a7a8d34#32),
  (0x3a7a8d38#32, 0x3a7a8d35#32),
  (0x3a7a8d39#32, 0x3a7a8d36#32),
  (0x3a7a8d3a#32, 0x3a7a8d37#32),
  (0x3a7a8d3b#32, 0x3a7a8d38#32),
  (0x3a7a8d3c#32, 0x3a7a8d39#32),
  (0x3a7a8d3d#32, 0x3a7a8d3a#32),
  (0x3a7a8d3e#32, 0x3a7a8d3b#32),
  (0x3a7a8d3f#32, 0x3a7a8d3c#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2 ++ sinB3

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk3 : sinB3.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, sinOk3, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3a0f1bba#32, 0x3f7ffffe#32),
  (0x3a0f1bbb#32, 0x3f7ffffe#32),
  (0x3a0f1bbc#32, 0x3f7ffffe#32),
  (0x3a0f1bbe#32, 0x3f7ffffd#32),
  (0x3a0f1bbf#32, 0x3f7ffffd#32),
  (0x3a0f1bc0#32, 0x3f7ffffd#32),
  (0x3a2953fb#32, 0x3f7ffffd#32),
  (0x3a2953fc#32, 0x3f7ffffd#32),
  (0x3a2953fd#32, 0x3f7ffffd#32),
  (0x3a2953fe#32, 0x3f7ffffc#32),
  (0x3a2953ff#32, 0x3f7ffffc#32),
  (0x3a295400#32, 0x3f7ffffc#32),
  (0x3a3ffffe#32, 0x3f7ffffc#32),
  (0x3a3fffff#32, 0x3f7ffffc#32),
  (0x3a400000#32, 0x3f7ffffc#32),
  (0x3a400001#32, 0x3f7ffffb#32),
  (0x3a400002#32, 0x3f7ffffb#32),
  (0x3a400003#32, 0x3f7ffffb#32),
  (0x3a544393#32, 0x3f7ffffb#32),
  (0x3a544394#32, 0x3f7ffffb#32),
  (0x3a544396#32, 0x3f7ffffa#32),
  (0x3a544397#32, 0x3f7ffffa#32),
  (0x3a66c159#32, 0x3f7ffffa#32),
  (0x3a66c15a#32, 0x3f7ffffa#32),
  (0x3a66c15b#32, 0x3f7ffff9#32),
  (0x3a66c15c#32, 0x3f7ffff9#32),
  (0x3a66c15d#32, 0x3f7ffff9#32),
  (0x3a77def4#32, 0x3f7ffff9#32),
  (0x3a77def5#32, 0x3f7ffff9#32),
  (0x3a77def6#32, 0x3f7ffff9#32),
  (0x3a77def7#32, 0x3f7ffff8#32),
  (0x3a77def8#32, 0x3f7ffff8#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 296 0 L0 p0 = true := by decide

theorem cov0 : coverOk 116 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 296 1 L1 p1 = true := by decide

theorem cov1 : coverOk 116 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 296 2 L2 p2 = true := by decide

theorem cov2 : coverOk 116 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 296 3 L3 p3 = true := by decide

theorem cov3 : coverOk 116 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB296
