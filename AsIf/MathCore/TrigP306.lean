import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB306

/-! The point checks of the binade `2^(-1)` of `sinf` and `cosf`: 33 sines and 25 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB306
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3f02ed0e#32, 0x3efa95d8#32),
  (0x3f07b9e5#32, 0x3f0174d4#32),
  (0x3f0804e2#32, 0x3f01b580#32),
  (0x3f0d33b7#32, 0x3f062686#32),
  (0x3f0ea2de#32, 0x3f075eb1#32),
  (0x3f11ef3f#32, 0x3f0a2877#32),
  (0x3f12a36c#32, 0x3f0ac003#32),
  (0x3f16289c#32, 0x3f0db1f9#32),
  (0x3f166a85#32, 0x3f0de8d9#32),
  (0x3f1bf7c1#32, 0x3f127f1a#32),
  (0x3f20567c#32, 0x3f160f0a#32),
  (0x3f21b122#32, 0x3f172759#32),
  (0x3f221414#32, 0x3f17772a#32),
  (0x3f27eb40#32, 0x3f1c225a#32),
  (0x3f29d6ae#32, 0x3f1da6ac#32),
  (0x3f2a008e#32, 0x3f1dc7a8#32),
  (0x3f2d93ec#32, 0x3f209489#32),
  (0x3f2e2c90#32, 0x3f210b4d#32),
  (0x3f339e43#32, 0x3f253d48#32),
  (0x3f357550#32, 0x3f26a3f7#32),
  (0x3f3c1208#32, 0x3f2b9a97#32),
  (0x3f3c9b9b#32, 0x3f2c0094#32),
  (0x3f3e6bfd#32, 0x3f2d576c#32),
  (0x3f401ae1#32, 0x3f2e938a#32),
  (0x3f42d118#32, 0x3f308cc8#32),
  (0x3f434989#32, 0x3f30e3eb#32),
  (0x3f437bbd#32, 0x3f310833#32),
  (0x3f44fac8#32, 0x3f321c1d#32),
  (0x3f45fd0f#32, 0x3f32d546#32),
  (0x3f4716f3#32, 0x3f339e8f#32),
  (0x3f48dcea#32, 0x3f34e0eb#32),
  (0x3f490080#32, 0x3f34fa17#32),
  (0x3f4905bb#32, 0x3f34fdcb#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := sinOk0

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3f00d426#32, 0x3f60433d#32),
  (0x3f02464f#32, 0x3f5f8fcf#32),
  (0x3f0333df#32, 0x3f5f1bb1#32),
  (0x3f05727d#32, 0x3f5dffbb#32),
  (0x3f108764#32, 0x3f584630#32),
  (0x3f11cf42#32, 0x3f579611#32),
  (0x3f170feb#32, 0x3f54b55f#32),
  (0x3f174fde#32, 0x3f5491c3#32),
  (0x3f193789#32, 0x3f538081#32),
  (0x3f1c26c6#32, 0x3f51d5b5#32),
  (0x3f1dc87c#32, 0x3f50e556#32),
  (0x3f1f127f#32, 0x3f5025e4#32),
  (0x3f20f065#32, 0x3f4f0e44#32),
  (0x3f22061d#32, 0x3f4e6a7a#32),
  (0x3f22f32a#32, 0x3f4dddeb#32),
  (0x3f2e6ea3#32, 0x3f46d644#32),
  (0x3f304e41#32, 0x3f45a6d0#32),
  (0x3f3161b3#32, 0x3f44f751#32),
  (0x3f3197b5#32, 0x3f44d4cd#32),
  (0x3f353c40#32, 0x3f427b73#32),
  (0x3f362cdd#32, 0x3f41dea5#32),
  (0x3f38f004#32, 0x3f400df4#32),
  (0x3f410e63#32, 0x3f3a9740#32),
  (0x3f44a58a#32, 0x3f381d46#32),
  (0x3f46459d#32, 0x3f36fb3b#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 306 0 L0 p0 = true := by decide

theorem cov0 : coverOk 126 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 306 1 L1 p1 = true := by decide

theorem cov1 : coverOk 126 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 306 2 L2 p2 = true := by decide

theorem cov2 : coverOk 126 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 306 3 L3 p3 = true := by decide

theorem cov3 : coverOk 126 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB306
