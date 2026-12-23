import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB303

/-! The point checks of the binade `2^(-4)` of `sinf` and `cosf`: 73 sines and 31 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB303
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3d81047a#32, 0x3d80eea2#32),
  (0x3d81939c#32, 0x3d817d7b#32),
  (0x3d81fcb3#32, 0x3d81e65c#32),
  (0x3d8236cc#32, 0x3d822058#32),
  (0x3d83158f#32, 0x3d82fea6#32),
  (0x3d851678#32, 0x3d84fe7e#32),
  (0x3d862804#32, 0x3d860f76#32),
  (0x3d87e090#32, 0x3d87c70d#32),
  (0x3d88bb58#32, 0x3d88a159#32),
  (0x3d8afb70#32, 0x3d8ae022#32),
  (0x3d8e2d29#32, 0x3d8e0fee#32),
  (0x3d8e8afa#32, 0x3d8e6d85#32),
  (0x3d8ef6c1#32, 0x3d8ed909#32),
  (0x3d906723#32, 0x3d904884#32),
  (0x3d912a9d#32, 0x3d910b80#32),
  (0x3d91b618#32, 0x3d9196a2#32),
  (0x3d91c587#32, 0x3d91a607#32),
  (0x3d932fa1#32, 0x3d930f33#32),
  (0x3d962fb9#32, 0x3d960d46#32),
  (0x3d9d0a20#32, 0x3d9ce2be#32),
  (0x3da17679#32, 0x3da14bab#32),
  (0x3da2ec5a#32, 0x3da2c060#32),
  (0x3da2f8b3#32, 0x3da2ccae#32),
  (0x3da40415#32, 0x3da3d737#32),
  (0x3da45ba6#32, 0x3da42e7f#32),
  (0x3da564fb#32, 0x3da536f8#32),
  (0x3da74168#32, 0x3da711d3#32),
  (0x3da974bc#32, 0x3da94341#32),
  (0x3dafaec8#32, 0x3daf77a5#32),
  (0x3db008e6#32, 0x3dafd16e#32),
  (0x3db2f52d#32, 0x3db2bae6#32),
  (0x3db8d571#32, 0x3db8953b#32),
  (0x3dc136cb#32, 0x3dc0ed74#32),
  (0x3dc5f71e#32, 0x3dc5a83b#32),
  (0x3dc73b62#32, 0x3dc6eafa#32),
  (0x3dc8042e#32, 0x3dc7b2d1#32),
  (0x3dc8ecbe#32, 0x3dc89a44#32),
  (0x3dc95621#32, 0x3dc90326#32),
  (0x3dc970d0#32, 0x3dc91db3#32),
  (0x3dcb585f#32, 0x3dcb02e1#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3dcb7d9f#32, 0x3dcb27f2#32),
  (0x3dcca8db#32, 0x3dcc51b3#32),
  (0x3dcd784e#32, 0x3dcd201b#32),
  (0x3dd3606b#32, 0x3dd30065#32),
  (0x3dd46765#32, 0x3dd405f7#32),
  (0x3dd68ea6#32, 0x3dd62a3a#32),
  (0x3dd8f71d#32, 0x3dd88f46#32),
  (0x3dddbaa6#32, 0x3ddd4bd3#32),
  (0x3de11065#32, 0x3de09c7f#32),
  (0x3de1fbca#32, 0x3de18676#32),
  (0x3de26fd0#32, 0x3de1f9c7#32),
  (0x3de376d4#32, 0x3de2ff2f#32),
  (0x3de44384#32, 0x3de3ca9a#32),
  (0x3de48267#32, 0x3de40919#32),
  (0x3de6fff6#32, 0x3de682a6#32),
  (0x3de74cb4#32, 0x3de6cee7#32),
  (0x3de7e941#32, 0x3de76a75#32),
  (0x3dea3612#32, 0x3de9b376#32),
  (0x3dea7b5c#32, 0x3de9f84c#32),
  (0x3deb1026#32, 0x3dea8c1d#32),
  (0x3dec8187#32, 0x3debfb0b#32),
  (0x3dedef9e#32, 0x3ded66ae#32),
  (0x3df0e4cb#32, 0x3df056b1#32),
  (0x3df1a349#32, 0x3df113dd#32),
  (0x3df49744#32, 0x3df40285#32),
  (0x3df6c465#32, 0x3df62ba6#32),
  (0x3df77055#32, 0x3df6d656#32),
  (0x3df7d1b5#32, 0x3df736ff#32),
  (0x3df9a56d#32, 0x3df90745#32),
  (0x3dfa1775#32, 0x3df97875#32),
  (0x3dfac5a9#32, 0x3dfa255b#32),
  (0x3dfde664#32, 0x3dfd4005#32),
  (0x3dfeb157#32, 0x3dfe0968#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3d89eec8#32, 0x3f7f6b6b#32),
  (0x3d967be8#32, 0x3f7f4f2a#32),
  (0x3da37788#32, 0x3f7f2f59#32),
  (0x3da378b5#32, 0x3f7f2f56#32),
  (0x3da4d031#32, 0x3f7f2be7#32),
  (0x3da84e2b#32, 0x3f7f22d2#32),
  (0x3dac4fc0#32, 0x3f7f182d#32),
  (0x3db0066a#32, 0x3f7f0e14#32),
  (0x3db10313#32, 0x3f7f0b5d#32),
  (0x3db686b2#32, 0x3f7efbe4#32),
  (0x3db99cae#32, 0x3f7ef307#32),
  (0x3dbee0e8#32, 0x3f7ee390#32),
  (0x3dbfc6b6#32, 0x3f7ee0e2#32),
  (0x3dc03f8c#32, 0x3f7edf77#32),
  (0x3dc3c71b#32, 0x3f7ed4c8#32),
  (0x3dcaa0d9#32, 0x3f7ebf7e#32),
  (0x3dce8c7d#32, 0x3f7eb2fb#32),
  (0x3dd00f5d#32, 0x3f7eae18#32),
  (0x3dd07d41#32, 0x3f7eacb4#32),
  (0x3dd206a4#32, 0x3f7ea7b0#32),
  (0x3dd22a0a#32, 0x3f7ea73b#32),
  (0x3dd62860#32, 0x3f7e9a04#32),
  (0x3dd777de#32, 0x3f7e95a0#32),
  (0x3dd865b7#32, 0x3f7e9280#32),
  (0x3ddaf071#32, 0x3f7e89df#32),
  (0x3ddc66aa#32, 0x3f7e84dc#32),
  (0x3de32a12#32, 0x3f7e6d43#32),
  (0x3de4fece#32, 0x3f7e66c0#32),
  (0x3df0814d#32, 0x3f7e3c9f#32),
  (0x3df08909#32, 0x3f7e3c82#32),
  (0x3dfe2ce7#32, 0x3f7e07eb#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 303 0 L0 p0 = true := by decide

theorem cov0 : coverOk 123 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 303 1 L1 p1 = true := by decide

theorem cov1 : coverOk 123 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 303 2 L2 p2 = true := by decide

theorem cov2 : coverOk 123 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 303 3 L3 p3 = true := by decide

theorem cov3 : coverOk 123 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB303
