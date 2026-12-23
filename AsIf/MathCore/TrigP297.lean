import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB297

/-! The point checks of the binade `2^(-10)` of `sinf` and `cosf`: 117 sines and 34 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB297
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3a85200c#32, 0x3a85200b#32),
  (0x3a85200d#32, 0x3a85200c#32),
  (0x3a85200e#32, 0x3a85200d#32),
  (0x3a85200f#32, 0x3a85200e#32),
  (0x3a852010#32, 0x3a85200f#32),
  (0x3a852011#32, 0x3a852010#32),
  (0x3a852012#32, 0x3a852011#32),
  (0x3a852013#32, 0x3a852012#32),
  (0x3a852014#32, 0x3a852013#32),
  (0x3a852015#32, 0x3a852014#32),
  (0x3a852016#32, 0x3a852015#32),
  (0x3a852017#32, 0x3a852016#32),
  (0x3a852019#32, 0x3a852017#32),
  (0x3a85201a#32, 0x3a852018#32),
  (0x3a85201b#32, 0x3a852019#32),
  (0x3a85201c#32, 0x3a85201a#32),
  (0x3a85201d#32, 0x3a85201b#32),
  (0x3a85201e#32, 0x3a85201c#32),
  (0x3a85201f#32, 0x3a85201d#32),
  (0x3a852020#32, 0x3a85201e#32),
  (0x3a852021#32, 0x3a85201f#32),
  (0x3a852022#32, 0x3a852020#32),
  (0x3a852023#32, 0x3a852021#32),
  (0x3a852024#32, 0x3a852022#32),
  (0x3a9dd663#32, 0x3a9dd661#32),
  (0x3a9dd664#32, 0x3a9dd662#32),
  (0x3a9dd665#32, 0x3a9dd663#32),
  (0x3a9dd666#32, 0x3a9dd664#32),
  (0x3a9dd667#32, 0x3a9dd665#32),
  (0x3a9dd668#32, 0x3a9dd666#32),
  (0x3a9dd669#32, 0x3a9dd667#32),
  (0x3a9dd66a#32, 0x3a9dd668#32),
  (0x3a9dd66b#32, 0x3a9dd669#32),
  (0x3a9dd66c#32, 0x3a9dd669#32),
  (0x3a9dd66d#32, 0x3a9dd66a#32),
  (0x3a9dd66e#32, 0x3a9dd66b#32),
  (0x3a9dd66f#32, 0x3a9dd66c#32),
  (0x3a9dd670#32, 0x3a9dd66d#32),
  (0x3a9dd671#32, 0x3a9dd66e#32),
  (0x3a9dd672#32, 0x3a9dd66f#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3a9dd673#32, 0x3a9dd670#32),
  (0x3a9dd674#32, 0x3a9dd671#32),
  (0x3ab09231#32, 0x3ab0922e#32),
  (0x3ab09232#32, 0x3ab0922f#32),
  (0x3ab09233#32, 0x3ab09230#32),
  (0x3ab09234#32, 0x3ab09231#32),
  (0x3ab09235#32, 0x3ab09232#32),
  (0x3ab09236#32, 0x3ab09233#32),
  (0x3ab09237#32, 0x3ab09234#32),
  (0x3ab09238#32, 0x3ab09234#32),
  (0x3ab09239#32, 0x3ab09235#32),
  (0x3ab0923a#32, 0x3ab09236#32),
  (0x3ab0923b#32, 0x3ab09237#32),
  (0x3ab0923c#32, 0x3ab09238#32),
  (0x3ab0923d#32, 0x3ab09239#32),
  (0x3ab0923e#32, 0x3ab0923a#32),
  (0x3abffffb#32, 0x3abffff7#32),
  (0x3abffffc#32, 0x3abffff8#32),
  (0x3abffffd#32, 0x3abffff9#32),
  (0x3abffffe#32, 0x3abffffa#32),
  (0x3abfffff#32, 0x3abffffb#32),
  (0x3ac00000#32, 0x3abffffc#32),
  (0x3ac00001#32, 0x3abffffc#32),
  (0x3ac00002#32, 0x3abffffd#32),
  (0x3ac00003#32, 0x3abffffe#32),
  (0x3ac00004#32, 0x3abfffff#32),
  (0x3ac00005#32, 0x3ac00000#32),
  (0x3ac00006#32, 0x3ac00001#32),
  (0x3acd483a#32, 0x3acd4835#32),
  (0x3acd483b#32, 0x3acd4836#32),
  (0x3acd483c#32, 0x3acd4837#32),
  (0x3acd483d#32, 0x3acd4838#32),
  (0x3acd483e#32, 0x3acd4839#32),
  (0x3acd483f#32, 0x3acd4839#32),
  (0x3acd4840#32, 0x3acd483a#32),
  (0x3acd4841#32, 0x3acd483b#32),
  (0x3acd4842#32, 0x3acd483c#32),
  (0x3acd4843#32, 0x3acd483d#32),
  (0x3ad90998#32, 0x3ad90992#32),
  (0x3ad90999#32, 0x3ad90993#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x3ad9099a#32, 0x3ad90994#32),
  (0x3ad9099b#32, 0x3ad90995#32),
  (0x3ad9099c#32, 0x3ad90996#32),
  (0x3ad9099d#32, 0x3ad90996#32),
  (0x3ad9099e#32, 0x3ad90997#32),
  (0x3ad9099f#32, 0x3ad90998#32),
  (0x3ad909a0#32, 0x3ad90999#32),
  (0x3ad909a1#32, 0x3ad9099a#32),
  (0x3ae3a421#32, 0x3ae3a41a#32),
  (0x3ae3a422#32, 0x3ae3a41b#32),
  (0x3ae3a423#32, 0x3ae3a41c#32),
  (0x3ae3a424#32, 0x3ae3a41d#32),
  (0x3ae3a425#32, 0x3ae3a41d#32),
  (0x3ae3a426#32, 0x3ae3a41e#32),
  (0x3ae3a427#32, 0x3ae3a41f#32),
  (0x3ae3a428#32, 0x3ae3a420#32),
  (0x3aed56e7#32, 0x3aed56df#32),
  (0x3aed56e8#32, 0x3aed56e0#32),
  (0x3aed56e9#32, 0x3aed56e1#32),
  (0x3aed56ea#32, 0x3aed56e2#32),
  (0x3aed56eb#32, 0x3aed56e2#32),
  (0x3aed56ec#32, 0x3aed56e3#32),
  (0x3aed56ed#32, 0x3aed56e4#32),
  (0x3aed56ee#32, 0x3aed56e5#32),
  (0x3af64dd6#32, 0x3af64dcd#32),
  (0x3af64dd7#32, 0x3af64dce#32),
  (0x3af64dd8#32, 0x3af64dcf#32),
  (0x3af64dd9#32, 0x3af64dcf#32),
  (0x3af64dda#32, 0x3af64dd0#32),
  (0x3af64ddb#32, 0x3af64dd1#32),
  (0x3af64ddc#32, 0x3af64dd2#32),
  (0x3afea8de#32, 0x3afea8d4#32),
  (0x3afea8df#32, 0x3afea8d5#32),
  (0x3afea8e0#32, 0x3afea8d6#32),
  (0x3afea8e1#32, 0x3afea8d6#32),
  (0x3afea8e2#32, 0x3afea8d7#32),
  (0x3afea8e3#32, 0x3afea8d8#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3a83f07b#32, 0x3f7ffff8#32),
  (0x3a83f07c#32, 0x3f7ffff7#32),
  (0x3a8b7c1a#32, 0x3f7ffff7#32),
  (0x3a8b7c1b#32, 0x3f7ffff6#32),
  (0x3a92a476#32, 0x3f7ffff6#32),
  (0x3a92a477#32, 0x3f7ffff5#32),
  (0x3a997774#32, 0x3f7ffff5#32),
  (0x3a997775#32, 0x3f7ffff4#32),
  (0x3aa00000#32, 0x3f7ffff4#32),
  (0x3aa00001#32, 0x3f7ffff3#32),
  (0x3aa646e2#32, 0x3f7ffff3#32),
  (0x3aa646e3#32, 0x3f7ffff2#32),
  (0x3aac5346#32, 0x3f7ffff1#32),
  (0x3ab22b21#32, 0x3f7ffff1#32),
  (0x3ab7d376#32, 0x3f7ffff0#32),
  (0x3abd5087#32, 0x3f7fffef#32),
  (0x3abd5088#32, 0x3f7fffee#32),
  (0x3ac2a5ff#32, 0x3f7fffed#32),
  (0x3ac7d707#32, 0x3f7fffed#32),
  (0x3ac7d708#32, 0x3f7fffec#32),
  (0x3acce666#32, 0x3f7fffec#32),
  (0x3ad1d68b#32, 0x3f7fffea#32),
  (0x3ad6a99d#32, 0x3f7fffe9#32),
  (0x3adb6187#32, 0x3f7fffe9#32),
  (0x3adb6188#32, 0x3f7fffe8#32),
  (0x3ae00002#32, 0x3f7fffe7#32),
  (0x3ae48697#32, 0x3f7fffe6#32),
  (0x3ae8f6ab#32, 0x3f7fffe6#32),
  (0x3aed5182#32, 0x3f7fffe4#32),
  (0x3af19841#32, 0x3f7fffe3#32),
  (0x3af5cbf4#32, 0x3f7fffe3#32),
  (0x3af5cbf5#32, 0x3f7fffe2#32),
  (0x3af9ed93#32, 0x3f7fffe2#32),
  (0x3afdfdff#32, 0x3f7fffe0#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 297 0 L0 p0 = true := by decide

theorem cov0 : coverOk 117 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 297 1 L1 p1 = true := by decide

theorem cov1 : coverOk 117 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 297 2 L2 p2 = true := by decide

theorem cov2 : coverOk 117 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 297 3 L3 p3 = true := by decide

theorem cov3 : coverOk 117 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB297
