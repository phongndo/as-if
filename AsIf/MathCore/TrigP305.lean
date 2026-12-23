import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB305

/-! The point checks of the binade `2^(-2)` of `sinf` and `cosf`: 50 sines and 35 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB305
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3e8180dd#32, 0x3e80207e#32),
  (0x3e818b6b#32, 0x3e802ab5#32),
  (0x3e82a456#32, 0x3e813a9b#32),
  (0x3e8d9b39#32, 0x3e8bced2#32),
  (0x3e8dc551#32, 0x3e8bf750#32),
  (0x3e8ea6a9#32, 0x3e8cd005#32),
  (0x3e937e1a#32, 0x3e91760a#32),
  (0x3e959f1c#32, 0x3e938043#32),
  (0x3e9a29f5#32, 0x3e97d850#32),
  (0x3e9b4596#32, 0x3e98e716#32),
  (0x3e9b8b92#32, 0x3e9929df#32),
  (0x3e9c74cb#32, 0x3e9a085a#32),
  (0x3e9d2d73#32, 0x3e9ab86a#32),
  (0x3e9ed245#32, 0x3e9c495b#32),
  (0x3ea18a6e#32, 0x3e9edfba#32),
  (0x3ea3e18b#32, 0x3ea118d7#32),
  (0x3eb00d62#32, 0x3eac9a7f#32),
  (0x3eb3d7a7#32, 0x3eb02abf#32),
  (0x3eb40bed#32, 0x3eb05bd3#32),
  (0x3eb47a08#32, 0x3eb0c32e#32),
  (0x3eb939cd#32, 0x3eb5363b#32),
  (0x3ec0327e#32, 0x3ebbb70d#32),
  (0x3ec0cc57#32, 0x3ebc4627#32),
  (0x3ec24a45#32, 0x3ebda91f#32),
  (0x3ec79c4d#32, 0x3ec2979d#32),
  (0x3ec840e6#32, 0x3ec32fd2#32),
  (0x3ec8e6e0#32, 0x3ec3c938#32),
  (0x3ec9bab2#32, 0x3ec48ce0#32),
  (0x3ecb07d4#32, 0x3ec5c052#32),
  (0x3ecb6363#32, 0x3ec614c4#32),
  (0x3ecbce9f#32, 0x3ec677a2#32),
  (0x3ecdf429#32, 0x3ec871c1#32),
  (0x3ed16ba2#32, 0x3ecba135#32),
  (0x3ed89132#32, 0x3ed22ab8#32),
  (0x3ed8baf6#32, 0x3ed250cc#32),
  (0x3ed8de09#32, 0x3ed270c7#32),
  (0x3ee399ba#32, 0x3edc2da0#32),
  (0x3ee55c59#32, 0x3eddc41f#32),
  (0x3ee73ad9#32, 0x3edf7306#32),
  (0x3ee93ae1#32, 0x3ee13f49#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3ee96b6a#32, 0x3ee16add#32),
  (0x3eec9b62#32, 0x3ee44660#32),
  (0x3eef1114#32, 0x3ee67957#32),
  (0x3eef8ede#32, 0x3ee6e9a3#32),
  (0x3ef32001#32, 0x3eea1732#32),
  (0x3ef4230b#32, 0x3eeafd75#32),
  (0x3ef9015d#32, 0x3eef4e04#32),
  (0x3efa13d9#32, 0x3ef0408b#32),
  (0x3efa4037#32, 0x3ef067b8#32),
  (0x3efee3d4#32, 0x3ef47dbc#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3e8721f6#32, 0x3f77229e#32),
  (0x3e89673a#32, 0x3f76d62d#32),
  (0x3e8bd9fc#32, 0x3f76825c#32),
  (0x3e8da6de#32, 0x3f7643ce#32),
  (0x3e8e9940#32, 0x3f762298#32),
  (0x3e8f3205#32, 0x3f760d8c#32),
  (0x3e947b89#32, 0x3f754f60#32),
  (0x3e970c54#32, 0x3f74f0ae#32),
  (0x3e974fe0#32, 0x3f74e6db#32),
  (0x3e9a2e97#32, 0x3f747ae0#32),
  (0x3e9c4368#32, 0x3f742b57#32),
  (0x3ea08330#32, 0x3f7385c3#32),
  (0x3ea0e6ef#32, 0x3f73765c#32),
  (0x3ea638fa#32, 0x3f72a07c#32),
  (0x3ea693df#32, 0x3f7291f9#32),
  (0x3eb4d76f#32, 0x3f70325e#32),
  (0x3ebceaaf#32, 0x3f6ec532#32),
  (0x3ec223b8#32, 0x3f6dd0e8#32),
  (0x3ec4e786#32, 0x3f6d4d06#32),
  (0x3ec5fd61#32, 0x3f6d18c3#32),
  (0x3ec84635#32, 0x3f6ca9e2#32),
  (0x3ec9e2cd#32, 0x3f6c5aee#32),
  (0x3ed47f19#32, 0x3f6a4436#32),
  (0x3ed7e97b#32, 0x3f699299#32),
  (0x3edafbb8#32, 0x3f68f09c#32),
  (0x3edd96df#32, 0x3f68657a#32),
  (0x3eddc428#32, 0x3f685bfb#32),
  (0x3ede99c3#32, 0x3f682f13#32),
  (0x3ee1383a#32, 0x3f67a118#32),
  (0x3ee38ac7#32, 0x3f6721e6#32),
  (0x3ee6b409#32, 0x3f6672cf#32),
  (0x3eeab081#32, 0x3f6592d0#32),
  (0x3eeff741#32, 0x3f6464d9#32),
  (0x3ef63405#32, 0x3f62f7e2#32),
  (0x3efec12e#32, 0x3f60f582#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 305 0 L0 p0 = true := by decide

theorem cov0 : coverOk 125 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 305 1 L1 p1 = true := by decide

theorem cov1 : coverOk 125 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 305 2 L2 p2 = true := by decide

theorem cov2 : coverOk 125 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 305 3 L3 p3 = true := by decide

theorem cov3 : coverOk 125 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB305
