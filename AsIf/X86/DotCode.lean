import AsIf.X86.DotDecode

namespace AsIf.X86.Dot

/-- Literal bytes in increasing address order, grouped for readability.
These boundaries are discarded before instruction decoding. -/
private def chunk (v : Nat) : Nat → Code
  | 0 => []
  | n+1 => BitVec.ofNat 8 (v / 256^n) :: chunk v n

private def hex (n : Nat) (xs : List Nat) := xs.flatMap (fun x => chunk x n)

def bytes : Code :=
  hex 4 [0x488d0c57, 0x4c8d0451, 0x4d8d0c50, 0x4c8d1456] ++ [0x31, 0xc0] ++
  hex 6 [0x62f17c4857c0, 0x62f1744857c9, 0x62f16c4857d2, 0x62f1644857db,
         0x62f15c4857e4, 0x62f1544857ed, 0x62f14c4857f6, 0x62f1444857ff,
         0x62513c4857c0, 0x6251344857c9, 0x62512c4857d2, 0x6251244857db,
         0x62511c4857e4, 0x6251144857ed, 0x62510c4857f6, 0x6251044857ff] ++
  hex 7 [0x62e17c48100406, 0x62c17c48100c02, 0x62e17c48101407,
         0x62e17c48101c01, 0x62c17c48102400, 0x62c17c48102c01] ++
  hex 6 [0x62b26e4052c0, 0x62b2664052c8, 0x62b25e4052d0, 0x62b2564052d8,
         0x62b26e4052e1, 0x62b2664052e9, 0x62b25e4052f1, 0x62b2564052f9] ++
  hex 8 [0x62e17c4810440601, 0x62c17c48104c0201, 0x62e17c4810540701,
         0x62e17c48105c0101, 0x62c17c4810640001, 0x62c17c48106c0101] ++
  hex 6 [0x62326e4052c0, 0x6232664052c8, 0x62325e4052d0, 0x6232564052d8,
         0x62326e4052e1, 0x6232664052e9, 0x62325e4052f1, 0x6232564052f9,
         0x480580000000] ++ hex 4 [0x4883ea40] ++ hex 6 [0x0f8536ffffff] ++
  hex 20 [0x62e37d4823c44462e37d4823ccee62b17c1058c1,
          0x62e3754823c54462e3754823cdee62b17c1058c9,
          0x62e36d4823c64462e36d4823ceee62b17c1058d1,
          0x62e3654823c74462e3654823cfee62b17c1058d9,
          0x62c33d4823c44462c33d4823ccee62317c1058c1,
          0x62c3354823c54462c3354823cdee62317c1058c9,
          0x62c32d4823c64462c32d4823ceee62317c1058d1,
          0x62c3254823c74462c3254823cfee62317c1058d9,
          0x62c37d4823c08862c37d4823c8dd62b17c1058c1,
          0x62c3754823c18862c3754823c9dd62b17c1058c9,
          0x62c36d4823c28862c36d4823cadd62b17c1058d1,
          0x62c3654823c38862c3654823cbdd62b17c1058d9,
          0x62e17c48c6c14462e17c48c6c9ee62b17c1058c1,
          0x62e16c48c6c34462e16c48c6cbee62b17c1058d1,
          0x62e17c48c6c28862e17c48c6cadd62b17c1058c1] ++
  hex 7 [0x62f37d481bc101] ++
  hex 6 [0x62f17c185ac0, 0x62f17c185ac9, 0x62f16c4857d2,
         0x62f1fd1858c2, 0x62f1fd1858c1, 0x62f1fd185ac0] ++ [0xc3]

def setup : List Op :=
  [.lea rcx rdi, .lea 8 rcx, .lea 9 8, .lea 10 rsi, .clear] ++
  (List.range 16).map Op.zero

def half (d i : Nat) : List Op :=
  [.load 16 rsi d, .load 17 10 d, .load 18 rdi d, .load 19 rcx d,
   .load 20 8 d, .load 21 9 d,
   .dot i 18 16, .dot (i+1) 19 16, .dot (i+2) 20 16, .dot (i+3) 21 16,
   .dot (i+4) 18 17, .dot (i+5) 19 17, .dot (i+6) 20 17, .dot (i+7) 21 17]

def body : List Op := half 0 0 ++ half 64 8 ++ [.advance 128, .sub 64]

def stage (shuffle : Nat → Nat → Nat → Nat → Op) (lo hi i j : Nat) : List Op :=
  [shuffle 16 i j lo, shuffle 17 i j hi, .plus i 16 17]

def tree : List Op :=
  let a := stage .shuf4 0x44 0xee
  let b := stage .shuf4 0x88 0xdd
  let c := stage .shuf 0x44 0xee
  let d := stage .shuf 0x88 0xdd
  a 0 4 ++ a 1 5 ++ a 2 6 ++ a 3 7 ++ a 8 12 ++ a 9 13 ++ a 10 14 ++ a 11 15 ++
  b 0 8 ++ b 1 9 ++ b 2 10 ++ b 3 11 ++ c 0 1 ++ c 2 3 ++ d 0 2

def merge : List Op :=
  [.extract 1 0 1, .widen 0 0, .widen 1 1, .zero 2,
   .plusD 0 0 2, .plusD 0 0 1, .narrow 0 0]

theorem entry : decodeAt bytes 0 = some (setup ++ body, .jnz 0x72 0x13c) := by decide +kernel
theorem again : decodeAt bytes 0x72 = some (body, .jnz 0x72 0x13c) := by decide +kernel
theorem last : decodeAt bytes 0x13c = some (tree ++ merge, .ret) := by decide +kernel

end AsIf.X86.Dot
