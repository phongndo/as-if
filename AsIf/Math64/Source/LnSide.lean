import AsIf.Math64.C
import AsIf.Math64.Source.Limbs

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/ln_side.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def ASIF_M64_LN : List (List W64) := [[0x0000000000000000#64, 0x0000000000000000#64,
  0x0000000000000000#64, 0x0000000000000000#64, 0x0000000000000000#64], [0x8a38a3ffec979e9d#64,
  0xdf6c758fe3673dcd#64, 0xaefae14cddf35ad1#64, 0x3e3f04f1ef229fae#64, 0x07e0a6c39e0cc013#64],
  [0x6172da6bde861006#64, 0x71851f0a96f69849#64, 0xd3474d3375b52596#64, 0xbe64b8b775997898#64,
  0x0f85186008b15330#64], [0x284ac3feba4a6521#64, 0x812f38a034b59afd#64, 0x50c1ef65087fdf23#64,
  0xe499b9ed19b640ce#64, 0x16f0d28ae56b4b9b#64], [0x9e05a342cfca2ad7#64, 0xdd0897c1ff917c95#64,
  0xb94ebc4017f6f957#64, 0xea87ffe1fe9e155d#64, 0x1e27076e2af2e5e9#64], [0xbdef2e4cc81786ff#64,
  0x3603f226de50d341#64, 0xfbc9070f7e29fbad#64, 0x0bb8e203edf4d109#64, 0x252aa5f03fea4698#64],
  [0xedbafdfd023311f9#64, 0xc0acfed6d928291d#64, 0xd55c7355fdf3e631#64, 0xe7c4140e424775fc#64,
  0x2bfe60e14f27a790#64], [0x9ba61844978b7d19#64, 0x13daa19ed7f0a39d#64, 0xa0bed3cf71766947#64,
  0x8260ea71712cec4c#64, 0x32a4b539e8ad68ec#64], [0xa192a8fd7cdd3baa#64, 0x70f133f564bfc746#64,
  0xc765ea7411adc1b1#64, 0x4bb03de5ff734495#64, 0x391fef8f35344358#64], [0xe9c83e0f6589e221#64,
  0x165f74d56916ddaa#64, 0x40584455b22c817b#64, 0xaa8cd86f29a59412#64, 0x3f7230dabc7c551a#64],
  [0x499727b2dc48152f#64, 0xc3c8dc3995940f17#64, 0x067d04a43c19f534#64, 0x731f55c41b8b823f#64,
  0x459d72aeae98380e#64], [0xf5fc616e20cd5936#64, 0x4cf267553164478e#64, 0x77ad6fb226f15213#64,
  0xb3246a14206cf37b#64, 0x4ba38aeb8474c270#64], [0xaf120d6ebba85f7d#64, 0xb5eeb55ca973fc98#64,
  0x72cd24c00b44393c#64, 0x2decdeccf1cd1057#64, 0x51862f08717b09f4#64], [0x3f984c404ca76681#64,
  0x4df9cbb7645143dc#64, 0x80b4a6b429a4bb09#64, 0x36383dc7fe1159f3#64, 0x5746f6fd60272942#64],
  [0x505d2dc14ac65d2a#64, 0xbc92784d23446f02#64, 0xdde10dcea59757bb#64, 0x89314feb4fbde5aa#64,
  0x5ce75fdaef401a73#64], [0x2fbbd96820267cbf#64, 0x501f739cc6f53831#64, 0xc63281b40515a31f#64,
  0x9c620440f055b3ff#64, 0x6268ce1b05096ad6#64], [0xc2df0cb19edaebb7#64, 0xb38ad78ec59e3b60#64,
  0x7d20ffb34547d7c2#64, 0xda35d9bd01488606#64, 0x67cc8fb2fe612fca#64], [0xf528ac22e8c5ff87#64,
  0xaa8920b12b96a198#64, 0x53ab4d08603cf111#64, 0xfbb6aba63878ef20#64, 0x6d13ddef323d8a32#64],
  [0x432551faf9ba7754#64, 0xe1e267eac97f8e8d#64, 0x8ecbd4e8235b8362#64, 0x97607bcbfee6892b#64,
  0x723fdf1e6a6886b0#64], [0x2451e71d7d60fbbe#64, 0x250ff6995c94d3aa#64, 0x50684ce6bafcfd59#64,
  0x989a927476e1fe9f#64, 0x7751a813071282fb#64], [0xc07f81b3669c3df9#64, 0xea5ce16b9dfd6268#64,
  0x649117429ec747b1#64, 0x720ec44c73d75cf5#64, 0x7c4a3d7ebc1bb2cd#64], [0x0ba664483605037f#64,
  0xa25591cfd7258b51#64, 0x4b8b8c4c34ebb89e#64, 0xe34aebf73ffe346e#64, 0x812a952d2e87f634#64],
  [0x60e4aff46ea5168f#64, 0x90936f50c52fb7f6#64, 0x366fbbf35d3ed11a#64, 0xc4bdd99effe69b64#64,
  0x85f39721295415b4#64], [0x50a4b66c38859b27#64, 0x26dfe9520e33c3df#64, 0x3a330f341cf1faee#64,
  0x799d1cb2f14054ed#64, 0x8aa61e97a6af4d4c#64], [0x6e709121ab58d60f#64, 0x9a4b1c065ba0cde2#64,
  0xca4f4817696ad39f#64, 0x62cd2f9f1e35f2e7#64, 0x8f42faf3820681ef#64], [0xb09a0aaea10dfdb1#64,
  0x7437d6659ec6647e#64, 0x527d7309433bbdf4#64, 0xc1f9edcb438ffc03#64, 0x93caf0944d88d75b#64],
  [0xd3bc93b7e748ff9a#64, 0x4042089c636df445#64, 0x0b7013338119ba91#64, 0xac850fab36cdee18#64,
  0x983eb99a7885f0fd#64], [0xbc176f0ab57fe9db#64, 0x41e7a8452170e2c2#64, 0x1717c9e700413260#64,
  0x221301b6f8c38f62#64, 0x9c9f069ab150cd4e#64], [0x6471b5af1bb82762#64, 0x247c0b842a5e02a7#64,
  0x4486ea2756f59974#64, 0x25e617a300bbca9c#64, 0xa0ec7f4233957323#64], [0x23bd3235db555408#64,
  0x5bf1a66c84ebc206#64, 0x6f7191d8af47e744#64, 0x3dfa3d3761b6316e#64, 0xa527c2ed81f5d811#64],
  [0xca138ee03e381ca3#64, 0xa388b63329d4eb53#64, 0xd0920f6a4c39b31e#64, 0xbe4578ad97aea7be#64,
  0xa9516932de2d5773#64], [0x0c7634647b2300e7#64, 0x7753b3c85b324a78#64, 0x839e04578161ccf7#64,
  0x4d552f811cd40845#64, 0xad6a0261acf967d9#64], [0xe7b876206debac98#64, 0x8a0d175b8baafa2b#64,
  0x40f343267298b62d#64, 0xc9e3b39803f2f6af#64, 0xb17217f7d1cf79ab#64]]

def asif_m64_two_atanh (r : List W64) (a : W64) (b : W64) (terms : Nat) (n : Nat) : List W64 :=
  let f : Nat := (n - 2)
  let t : List W64 := (limbs n)
  let w : List W64 := (limbs n)
  let u : List W64 := (limbs n)
  let p : List W64 := (limbs (2 * f))
  let t := setNth t f (2#64 * a)
  let (_, t) := (asif_m64_div_limb t n b)
  let w := setNth w f a
  let (_, w) := (asif_m64_div_limb w n b)
  let (_, w) := (asif_m64_mul_limb w n a)
  let (_, w) := (asif_m64_div_limb w n b)
  let (u, r, p, t) := loop (fun k (u, r, p, t) =>
      let j : Nat := k
      let u := (asif_m64_copy u t n)
      let u := (divSize u n ((2 * j) + 1))
      let (_, r) := (asif_m64_add r u n)
      let p := (asif_m64_mul p t w f)
      let t := loop (fun k t =>
          let i : Nat := k
          let t := setNth t i (nth p (i + f))
          t
        ) f t
      (u, r, p, t)
    ) terms (u, r, p, t)
  r

def asif_m64_ln_ratio (r : List W64) (c : W64) (n : Nat) : List W64 :=
  let r :=
    cond (n == 7)
      (let r := loop (fun k r =>
          let i : Nat := k
          let r := setNth r i (nth (get ASIF_M64_LN (c - 32#64)) i)
          r
        ) 5 r
      r)
      (let r := (asif_m64_two_atanh r (c - 32#64) (c + 32#64) (21 * (n - 2)) n)
      r)
  r

def asif_m64_ln_mantissa (r : List W64) (m : W64) (n : Nat) : List W64 :=
  let c : W64 := (m >>> 52)
  let r := (asif_m64_ln_ratio r c n)
  let r := (asif_m64_two_atanh r ((m <<< 5) - (c <<< 57)) ((m <<< 5) + (c <<< 57)) (((16 * (n - 2)) / 3) + 1) n)
  r

def asif_m64_ln_term (pos : List W64) (neg : List W64) (v : List W64) (c : W64) (d : W64) (s : W) (minus : W) (n : Nat) : List W64 × List W64 :=
  let u : List W64 := (limbs n)
  let u := (asif_m64_copy u v n)
  let (_, u) := (asif_m64_mul_limb u n c)
  let (_, u) := (asif_m64_mul_limb u n d)
  let u := (asif_m64_shr u n s)
  let (neg, pos) :=
    cond (minus != 0#32)
      (let (_, neg) := (asif_m64_add neg u n)
      (neg, pos))
      (let (_, pos) := (asif_m64_add pos u n)
      (neg, pos))
  (pos, neg)

def asif_m64_ln_abs (e : W) : W64 :=
  let u : W := e
  (BitVec.setWidth 64 (cond (BitVec.slt e 0#32) (0#32 - u) u))

def asif_m64_ln_try (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) (n : Nat) : W64 :=
  let pos : List W64 := (limbs n)
  let neg : List W64 := (limbs n)
  let two : List W64 := (limbs n)
  let b : List W64 := (limbs n)
  let z : List W64 := (limbs n)
  let two := (asif_m64_ln_ratio two 64#64 n)
  let z := (asif_m64_ln_mantissa z mz n)
  let (pos, neg) := (asif_m64_ln_term pos neg z 1#64 1#64 0#32 1#32 n)
  let (pos, neg) := (asif_m64_ln_term pos neg two (asif_m64_ln_abs ez) 1#64 0#32 (cond (BitVec.sle 0#32 ez) 1#32 0#32) n)
  let (b, pos, neg) :=
    cond (mb == 0#64)
      (let b := setNth b (n - 2) 1#64
      let (pos, neg) := (asif_m64_ln_term pos neg b 1#64 y s minus n)
      (b, pos, neg))
      (let b := (asif_m64_ln_mantissa b mb n)
      let (pos, neg) := (asif_m64_ln_term pos neg b 1#64 y s minus n)
      let (pos, neg) := (asif_m64_ln_term pos neg two (asif_m64_ln_abs eb) y s (cond (BitVec.slt eb 0#32) (cond (minus == 0#32) 1#32 0#32) minus) n)
      (b, pos, neg))
  let (r1, pos) := (asif_m64_sub pos neg n)
  let below : W64 := r1
  let same : W64 := (0#64 - below)
  let high : W64 := 0#64
  let high := loop (fun k high =>
      let i : Nat := ((n / 3) + k)
      let high := (high ||| ((nth pos i) ^^^ same))
      high
    ) (n - (n / 3)) high
  (cond (high == 0#64) 0#64 (1#64 + below))

def asif_m64_ln_side (fuel : Nat) (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) : Option (W) :=
  searchM (fun (n : Nat) =>
      let side : W64 := (asif_m64_ln_try minus y s mb eb mz ez n)
      cond (side != 0#64)
          (some (some (bit (side == 1#64))))
        <|
      some none
    ) (fun (n : Nat) =>
      let n := (2 * n)
      n
    ) fuel 7

end AsIf.Math64
