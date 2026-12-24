import AsIf.Math64.Source.LnSide
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Limbs

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_ln_ratio_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : tensor<i32>
  %1 = stablehlo.constant dense<1> : tensor<i32>
  %2 = stablehlo.constant dense<5> : tensor<i32>
  %3 = stablehlo.constant dense<0> : !w
  %4:9 = stablehlo.while(%s4_0 = %0, %s4_1 = %3, %s4_2 = %arg0, %s4_3 = %arg1, %s4_4 = %arg2, %s4_5 = %arg3, %s4_6 = %arg4, %s4_7 = %arg5, %s4_8 = %arg6) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  cond {
    %5 = stablehlo.compare LT, %s4_0, %2, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %5 : tensor<i1>
  } do {
    %6 = stablehlo.constant dense<32> : !d
    %7 = stablehlo.subtract %arg7, %6 : !d
    %8 = stablehlo.convert %s4_1 : (!w) -> !d
    %9 = stablehlo.constant dense<5> : !d
    %10 = stablehlo.multiply %7, %9 : !d
    %11 = stablehlo.add %10, %8 : !d
    %12 = stablehlo.constant dense<[0, 0, 0, 0, 0, 0x8a38a3ffec979e9d, 0xdf6c758fe3673dcd, 0xaefae14cddf35ad1, 0x3e3f04f1ef229fae, 0x7e0a6c39e0cc013, 0x6172da6bde861006, 0x71851f0a96f69849, 0xd3474d3375b52596, 0xbe64b8b775997898, 0xf85186008b15330, 0x284ac3feba4a6521, 0x812f38a034b59afd, 0x50c1ef65087fdf23, 0xe499b9ed19b640ce, 0x16f0d28ae56b4b9b, 0x9e05a342cfca2ad7, 0xdd0897c1ff917c95, 0xb94ebc4017f6f957, 0xea87ffe1fe9e155d, 0x1e27076e2af2e5e9, 0xbdef2e4cc81786ff, 0x3603f226de50d341, 0xfbc9070f7e29fbad, 0xbb8e203edf4d109, 0x252aa5f03fea4698, 0xedbafdfd023311f9, 0xc0acfed6d928291d, 0xd55c7355fdf3e631, 0xe7c4140e424775fc, 0x2bfe60e14f27a790, 0x9ba61844978b7d19, 0x13daa19ed7f0a39d, 0xa0bed3cf71766947, 0x8260ea71712cec4c, 0x32a4b539e8ad68ec, 0xa192a8fd7cdd3baa, 0x70f133f564bfc746, 0xc765ea7411adc1b1, 0x4bb03de5ff734495, 0x391fef8f35344358, 0xe9c83e0f6589e221, 0x165f74d56916ddaa, 0x40584455b22c817b, 0xaa8cd86f29a59412, 0x3f7230dabc7c551a, 0x499727b2dc48152f, 0xc3c8dc3995940f17, 0x67d04a43c19f534, 0x731f55c41b8b823f, 0x459d72aeae98380e, 0xf5fc616e20cd5936, 0x4cf267553164478e, 0x77ad6fb226f15213, 0xb3246a14206cf37b, 0x4ba38aeb8474c270, 0xaf120d6ebba85f7d, 0xb5eeb55ca973fc98, 0x72cd24c00b44393c, 0x2decdeccf1cd1057, 0x51862f08717b09f4, 0x3f984c404ca76681, 0x4df9cbb7645143dc, 0x80b4a6b429a4bb09, 0x36383dc7fe1159f3, 0x5746f6fd60272942, 0x505d2dc14ac65d2a, 0xbc92784d23446f02, 0xdde10dcea59757bb, 0x89314feb4fbde5aa, 0x5ce75fdaef401a73, 0x2fbbd96820267cbf, 0x501f739cc6f53831, 0xc63281b40515a31f, 0x9c620440f055b3ff, 0x6268ce1b05096ad6, 0xc2df0cb19edaebb7, 0xb38ad78ec59e3b60, 0x7d20ffb34547d7c2, 0xda35d9bd01488606, 0x67cc8fb2fe612fca, 0xf528ac22e8c5ff87, 0xaa8920b12b96a198, 0x53ab4d08603cf111, 0xfbb6aba63878ef20, 0x6d13ddef323d8a32, 0x432551faf9ba7754, 0xe1e267eac97f8e8d, 0x8ecbd4e8235b8362, 0x97607bcbfee6892b, 0x723fdf1e6a6886b0, 0x2451e71d7d60fbbe, 0x250ff6995c94d3aa, 0x50684ce6bafcfd59, 0x989a927476e1fe9f, 0x7751a813071282fb, 0xc07f81b3669c3df9, 0xea5ce16b9dfd6268, 0x649117429ec747b1, 0x720ec44c73d75cf5, 0x7c4a3d7ebc1bb2cd, 0xba664483605037f, 0xa25591cfd7258b51, 0x4b8b8c4c34ebb89e, 0xe34aebf73ffe346e, 0x812a952d2e87f634, 0x60e4aff46ea5168f, 0x90936f50c52fb7f6, 0x366fbbf35d3ed11a, 0xc4bdd99effe69b64, 0x85f39721295415b4, 0x50a4b66c38859b27, 0x26dfe9520e33c3df, 0x3a330f341cf1faee, 0x799d1cb2f14054ed, 0x8aa61e97a6af4d4c, 0x6e709121ab58d60f, 0x9a4b1c065ba0cde2, 0xca4f4817696ad39f, 0x62cd2f9f1e35f2e7, 0x8f42faf3820681ef, 0xb09a0aaea10dfdb1, 0x7437d6659ec6647e, 0x527d7309433bbdf4, 0xc1f9edcb438ffc03, 0x93caf0944d88d75b, 0xd3bc93b7e748ff9a, 0x4042089c636df445, 0xb7013338119ba91, 0xac850fab36cdee18, 0x983eb99a7885f0fd, 0xbc176f0ab57fe9db, 0x41e7a8452170e2c2, 0x1717c9e700413260, 0x221301b6f8c38f62, 0x9c9f069ab150cd4e, 0x6471b5af1bb82762, 0x247c0b842a5e02a7, 0x4486ea2756f59974, 0x25e617a300bbca9c, 0xa0ec7f4233957323, 0x23bd3235db555408, 0x5bf1a66c84ebc206, 0x6f7191d8af47e744, 0x3dfa3d3761b6316e, 0xa527c2ed81f5d811, 0xca138ee03e381ca3, 0xa388b63329d4eb53, 0xd0920f6a4c39b31e, 0xbe4578ad97aea7be, 0xa9516932de2d5773, 0xc7634647b2300e7, 0x7753b3c85b324a78, 0x839e04578161ccf7, 0x4d552f811cd40845, 0xad6a0261acf967d9, 0xe7b876206debac98, 0x8a0d175b8baafa2b, 0x40f343267298b62d, 0xc9e3b39803f2f6af, 0xb17217f7d1cf79ab]> : tensor<165xui64>
    %13 = stablehlo.reshape %11 : (!d) -> !d1
    %14 = "stablehlo.gather"(%12, %13) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<165xui64>, !d1) -> !d
    %15 = stablehlo.constant dense<33> : !d
    %16 = stablehlo.compare LT, %7, %15, UNSIGNED : (!d, !d) -> !b
    %17 = stablehlo.compare LT, %8, %9, UNSIGNED : (!d, !d) -> !b
    %18 = stablehlo.and %16, %17 : !b
    %19 = stablehlo.constant dense<0> : !d
    %20 = stablehlo.select %18, %14, %19 : !b, !d
    %21 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %22 = stablehlo.select %21, %20, %s4_2 : !b, !d
    %23 = stablehlo.constant dense<1> : !w
    %24 = stablehlo.compare EQ, %s4_1, %23, UNSIGNED : (!w, !w) -> !b
    %25 = stablehlo.select %24, %20, %s4_3 : !b, !d
    %26 = stablehlo.constant dense<2> : !w
    %27 = stablehlo.compare EQ, %s4_1, %26, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %20, %s4_4 : !b, !d
    %29 = stablehlo.constant dense<3> : !w
    %30 = stablehlo.compare EQ, %s4_1, %29, UNSIGNED : (!w, !w) -> !b
    %31 = stablehlo.select %30, %20, %s4_5 : !b, !d
    %32 = stablehlo.constant dense<4> : !w
    %33 = stablehlo.compare EQ, %s4_1, %32, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %20, %s4_6 : !b, !d
    %35 = stablehlo.constant dense<5> : !w
    %36 = stablehlo.compare EQ, %s4_1, %35, UNSIGNED : (!w, !w) -> !b
    %37 = stablehlo.select %36, %20, %s4_7 : !b, !d
    %38 = stablehlo.constant dense<6> : !w
    %39 = stablehlo.compare EQ, %s4_1, %38, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %20, %s4_8 : !b, !d
    %41 = stablehlo.add %s4_0, %1 : tensor<i32>
    %42 = stablehlo.add %s4_1, %23 : !w
    stablehlo.return %41, %42, %22, %25, %28, %31, %34, %37, %40 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  }
  return %4#2, %4#3, %4#4, %4#5, %4#6, %4#7, %4#8 : !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_two_atanh_27_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<2> : !d
  %2 = stablehlo.multiply %1, %arg7 : !d
  %3:8 = func.call @asif_m64_div_limb_7(%0, %0, %0, %0, %0, %2, %0, %arg8) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %4:8 = func.call @asif_m64_div_limb_7(%0, %0, %0, %0, %0, %arg7, %0, %arg8) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %5:8 = func.call @asif_m64_mul_limb_7(%4#1, %4#2, %4#3, %4#4, %4#5, %4#6, %4#7, %arg7) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %6:8 = func.call @asif_m64_div_limb_7(%5#1, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %arg8) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %7 = stablehlo.constant dense<0> : tensor<i32>
  %8 = stablehlo.constant dense<1> : tensor<i32>
  %9 = stablehlo.constant dense<27> : tensor<i32>
  %10 = stablehlo.constant dense<0> : !w
  %11:33 = stablehlo.while(%s11_0 = %7, %s11_1 = %10, %s11_2 = %0, %s11_3 = %0, %s11_4 = %0, %s11_5 = %0, %s11_6 = %0, %s11_7 = %0, %s11_8 = %0, %s11_9 = %arg0, %s11_10 = %arg1, %s11_11 = %arg2, %s11_12 = %arg3, %s11_13 = %arg4, %s11_14 = %arg5, %s11_15 = %arg6, %s11_16 = %0, %s11_17 = %0, %s11_18 = %0, %s11_19 = %0, %s11_20 = %0, %s11_21 = %0, %s11_22 = %0, %s11_23 = %0, %s11_24 = %0, %s11_25 = %0, %s11_26 = %3#1, %s11_27 = %3#2, %s11_28 = %3#3, %s11_29 = %3#4, %s11_30 = %3#5, %s11_31 = %3#6, %s11_32 = %3#7) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %12 = stablehlo.compare LT, %s11_0, %9, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %12 : tensor<i1>
  } do {
    %13:7 = func.call @asif_m64_copy_7(%s11_2, %s11_3, %s11_4, %s11_5, %s11_6, %s11_7, %s11_8, %s11_26, %s11_27, %s11_28, %s11_29, %s11_30, %s11_31, %s11_32) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
    %14 = stablehlo.constant dense<2> : !w
    %15 = stablehlo.multiply %14, %s11_1 : !w
    %16 = stablehlo.constant dense<1> : !w
    %17 = stablehlo.add %15, %16 : !w
    %18 = stablehlo.convert %17 : (!w) -> !d
    %19:8 = func.call @asif_m64_div_limb_7(%13#0, %13#1, %13#2, %13#3, %13#4, %13#5, %13#6, %18) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
    %20:8 = func.call @asif_m64_add_7(%s11_9, %s11_10, %s11_11, %s11_12, %s11_13, %s11_14, %s11_15, %19#1, %19#2, %19#3, %19#4, %19#5, %19#6, %19#7) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
    %21:10 = func.call @asif_m64_mul_5(%s11_16, %s11_17, %s11_18, %s11_19, %s11_20, %s11_21, %s11_22, %s11_23, %s11_24, %s11_25, %s11_26, %s11_27, %s11_28, %s11_29, %s11_30, %s11_31, %s11_32, %6#1, %6#2, %6#3, %6#4, %6#5, %6#6, %6#7) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
    %22 = stablehlo.constant dense<5> : tensor<i32>
    %23:9 = stablehlo.while(%s23_0 = %7, %s23_1 = %10, %s23_2 = %s11_26, %s23_3 = %s11_27, %s23_4 = %s11_28, %s23_5 = %s11_29, %s23_6 = %s11_30, %s23_7 = %s11_31, %s23_8 = %s11_32) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
    cond {
      %24 = stablehlo.compare LT, %s23_0, %22, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
      stablehlo.return %24 : tensor<i1>
    } do {
      %25 = stablehlo.constant dense<5> : !w
      %26 = stablehlo.add %s23_1, %25 : !w
      %27 = stablehlo.compare EQ, %26, %10, UNSIGNED : (!w, !w) -> !b
      %28 = stablehlo.select %27, %21#0, %0 : !b, !d
      %29 = stablehlo.compare EQ, %26, %16, UNSIGNED : (!w, !w) -> !b
      %30 = stablehlo.select %29, %21#1, %28 : !b, !d
      %31 = stablehlo.compare EQ, %26, %14, UNSIGNED : (!w, !w) -> !b
      %32 = stablehlo.select %31, %21#2, %30 : !b, !d
      %33 = stablehlo.constant dense<3> : !w
      %34 = stablehlo.compare EQ, %26, %33, UNSIGNED : (!w, !w) -> !b
      %35 = stablehlo.select %34, %21#3, %32 : !b, !d
      %36 = stablehlo.constant dense<4> : !w
      %37 = stablehlo.compare EQ, %26, %36, UNSIGNED : (!w, !w) -> !b
      %38 = stablehlo.select %37, %21#4, %35 : !b, !d
      %39 = stablehlo.compare EQ, %26, %25, UNSIGNED : (!w, !w) -> !b
      %40 = stablehlo.select %39, %21#5, %38 : !b, !d
      %41 = stablehlo.constant dense<6> : !w
      %42 = stablehlo.compare EQ, %26, %41, UNSIGNED : (!w, !w) -> !b
      %43 = stablehlo.select %42, %21#6, %40 : !b, !d
      %44 = stablehlo.constant dense<7> : !w
      %45 = stablehlo.compare EQ, %26, %44, UNSIGNED : (!w, !w) -> !b
      %46 = stablehlo.select %45, %21#7, %43 : !b, !d
      %47 = stablehlo.constant dense<8> : !w
      %48 = stablehlo.compare EQ, %26, %47, UNSIGNED : (!w, !w) -> !b
      %49 = stablehlo.select %48, %21#8, %46 : !b, !d
      %50 = stablehlo.constant dense<9> : !w
      %51 = stablehlo.compare EQ, %26, %50, UNSIGNED : (!w, !w) -> !b
      %52 = stablehlo.select %51, %21#9, %49 : !b, !d
      %53 = stablehlo.compare EQ, %s23_1, %10, UNSIGNED : (!w, !w) -> !b
      %54 = stablehlo.select %53, %52, %s23_2 : !b, !d
      %55 = stablehlo.compare EQ, %s23_1, %16, UNSIGNED : (!w, !w) -> !b
      %56 = stablehlo.select %55, %52, %s23_3 : !b, !d
      %57 = stablehlo.compare EQ, %s23_1, %14, UNSIGNED : (!w, !w) -> !b
      %58 = stablehlo.select %57, %52, %s23_4 : !b, !d
      %59 = stablehlo.compare EQ, %s23_1, %33, UNSIGNED : (!w, !w) -> !b
      %60 = stablehlo.select %59, %52, %s23_5 : !b, !d
      %61 = stablehlo.compare EQ, %s23_1, %36, UNSIGNED : (!w, !w) -> !b
      %62 = stablehlo.select %61, %52, %s23_6 : !b, !d
      %63 = stablehlo.compare EQ, %s23_1, %25, UNSIGNED : (!w, !w) -> !b
      %64 = stablehlo.select %63, %52, %s23_7 : !b, !d
      %65 = stablehlo.compare EQ, %s23_1, %41, UNSIGNED : (!w, !w) -> !b
      %66 = stablehlo.select %65, %52, %s23_8 : !b, !d
      %67 = stablehlo.add %s23_0, %8 : tensor<i32>
      %68 = stablehlo.add %s23_1, %16 : !w
      stablehlo.return %67, %68, %54, %56, %58, %60, %62, %64, %66 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
    }
    %69 = stablehlo.add %s11_0, %8 : tensor<i32>
    %70 = stablehlo.add %s11_1, %16 : !w
    stablehlo.return %69, %70, %19#1, %19#2, %19#3, %19#4, %19#5, %19#6, %19#7, %20#1, %20#2, %20#3, %20#4, %20#5, %20#6, %20#7, %21#0, %21#1, %21#2, %21#3, %21#4, %21#5, %21#6, %21#7, %21#8, %21#9, %23#2, %23#3, %23#4, %23#5, %23#6, %23#7, %23#8 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %11#9, %11#10, %11#11, %11#12, %11#13, %11#14, %11#15 : !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_ln_mantissa_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg7, %0 : !d
  %2:7 = func.call @asif_m64_ln_ratio_7(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6, %1) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %3 = stablehlo.constant dense<5> : !d
  %4 = stablehlo.shift_left %arg7, %3 : !d
  %5 = stablehlo.constant dense<57> : !d
  %6 = stablehlo.shift_left %1, %5 : !d
  %7 = stablehlo.subtract %4, %6 : !d
  %8 = stablehlo.shift_left %arg7, %3 : !d
  %9 = stablehlo.shift_left %1, %5 : !d
  %10 = stablehlo.add %8, %9 : !d
  %11:7 = func.call @asif_m64_two_atanh_27_7(%2#0, %2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %7, %10) : (!d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  return %11#0, %11#1, %11#2, %11#3, %11#4, %11#5, %11#6 : !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_ln_term_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d, %arg14: !d, %arg15: !d, %arg16: !d, %arg17: !d, %arg18: !d, %arg19: !d, %arg20: !d, %arg21: !d, %arg22: !d, %arg23: !w, %arg24: !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1:7 = func.call @asif_m64_copy_7(%0, %0, %0, %0, %0, %0, %0, %arg14, %arg15, %arg16, %arg17, %arg18, %arg19, %arg20) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %2:8 = func.call @asif_m64_mul_limb_7(%1#0, %1#1, %1#2, %1#3, %1#4, %1#5, %1#6, %arg21) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %3:8 = func.call @asif_m64_mul_limb_7(%2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %2#7, %arg22) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %4:7 = func.call @asif_m64_shr_7(%3#1, %3#2, %3#3, %3#4, %3#5, %3#6, %3#7, %arg23) : (!d, !d, !d, !d, !d, !d, !d, !w) -> (!d, !d, !d, !d, !d, !d, !d)
  %5 = stablehlo.constant dense<0> : !w
  %6 = stablehlo.compare NE, %arg24, %5, UNSIGNED : (!w, !w) -> !b
  %7:8 = func.call @asif_m64_add_7(%arg7, %arg8, %arg9, %arg10, %arg11, %arg12, %arg13, %4#0, %4#1, %4#2, %4#3, %4#4, %4#5, %4#6) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %8:8 = func.call @asif_m64_add_7(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6, %4#0, %4#1, %4#2, %4#3, %4#4, %4#5, %4#6) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %9 = stablehlo.select %6, %7#1, %arg7 : !b, !d
  %10 = stablehlo.select %6, %7#2, %arg8 : !b, !d
  %11 = stablehlo.select %6, %7#3, %arg9 : !b, !d
  %12 = stablehlo.select %6, %7#4, %arg10 : !b, !d
  %13 = stablehlo.select %6, %7#5, %arg11 : !b, !d
  %14 = stablehlo.select %6, %7#6, %arg12 : !b, !d
  %15 = stablehlo.select %6, %7#7, %arg13 : !b, !d
  %16 = stablehlo.select %6, %arg0, %8#1 : !b, !d
  %17 = stablehlo.select %6, %arg1, %8#2 : !b, !d
  %18 = stablehlo.select %6, %arg2, %8#3 : !b, !d
  %19 = stablehlo.select %6, %arg3, %8#4 : !b, !d
  %20 = stablehlo.select %6, %arg4, %8#5 : !b, !d
  %21 = stablehlo.select %6, %arg5, %8#6 : !b, !d
  %22 = stablehlo.select %6, %arg6, %8#7 : !b, !d
  return %16, %17, %18, %19, %20, %21, %22, %9, %10, %11, %12, %13, %14, %15 : !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_ln_abs(%arg0: !w) -> !d {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.bitcast_convert %arg0 : (!w) -> !s
  %2 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %3 = stablehlo.compare LT, %1, %2, SIGNED : (!s, !s) -> !b
  %4 = stablehlo.subtract %0, %arg0 : !w
  %5 = stablehlo.select %3, %4, %arg0 : !b, !w
  %6 = stablehlo.convert %5 : (!w) -> !d
  return %6 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_ln_try_7(%arg0: !w, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<64> : !d
  %2:7 = func.call @asif_m64_ln_ratio_7(%0, %0, %0, %0, %0, %0, %0, %1) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %3:7 = func.call @asif_m64_ln_mantissa_7(%0, %0, %0, %0, %0, %0, %0, %arg5) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %4 = stablehlo.constant dense<1> : !d
  %5 = stablehlo.constant dense<0> : !w
  %6 = stablehlo.constant dense<1> : !w
  %7:14 = func.call @asif_m64_ln_term_7(%0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %3#0, %3#1, %3#2, %3#3, %3#4, %3#5, %3#6, %4, %4, %5, %6) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %8 = func.call @asif_m64_ln_abs(%arg6) : (!w) -> !d
  %9 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %10 = stablehlo.bitcast_convert %arg6 : (!w) -> !s
  %11 = stablehlo.compare LE, %9, %10, SIGNED : (!s, !s) -> !b
  %12 = stablehlo.select %11, %6, %5 : !b, !w
  %13:14 = func.call @asif_m64_ln_term_7(%7#0, %7#1, %7#2, %7#3, %7#4, %7#5, %7#6, %7#7, %7#8, %7#9, %7#10, %7#11, %7#12, %7#13, %2#0, %2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %8, %4, %5, %12) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %14 = stablehlo.compare EQ, %arg3, %0, UNSIGNED : (!d, !d) -> !b
  %15:14 = func.call @asif_m64_ln_term_7(%13#0, %13#1, %13#2, %13#3, %13#4, %13#5, %13#6, %13#7, %13#8, %13#9, %13#10, %13#11, %13#12, %13#13, %0, %0, %0, %0, %0, %4, %0, %4, %arg1, %arg2, %arg0) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %16:7 = func.call @asif_m64_ln_mantissa_7(%0, %0, %0, %0, %0, %0, %0, %arg3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %17:14 = func.call @asif_m64_ln_term_7(%13#0, %13#1, %13#2, %13#3, %13#4, %13#5, %13#6, %13#7, %13#8, %13#9, %13#10, %13#11, %13#12, %13#13, %16#0, %16#1, %16#2, %16#3, %16#4, %16#5, %16#6, %4, %arg1, %arg2, %arg0) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %18 = func.call @asif_m64_ln_abs(%arg4) : (!w) -> !d
  %19 = stablehlo.bitcast_convert %arg4 : (!w) -> !s
  %20 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %21 = stablehlo.compare LT, %19, %20, SIGNED : (!s, !s) -> !b
  %22 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!w, !w) -> !b
  %23 = stablehlo.select %22, %6, %5 : !b, !w
  %24 = stablehlo.select %21, %23, %arg0 : !b, !w
  %25:14 = func.call @asif_m64_ln_term_7(%17#0, %17#1, %17#2, %17#3, %17#4, %17#5, %17#6, %17#7, %17#8, %17#9, %17#10, %17#11, %17#12, %17#13, %2#0, %2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %18, %arg1, %arg2, %24) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %26 = stablehlo.select %14, %15#0, %25#0 : !b, !d
  %27 = stablehlo.select %14, %15#1, %25#1 : !b, !d
  %28 = stablehlo.select %14, %15#2, %25#2 : !b, !d
  %29 = stablehlo.select %14, %15#3, %25#3 : !b, !d
  %30 = stablehlo.select %14, %15#4, %25#4 : !b, !d
  %31 = stablehlo.select %14, %15#5, %25#5 : !b, !d
  %32 = stablehlo.select %14, %15#6, %25#6 : !b, !d
  %33 = stablehlo.select %14, %15#7, %25#7 : !b, !d
  %34 = stablehlo.select %14, %15#8, %25#8 : !b, !d
  %35 = stablehlo.select %14, %15#9, %25#9 : !b, !d
  %36 = stablehlo.select %14, %15#10, %25#10 : !b, !d
  %37 = stablehlo.select %14, %15#11, %25#11 : !b, !d
  %38 = stablehlo.select %14, %15#12, %25#12 : !b, !d
  %39 = stablehlo.select %14, %15#13, %25#13 : !b, !d
  %40:8 = func.call @asif_m64_sub_7(%26, %27, %28, %29, %30, %31, %32, %33, %34, %35, %36, %37, %38, %39) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %41 = stablehlo.subtract %0, %40#0 : !d
  %42 = stablehlo.constant dense<0> : tensor<i32>
  %43 = stablehlo.constant dense<1> : tensor<i32>
  %44 = stablehlo.constant dense<5> : tensor<i32>
  %45:3 = stablehlo.while(%s45_0 = %42, %s45_1 = %5, %s45_2 = %0) : tensor<i32>, !w, !d
  cond {
    %46 = stablehlo.compare LT, %s45_0, %44, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %46 : tensor<i1>
  } do {
    %47 = stablehlo.constant dense<2> : !w
    %48 = stablehlo.add %47, %s45_1 : !w
    %49 = stablehlo.compare EQ, %48, %5, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %40#1, %0 : !b, !d
    %51 = stablehlo.compare EQ, %48, %6, UNSIGNED : (!w, !w) -> !b
    %52 = stablehlo.select %51, %40#2, %50 : !b, !d
    %53 = stablehlo.compare EQ, %48, %47, UNSIGNED : (!w, !w) -> !b
    %54 = stablehlo.select %53, %40#3, %52 : !b, !d
    %55 = stablehlo.constant dense<3> : !w
    %56 = stablehlo.compare EQ, %48, %55, UNSIGNED : (!w, !w) -> !b
    %57 = stablehlo.select %56, %40#4, %54 : !b, !d
    %58 = stablehlo.constant dense<4> : !w
    %59 = stablehlo.compare EQ, %48, %58, UNSIGNED : (!w, !w) -> !b
    %60 = stablehlo.select %59, %40#5, %57 : !b, !d
    %61 = stablehlo.constant dense<5> : !w
    %62 = stablehlo.compare EQ, %48, %61, UNSIGNED : (!w, !w) -> !b
    %63 = stablehlo.select %62, %40#6, %60 : !b, !d
    %64 = stablehlo.constant dense<6> : !w
    %65 = stablehlo.compare EQ, %48, %64, UNSIGNED : (!w, !w) -> !b
    %66 = stablehlo.select %65, %40#7, %63 : !b, !d
    %67 = stablehlo.xor %66, %41 : !d
    %68 = stablehlo.or %s45_2, %67 : !d
    %69 = stablehlo.add %s45_0, %43 : tensor<i32>
    %70 = stablehlo.add %s45_1, %6 : !w
    stablehlo.return %69, %70, %68 : tensor<i32>, !w, !d
  }
  %71 = stablehlo.compare EQ, %45#2, %0, UNSIGNED : (!d, !d) -> !b
  %72 = stablehlo.add %4, %40#0 : !d
  %73 = stablehlo.select %71, %0, %72 : !b, !d
  return %73 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_ln_side_1(%arg0: !w, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> (!b, !w) {
  %0 = func.call @asif_m64_ln_try_7(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6) : (!w, !d, !w, !d, !w, !d, !w) -> !d
  %1 = stablehlo.constant dense<0> : !d
  %2 = stablehlo.compare NE, %0, %1, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.constant dense<1> : !d
  %4 = stablehlo.compare EQ, %0, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.convert %4 : (!b) -> !w
  %6 = stablehlo.constant dense<true> : !b
  %7 = stablehlo.constant dense<false> : !b
  %8 = stablehlo.select %2, %6, %7 : !b, !b
  return %8, %5 : !b, !w
}
"#

end AsIf.TPU.HLO
