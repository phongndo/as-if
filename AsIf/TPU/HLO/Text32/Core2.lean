import AsIf.MathCore.Source
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text32.Core1
import AsIf.TPU.HLO.Text32.Soft32

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math32.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text32 r#"func.func private @asif_erfcinv_tail_df(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = func.call @asif_erfcinv_guess(%arg0, %arg1) : (!w, !w) -> !w
  %1 = stablehlo.constant dense<0x3f62dfc5> : !w
  %2 = stablehlo.constant dense<0xb2e4b109> : !w
  %3:2 = func.call @asif_df_2prod(%0, %0) : (!w, !w) -> (!w, !w)
  %4:3 = func.call @asif_exp_df_scaled(%3#0, %3#1) : (!w, !w) -> (!w, !w, !w)
  %5 = stablehlo.constant dense<0x3fc00000> : !w
  %6 = func.call @soft32_lt(%0, %5) : (!w, !w) -> !b
  %7:2 = func.call @asif_eval_erf_pos_df(%0) : (!w) -> (!w, !w)
  %8 = stablehlo.constant dense<0x80000000> : !w
  %9 = stablehlo.xor %7#0, %8 : !w
  %10 = stablehlo.xor %7#1, %8 : !w
  %11 = stablehlo.constant dense<0x3f800000> : !w
  %12:2 = func.call @asif_df_add_f(%9, %10, %11) : (!w, !w, !w) -> (!w, !w)
  %13 = stablehlo.constant dense<127> : !w
  %14 = stablehlo.add %arg1, %13 : !w
  %15 = stablehlo.constant dense<23> : !w
  %16 = stablehlo.shift_left %14, %15 : !w
  %17 = func.call @soft32_mul(%arg0, %16) : (!w, !w) -> !w
  %18 = stablehlo.xor %17, %8 : !w
  %19:2 = func.call @asif_df_add_f(%12#0, %12#1, %18) : (!w, !w, !w) -> (!w, !w)
  %20:2 = func.call @asif_df_mul(%4#0, %4#1, %19#0, %19#1) : (!w, !w, !w, !w) -> (!w, !w)
  %21:2 = func.call @asif_df_mul(%1, %2, %20#0, %20#1) : (!w, !w, !w, !w) -> (!w, !w)
  %22 = stablehlo.add %4#2, %13 : !w
  %23 = stablehlo.shift_left %22, %15 : !w
  %24 = func.call @soft32_mul(%21#0, %23) : (!w, !w) -> !w
  %25 = func.call @soft32_mul(%21#1, %23) : (!w, !w) -> !w
  %26:2 = func.call @asif_df_mul_f(%24, %25, %0) : (!w, !w, !w) -> (!w, !w)
  %27:2 = func.call @asif_df_add_f(%26#0, %26#1, %11) : (!w, !w, !w) -> (!w, !w)
  %28:2 = func.call @asif_df_mul(%24, %25, %27#0, %27#1) : (!w, !w, !w, !w) -> (!w, !w)
  %29:2 = func.call @asif_df_add_f(%28#0, %28#1, %0) : (!w, !w, !w) -> (!w, !w)
  %30:2 = func.call @asif_eval_erfcx_pos_df(%0) : (!w) -> (!w, !w)
  %31:2 = func.call @asif_df_mul_f(%4#0, %4#1, %arg0) : (!w, !w, !w) -> (!w, !w)
  %32 = stablehlo.add %arg1, %4#2 : !w
  %33 = stablehlo.add %32, %13 : !w
  %34 = stablehlo.shift_left %33, %15 : !w
  %35 = func.call @soft32_mul(%31#0, %34) : (!w, !w) -> !w
  %36 = func.call @soft32_mul(%31#1, %34) : (!w, !w) -> !w
  %37 = stablehlo.xor %35, %8 : !w
  %38 = stablehlo.xor %36, %8 : !w
  %39:2 = func.call @asif_df_add(%30#0, %30#1, %37, %38) : (!w, !w, !w, !w) -> (!w, !w)
  %40:2 = func.call @asif_df_mul(%1, %2, %39#0, %39#1) : (!w, !w, !w, !w) -> (!w, !w)
  %41:2 = func.call @asif_df_mul_f(%40#0, %40#1, %0) : (!w, !w, !w) -> (!w, !w)
  %42:2 = func.call @asif_df_add_f(%41#0, %41#1, %11) : (!w, !w, !w) -> (!w, !w)
  %43:2 = func.call @asif_df_mul(%40#0, %40#1, %42#0, %42#1) : (!w, !w, !w, !w) -> (!w, !w)
  %44:2 = func.call @asif_df_add_f(%43#0, %43#1, %0) : (!w, !w, !w) -> (!w, !w)
  %45 = stablehlo.select %6, %29#0, %44#0 : !b, !w
  %46 = stablehlo.select %6, %29#1, %44#1 : !b, !w
  return %45, %46 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_lgamma_log_df_pos(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.constant dense<0x800000> : !w
  %2 = stablehlo.compare LT, %arg0, %1, UNSIGNED : (!w, !w) -> !b
  %3 = stablehlo.constant dense<1> : !w
  %4 = stablehlo.or %arg0, %3 : !w
  %5 = stablehlo.count_leading_zeros %4 : !w
  %6 = stablehlo.constant dense<8> : !w
  %7 = stablehlo.subtract %5, %6 : !w
  %8 = stablehlo.constant dense<0xffffff82> : !w
  %9 = stablehlo.subtract %8, %7 : !w
  %10 = stablehlo.constant dense<0x3f800000> : !w
  %11 = stablehlo.shift_left %arg0, %7 : !w
  %12 = stablehlo.constant dense<0x7fffff> : !w
  %13 = stablehlo.and %11, %12 : !w
  %14 = stablehlo.or %10, %13 : !w
  %15 = stablehlo.constant dense<23> : !w
  %16 = stablehlo.shift_right_logical %arg0, %15 : !w
  %17 = stablehlo.constant dense<127> : !w
  %18 = stablehlo.subtract %16, %17 : !w
  %19 = stablehlo.subtract %17, %18 : !w
  %20 = stablehlo.shift_left %19, %15 : !w
  %21 = func.call @soft32_mul(%arg0, %20) : (!w, !w) -> !w
  %22 = func.call @soft32_mul(%arg1, %20) : (!w, !w) -> !w
  %23 = stablehlo.select %2, %9, %18 : !b, !w
  %24 = stablehlo.select %2, %14, %21 : !b, !w
  %25 = stablehlo.select %2, %0, %22 : !b, !w
  %26 = stablehlo.and %24, %12 : !w
  %27 = stablehlo.constant dense<0x10000> : !w
  %28 = stablehlo.add %26, %27 : !w
  %29 = stablehlo.constant dense<17> : !w
  %30 = stablehlo.shift_right_logical %28, %29 : !w
  %31 = stablehlo.constant dense<[0x3f800000, 0x3f7c0000, 0x3f780000, 0x3f750000, 0x3f710000, 0x3f6d0000, 0x3f6a0000, 0x3f670000, 0x3f640000, 0x3f600000, 0x3f5d0000, 0x3f5a0000, 0x3f580000, 0x3f550000, 0x3f520000, 0x3f4f0000, 0x3f4d0000, 0x3f4a0000, 0x3f480000, 0x3f450000, 0x3f430000, 0x3f410000, 0x3f3f0000, 0x3f3c0000, 0x3f3a0000, 0x3f380000, 0x3f360000, 0x3f340000, 0x3f320000, 0x3f300000, 0x3f2e0000, 0x3f2c0000, 0x3f2b0000, 0x3f290000, 0x3f270000, 0x3f250000, 0x3f240000, 0x3f220000, 0x3f210000, 0x3f1f0000, 0x3f1e0000, 0x3f1c0000, 0x3f1b0000, 0x3f190000, 0x3f180000, 0x3f160000, 0x3f150000, 0x3f140000, 0x3f120000, 0x3f110000, 0x3f100000, 0x3f0e0000, 0x3f0d0000, 0x3f0c0000, 0x3f0b0000, 0x3f0a0000, 0x3f090000, 0x3f070000, 0x3f060000, 0x3f050000, 0x3f040000, 0x3f030000, 0x3f020000, 0x3f010000, 0x3f000000]> : tensor<65xui32>
  %32 = stablehlo.reshape %30 : (!w) -> !w1
  %33 = "stablehlo.gather"(%31, %32) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<65xui32>, !w1) -> !w
  %34 = stablehlo.constant dense<65> : !w
  %35 = stablehlo.compare LT, %30, %34, UNSIGNED : (!w, !w) -> !b
  %36 = stablehlo.select %35, %33, %0 : !b, !w
  %37:2 = func.call @asif_df_mul_f(%24, %25, %36) : (!w, !w, !w) -> (!w, !w)
  %38 = stablehlo.constant dense<0x80000000> : !w
  %39 = stablehlo.xor %10, %38 : !w
  %40:2 = func.call @asif_df_add_f(%37#0, %37#1, %39) : (!w, !w, !w) -> (!w, !w)
  %41 = stablehlo.constant dense<0x3e124925> : !w
  %42 = stablehlo.constant dense<0x3e2aaaab> : !w
  %43 = stablehlo.xor %42, %38 : !w
  %44 = func.call @soft32_fma(%40#0, %41, %43) : (!w, !w, !w) -> !w
  %45 = stablehlo.constant dense<0x3e4ccccd> : !w
  %46 = func.call @soft32_fma(%40#0, %44, %45) : (!w, !w, !w) -> !w
  %47 = stablehlo.constant dense<0x3e800000> : !w
  %48 = stablehlo.xor %47, %38 : !w
  %49 = func.call @soft32_fma(%40#0, %46, %48) : (!w, !w, !w) -> !w
  %50 = stablehlo.constant dense<0x3eaaaaab> : !w
  %51 = stablehlo.constant dense<0xb22aaaab> : !w
  %52 = func.call @soft32_mul(%40#0, %49) : (!w, !w) -> !w
  %53:2 = func.call @asif_df_add_f(%50, %51, %52) : (!w, !w, !w) -> (!w, !w)
  %54:2 = func.call @asif_df_mul(%53#0, %53#1, %40#0, %40#1) : (!w, !w, !w, !w) -> (!w, !w)
  %55 = stablehlo.constant dense<0x3f000000> : !w
  %56 = stablehlo.xor %55, %38 : !w
  %57:2 = func.call @asif_df_add_f(%54#0, %54#1, %56) : (!w, !w, !w) -> (!w, !w)
  %58:2 = func.call @asif_df_mul(%57#0, %57#1, %40#0, %40#1) : (!w, !w, !w, !w) -> (!w, !w)
  %59:2 = func.call @asif_df_add_f(%58#0, %58#1, %10) : (!w, !w, !w) -> (!w, !w)
  %60:2 = func.call @asif_df_mul(%59#0, %59#1, %40#0, %40#1) : (!w, !w, !w, !w) -> (!w, !w)
  %61 = stablehlo.constant dense<0x3f317218> : !w
  %62 = stablehlo.constant dense<0xb102e308> : !w
  %63 = stablehlo.constant dense<[0, 0x3cba1f74, 0x3d3b9ca6, 0x3d81c3f8, 0x3db26713, 0x3de3da94, 0x3e04bf1c, 0x3e17cf19, 0x3e2b1ee1, 0x3e4544c0, 0x3e593012, 0x3e6d6117, 0x3e7afec5, 0x3e87d424, 0x3e924e69, 0x3e9cef47, 0x3ea41b2f, 0x3eaefee8, 0x3eb6587b, 0x3ec1826d, 0x3ec90c00, 0x3ed0a979, 0x3ed85b40, 0x3ee40cee, 0x3eebf360, 0x3ef3efb0, 0x3efc0257, 0x3f0215ea, 0x3f063655, 0x3f0a62b0, 0x3f0e9b41, 0x3f12e050, 0x3f15079e, 0x3f195ff7, 0x3f1dc58e, 0x3f2238b5, 0x3f247779, 0x3f28ff97, 0x3f2b4908, 0x3f2fe6e7, 0x3f323b6d, 0x3f36efe1, 0x3f394fe9, 0x3f3e1bd5, 0x3f4087d3, 0x3f456c23, 0x3f47e492, 0x3f4a6144, 0x3f4f67a8, 0x3f51f17a, 0x3f547fcc, 0x3f59aa2c, 0x3f5c465d, 0x3f5ee74f, 0x3f618d14, 0x3f6437be, 0x3f66e75f, 0x3f6c55d0, 0x3f6f14c7, 0x3f71d903, 0x3f74a296, 0x3f777197, 0x3f7a461a, 0x3f7d2036, 0x3f800000]> : tensor<65xui32>
  %64 = stablehlo.reshape %30 : (!w) -> !w1
  %65 = "stablehlo.gather"(%63, %64) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<65xui32>, !w1) -> !w
  %66 = stablehlo.compare LT, %30, %34, UNSIGNED : (!w, !w) -> !b
  %67 = stablehlo.select %66, %65, %0 : !b, !w
  %68 = stablehlo.constant dense<[0, 0x2fc3e6ab, 0x309d958d, 0xb086af2c, 0x31406715, 0x31370f1c, 0x31ce6065, 0x31d5bfdd, 0x319ffacb, 0x31abfbd3, 0x3197d534, 0xb1c1bbe3, 0x319063e3, 0x2f8966a2, 0x32313cd7, 0x30aacfb8, 0x31d2baf3, 0xb261151f, 0x32065c8f, 0xb273ee03, 0x32124dd4, 0xb23d67e5, 0xb230b97f, 0x313517f9, 0x322bc358, 0xb0d63aa6, 0x320d0cd0, 0x32b9a7ca, 0x32f0c559, 0x32fe68b0, 0x3296b525, 0x320c77d6, 0x31d01c17, 0x31dc3b9a, 0x3251f4de, 0x31b02099, 0xb259d0ce, 0x31c0852f, 0x316cda53, 0x319c9f77, 0xb26a4cdf, 0x32a78fc6, 0x3256e0f9, 0xb2dd8180, 0xb2e409a0, 0x32cf369a, 0x32c89ac8, 0xb2b6d3b2, 0x32bf43f1, 0x32ac43f6, 0xb2e7ef5a, 0x326c3a8f, 0xb23aa95c, 0xb1cda79e, 0xb18bfd2e, 0xb2815b57, 0xb2dc8c67, 0x320b6039, 0x32c0bac1, 0xb2b90aab, 0x328a7102, 0x31abb330, 0x32bd1e97, 0xb1b6ef08, 0]> : tensor<65xui32>
  %69 = stablehlo.reshape %30 : (!w) -> !w1
  %70 = "stablehlo.gather"(%68, %69) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<65xui32>, !w1) -> !w
  %71 = stablehlo.compare LT, %30, %34, UNSIGNED : (!w, !w) -> !b
  %72 = stablehlo.select %71, %70, %0 : !b, !w
  %73 = func.call @soft32_of_i32(%23) : (!w) -> !w
  %74:2 = func.call @asif_df_add_f(%67, %72, %73) : (!w, !w, !w) -> (!w, !w)
  %75:2 = func.call @asif_df_mul(%74#0, %74#1, %61, %62) : (!w, !w, !w, !w) -> (!w, !w)
  %76 = stablehlo.constant dense<0xa4ca86c4> : !w
  %77 = func.call @soft32_fma(%74#0, %76, %75#1) : (!w, !w, !w) -> !w
  %78:2 = func.call @asif_df_add(%75#0, %77, %60#0, %60#1) : (!w, !w, !w, !w) -> (!w, !w)
  return %78#0, %78#1 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_lgamma_log1p_df(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x3c800000> : !w
  %3 = func.call @soft32_lt(%1, %2) : (!w, !w) -> !b
  %4 = stablehlo.constant dense<0x3e124925> : !w
  %5 = stablehlo.constant dense<0x3e2aaaab> : !w
  %6 = stablehlo.constant dense<0x80000000> : !w
  %7 = stablehlo.xor %5, %6 : !w
  %8 = func.call @soft32_fma(%arg0, %4, %7) : (!w, !w, !w) -> !w
  %9 = stablehlo.constant dense<0x3e4ccccd> : !w
  %10 = func.call @soft32_fma(%arg0, %8, %9) : (!w, !w, !w) -> !w
  %11 = stablehlo.constant dense<0> : !w
  %12:2 = func.call @asif_df_mul_f(%10, %11, %arg0) : (!w, !w, !w) -> (!w, !w)
  %13 = stablehlo.constant dense<0x3e800000> : !w
  %14 = stablehlo.xor %13, %6 : !w
  %15:2 = func.call @asif_df_add_f(%12#0, %12#1, %14) : (!w, !w, !w) -> (!w, !w)
  %16:2 = func.call @asif_df_mul(%15#0, %15#1, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
  %17 = stablehlo.constant dense<0x3eaaaaab> : !w
  %18 = stablehlo.constant dense<0xb22aaaab> : !w
  %19:2 = func.call @asif_df_add(%16#0, %16#1, %17, %18) : (!w, !w, !w, !w) -> (!w, !w)
  %20:2 = func.call @asif_df_mul(%19#0, %19#1, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
  %21 = stablehlo.constant dense<0x3f000000> : !w
  %22 = stablehlo.xor %21, %6 : !w
  %23:2 = func.call @asif_df_add_f(%20#0, %20#1, %22) : (!w, !w, !w) -> (!w, !w)
  %24:2 = func.call @asif_df_mul(%23#0, %23#1, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
  %25 = stablehlo.constant dense<0x3f800000> : !w
  %26:2 = func.call @asif_df_add_f(%24#0, %24#1, %25) : (!w, !w, !w) -> (!w, !w)
  %27:2 = func.call @asif_df_mul(%26#0, %26#1, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
  %28:2 = func.call @asif_df_add_f(%arg0, %arg1, %25) : (!w, !w, !w) -> (!w, !w)
  %29:2 = func.call @asif_lgamma_log_df_pos(%28#0, %28#1) : (!w, !w) -> (!w, !w)
  %30 = stablehlo.select %3, %27#0, %29#0 : !b, !w
  %31 = stablehlo.select %3, %27#1, %29#1 : !b, !w
  return %30, %31 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_bessel_payne_hanek(%arg0: !w) -> (!w, !w, !w) {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.constant dense<23> : !w
  %2 = stablehlo.shift_right_logical %arg0, %1 : !w
  %3 = stablehlo.constant dense<255> : !w
  %4 = stablehlo.and %2, %3 : !w
  %5 = stablehlo.constant dense<127> : !w
  %6 = stablehlo.subtract %4, %5 : !w
  %7 = stablehlo.subtract %6, %1 : !w
  %8 = stablehlo.constant dense<0x7fffff> : !w
  %9 = stablehlo.and %arg0, %8 : !w
  %10 = stablehlo.constant dense<0x800000> : !w
  %11 = stablehlo.or %9, %10 : !w
  %12 = stablehlo.constant dense<30> : !w
  %13 = stablehlo.add %7, %12 : !w
  %14 = stablehlo.bitcast_convert %13 : (!w) -> !s
  %15 = stablehlo.constant dense<5> : !s
  %16 = stablehlo.shift_right_arithmetic %14, %15 : !s
  %17 = stablehlo.bitcast_convert %16 : (!s) -> !w
  %18 = stablehlo.constant dense<31> : !w
  %19 = stablehlo.and %13, %18 : !w
  %20 = stablehlo.constant dense<0> : tensor<i32>
  %21 = stablehlo.constant dense<1> : tensor<i32>
  %22 = stablehlo.constant dense<6> : tensor<i32>
  %23:8 = stablehlo.while(%s23_0 = %20, %s23_1 = %0, %s23_2 = %0, %s23_3 = %0, %s23_4 = %0, %s23_5 = %0, %s23_6 = %0, %s23_7 = %0) : tensor<i32>, !w, !w, !w, !w, !w, !w, !w
  cond {
    %24 = stablehlo.compare LT, %s23_0, %22, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %24 : tensor<i1>
  } do {
    %25 = stablehlo.add %17, %s23_1 : !w
    %26 = stablehlo.constant dense<10> : !w
    %27 = stablehlo.bitcast_convert %25 : (!w) -> !s
    %28 = stablehlo.bitcast_convert %26 : (!w) -> !s
    %29 = stablehlo.compare LT, %27, %28, SIGNED : (!s, !s) -> !b
    %30 = stablehlo.add %17, %s23_1 : !w
    %31 = stablehlo.constant dense<[0, 0xa2f9836e, 0x4e441529, 0xfc2757d1, 0xf534ddc0, 0xdb629599, 0x3c439041, 0xfe5163ab, 0xdebbc561, 0xb7246e25]> : tensor<10xui32>
    %32 = stablehlo.reshape %30 : (!w) -> !w1
    %33 = "stablehlo.gather"(%31, %32) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<10xui32>, !w1) -> !w
    %34 = stablehlo.compare LT, %30, %26, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %33, %0 : !b, !w
    %36 = stablehlo.select %29, %35, %0 : !b, !w
    %37 = stablehlo.compare EQ, %s23_1, %0, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %36, %s23_2 : !b, !w
    %39 = stablehlo.constant dense<1> : !w
    %40 = stablehlo.compare EQ, %s23_1, %39, UNSIGNED : (!w, !w) -> !b
    %41 = stablehlo.select %40, %36, %s23_3 : !b, !w
    %42 = stablehlo.constant dense<2> : !w
    %43 = stablehlo.compare EQ, %s23_1, %42, UNSIGNED : (!w, !w) -> !b
    %44 = stablehlo.select %43, %36, %s23_4 : !b, !w
    %45 = stablehlo.constant dense<3> : !w
    %46 = stablehlo.compare EQ, %s23_1, %45, UNSIGNED : (!w, !w) -> !b
    %47 = stablehlo.select %46, %36, %s23_5 : !b, !w
    %48 = stablehlo.constant dense<4> : !w
    %49 = stablehlo.compare EQ, %s23_1, %48, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %36, %s23_6 : !b, !w
    %51 = stablehlo.constant dense<5> : !w
    %52 = stablehlo.compare EQ, %s23_1, %51, UNSIGNED : (!w, !w) -> !b
    %53 = stablehlo.select %52, %36, %s23_7 : !b, !w
    %54 = stablehlo.add %s23_0, %21 : tensor<i32>
    %55 = stablehlo.add %s23_1, %39 : !w
    stablehlo.return %54, %55, %38, %41, %44, %47, %50, %53 : tensor<i32>, !w, !w, !w, !w, !w, !w, !w
  }
  %56 = stablehlo.constant dense<5> : tensor<i32>
  %57:7 = stablehlo.while(%s57_0 = %20, %s57_1 = %0, %s57_2 = %0, %s57_3 = %0, %s57_4 = %0, %s57_5 = %0, %s57_6 = %0) : tensor<i32>, !w, !w, !w, !w, !w, !w
  cond {
    %58 = stablehlo.compare LT, %s57_0, %56, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %58 : tensor<i1>
  } do {
    %59 = stablehlo.compare EQ, %19, %0, UNSIGNED : (!w, !w) -> !b
    %60 = stablehlo.compare EQ, %s57_1, %0, UNSIGNED : (!w, !w) -> !b
    %61 = stablehlo.select %60, %23#2, %0 : !b, !w
    %62 = stablehlo.constant dense<1> : !w
    %63 = stablehlo.compare EQ, %s57_1, %62, UNSIGNED : (!w, !w) -> !b
    %64 = stablehlo.select %63, %23#3, %61 : !b, !w
    %65 = stablehlo.constant dense<2> : !w
    %66 = stablehlo.compare EQ, %s57_1, %65, UNSIGNED : (!w, !w) -> !b
    %67 = stablehlo.select %66, %23#4, %64 : !b, !w
    %68 = stablehlo.constant dense<3> : !w
    %69 = stablehlo.compare EQ, %s57_1, %68, UNSIGNED : (!w, !w) -> !b
    %70 = stablehlo.select %69, %23#5, %67 : !b, !w
    %71 = stablehlo.constant dense<4> : !w
    %72 = stablehlo.compare EQ, %s57_1, %71, UNSIGNED : (!w, !w) -> !b
    %73 = stablehlo.select %72, %23#6, %70 : !b, !w
    %74 = stablehlo.constant dense<5> : !w
    %75 = stablehlo.compare EQ, %s57_1, %74, UNSIGNED : (!w, !w) -> !b
    %76 = stablehlo.select %75, %23#7, %73 : !b, !w
    %77 = stablehlo.compare EQ, %s57_1, %0, UNSIGNED : (!w, !w) -> !b
    %78 = stablehlo.select %77, %23#2, %0 : !b, !w
    %79 = stablehlo.compare EQ, %s57_1, %62, UNSIGNED : (!w, !w) -> !b
    %80 = stablehlo.select %79, %23#3, %78 : !b, !w
    %81 = stablehlo.compare EQ, %s57_1, %65, UNSIGNED : (!w, !w) -> !b
    %82 = stablehlo.select %81, %23#4, %80 : !b, !w
    %83 = stablehlo.compare EQ, %s57_1, %68, UNSIGNED : (!w, !w) -> !b
    %84 = stablehlo.select %83, %23#5, %82 : !b, !w
    %85 = stablehlo.compare EQ, %s57_1, %71, UNSIGNED : (!w, !w) -> !b
    %86 = stablehlo.select %85, %23#6, %84 : !b, !w
    %87 = stablehlo.compare EQ, %s57_1, %74, UNSIGNED : (!w, !w) -> !b
    %88 = stablehlo.select %87, %23#7, %86 : !b, !w
    %89 = stablehlo.shift_left %88, %19 : !w
    %90 = stablehlo.add %s57_1, %62 : !w
    %91 = stablehlo.compare EQ, %90, %0, UNSIGNED : (!w, !w) -> !b
    %92 = stablehlo.select %91, %23#2, %0 : !b, !w
    %93 = stablehlo.compare EQ, %90, %62, UNSIGNED : (!w, !w) -> !b
    %94 = stablehlo.select %93, %23#3, %92 : !b, !w
    %95 = stablehlo.compare EQ, %90, %65, UNSIGNED : (!w, !w) -> !b
    %96 = stablehlo.select %95, %23#4, %94 : !b, !w
    %97 = stablehlo.compare EQ, %90, %68, UNSIGNED : (!w, !w) -> !b
    %98 = stablehlo.select %97, %23#5, %96 : !b, !w
    %99 = stablehlo.compare EQ, %90, %71, UNSIGNED : (!w, !w) -> !b
    %100 = stablehlo.select %99, %23#6, %98 : !b, !w
    %101 = stablehlo.compare EQ, %90, %74, UNSIGNED : (!w, !w) -> !b
    %102 = stablehlo.select %101, %23#7, %100 : !b, !w
    %103 = stablehlo.constant dense<32> : !w
    %104 = stablehlo.subtract %103, %19 : !w
    %105 = stablehlo.shift_right_logical %102, %104 : !w
    %106 = stablehlo.or %89, %105 : !w
    %107 = stablehlo.select %59, %76, %106 : !b, !w
    %108 = stablehlo.compare EQ, %s57_1, %0, UNSIGNED : (!w, !w) -> !b
    %109 = stablehlo.select %108, %107, %s57_2 : !b, !w
    %110 = stablehlo.compare EQ, %s57_1, %62, UNSIGNED : (!w, !w) -> !b
    %111 = stablehlo.select %110, %107, %s57_3 : !b, !w
    %112 = stablehlo.compare EQ, %s57_1, %65, UNSIGNED : (!w, !w) -> !b
    %113 = stablehlo.select %112, %107, %s57_4 : !b, !w
    %114 = stablehlo.compare EQ, %s57_1, %68, UNSIGNED : (!w, !w) -> !b
    %115 = stablehlo.select %114, %107, %s57_5 : !b, !w
    %116 = stablehlo.compare EQ, %s57_1, %71, UNSIGNED : (!w, !w) -> !b
    %117 = stablehlo.select %116, %107, %s57_6 : !b, !w
    %118 = stablehlo.add %s57_0, %21 : tensor<i32>
    %119 = stablehlo.add %s57_1, %62 : !w
    stablehlo.return %118, %119, %109, %111, %113, %115, %117 : tensor<i32>, !w, !w, !w, !w, !w, !w
  }
  %120 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %121 = stablehlo.convert %120 : (!s) -> !l
  %122 = stablehlo.bitcast_convert %121 : (!l) -> !d
  %123:9 = stablehlo.while(%s123_0 = %20, %s123_1 = %0, %s123_2 = %0, %s123_3 = %0, %s123_4 = %0, %s123_5 = %0, %s123_6 = %0, %s123_7 = %0, %s123_8 = %122) : tensor<i32>, !w, !w, !w, !w, !w, !w, !w, !d
  cond {
    %124 = stablehlo.compare LT, %s123_0, %56, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %124 : tensor<i1>
  } do {
    %125 = stablehlo.constant dense<4> : !w
    %126 = stablehlo.subtract %125, %s123_1 : !w
    %127 = stablehlo.compare EQ, %126, %0, UNSIGNED : (!w, !w) -> !b
    %128 = stablehlo.select %127, %57#2, %0 : !b, !w
    %129 = stablehlo.constant dense<1> : !w
    %130 = stablehlo.compare EQ, %126, %129, UNSIGNED : (!w, !w) -> !b
    %131 = stablehlo.select %130, %57#3, %128 : !b, !w
    %132 = stablehlo.constant dense<2> : !w
    %133 = stablehlo.compare EQ, %126, %132, UNSIGNED : (!w, !w) -> !b
    %134 = stablehlo.select %133, %57#4, %131 : !b, !w
    %135 = stablehlo.constant dense<3> : !w
    %136 = stablehlo.compare EQ, %126, %135, UNSIGNED : (!w, !w) -> !b
    %137 = stablehlo.select %136, %57#5, %134 : !b, !w
    %138 = stablehlo.compare EQ, %126, %125, UNSIGNED : (!w, !w) -> !b
    %139 = stablehlo.select %138, %57#6, %137 : !b, !w
    %140 = stablehlo.convert %139 : (!w) -> !d
    %141 = stablehlo.convert %11 : (!w) -> !d
    %142 = stablehlo.multiply %140, %141 : !d
    %143 = stablehlo.add %142, %s123_8 : !d
    %144 = stablehlo.add %126, %129 : !w
    %145 = stablehlo.convert %143 : (!d) -> !w
    %146 = stablehlo.compare EQ, %144, %0, UNSIGNED : (!w, !w) -> !b
    %147 = stablehlo.select %146, %145, %s123_2 : !b, !w
    %148 = stablehlo.compare EQ, %144, %129, UNSIGNED : (!w, !w) -> !b
    %149 = stablehlo.select %148, %145, %s123_3 : !b, !w
    %150 = stablehlo.compare EQ, %144, %132, UNSIGNED : (!w, !w) -> !b
    %151 = stablehlo.select %150, %145, %s123_4 : !b, !w
    %152 = stablehlo.compare EQ, %144, %135, UNSIGNED : (!w, !w) -> !b
    %153 = stablehlo.select %152, %145, %s123_5 : !b, !w
    %154 = stablehlo.compare EQ, %144, %125, UNSIGNED : (!w, !w) -> !b
    %155 = stablehlo.select %154, %145, %s123_6 : !b, !w
    %156 = stablehlo.constant dense<5> : !w
    %157 = stablehlo.compare EQ, %144, %156, UNSIGNED : (!w, !w) -> !b
    %158 = stablehlo.select %157, %145, %s123_7 : !b, !w
    %159 = stablehlo.constant dense<32> : !d
    %160 = stablehlo.shift_right_logical %143, %159 : !d
    %161 = stablehlo.add %s123_0, %21 : tensor<i32>
    %162 = stablehlo.add %s123_1, %129 : !w
    stablehlo.return %161, %162, %147, %149, %151, %153, %155, %158, %160 : tensor<i32>, !w, !w, !w, !w, !w, !w, !w, !d
  }
  %163 = stablehlo.constant dense<1> : !w
  %164 = stablehlo.shift_right_logical %123#3, %12 : !w
  %165 = stablehlo.constant dense<3> : !w
  %166 = stablehlo.and %164, %165 : !w
  %167 = stablehlo.constant dense<0x3fffffff> : !w
  %168 = stablehlo.and %123#3, %167 : !w
  %169 = stablehlo.constant dense<0x20000000> : !w
  %170 = stablehlo.and %168, %169 : !w
  %171 = stablehlo.compare NE, %170, %0, UNSIGNED : (!w, !w) -> !b
  %172 = stablehlo.constant dense<0x1fffffff> : !w
  %173 = stablehlo.and %168, %172 : !w
  %174 = stablehlo.constant dense<0> : !d
  %175 = stablehlo.convert %123#6 : (!w) -> !d
  %176 = stablehlo.subtract %174, %175 : !d
  %177 = stablehlo.convert %176 : (!d) -> !w
  %178 = stablehlo.constant dense<63> : !d
  %179 = stablehlo.shift_right_logical %176, %178 : !d
  %180 = stablehlo.convert %123#5 : (!w) -> !d
  %181 = stablehlo.subtract %174, %180 : !d
  %182 = stablehlo.subtract %181, %179 : !d
  %183 = stablehlo.convert %182 : (!d) -> !w
  %184 = stablehlo.shift_right_logical %182, %178 : !d
  %185 = stablehlo.convert %123#4 : (!w) -> !d
  %186 = stablehlo.subtract %174, %185 : !d
  %187 = stablehlo.subtract %186, %184 : !d
  %188 = stablehlo.convert %187 : (!d) -> !w
  %189 = stablehlo.shift_right_logical %187, %178 : !d
  %190 = stablehlo.constant dense<0x20000000> : !d
  %191 = stablehlo.convert %168 : (!w) -> !d
  %192 = stablehlo.subtract %190, %191 : !d
  %193 = stablehlo.subtract %192, %189 : !d
  %194 = stablehlo.convert %193 : (!d) -> !w
  %195 = stablehlo.select %171, %173, %194 : !b, !w
  %196 = stablehlo.select %171, %0, %163 : !b, !w
  %197 = stablehlo.select %171, %123#6, %177 : !b, !w
  %198 = stablehlo.select %171, %123#5, %183 : !b, !w
  %199 = stablehlo.select %171, %123#4, %188 : !b, !w
  %200 = stablehlo.convert %195 : (!w) -> !d
  %201 = stablehlo.constant dense<34> : !d
  %202 = stablehlo.shift_left %200, %201 : !d
  %203 = stablehlo.convert %199 : (!w) -> !d
  %204 = stablehlo.constant dense<2> : !d
  %205 = stablehlo.shift_left %203, %204 : !d
  %206 = stablehlo.or %202, %205 : !d
  %207 = stablehlo.shift_right_logical %198, %12 : !w
  %208 = stablehlo.convert %207 : (!w) -> !d
  %209 = stablehlo.or %206, %208 : !d
  %210 = stablehlo.and %198, %167 : !w
  %211 = stablehlo.convert %210 : (!w) -> !d
  %212 = stablehlo.constant dense<32> : !d
  %213 = stablehlo.shift_left %211, %212 : !d
  %214 = stablehlo.convert %197 : (!w) -> !d
  %215 = stablehlo.or %213, %214 : !d
  %216 = stablehlo.compare EQ, %209, %174, UNSIGNED : (!d, !d) -> !b
  %217 = stablehlo.shift_left %215, %204 : !d
  %218 = stablehlo.constant dense<64> : !w
  %219 = stablehlo.constant dense<1> : !d
  %220 = stablehlo.or %209, %219 : !d
  %221 = stablehlo.count_leading_zeros %220 : !d
  %222 = stablehlo.convert %221 : (!d) -> !w
  %223 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %224 = stablehlo.bitcast_convert %222 : (!w) -> !s
  %225 = stablehlo.compare LT, %223, %224, SIGNED : (!s, !s) -> !b
  %226 = stablehlo.convert %222 : (!w) -> !d
  %227 = stablehlo.shift_left %209, %226 : !d
  %228 = stablehlo.constant dense<62> : !w
  %229 = stablehlo.subtract %228, %222 : !w
  %230 = stablehlo.convert %229 : (!w) -> !d
  %231 = stablehlo.shift_right_logical %215, %230 : !d
  %232 = stablehlo.or %227, %231 : !d
  %233 = stablehlo.select %225, %232, %209 : !b, !d
  %234 = stablehlo.select %225, %222, %0 : !b, !w
  %235 = stablehlo.select %216, %217, %233 : !b, !d
  %236 = stablehlo.select %216, %218, %234 : !b, !w
  %237 = stablehlo.shift_right_logical %235, %212 : !d
  %238 = stablehlo.convert %237 : (!d) -> !w
  %239 = stablehlo.convert %235 : (!d) -> !w
  %240 = stablehlo.constant dense<16> : !w
  %241 = stablehlo.shift_right_logical %238, %240 : !w
  %242 = func.call @soft32_of_u32(%241) : (!w) -> !w
  %243 = stablehlo.constant dense<0x37800000> : !w
  %244 = func.call @soft32_mul(%242, %243) : (!w, !w) -> !w
  %245 = stablehlo.constant dense<0xffff> : !w
  %246 = stablehlo.and %238, %245 : !w
  %247 = func.call @soft32_of_u32(%246) : (!w) -> !w
  %248 = stablehlo.constant dense<0x2f800000> : !w
  %249 = func.call @soft32_mul(%247, %248) : (!w, !w) -> !w
  %250 = stablehlo.shift_right_logical %239, %240 : !w
  %251 = func.call @soft32_of_u32(%250) : (!w) -> !w
  %252 = stablehlo.constant dense<0x27800000> : !w
  %253 = func.call @soft32_mul(%251, %252) : (!w, !w) -> !w
  %254 = stablehlo.and %239, %245 : !w
  %255 = func.call @soft32_of_u32(%254) : (!w) -> !w
  %256 = stablehlo.constant dense<0x1f800000> : !w
  %257 = func.call @soft32_mul(%255, %256) : (!w, !w) -> !w
  %258:2 = func.call @asif_df_fast2sum(%244, %249) : (!w, !w) -> (!w, !w)
  %259:2 = func.call @asif_df_fast2sum(%253, %257) : (!w, !w) -> (!w, !w)
  %260:2 = func.call @asif_df_add(%258#0, %258#1, %259#0, %259#1) : (!w, !w, !w, !w) -> (!w, !w)
  %261 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %262 = stablehlo.bitcast_convert %236 : (!w) -> !s
  %263 = stablehlo.compare LT, %261, %262, SIGNED : (!s, !s) -> !b
  %264 = stablehlo.subtract %5, %236 : !w
  %265 = stablehlo.shift_left %264, %1 : !w
  %266 = func.call @soft32_mul(%260#0, %265) : (!w, !w) -> !w
  %267 = func.call @soft32_mul(%260#1, %265) : (!w, !w) -> !w
  %268 = stablehlo.select %263, %266, %260#0 : !b, !w
  %269 = stablehlo.select %263, %267, %260#1 : !b, !w
  %270 = stablehlo.compare NE, %196, %0, UNSIGNED : (!w, !w) -> !b
  %271 = stablehlo.constant dense<0x80000000> : !w
  %272 = stablehlo.xor %268, %271 : !w
  %273 = stablehlo.xor %269, %271 : !w
  %274 = stablehlo.select %270, %272, %268 : !b, !w
  %275 = stablehlo.select %270, %273, %269 : !b, !w
  %276 = stablehlo.constant dense<0x3fc90fdb> : !w
  %277 = stablehlo.constant dense<0xb33bbd2e> : !w
  %278:2 = func.call @asif_df_mul(%274, %275, %276, %277) : (!w, !w, !w, !w) -> (!w, !w)
  %279 = stablehlo.constant dense<0xa6f72ced> : !w
  %280 = func.call @soft32_mul(%274, %279) : (!w, !w) -> !w
  %281:2 = func.call @asif_df_add_f(%278#0, %278#1, %280) : (!w, !w, !w) -> (!w, !w)
  return %166, %281#0, %281#1 : !w, !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_bessel_inv_sqrt_norm(%arg0: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0x3f800000> : !w
  %1 = func.call @soft32_sqrt(%arg0) : (!w) -> !w
  %2 = func.call @soft32_div(%0, %1) : (!w, !w) -> !w
  %3:2 = func.call @asif_df_2prod(%2, %2) : (!w, !w) -> (!w, !w)
  %4:2 = func.call @asif_df_mul_f(%3#0, %3#1, %arg0) : (!w, !w, !w) -> (!w, !w)
  %5 = stablehlo.constant dense<0x80000000> : !w
  %6 = stablehlo.xor %4#0, %5 : !w
  %7 = stablehlo.xor %4#1, %5 : !w
  %8:2 = func.call @asif_df_add_f(%6, %7, %0) : (!w, !w, !w) -> (!w, !w)
  %9 = stablehlo.constant dense<0x3f000000> : !w
  %10 = func.call @soft32_mul(%9, %2) : (!w, !w) -> !w
  %11:2 = func.call @asif_df_mul_f(%8#0, %8#1, %10) : (!w, !w, !w) -> (!w, !w)
  %12 = func.call @soft32_add(%11#0, %11#1) : (!w, !w) -> !w
  %13:2 = func.call @asif_df_fast2sum(%2, %12) : (!w, !w) -> (!w, !w)
  return %13#0, %13#1 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_ibessel_eval_df_ASIF_I0_0_4_HI_ASIF_I0_0_4_LO_12(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0x28bb7446> : !w
  %1 = stablehlo.constant dense<0x1bbc33e1> : !w
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.constant dense<1> : !w
  %4 = stablehlo.constant dense<11> : !w
  %5 = stablehlo.constant dense<0> : tensor<i32>
  %6 = stablehlo.constant dense<1> : tensor<i32>
  %7 = stablehlo.constant dense<12> : tensor<i32>
  %8:4 = stablehlo.while(%s8_0 = %5, %s8_1 = %2, %s8_2 = %0, %s8_3 = %1) : tensor<i32>, !w, !w, !w
  cond {
    %9 = stablehlo.compare LT, %s8_0, %7, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %9 : tensor<i1>
  } do {
    %10 = stablehlo.subtract %4, %s8_1 : !w
    %11 = stablehlo.constant dense<[0x40881342, 0x409944f2, 0x3fedc325, 0x3eb76754, 0x3d27a4c9, 0x3b49ba24, 0x392b6c9a, 0x36d860b5, 0x3452a6bf, 0x31a2e274, 0x2eccd2b8, 0x2bd596ff, 0x28bb7446]> : tensor<13xui32>
    %12 = stablehlo.reshape %10 : (!w) -> !w1
    %13 = "stablehlo.gather"(%11, %12) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<13xui32>, !w1) -> !w
    %14 = stablehlo.constant dense<13> : !w
    %15 = stablehlo.compare LT, %10, %14, UNSIGNED : (!w, !w) -> !b
    %16 = stablehlo.select %15, %13, %2 : !b, !w
    %17 = stablehlo.constant dense<[0x339b4a51, 0x32c307c7, 0xb37a2d4f, 0x31e4fc05, 0x30c56fa2, 0x2ea71e52, 0xac9bbe01, 0xa980eb54, 0xa78d9f15, 0xa4c19539, 0x21dab435, 0x9f6aecc3, 0x1bbc33e1]> : tensor<13xui32>
    %18 = stablehlo.reshape %10 : (!w) -> !w1
    %19 = "stablehlo.gather"(%17, %18) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<13xui32>, !w1) -> !w
    %20 = stablehlo.compare LT, %10, %14, UNSIGNED : (!w, !w) -> !b
    %21 = stablehlo.select %20, %19, %2 : !b, !w
    %22:2 = func.call @asif_df_mul(%s8_2, %s8_3, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
    %23:2 = func.call @asif_df_add(%16, %21, %22#0, %22#1) : (!w, !w, !w, !w) -> (!w, !w)
    %24 = stablehlo.add %s8_0, %6 : tensor<i32>
    %25 = stablehlo.add %s8_1, %3 : !w
    stablehlo.return %24, %25, %23#0, %23#1 : tensor<i32>, !w, !w, !w
  }
  return %8#2, %8#3 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_ibessel_eval_df_ASIF_I1X_0_4_HI_ASIF_I1X_0_4_LO_12(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0x26643781> : !w
  %1 = stablehlo.constant dense<0x1987d773> : !w
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.constant dense<1> : !w
  %4 = stablehlo.constant dense<11> : !w
  %5 = stablehlo.constant dense<0> : tensor<i32>
  %6 = stablehlo.constant dense<1> : tensor<i32>
  %7 = stablehlo.constant dense<12> : tensor<i32>
  %8:4 = stablehlo.while(%s8_0 = %5, %s8_1 = %2, %s8_2 = %0, %s8_3 = %1) : tensor<i32>, !w, !w, !w
  cond {
    %9 = stablehlo.compare LT, %s8_0, %7, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %9 : tensor<i1>
  } do {
    %10 = stablehlo.subtract %4, %s8_1 : !w
    %11 = stablehlo.constant dense<[0x3f9944f2, 0x3f6dc325, 0x3e898d7f, 0x3d27a4c9, 0x3b7c28ad, 0x39809173, 0x373d549e, 0x34d2a6bf, 0x32373ec5, 0x2f8003b3, 0x2c92c432, 0x298c9983, 0x26643781]> : tensor<13xui32>
    %12 = stablehlo.reshape %10 : (!w) -> !w1
    %13 = "stablehlo.gather"(%11, %12) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<13xui32>, !w1) -> !w
    %14 = stablehlo.constant dense<13> : !w
    %15 = stablehlo.compare LT, %10, %14, UNSIGNED : (!w, !w) -> !b
    %16 = stablehlo.select %15, %13, %2 : !b, !w
    %17 = stablehlo.constant dense<[0x31c307c7, 0xb2fa2d4f, 0x31abbd03, 0x30c56fa2, 0x2ed0e606, 0x2d0b317b, 0x2a870347, 0xa80d758f, 0xa5525d4e, 0xa2e8663e, 0x1ffd5e03, 0x1cba2a07, 0x1987d773]> : tensor<13xui32>
    %18 = stablehlo.reshape %10 : (!w) -> !w1
    %19 = "stablehlo.gather"(%17, %18) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<13xui32>, !w1) -> !w
    %20 = stablehlo.compare LT, %10, %14, UNSIGNED : (!w, !w) -> !b
    %21 = stablehlo.select %20, %19, %2 : !b, !w
    %22:2 = func.call @asif_df_mul(%s8_2, %s8_3, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
    %23:2 = func.call @asif_df_add(%16, %21, %22#0, %22#1) : (!w, !w, !w, !w) -> (!w, !w)
    %24 = stablehlo.add %s8_0, %6 : tensor<i32>
    %25 = stablehlo.add %s8_1, %3 : !w
    stablehlo.return %24, %25, %23#0, %23#1 : tensor<i32>, !w, !w, !w
  }
  return %8#2, %8#3 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_mc_sig(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x800000> : !w
  %3 = stablehlo.or %1, %2 : !w
  return %3 : !w
}
"#

hlo_lift Text32 r#"func.func private @asif_mc_recip_gap(%arg0: !w, %arg1: !w, %arg2: !w) -> !w {
  %0 = stablehlo.constant dense<0x800000> : !w
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<0x1000000> : !w
  %3 = func.call @asif_mc_sig(%arg1) : (!w) -> !w
  %4 = stablehlo.select %1, %2, %3 : !b, !w
  %5 = stablehlo.constant dense<0> : !w
  %6 = stablehlo.compare NE, %arg2, %5, UNSIGNED : (!w, !w) -> !b
  %7 = stablehlo.constant dense<2> : !w
  %8 = stablehlo.multiply %7, %4 : !w
  %9 = stablehlo.constant dense<1> : !w
  %10 = stablehlo.add %8, %9 : !w
  %11 = stablehlo.multiply %arg0, %10 : !w
  %12 = stablehlo.multiply %7, %4 : !w
  %13 = stablehlo.subtract %12, %9 : !w
  %14 = stablehlo.multiply %arg0, %13 : !w
  %15 = stablehlo.subtract %5, %14 : !w
  %16 = stablehlo.select %6, %11, %15 : !b, !w
  return %16 : !w
}
"#

end AsIf.TPU.HLO
