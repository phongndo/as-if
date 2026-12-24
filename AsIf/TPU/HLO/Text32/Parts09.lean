import AsIf.MathCore.Source
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text32.Core1
import AsIf.TPU.HLO.Text32.Core2
import AsIf.TPU.HLO.Text32.Soft32

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math32.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text32 r#"func.func private @ASIF_BLOOM1_ACOS() -> !d {
  %0 = stablehlo.constant dense<0x842000029208202> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM2_ACOS() -> !d {
  %0 = stablehlo.constant dense<0x410004010a00a022> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @as_if_acosf_cr(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x80000000> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x7fffffff> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LT, %4, %3, UNSIGNED : (!w, !w) -> !b
  %6 = func.call @soft32_add(%arg0, %arg0) : (!w, !w) -> !w
  %7 = stablehlo.constant dense<0x3f800000> : !w
  %8 = stablehlo.compare LT, %7, %3, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.constant dense<0x7fc00000> : !w
  %10 = stablehlo.compare EQ, %3, %7, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.constant dense<0> : !w
  %12 = stablehlo.compare NE, %1, %11, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.constant dense<0x40490fdb> : !w
  %14 = stablehlo.select %12, %13, %11 : !b, !w
  %15 = stablehlo.constant dense<0x32000000> : !w
  %16 = stablehlo.compare LT, %3, %15, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.constant dense<0x3fc90fdb> : !w
  %18 = func.call @ASIF_BLOOM1_ACOS() : () -> !d
  %19 = stablehlo.constant dense<0x9e3779b1> : !w
  %20 = stablehlo.multiply %arg0, %19 : !w
  %21 = stablehlo.constant dense<26> : !w
  %22 = stablehlo.shift_right_logical %20, %21 : !w
  %23 = stablehlo.convert %22 : (!w) -> !d
  %24 = stablehlo.shift_right_logical %18, %23 : !d
  %25 = func.call @ASIF_BLOOM2_ACOS() : () -> !d
  %26 = stablehlo.constant dense<0x85ebca6b> : !w
  %27 = stablehlo.multiply %arg0, %26 : !w
  %28 = stablehlo.shift_right_logical %27, %21 : !w
  %29 = stablehlo.convert %28 : (!w) -> !d
  %30 = stablehlo.shift_right_logical %25, %29 : !d
  %31 = stablehlo.and %24, %30 : !d
  %32 = stablehlo.constant dense<1> : !d
  %33 = stablehlo.and %31, %32 : !d
  %34 = stablehlo.constant dense<0> : !d
  %35 = stablehlo.compare NE, %33, %34, UNSIGNED : (!d, !d) -> !b
  %36 = stablehlo.constant dense<0x328885a3> : !w
  %37 = stablehlo.compare EQ, %arg0, %36, UNSIGNED : (!w, !w) -> !b
  %38 = stablehlo.constant dense<true> : !b
  %39 = stablehlo.constant dense<false> : !b
  %40 = stablehlo.select %37, %38, %39 : !b, !b
  %41 = stablehlo.constant dense<0x39826222> : !w
  %42 = stablehlo.compare EQ, %arg0, %41, UNSIGNED : (!w, !w) -> !b
  %43 = stablehlo.constant dense<0x3fc907b5> : !w
  %44 = stablehlo.select %42, %38, %39 : !b, !b
  %45 = stablehlo.or %40, %44 : !b
  %46 = stablehlo.select %40, %17, %43 : !b, !w
  %47 = stablehlo.constant dense<0x39827222> : !w
  %48 = stablehlo.compare EQ, %arg0, %47, UNSIGNED : (!w, !w) -> !b
  %49 = stablehlo.constant dense<0x3fc907b3> : !w
  %50 = stablehlo.select %48, %38, %39 : !b, !b
  %51 = stablehlo.or %45, %50 : !b
  %52 = stablehlo.select %45, %46, %49 : !b, !w
  %53 = stablehlo.constant dense<0x3a3b4910> : !w
  %54 = stablehlo.compare EQ, %arg0, %53, UNSIGNED : (!w, !w) -> !b
  %55 = stablehlo.constant dense<0x3fc8f871> : !w
  %56 = stablehlo.select %54, %38, %39 : !b, !b
  %57 = stablehlo.or %51, %56 : !b
  %58 = stablehlo.select %51, %52, %55 : !b, !w
  %59 = stablehlo.constant dense<0x3db6ec75> : !w
  %60 = stablehlo.compare EQ, %arg0, %59, UNSIGNED : (!w, !w) -> !b
  %61 = stablehlo.constant dense<0x3fbd9d2b> : !w
  %62 = stablehlo.select %60, %38, %39 : !b, !b
  %63 = stablehlo.or %57, %62 : !b
  %64 = stablehlo.select %57, %58, %61 : !b, !w
  %65 = stablehlo.constant dense<0x3e0b7255> : !w
  %66 = stablehlo.compare EQ, %arg0, %65, UNSIGNED : (!w, !w) -> !b
  %67 = stablehlo.constant dense<0x3fb793a7> : !w
  %68 = stablehlo.select %66, %38, %39 : !b, !b
  %69 = stablehlo.or %63, %68 : !b
  %70 = stablehlo.select %63, %64, %67 : !b, !w
  %71 = stablehlo.constant dense<0x3f016902> : !w
  %72 = stablehlo.compare EQ, %arg0, %71, UNSIGNED : (!w, !w) -> !b
  %73 = stablehlo.constant dense<0x3f8539c1> : !w
  %74 = stablehlo.select %72, %38, %39 : !b, !b
  %75 = stablehlo.or %69, %74 : !b
  %76 = stablehlo.select %69, %70, %73 : !b, !w
  %77 = stablehlo.constant dense<0xb3ddde97> : !w
  %78 = stablehlo.compare EQ, %arg0, %77, UNSIGNED : (!w, !w) -> !b
  %79 = stablehlo.select %78, %38, %39 : !b, !b
  %80 = stablehlo.or %75, %79 : !b
  %81 = stablehlo.select %75, %76, %17 : !b, !w
  %82 = stablehlo.constant dense<0xbd56bd25> : !w
  %83 = stablehlo.compare EQ, %arg0, %82, UNSIGNED : (!w, !w) -> !b
  %84 = stablehlo.constant dense<0x3fcfc68d> : !w
  %85 = stablehlo.select %83, %38, %39 : !b, !b
  %86 = stablehlo.or %80, %85 : !b
  %87 = stablehlo.select %80, %81, %84 : !b, !w
  %88 = stablehlo.constant dense<0xbe6dff37> : !w
  %89 = stablehlo.compare EQ, %arg0, %88, UNSIGNED : (!w, !w) -> !b
  %90 = stablehlo.constant dense<0x3fe7160b> : !w
  %91 = stablehlo.select %89, %38, %39 : !b, !b
  %92 = stablehlo.or %86, %91 : !b
  %93 = stablehlo.select %86, %87, %90 : !b, !w
  %94 = stablehlo.constant dense<0xb33bbd2e> : !w
  %95 = stablehlo.constant dense<0x3f000000> : !w
  %96 = stablehlo.compare LE, %3, %95, UNSIGNED : (!w, !w) -> !b
  %97:2 = func.call @asif_df_2prod(%3, %3) : (!w, !w) -> (!w, !w)
  %98:2 = func.call @asif_df_mul_f(%97#0, %97#1, %3) : (!w, !w, !w) -> (!w, !w)
  %99:2 = func.call @asif_asin_poly_df(%97#0, %97#1) : (!w, !w) -> (!w, !w)
  %100:2 = func.call @asif_df_mul(%98#0, %98#1, %99#0, %99#1) : (!w, !w, !w, !w) -> (!w, !w)
  %101:2 = func.call @asif_df_add(%3, %11, %100#0, %100#1) : (!w, !w, !w, !w) -> (!w, !w)
  %102 = stablehlo.compare NE, %1, %11, UNSIGNED : (!w, !w) -> !b
  %103:2 = func.call @asif_df_add(%17, %94, %101#0, %101#1) : (!w, !w, !w, !w) -> (!w, !w)
  %104 = stablehlo.xor %101#0, %0 : !w
  %105 = stablehlo.xor %101#1, %0 : !w
  %106:2 = func.call @asif_df_add(%17, %94, %104, %105) : (!w, !w, !w, !w) -> (!w, !w)
  %107 = stablehlo.select %102, %103#0, %106#0 : !b, !w
  %108 = stablehlo.select %102, %103#1, %106#1 : !b, !w
  %109 = func.call @soft32_add(%107, %108) : (!w, !w) -> !w
  %110 = func.call @soft32_sub(%7, %3) : (!w, !w) -> !w
  %111 = func.call @soft32_mul(%110, %95) : (!w, !w) -> !w
  %112:2 = func.call @asif_sqrt_df(%111) : (!w) -> (!w, !w)
  %113:2 = func.call @asif_asin_poly_df(%111, %11) : (!w, !w) -> (!w, !w)
  %114:2 = func.call @asif_df_mul_f(%112#0, %112#1, %111) : (!w, !w, !w) -> (!w, !w)
  %115:2 = func.call @asif_df_mul(%114#0, %114#1, %113#0, %113#1) : (!w, !w, !w, !w) -> (!w, !w)
  %116:2 = func.call @asif_df_add(%112#0, %112#1, %115#0, %115#1) : (!w, !w, !w, !w) -> (!w, !w)
  %117 = stablehlo.constant dense<0x40000000> : !w
  %118 = func.call @soft32_mul(%117, %116#0) : (!w, !w) -> !w
  %119 = func.call @soft32_mul(%117, %116#1) : (!w, !w) -> !w
  %120 = stablehlo.compare NE, %1, %11, UNSIGNED : (!w, !w) -> !b
  %121 = stablehlo.not %120 : !b
  %122 = func.call @soft32_add(%118, %119) : (!w, !w) -> !w
  %123 = stablehlo.constant dense<0xb3bbbd2e> : !w
  %124 = stablehlo.xor %118, %0 : !w
  %125 = stablehlo.xor %119, %0 : !w
  %126:2 = func.call @asif_df_add(%13, %123, %124, %125) : (!w, !w, !w, !w) -> (!w, !w)
  %127 = func.call @soft32_add(%126#0, %126#1) : (!w, !w) -> !w
  %128 = stablehlo.select %121, %122, %127 : !b, !w
  %129 = stablehlo.select %96, %109, %128 : !b, !w
  %130 = stablehlo.select %92, %93, %129 : !b, !w
  %131 = stablehlo.select %35, %130, %129 : !b, !w
  %132 = stablehlo.select %16, %17, %131 : !b, !w
  %133 = stablehlo.select %10, %14, %132 : !b, !w
  %134 = stablehlo.select %8, %9, %133 : !b, !w
  %135 = stablehlo.select %5, %6, %134 : !b, !w
  return %135 : !w
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM1_TANPI() -> !d {
  %0 = stablehlo.constant dense<0x5000018000204900> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM2_TANPI() -> !d {
  %0 = stablehlo.constant dense<0x20069820020000> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @as_if_tanpif_cr(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x80000000> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x7fffffff> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LE, %4, %3, UNSIGNED : (!w, !w) -> !b
  %6 = func.call @soft32_sub(%arg0, %arg0) : (!w, !w) -> !w
  %7 = stablehlo.constant dense<0> : !w
  %8 = stablehlo.compare EQ, %3, %7, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.constant dense<0x4b800000> : !w
  %10 = stablehlo.compare LE, %9, %3, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.constant dense<0x4b000000> : !w
  %12 = stablehlo.compare LE, %11, %3, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.constant dense<1> : !w
  %14 = stablehlo.and %3, %13 : !w
  %15 = stablehlo.constant dense<31> : !w
  %16 = stablehlo.shift_left %14, %15 : !w
  %17 = stablehlo.xor %1, %16 : !w
  %18 = func.call @ASIF_BLOOM1_TANPI() : () -> !d
  %19 = stablehlo.constant dense<0x9e3779b1> : !w
  %20 = stablehlo.multiply %3, %19 : !w
  %21 = stablehlo.constant dense<26> : !w
  %22 = stablehlo.shift_right_logical %20, %21 : !w
  %23 = stablehlo.convert %22 : (!w) -> !d
  %24 = stablehlo.shift_right_logical %18, %23 : !d
  %25 = func.call @ASIF_BLOOM2_TANPI() : () -> !d
  %26 = stablehlo.constant dense<0x85ebca6b> : !w
  %27 = stablehlo.multiply %3, %26 : !w
  %28 = stablehlo.shift_right_logical %27, %21 : !w
  %29 = stablehlo.convert %28 : (!w) -> !d
  %30 = stablehlo.shift_right_logical %25, %29 : !d
  %31 = stablehlo.and %24, %30 : !d
  %32 = stablehlo.constant dense<1> : !d
  %33 = stablehlo.and %31, %32 : !d
  %34 = stablehlo.constant dense<0> : !d
  %35 = stablehlo.compare NE, %33, %34, UNSIGNED : (!d, !d) -> !b
  %36 = stablehlo.constant dense<0x34145060> : !w
  %37 = stablehlo.compare EQ, %3, %36, UNSIGNED : (!w, !w) -> !b
  %38 = stablehlo.constant dense<0x34e8f895> : !w
  %39 = stablehlo.xor %1, %38 : !w
  %40 = stablehlo.constant dense<true> : !b
  %41 = stablehlo.constant dense<false> : !b
  %42 = stablehlo.select %37, %40, %41 : !b, !b
  %43 = stablehlo.constant dense<0x344a79fe> : !w
  %44 = stablehlo.compare EQ, %3, %43, UNSIGNED : (!w, !w) -> !b
  %45 = stablehlo.constant dense<0x351f0652> : !w
  %46 = stablehlo.xor %1, %45 : !w
  %47 = stablehlo.select %44, %40, %41 : !b, !b
  %48 = stablehlo.or %42, %47 : !b
  %49 = stablehlo.select %42, %39, %46 : !b, !w
  %50 = stablehlo.constant dense<2> : !w
  %51 = stablehlo.constant dense<0x37c8dd2a> : !w
  %52 = stablehlo.compare EQ, %3, %51, UNSIGNED : (!w, !w) -> !b
  %53 = stablehlo.constant dense<0x389dc217> : !w
  %54 = stablehlo.xor %1, %53 : !w
  %55 = stablehlo.select %52, %40, %41 : !b, !b
  %56 = stablehlo.or %48, %55 : !b
  %57 = stablehlo.select %48, %49, %54 : !b, !w
  %58 = stablehlo.constant dense<3> : !w
  %59 = stablehlo.constant dense<0x37fb3117> : !w
  %60 = stablehlo.compare EQ, %3, %59, UNSIGNED : (!w, !w) -> !b
  %61 = stablehlo.constant dense<0x38c54919> : !w
  %62 = stablehlo.xor %1, %61 : !w
  %63 = stablehlo.select %60, %40, %41 : !b, !b
  %64 = stablehlo.or %56, %63 : !b
  %65 = stablehlo.select %56, %57, %62 : !b, !w
  %66 = stablehlo.constant dense<0x3980c199> : !w
  %67 = stablehlo.compare EQ, %3, %66, UNSIGNED : (!w, !w) -> !b
  %68 = stablehlo.constant dense<0x3a4a3ff7> : !w
  %69 = stablehlo.xor %1, %68 : !w
  %70 = stablehlo.select %67, %40, %41 : !b, !b
  %71 = stablehlo.or %64, %70 : !b
  %72 = stablehlo.select %64, %65, %69 : !b, !w
  %73 = stablehlo.constant dense<0x3bd91ee5> : !w
  %74 = stablehlo.compare EQ, %3, %73, UNSIGNED : (!w, !w) -> !b
  %75 = stablehlo.constant dense<0x3caa8d03> : !w
  %76 = stablehlo.xor %1, %75 : !w
  %77 = stablehlo.select %74, %40, %41 : !b, !b
  %78 = stablehlo.or %71, %77 : !b
  %79 = stablehlo.select %71, %72, %76 : !b, !w
  %80 = stablehlo.constant dense<0x3d68fef2> : !w
  %81 = stablehlo.compare EQ, %3, %80, UNSIGNED : (!w, !w) -> !b
  %82 = stablehlo.constant dense<0x3e38f7c0> : !w
  %83 = stablehlo.xor %1, %82 : !w
  %84 = stablehlo.select %81, %40, %41 : !b, !b
  %85 = stablehlo.or %78, %84 : !b
  %86 = stablehlo.select %78, %79, %83 : !b, !w
  %87 = stablehlo.constant dense<0x3ebb6201> : !w
  %88 = stablehlo.compare EQ, %3, %87, UNSIGNED : (!w, !w) -> !b
  %89 = stablehlo.constant dense<0x400eeb19> : !w
  %90 = stablehlo.xor %1, %89 : !w
  %91 = stablehlo.select %88, %40, %41 : !b, !b
  %92 = stablehlo.or %85, %91 : !b
  %93 = stablehlo.select %85, %86, %90 : !b, !w
  %94 = stablehlo.constant dense<0x33000000> : !w
  %95 = stablehlo.compare LT, %3, %94, UNSIGNED : (!w, !w) -> !b
  %96 = stablehlo.constant dense<0x800000> : !w
  %97 = stablehlo.compare LT, %3, %96, UNSIGNED : (!w, !w) -> !b
  %98 = stablehlo.or %3, %13 : !w
  %99 = stablehlo.count_leading_zeros %98 : !w
  %100 = stablehlo.constant dense<8> : !w
  %101 = stablehlo.subtract %99, %100 : !w
  %102 = stablehlo.constant dense<127> : !w
  %103 = stablehlo.constant dense<23> : !w
  %104 = stablehlo.shift_left %102, %103 : !w
  %105 = stablehlo.shift_left %3, %101 : !w
  %106 = stablehlo.constant dense<0x7fffff> : !w
  %107 = stablehlo.and %105, %106 : !w
  %108 = stablehlo.or %104, %107 : !w
  %109 = stablehlo.constant dense<0xffffff82> : !w
  %110 = stablehlo.subtract %109, %101 : !w
  %111 = stablehlo.shift_left %102, %103 : !w
  %112 = stablehlo.and %3, %106 : !w
  %113 = stablehlo.or %111, %112 : !w
  %114 = stablehlo.shift_right_logical %3, %103 : !w
  %115 = stablehlo.subtract %114, %102 : !w
  %116 = stablehlo.select %97, %108, %113 : !b, !w
  %117 = stablehlo.select %97, %110, %115 : !b, !w
  %118 = stablehlo.constant dense<0x40490fdb> : !w
  %119 = stablehlo.constant dense<0xb3bbbd2e> : !w
  %120:2 = func.call @asif_df_mul_f(%118, %119, %116) : (!w, !w, !w) -> (!w, !w)
  %121 = func.call @asif_mc_scale_df_pow2(%120#0, %120#1, %117) : (!w, !w, !w) -> !w
  %122 = stablehlo.or %1, %121 : !w
  %123 = stablehlo.constant dense<0x40000000> : !w
  %124 = func.call @soft32_mul(%3, %123) : (!w, !w) -> !w
  %125 = func.call @soft32_rint(%124) : (!w) -> !w
  %126 = func.call @soft32_to_i32(%125) : (!w) -> !w
  %127 = stablehlo.and %126, %58 : !w
  %128 = stablehlo.constant dense<0x3f000000> : !w
  %129 = func.call @soft32_mul(%128, %125) : (!w, !w) -> !w
  %130 = func.call @soft32_sub(%3, %129) : (!w, !w) -> !w
  %131 = func.call @soft32_eq(%130, %7) : (!w, !w) -> !b
  %132 = stablehlo.and %127, %13 : !w
  %133 = stablehlo.compare EQ, %132, %7, UNSIGNED : (!w, !w) -> !b
  %134 = stablehlo.and %127, %50 : !w
  %135 = stablehlo.compare NE, %134, %7, UNSIGNED : (!w, !w) -> !b
  %136 = stablehlo.select %135, %0, %7 : !b, !w
  %137 = stablehlo.xor %1, %136 : !w
  %138 = stablehlo.and %127, %50 : !w
  %139 = stablehlo.compare NE, %138, %7, UNSIGNED : (!w, !w) -> !b
  %140 = stablehlo.select %139, %0, %7 : !b, !w
  %141 = stablehlo.xor %1, %140 : !w
  %142 = stablehlo.xor %141, %4 : !w
  %143 = stablehlo.select %133, %137, %142 : !b, !w
  %144:2 = func.call @asif_df_mul_f(%118, %119, %130) : (!w, !w, !w) -> (!w, !w)
  %145:4 = func.call @asif_mc_sincos_reduced(%144#0, %144#1) : (!w, !w) -> (!w, !w, !w, !w)
  %146 = stablehlo.and %127, %13 : !w
  %147 = stablehlo.compare NE, %146, %7, UNSIGNED : (!w, !w) -> !b
  %148 = stablehlo.xor %145#2, %0 : !w
  %149 = stablehlo.xor %145#3, %0 : !w
  %150:2 = func.call @asif_df_div(%148, %149, %145#0, %145#1) : (!w, !w, !w, !w) -> (!w, !w)
  %151:2 = func.call @asif_df_div(%145#0, %145#1, %145#2, %145#3) : (!w, !w, !w, !w) -> (!w, !w)
  %152 = stablehlo.select %147, %150#0, %151#0 : !b, !w
  %153 = stablehlo.select %147, %150#1, %151#1 : !b, !w
  %154 = func.call @soft32_add(%152, %153) : (!w, !w) -> !w
  %155 = stablehlo.xor %154, %1 : !w
  %156 = stablehlo.select %131, %143, %155 : !b, !w
  %157 = stablehlo.select %95, %122, %156 : !b, !w
  %158 = stablehlo.select %92, %93, %157 : !b, !w
  %159 = stablehlo.select %35, %158, %157 : !b, !w
  %160 = stablehlo.select %12, %17, %159 : !b, !w
  %161 = stablehlo.select %10, %1, %160 : !b, !w
  %162 = stablehlo.select %8, %arg0, %161 : !b, !w
  %163 = stablehlo.select %5, %6, %162 : !b, !w
  return %163 : !w
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM1_EXP10M1() -> !d {
  %0 = stablehlo.constant dense<0x98841a0a411d787e> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM2_EXP10M1() -> !d {
  %0 = stablehlo.constant dense<0x8885777ac6923028> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @as_if_exp10m1f_cr(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x80000000> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x7fffffff> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LT, %4, %3, UNSIGNED : (!w, !w) -> !b
  %6 = func.call @soft32_add(%arg0, %arg0) : (!w, !w) -> !w
  %7 = stablehlo.constant dense<0> : !w
  %8 = stablehlo.compare EQ, %3, %7, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.compare NE, %1, %7, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0x41000000> : !w
  %11 = stablehlo.compare LE, %10, %3, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.and %9, %11 : !b
  %13 = stablehlo.constant dense<0x3f800000> : !w
  %14 = stablehlo.xor %13, %0 : !w
  %15 = stablehlo.compare NE, %1, %7, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.not %15 : !b
  %17 = stablehlo.constant dense<0x421a209b> : !w
  %18 = stablehlo.compare LE, %17, %3, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.and %16, %18 : !b
  %20 = func.call @ASIF_BLOOM1_EXP10M1() : () -> !d
  %21 = stablehlo.constant dense<0x9e3779b1> : !w
  %22 = stablehlo.multiply %arg0, %21 : !w
  %23 = stablehlo.constant dense<26> : !w
  %24 = stablehlo.shift_right_logical %22, %23 : !w
  %25 = stablehlo.convert %24 : (!w) -> !d
  %26 = stablehlo.shift_right_logical %20, %25 : !d
  %27 = func.call @ASIF_BLOOM2_EXP10M1() : () -> !d
  %28 = stablehlo.constant dense<0x85ebca6b> : !w
  %29 = stablehlo.multiply %arg0, %28 : !w
  %30 = stablehlo.shift_right_logical %29, %23 : !w
  %31 = stablehlo.convert %30 : (!w) -> !d
  %32 = stablehlo.shift_right_logical %27, %31 : !d
  %33 = stablehlo.and %26, %32 : !d
  %34 = stablehlo.constant dense<1> : !d
  %35 = stablehlo.and %33, %34 : !d
  %36 = stablehlo.constant dense<0> : !d
  %37 = stablehlo.compare NE, %35, %36, UNSIGNED : (!d, !d) -> !b
  %38 = stablehlo.constant dense<0x2c0d8e45> : !w
  %39 = stablehlo.compare EQ, %arg0, %38, UNSIGNED : (!w, !w) -> !b
  %40 = stablehlo.constant dense<1> : !w
  %41 = stablehlo.constant dense<0x2ca2f8d9> : !w
  %42 = stablehlo.constant dense<true> : !b
  %43 = stablehlo.constant dense<false> : !b
  %44 = stablehlo.select %39, %42, %43 : !b, !b
  %45 = stablehlo.constant dense<0x2c688eb3> : !w
  %46 = stablehlo.compare EQ, %arg0, %45, UNSIGNED : (!w, !w) -> !b
  %47 = stablehlo.constant dense<0x2d05deed> : !w
  %48 = stablehlo.select %46, %42, %43 : !b, !b
  %49 = stablehlo.or %44, %48 : !b
  %50 = stablehlo.select %44, %41, %47 : !b, !w
  %51 = stablehlo.constant dense<0x2f2fc918> : !w
  %52 = stablehlo.compare EQ, %arg0, %51, UNSIGNED : (!w, !w) -> !b
  %53 = stablehlo.constant dense<0x2fca616d> : !w
  %54 = stablehlo.select %52, %42, %43 : !b, !b
  %55 = stablehlo.or %49, %54 : !b
  %56 = stablehlo.select %49, %50, %53 : !b, !w
  %57 = stablehlo.constant dense<0x308c5659> : !w
  %58 = stablehlo.compare EQ, %arg0, %57, UNSIGNED : (!w, !w) -> !b
  %59 = stablehlo.constant dense<0x312191bd> : !w
  %60 = stablehlo.select %58, %42, %43 : !b, !b
  %61 = stablehlo.or %55, %60 : !b
  %62 = stablehlo.select %55, %56, %59 : !b, !w
  %63 = stablehlo.constant dense<0x320d362c> : !w
  %64 = stablehlo.compare EQ, %arg0, %63, UNSIGNED : (!w, !w) -> !b
  %65 = stablehlo.constant dense<0x32a2936d> : !w
  %66 = stablehlo.select %64, %42, %43 : !b, !b
  %67 = stablehlo.or %61, %66 : !b
  %68 = stablehlo.select %61, %62, %65 : !b, !w
  %69 = stablehlo.constant dense<0x32878b71> : !w
  %70 = stablehlo.compare EQ, %arg0, %69, UNSIGNED : (!w, !w) -> !b
  %71 = stablehlo.constant dense<0x331c0d35> : !w
  %72 = stablehlo.select %70, %42, %43 : !b, !b
  %73 = stablehlo.or %67, %72 : !b
  %74 = stablehlo.select %67, %68, %71 : !b, !w
  %75 = stablehlo.constant dense<0x3385f26d> : !w
  %76 = stablehlo.compare EQ, %arg0, %75, UNSIGNED : (!w, !w) -> !b
  %77 = stablehlo.constant dense<0x341a3651> : !w
  %78 = stablehlo.select %76, %42, %43 : !b, !b
  %79 = stablehlo.or %73, %78 : !b
  %80 = stablehlo.select %73, %74, %77 : !b, !w
  %81 = stablehlo.constant dense<0x341a766e> : !w
  %82 = stablehlo.compare EQ, %arg0, %81, UNSIGNED : (!w, !w) -> !b
  %83 = stablehlo.constant dense<0x34b1d4e9> : !w
  %84 = stablehlo.select %82, %42, %43 : !b, !b
  %85 = stablehlo.or %79, %84 : !b
  %86 = stablehlo.select %79, %80, %83 : !b, !w
  %87 = stablehlo.constant dense<8> : !w
  %88 = stablehlo.constant dense<0x368018f2> : !w
  %89 = stablehlo.compare EQ, %arg0, %88, UNSIGNED : (!w, !w) -> !b
  %90 = stablehlo.constant dense<0x37137a71> : !w
  %91 = stablehlo.select %89, %42, %43 : !b, !b
  %92 = stablehlo.or %85, %91 : !b
  %93 = stablehlo.select %85, %86, %90 : !b, !w
  %94 = stablehlo.constant dense<0x3729fb43> : !w
  %95 = stablehlo.compare EQ, %arg0, %94, UNSIGNED : (!w, !w) -> !b
  %96 = stablehlo.constant dense<0x37c3b361> : !w
  %97 = stablehlo.select %95, %42, %43 : !b, !b
  %98 = stablehlo.or %92, %97 : !b
  %99 = stablehlo.select %92, %93, %96 : !b, !w
  %100 = stablehlo.constant dense<0x3bde7cc1> : !w
  %101 = stablehlo.compare EQ, %arg0, %100, UNSIGNED : (!w, !w) -> !b
  %102 = stablehlo.constant dense<0x3c811495> : !w
  %103 = stablehlo.select %101, %42, %43 : !b, !b
  %104 = stablehlo.or %98, %103 : !b
  %105 = stablehlo.select %98, %99, %102 : !b, !w
  %106 = stablehlo.constant dense<0x3cda9162> : !w
  %107 = stablehlo.compare EQ, %arg0, %106, UNSIGNED : (!w, !w) -> !b
  %108 = stablehlo.constant dense<0x3d81c351> : !w
  %109 = stablehlo.select %107, %42, %43 : !b, !b
  %110 = stablehlo.or %104, %109 : !b
  %111 = stablehlo.select %104, %105, %108 : !b, !w
  %112 = stablehlo.constant dense<0x3dda7ecc> : !w
  %113 = stablehlo.compare EQ, %arg0, %112, UNSIGNED : (!w, !w) -> !b
  %114 = stablehlo.constant dense<0x3e8e9251> : !w
  %115 = stablehlo.select %113, %42, %43 : !b, !b
  %116 = stablehlo.or %110, %115 : !b
  %117 = stablehlo.select %110, %111, %114 : !b, !w
  %118 = stablehlo.constant dense<0x3df7de38> : !w
  %119 = stablehlo.compare EQ, %arg0, %118, UNSIGNED : (!w, !w) -> !b
  %120 = stablehlo.constant dense<0x3ea48c8e> : !w
  %121 = stablehlo.select %119, %42, %43 : !b, !b
  %122 = stablehlo.or %116, %121 : !b
  %123 = stablehlo.select %116, %117, %120 : !b, !w
  %124 = stablehlo.constant dense<0x3ee25e60> : !w
  %125 = stablehlo.compare EQ, %arg0, %124, UNSIGNED : (!w, !w) -> !b
  %126 = stablehlo.constant dense<0x3fe24583> : !w
  %127 = stablehlo.select %125, %42, %43 : !b, !b
  %128 = stablehlo.or %122, %127 : !b
  %129 = stablehlo.select %122, %123, %126 : !b, !w
  %130 = stablehlo.constant dense<0x4130c914> : !w
  %131 = stablehlo.compare EQ, %arg0, %130, UNSIGNED : (!w, !w) -> !b
  %132 = stablehlo.constant dense<0x51d08e2f> : !w
  %133 = stablehlo.select %131, %42, %43 : !b, !b
  %134 = stablehlo.or %128, %133 : !b
  %135 = stablehlo.select %128, %129, %132 : !b, !w
  %136 = stablehlo.constant dense<0x416f5583> : !w
  %137 = stablehlo.compare EQ, %arg0, %136, UNSIGNED : (!w, !w) -> !b
  %138 = stablehlo.constant dense<0x584e97fd> : !w
  %139 = stablehlo.select %137, %42, %43 : !b, !b
  %140 = stablehlo.or %134, %139 : !b
  %141 = stablehlo.select %134, %135, %138 : !b, !w
  %142 = stablehlo.constant dense<0x418f3822> : !w
  %143 = stablehlo.compare EQ, %arg0, %142, UNSIGNED : (!w, !w) -> !b
  %144 = stablehlo.constant dense<0x5d315b72> : !w
  %145 = stablehlo.select %143, %42, %43 : !b, !b
  %146 = stablehlo.or %140, %145 : !b
  %147 = stablehlo.select %140, %141, %144 : !b, !w
  %148 = stablehlo.constant dense<0x41bbba0e> : !w
  %149 = stablehlo.compare EQ, %arg0, %148, UNSIGNED : (!w, !w) -> !b
  %150 = stablehlo.constant dense<0x6677991d> : !w
  %151 = stablehlo.select %149, %42, %43 : !b, !b
  %152 = stablehlo.or %146, %151 : !b
  %153 = stablehlo.select %146, %147, %150 : !b, !w
  %154 = stablehlo.constant dense<0x41f43bf0> : !w
  %155 = stablehlo.compare EQ, %arg0, %154, UNSIGNED : (!w, !w) -> !b
  %156 = stablehlo.constant dense<0x722ac8a9> : !w
  %157 = stablehlo.select %155, %42, %43 : !b, !b
  %158 = stablehlo.or %152, %157 : !b
  %159 = stablehlo.select %152, %153, %156 : !b, !w
  %160 = stablehlo.constant dense<0x420bf42d> : !w
  %161 = stablehlo.compare EQ, %arg0, %160, UNSIGNED : (!w, !w) -> !b
  %162 = stablehlo.constant dense<0x79960826> : !w
  %163 = stablehlo.select %161, %42, %43 : !b, !b
  %164 = stablehlo.or %158, %163 : !b
  %165 = stablehlo.select %158, %159, %162 : !b, !w
  %166 = stablehlo.constant dense<0xabe7e7ba> : !w
  %167 = stablehlo.compare EQ, %arg0, %166, UNSIGNED : (!w, !w) -> !b
  %168 = stablehlo.constant dense<0xac857ecf> : !w
  %169 = stablehlo.select %167, %42, %43 : !b, !b
  %170 = stablehlo.or %164, %169 : !b
  %171 = stablehlo.select %164, %165, %168 : !b, !w
  %172 = stablehlo.constant dense<0xac40fb72> : !w
  %173 = stablehlo.compare EQ, %arg0, %172, UNSIGNED : (!w, !w) -> !b
  %174 = stablehlo.constant dense<0xacde2dd1> : !w
  %175 = stablehlo.select %173, %42, %43 : !b, !b
  %176 = stablehlo.or %170, %175 : !b
  %177 = stablehlo.select %170, %171, %174 : !b, !w
  %178 = stablehlo.constant dense<23> : !w
  %179 = stablehlo.constant dense<0xad02c566> : !w
  %180 = stablehlo.compare EQ, %arg0, %179, UNSIGNED : (!w, !w) -> !b
  %181 = stablehlo.constant dense<0xad968e47> : !w
  %182 = stablehlo.select %180, %42, %43 : !b, !b
  %183 = stablehlo.or %176, %182 : !b
  %184 = stablehlo.select %176, %177, %181 : !b, !w
  %185 = stablehlo.constant dense<0xaf57b2a6> : !w
  %186 = stablehlo.compare EQ, %arg0, %185, UNSIGNED : (!w, !w) -> !b
  %187 = stablehlo.constant dense<0xaff854d1> : !w
  %188 = stablehlo.select %186, %42, %43 : !b, !b
  %189 = stablehlo.or %183, %188 : !b
  %190 = stablehlo.select %183, %184, %187 : !b, !w
  %191 = stablehlo.constant dense<0xb4549435> : !w
  %192 = stablehlo.compare EQ, %arg0, %191, UNSIGNED : (!w, !w) -> !b
  %193 = stablehlo.constant dense<0xb4f4bd91> : !w
  %194 = stablehlo.select %192, %42, %43 : !b, !b
  %195 = stablehlo.or %189, %194 : !b
  %196 = stablehlo.select %189, %190, %193 : !b, !w
  %197 = stablehlo.constant dense<0xb69e61fe> : !w
  %198 = stablehlo.compare EQ, %arg0, %197, UNSIGNED : (!w, !w) -> !b
  %199 = stablehlo.constant dense<0xb736580c> : !w
  %200 = stablehlo.select %198, %42, %43 : !b, !b
  %201 = stablehlo.or %195, %200 : !b
  %202 = stablehlo.select %195, %196, %199 : !b, !w
  %203 = stablehlo.constant dense<0xb6a23516> : !w
  %204 = stablehlo.compare EQ, %arg0, %203, UNSIGNED : (!w, !w) -> !b
  %205 = stablehlo.constant dense<0xb73abf41> : !w
  %206 = stablehlo.select %204, %42, %43 : !b, !b
  %207 = stablehlo.or %201, %206 : !b
  %208 = stablehlo.select %201, %202, %205 : !b, !w
  %209 = stablehlo.constant dense<0xb9df9a10> : !w
  %210 = stablehlo.compare EQ, %arg0, %209, UNSIGNED : (!w, !w) -> !b
  %211 = stablehlo.constant dense<0xba80a701> : !w
  %212 = stablehlo.select %210, %42, %43 : !b, !b
  %213 = stablehlo.or %207, %212 : !b
  %214 = stablehlo.select %207, %208, %211 : !b, !w
  %215 = stablehlo.constant dense<0xbc80c91d> : !w
  %216 = stablehlo.compare EQ, %arg0, %215, UNSIGNED : (!w, !w) -> !b
  %217 = stablehlo.constant dense<0xbd119e4f> : !w
  %218 = stablehlo.select %216, %42, %43 : !b, !b
  %219 = stablehlo.or %213, %218 : !b
  %220 = stablehlo.select %213, %214, %217 : !b, !w
  %221 = stablehlo.constant dense<0xbdc2e771> : !w
  %222 = stablehlo.compare EQ, %arg0, %221, UNSIGNED : (!w, !w) -> !b
  %223 = stablehlo.constant dense<0xbe4981eb> : !w
  %224 = stablehlo.select %222, %42, %43 : !b, !b
  %225 = stablehlo.or %219, %224 : !b
  %226 = stablehlo.select %219, %220, %223 : !b, !w
  %227 = stablehlo.constant dense<0xbdf69782> : !w
  %228 = stablehlo.compare EQ, %arg0, %227, UNSIGNED : (!w, !w) -> !b
  %229 = stablehlo.constant dense<0xbe77f155> : !w
  %230 = stablehlo.select %228, %42, %43 : !b, !b
  %231 = stablehlo.or %225, %230 : !b
  %232 = stablehlo.select %225, %226, %229 : !b, !w
  %233 = stablehlo.constant dense<0x25000000> : !w
  %234 = stablehlo.compare LT, %3, %233, UNSIGNED : (!w, !w) -> !b
  %235 = stablehlo.constant dense<0x800000> : !w
  %236 = stablehlo.compare LT, %3, %235, UNSIGNED : (!w, !w) -> !b
  %237 = stablehlo.or %3, %40 : !w
  %238 = stablehlo.count_leading_zeros %237 : !w
  %239 = stablehlo.subtract %238, %87 : !w
  %240 = stablehlo.constant dense<127> : !w
  %241 = stablehlo.shift_left %240, %178 : !w
  %242 = stablehlo.shift_left %3, %239 : !w
  %243 = stablehlo.constant dense<0x7fffff> : !w
  %244 = stablehlo.and %242, %243 : !w
  %245 = stablehlo.or %241, %244 : !w
  %246 = stablehlo.constant dense<0xffffff82> : !w
  %247 = stablehlo.subtract %246, %239 : !w
  %248 = stablehlo.shift_left %240, %178 : !w
  %249 = stablehlo.and %3, %243 : !w
  %250 = stablehlo.or %248, %249 : !w
  %251 = stablehlo.shift_right_logical %3, %178 : !w
  %252 = stablehlo.subtract %251, %240 : !w
  %253 = stablehlo.select %236, %245, %250 : !b, !w
  %254 = stablehlo.select %236, %247, %252 : !b, !w
  %255 = stablehlo.constant dense<0x40135d8e> : !w
  %256 = stablehlo.constant dense<0xb309555d> : !w
  %257:2 = func.call @asif_df_mul_f(%255, %256, %253) : (!w, !w, !w) -> (!w, !w)
  %258 = func.call @asif_mc_scale_df_pow2(%257#0, %257#1, %254) : (!w, !w, !w) -> !w
  %259 = stablehlo.or %1, %258 : !w
  %260 = stablehlo.constant dense<0x3e000000> : !w
  %261 = stablehlo.compare LE, %3, %260, UNSIGNED : (!w, !w) -> !b
  %262:2 = func.call @asif_df_mul_f(%255, %256, %arg0) : (!w, !w, !w) -> (!w, !w)
  %263:2 = func.call @asif_df_mul(%262#0, %262#1, %262#0, %262#1) : (!w, !w, !w, !w) -> (!w, !w)
  %264 = stablehlo.constant dense<0x3493f27e> : !w
  %265 = stablehlo.constant dense<0x3638ef1d> : !w
  %266 = func.call @soft32_fma(%262#0, %264, %265) : (!w, !w, !w) -> !w
  %267 = stablehlo.constant dense<0x37d00d01> : !w
  %268 = func.call @soft32_fma(%262#0, %266, %267) : (!w, !w, !w) -> !w
  %269 = stablehlo.constant dense<0x39500d01> : !w
  %270 = func.call @soft32_fma(%262#0, %268, %269) : (!w, !w, !w) -> !w
  %271 = stablehlo.constant dense<0x3ab60b61> : !w
  %272 = stablehlo.constant dense<0xae13e93f> : !w
  %273 = func.call @soft32_mul(%262#0, %270) : (!w, !w) -> !w
  %274:2 = func.call @asif_df_add_f(%271, %272, %273) : (!w, !w, !w) -> (!w, !w)
  %275 = stablehlo.constant dense<0x3c088889> : !w
  %276 = stablehlo.constant dense<0xafeeeeef> : !w
  %277:2 = func.call @asif_df_mul(%274#0, %274#1, %262#0, %262#1) : (!w, !w, !w, !w) -> (!w, !w)
  %278:2 = func.call @asif_df_add(%275, %276, %277#0, %277#1) : (!w, !w, !w, !w) -> (!w, !w)
  %279 = stablehlo.constant dense<0x3d2aaaab> : !w
  %280 = stablehlo.constant dense<0xb0aaaaab> : !w
  %281:2 = func.call @asif_df_mul(%278#0, %278#1, %262#0, %262#1) : (!w, !w, !w, !w) -> (!w, !w)
  %282:2 = func.call @asif_df_add(%279, %280, %281#0, %281#1) : (!w, !w, !w, !w) -> (!w, !w)
  %283 = stablehlo.constant dense<0x3e2aaaab> : !w
  %284 = stablehlo.constant dense<0xb1aaaaab> : !w
  %285:2 = func.call @asif_df_mul(%282#0, %282#1, %262#0, %262#1) : (!w, !w, !w, !w) -> (!w, !w)
  %286:2 = func.call @asif_df_add(%283, %284, %285#0, %285#1) : (!w, !w, !w, !w) -> (!w, !w)
  %287 = stablehlo.constant dense<0x3f000000> : !w
  %288:2 = func.call @asif_df_mul(%286#0, %286#1, %262#0, %262#1) : (!w, !w, !w, !w) -> (!w, !w)
  %289:2 = func.call @asif_df_add(%287, %7, %288#0, %288#1) : (!w, !w, !w, !w) -> (!w, !w)
  %290:2 = func.call @asif_df_mul(%263#0, %263#1, %289#0, %289#1) : (!w, !w, !w, !w) -> (!w, !w)
  %291:2 = func.call @asif_df_add(%262#0, %262#1, %290#0, %290#1) : (!w, !w, !w, !w) -> (!w, !w)
  %292 = func.call @soft32_add(%291#0, %291#1) : (!w, !w) -> !w
  %293 = stablehlo.constant dense<0x40549a78> : !w
  %294 = stablehlo.constant dense<0x33979a37> : !w
  %295:2 = func.call @asif_df_mul_f(%293, %294, %arg0) : (!w, !w, !w) -> (!w, !w)
  %296 = stablehlo.constant dense<0x42800000> : !w
  %297 = func.call @soft32_mul(%295#0, %296) : (!w, !w) -> !w
  %298 = func.call @soft32_rint(%297) : (!w) -> !w
  %299 = func.call @soft32_to_i32(%298) : (!w) -> !w
  %300 = stablehlo.bitcast_convert %299 : (!w) -> !s
  %301 = stablehlo.constant dense<6> : !s
  %302 = stablehlo.shift_right_arithmetic %300, %301 : !s
  %303 = stablehlo.bitcast_convert %302 : (!s) -> !w
  %304 = stablehlo.constant dense<63> : !w
  %305 = stablehlo.and %299, %304 : !w
  %306 = stablehlo.xor %298, %0 : !w
  %307 = stablehlo.constant dense<0x3c800000> : !w
  %308 = func.call @soft32_mul(%306, %307) : (!w, !w) -> !w
  %309:2 = func.call @asif_df_add_f(%295#0, %295#1, %308) : (!w, !w, !w) -> (!w, !w)
  %310 = stablehlo.constant dense<[0x3f800000, 0x3f8164d2, 0x3f82cd87, 0x3f843a29, 0x3f85aac3, 0x3f871f62, 0x3f88980f, 0x3f8a14d5, 0x3f8b95c2, 0x3f8d1adf, 0x3f8ea43a, 0x3f9031dc, 0x3f91c3d3, 0x3f935a2b, 0x3f94f4f0, 0x3f96942d, 0x3f9837f0, 0x3f99e046, 0x3f9b8d3a, 0x3f9d3eda, 0x3f9ef532, 0x3fa0b051, 0x3fa27043, 0x3fa43516, 0x3fa5fed7, 0x3fa7cd94, 0x3fa9a15b, 0x3fab7a3a, 0x3fad583f, 0x3faf3b79, 0x3fb123f6, 0x3fb311c4, 0x3fb504f3, 0x3fb6fd92, 0x3fb8fbaf, 0x3fbaff5b, 0x3fbd08a4, 0x3fbf179a, 0x3fc12c4d, 0x3fc346cd, 0x3fc5672a, 0x3fc78d75, 0x3fc9b9be, 0x3fcbec15, 0x3fce248c, 0x3fd06334, 0x3fd2a81e, 0x3fd4f35b, 0x3fd744fd, 0x3fd99d16, 0x3fdbfbb8, 0x3fde60f5, 0x3fe0ccdf, 0x3fe33f89, 0x3fe5b907, 0x3fe8396a, 0x3feac0c7, 0x3fed4f30, 0x3fefe4ba, 0x3ff28177, 0x3ff5257d, 0x3ff7d0df, 0x3ffa83b3, 0x3ffd3e0c]> : tensor<64xui32>
  %311 = stablehlo.reshape %305 : (!w) -> !w1
  %312 = "stablehlo.gather"(%310, %311) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<64xui32>, !w1) -> !w
  %313 = stablehlo.constant dense<64> : !w
  %314 = stablehlo.compare LT, %305, %313, UNSIGNED : (!w, !w) -> !b
  %315 = stablehlo.select %314, %312, %7 : !b, !w
  %316 = stablehlo.constant dense<[0, 0xb1c43fd0, 0xb34ea7a9, 0xb2f14c87, 0x334f9891, 0xb352c2e6, 0xb37eda4b, 0x336a92de, 0xb260aba1, 0x3336fcb7, 0xb3697465, 0x330628cd, 0x33675624, 0x32bc4f9c, 0xb32e0212, 0x32dc8061, 0x33231b71, 0xb359be90, 0xb30c5563, 0xb331a601, 0x33412342, 0x31fb9715, 0x30c3125a, 0xb323ec33, 0xb32c9d5e, 0xb3162d36, 0xb3162b08, 0xb314ad82, 0xb22deaf6, 0xb3252deb, 0xb37c5aa8, 0x32154889, 0x32cfe77a, 0xb266b974, 0x330ec5f7, 0xb31bd983, 0xb3414fe8, 0xb3130b1a, 0xb2d6663e, 0xb2976da2, 0x320aa837, 0xb2dd5119, 0xb37323a2, 0xb006c6c2, 0x3228fc24, 0xb2944353, 0xb35c1daa, 0xb3286024, 0xb2d4a58a, 0xb2f61d41, 0xb3504a1c, 0xb37b43e3, 0xb21eab59, 0x33657d15, 0xb2441be6, 0x33207898, 0xb24116de, 0x3276cca1, 0xb348464a, 0x32f167ff, 0x32292436, 0x336615a2, 0xb2923758, 0x31cf486c]> : tensor<64xui32>
  %317 = stablehlo.reshape %305 : (!w) -> !w1
  %318 = "stablehlo.gather"(%316, %317) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<64xui32>, !w1) -> !w
  %319 = stablehlo.compare LT, %305, %313, UNSIGNED : (!w, !w) -> !b
  %320 = stablehlo.select %319, %318, %7 : !b, !w
  %321 = stablehlo.constant dense<0x39218489> : !w
  %322 = stablehlo.constant dense<0x3aaec3ff> : !w
  %323 = func.call @soft32_fma(%309#0, %321, %322) : (!w, !w, !w) -> !w
  %324 = stablehlo.constant dense<0x3c1d955b> : !w
  %325 = func.call @soft32_fma(%309#0, %323, %324) : (!w, !w, !w) -> !w
  %326 = stablehlo.constant dense<0x3d635847> : !w
  %327 = stablehlo.constant dense<0xb08fb5f4> : !w
  %328 = func.call @soft32_mul(%309#0, %325) : (!w, !w) -> !w
  %329:2 = func.call @asif_df_add_f(%326, %327, %328) : (!w, !w, !w) -> (!w, !w)
  %330 = stablehlo.constant dense<0x3e75fdf0> : !w
  %331 = stablehlo.constant dense<0xaf7a74e3> : !w
  %332:2 = func.call @asif_df_mul(%329#0, %329#1, %309#0, %309#1) : (!w, !w, !w, !w) -> (!w, !w)
  %333:2 = func.call @asif_df_add(%330, %331, %332#0, %332#1) : (!w, !w, !w, !w) -> (!w, !w)
  %334 = stablehlo.constant dense<0x3f317218> : !w
  %335 = stablehlo.constant dense<0xb102e308> : !w
  %336:2 = func.call @asif_df_mul(%333#0, %333#1, %309#0, %309#1) : (!w, !w, !w, !w) -> (!w, !w)
  %337:2 = func.call @asif_df_add(%334, %335, %336#0, %336#1) : (!w, !w, !w, !w) -> (!w, !w)
  %338:2 = func.call @asif_df_mul(%337#0, %337#1, %309#0, %309#1) : (!w, !w, !w, !w) -> (!w, !w)
  %339:2 = func.call @asif_df_mul(%315, %320, %338#0, %338#1) : (!w, !w, !w, !w) -> (!w, !w)
  %340:2 = func.call @asif_df_add(%315, %320, %339#0, %339#1) : (!w, !w, !w, !w) -> (!w, !w)
  %341 = stablehlo.constant dense<50> : !w
  %342 = stablehlo.bitcast_convert %341 : (!w) -> !s
  %343 = stablehlo.bitcast_convert %303 : (!w) -> !s
  %344 = stablehlo.compare LE, %342, %343, SIGNED : (!s, !s) -> !b
  %345 = func.call @asif_mc_scale_df_pow2(%340#0, %340#1, %303) : (!w, !w, !w) -> !w
  %346 = stablehlo.add %303, %240 : !w
  %347 = stablehlo.shift_left %346, %178 : !w
  %348 = func.call @soft32_mul(%340#0, %347) : (!w, !w) -> !w
  %349 = func.call @soft32_mul(%340#1, %347) : (!w, !w) -> !w
  %350 = stablehlo.xor %13, %0 : !w
  %351:2 = func.call @asif_df_add_f(%348, %349, %350) : (!w, !w, !w) -> (!w, !w)
  %352 = func.call @soft32_add(%351#0, %351#1) : (!w, !w) -> !w
  %353 = stablehlo.select %344, %345, %352 : !b, !w
  %354 = stablehlo.select %261, %292, %353 : !b, !w
  %355 = stablehlo.select %234, %259, %354 : !b, !w
  %356 = stablehlo.select %231, %232, %355 : !b, !w
  %357 = stablehlo.select %37, %356, %355 : !b, !w
  %358 = stablehlo.select %19, %4, %357 : !b, !w
  %359 = stablehlo.select %12, %14, %358 : !b, !w
  %360 = stablehlo.select %8, %arg0, %359 : !b, !w
  %361 = stablehlo.select %5, %6, %360 : !b, !w
  return %361 : !w
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM1_ERFCX() -> !d {
  %0 = stablehlo.constant dense<0x52ca4689048109> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM2_ERFCX() -> !d {
  %0 = stablehlo.constant dense<0x50062011850078d0> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @as_if_erfcxf_cr(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x80000000> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LT, %4, %1, UNSIGNED : (!w, !w) -> !b
  %6 = func.call @soft32_add(%arg0, %arg0) : (!w, !w) -> !w
  %7 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare NE, %3, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.select %9, %4, %8 : !b, !w
  %11 = stablehlo.constant dense<0x32800000> : !w
  %12 = stablehlo.compare LT, %1, %11, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.constant dense<0x3f800000> : !w
  %14 = stablehlo.compare NE, %3, %8, UNSIGNED : (!w, !w) -> !b
  %15 = stablehlo.constant dense<0x41166666> : !w
  %16 = stablehlo.xor %15, %2 : !w
  %17 = func.call @soft32_le(%arg0, %16) : (!w, !w) -> !b
  %18 = stablehlo.and %14, %17 : !b
  %19 = func.call @ASIF_BLOOM1_ERFCX() : () -> !d
  %20 = stablehlo.constant dense<0x9e3779b1> : !w
  %21 = stablehlo.multiply %arg0, %20 : !w
  %22 = stablehlo.constant dense<26> : !w
  %23 = stablehlo.shift_right_logical %21, %22 : !w
  %24 = stablehlo.convert %23 : (!w) -> !d
  %25 = stablehlo.shift_right_logical %19, %24 : !d
  %26 = func.call @ASIF_BLOOM2_ERFCX() : () -> !d
  %27 = stablehlo.constant dense<0x85ebca6b> : !w
  %28 = stablehlo.multiply %arg0, %27 : !w
  %29 = stablehlo.shift_right_logical %28, %22 : !w
  %30 = stablehlo.convert %29 : (!w) -> !d
  %31 = stablehlo.shift_right_logical %26, %30 : !d
  %32 = stablehlo.and %25, %31 : !d
  %33 = stablehlo.constant dense<1> : !d
  %34 = stablehlo.and %32, %33 : !d
  %35 = stablehlo.constant dense<0> : !d
  %36 = stablehlo.compare NE, %34, %35, UNSIGNED : (!d, !d) -> !b
  %37 = stablehlo.constant dense<0x3e723653> : !w
  %38 = stablehlo.compare EQ, %arg0, %37, UNSIGNED : (!w, !w) -> !b
  %39 = stablehlo.constant dense<1> : !w
  %40 = stablehlo.constant dense<0x3f47cc43> : !w
  %41 = stablehlo.constant dense<true> : !b
  %42 = stablehlo.constant dense<false> : !b
  %43 = stablehlo.select %38, %41, %42 : !b, !b
  %44 = stablehlo.constant dense<0x3f3a8ed5> : !w
  %45 = stablehlo.compare EQ, %arg0, %44, UNSIGNED : (!w, !w) -> !b
  %46 = stablehlo.constant dense<0x3f03ce3d> : !w
  %47 = stablehlo.select %45, %41, %42 : !b, !b
  %48 = stablehlo.or %43, %47 : !b
  %49 = stablehlo.select %43, %40, %46 : !b, !w
  %50 = stablehlo.constant dense<0x3f704786> : !w
  %51 = stablehlo.compare EQ, %arg0, %50, UNSIGNED : (!w, !w) -> !b
  %52 = stablehlo.constant dense<0x3ee3d215> : !w
  %53 = stablehlo.select %51, %41, %42 : !b, !b
  %54 = stablehlo.or %48, %53 : !b
  %55 = stablehlo.select %48, %49, %52 : !b, !w
  %56 = stablehlo.constant dense<0x3f8fce4e> : !w
  %57 = stablehlo.compare EQ, %arg0, %56, UNSIGNED : (!w, !w) -> !b
  %58 = stablehlo.constant dense<0x3ecac84d> : !w
  %59 = stablehlo.select %57, %41, %42 : !b, !b
  %60 = stablehlo.or %54, %59 : !b
  %61 = stablehlo.select %54, %55, %58 : !b, !w
  %62 = stablehlo.constant dense<0x3febd466> : !w
  %63 = stablehlo.compare EQ, %arg0, %62, UNSIGNED : (!w, !w) -> !b
  %64 = stablehlo.constant dense<0x3e8bf17d> : !w
  %65 = stablehlo.select %63, %41, %42 : !b, !b
  %66 = stablehlo.or %60, %65 : !b
  %67 = stablehlo.select %60, %61, %64 : !b, !w
  %68 = stablehlo.constant dense<0x40322af2> : !w
  %69 = stablehlo.compare EQ, %arg0, %68, UNSIGNED : (!w, !w) -> !b
  %70 = stablehlo.constant dense<0x3e4423bf> : !w
  %71 = stablehlo.select %69, %41, %42 : !b, !b
  %72 = stablehlo.or %66, %71 : !b
  %73 = stablehlo.select %66, %67, %70 : !b, !w
  %74 = stablehlo.constant dense<6> : !w
  %75 = stablehlo.constant dense<0x40576047> : !w
  %76 = stablehlo.compare EQ, %arg0, %75, UNSIGNED : (!w, !w) -> !b
  %77 = stablehlo.constant dense<0x3e24ed83> : !w
  %78 = stablehlo.select %76, %41, %42 : !b, !b
  %79 = stablehlo.or %72, %78 : !b
  %80 = stablehlo.select %72, %73, %77 : !b, !w
  %81 = stablehlo.constant dense<7> : !w
  %82 = stablehlo.constant dense<0x40d1ea77> : !w
  %83 = stablehlo.compare EQ, %arg0, %82, UNSIGNED : (!w, !w) -> !b
  %84 = stablehlo.constant dense<0x3dae295d> : !w
  %85 = stablehlo.select %83, %41, %42 : !b, !b
  %86 = stablehlo.or %79, %85 : !b
  %87 = stablehlo.select %79, %80, %84 : !b, !w
  %88 = stablehlo.constant dense<8> : !w
  %89 = stablehlo.constant dense<0x41016f41> : !w
  %90 = stablehlo.compare EQ, %arg0, %89, UNSIGNED : (!w, !w) -> !b
  %91 = stablehlo.constant dense<0x3d8dc3b9> : !w
  %92 = stablehlo.select %90, %41, %42 : !b, !b
  %93 = stablehlo.or %86, %92 : !b
  %94 = stablehlo.select %86, %87, %91 : !b, !w
  %95 = stablehlo.constant dense<9> : !w
  %96 = stablehlo.constant dense<0x419972ac> : !w
  %97 = stablehlo.compare EQ, %arg0, %96, UNSIGNED : (!w, !w) -> !b
  %98 = stablehlo.constant dense<0x3cf0a21f> : !w
  %99 = stablehlo.select %97, %41, %42 : !b, !b
  %100 = stablehlo.or %93, %99 : !b
  %101 = stablehlo.select %93, %94, %98 : !b, !w
  %102 = stablehlo.constant dense<10> : !w
  %103 = stablehlo.constant dense<0x4a1d88b1> : !w
  %104 = stablehlo.compare EQ, %arg0, %103, UNSIGNED : (!w, !w) -> !b
  %105 = stablehlo.constant dense<0x346ab5a7> : !w
  %106 = stablehlo.select %104, %41, %42 : !b, !b
  %107 = stablehlo.or %100, %106 : !b
  %108 = stablehlo.select %100, %101, %105 : !b, !w
  %109 = stablehlo.constant dense<11> : !w
  %110 = stablehlo.constant dense<0x4a4ecf8b> : !w
  %111 = stablehlo.compare EQ, %arg0, %110, UNSIGNED : (!w, !w) -> !b
  %112 = stablehlo.constant dense<0x3432c90d> : !w
  %113 = stablehlo.select %111, %41, %42 : !b, !b
  %114 = stablehlo.or %107, %113 : !b
  %115 = stablehlo.select %107, %108, %112 : !b, !w
  %116 = stablehlo.constant dense<12> : !w
  %117 = stablehlo.constant dense<0x4a7a083a> : !w
  %118 = stablehlo.compare EQ, %arg0, %117, UNSIGNED : (!w, !w) -> !b
  %119 = stablehlo.constant dense<0x3413e141> : !w
  %120 = stablehlo.select %118, %41, %42 : !b, !b
  %121 = stablehlo.or %114, %120 : !b
  %122 = stablehlo.select %114, %115, %119 : !b, !w
  %123 = stablehlo.constant dense<0xbe925671> : !w
  %124 = stablehlo.compare EQ, %arg0, %123, UNSIGNED : (!w, !w) -> !b
  %125 = stablehlo.constant dense<0x3fb67ff7> : !w
  %126 = stablehlo.select %124, %41, %42 : !b, !b
  %127 = stablehlo.or %121, %126 : !b
  %128 = stablehlo.select %121, %122, %125 : !b, !w
  %129 = stablehlo.constant dense<14> : !w
  %130 = stablehlo.constant dense<0xc003ef23> : !w
  %131 = stablehlo.compare EQ, %arg0, %130, UNSIGNED : (!w, !w) -> !b
  %132 = stablehlo.constant dense<0x430bea17> : !w
  %133 = stablehlo.select %131, %41, %42 : !b, !b
  %134 = stablehlo.or %127, %133 : !b
  %135 = stablehlo.select %127, %128, %132 : !b, !w
  %136 = stablehlo.constant dense<0xc0c7d8c1> : !w
  %137 = stablehlo.compare EQ, %arg0, %136, UNSIGNED : (!w, !w) -> !b
  %138 = stablehlo.constant dense<0x5c1a3a24> : !w
  %139 = stablehlo.select %137, %41, %42 : !b, !b
  %140 = stablehlo.or %134, %139 : !b
  %141 = stablehlo.select %134, %135, %138 : !b, !w
  %142 = stablehlo.constant dense<0xc0ce56a8> : !w
  %143 = stablehlo.compare EQ, %arg0, %142, UNSIGNED : (!w, !w) -> !b
  %144 = stablehlo.constant dense<0x5dfd2b58> : !w
  %145 = stablehlo.select %143, %41, %42 : !b, !b
  %146 = stablehlo.or %140, %145 : !b
  %147 = stablehlo.select %140, %141, %144 : !b, !w
  %148 = stablehlo.constant dense<0xc0edeed2> : !w
  %149 = stablehlo.compare EQ, %arg0, %148, UNSIGNED : (!w, !w) -> !b
  %150 = stablehlo.constant dense<0x67d8b906> : !w
  %151 = stablehlo.select %149, %41, %42 : !b, !b
  %152 = stablehlo.or %146, %151 : !b
  %153 = stablehlo.select %146, %147, %150 : !b, !w
  %154 = stablehlo.constant dense<0xc0f3f19d> : !w
  %155 = stablehlo.compare EQ, %arg0, %154, UNSIGNED : (!w, !w) -> !b
  %156 = stablehlo.constant dense<0x69e5370b> : !w
  %157 = stablehlo.select %155, %41, %42 : !b, !b
  %158 = stablehlo.or %152, %157 : !b
  %159 = stablehlo.select %152, %153, %156 : !b, !w
  %160 = stablehlo.constant dense<0xc113d26a> : !w
  %161 = stablehlo.compare EQ, %arg0, %160, UNSIGNED : (!w, !w) -> !b
  %162 = stablehlo.constant dense<0x7d8d68be> : !w
  %163 = stablehlo.select %161, %41, %42 : !b, !b
  %164 = stablehlo.or %158, %163 : !b
  %165 = stablehlo.select %158, %159, %162 : !b, !w
  %166 = stablehlo.constant dense<0xc1157561> : !w
  %167 = stablehlo.compare EQ, %arg0, %166, UNSIGNED : (!w, !w) -> !b
  %168 = stablehlo.constant dense<0x7eec79d1> : !w
  %169 = stablehlo.select %167, %41, %42 : !b, !b
  %170 = stablehlo.or %164, %169 : !b
  %171 = stablehlo.select %164, %165, %168 : !b, !w
  %172 = stablehlo.compare NE, %3, %8, UNSIGNED : (!w, !w) -> !b
  %173 = stablehlo.not %172 : !b
  %174 = stablehlo.constant dense<0x41200000> : !w
  %175 = stablehlo.compare LE, %174, %1, UNSIGNED : (!w, !w) -> !b
  %176 = stablehlo.and %173, %175 : !b
  %177 = stablehlo.constant dense<0x3f106ebb> : !w
  %178 = stablehlo.constant dense<0xb2fbd649> : !w
  %179 = stablehlo.constant dense<0x4c000000> : !w
  %180 = stablehlo.compare LE, %179, %1, UNSIGNED : (!w, !w) -> !b
  %181 = stablehlo.constant dense<23> : !w
  %182 = stablehlo.shift_right_logical %1, %181 : !w
  %183 = stablehlo.constant dense<127> : !w
  %184 = stablehlo.subtract %182, %183 : !w
  %185 = stablehlo.constant dense<0x7fffff> : !w
  %186 = stablehlo.and %1, %185 : !w
  %187 = stablehlo.or %186, %13 : !w
  %188:2 = func.call @asif_df_div(%177, %178, %187, %8) : (!w, !w, !w, !w) -> (!w, !w)
  %189 = stablehlo.subtract %8, %184 : !w
  %190 = func.call @asif_mc_scale_df_pow2(%188#0, %188#1, %189) : (!w, !w, !w) -> !w
  %191:2 = func.call @asif_df_2prod(%1, %1) : (!w, !w) -> (!w, !w)
  %192 = stablehlo.constant dense<0> : tensor<i32>
  %193 = stablehlo.constant dense<1> : tensor<i32>
  %194 = stablehlo.constant dense<6> : tensor<i32>
  %195:3 = stablehlo.while(%s195_0 = %192, %s195_1 = %8, %s195_2 = %8) : tensor<i32>, !w, !w
  cond {
    %196 = stablehlo.compare LT, %s195_0, %194, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %196 : tensor<i1>
  } do {
    %197 = stablehlo.subtract %88, %s195_1 : !w
    %198 = func.call @soft32_of_i32(%197) : (!w) -> !w
    %199 = stablehlo.constant dense<0x3f000000> : !w
    %200 = func.call @soft32_sub(%198, %199) : (!w, !w) -> !w
    %201 = func.call @soft32_of_i32(%197) : (!w) -> !w
    %202 = func.call @soft32_add(%13, %s195_2) : (!w, !w) -> !w
    %203 = func.call @soft32_div(%201, %202) : (!w, !w) -> !w
    %204 = func.call @soft32_add(%191#0, %203) : (!w, !w) -> !w
    %205 = func.call @soft32_div(%200, %204) : (!w, !w) -> !w
    %206 = stablehlo.add %s195_0, %193 : tensor<i32>
    %207 = stablehlo.add %s195_1, %39 : !w
    stablehlo.return %206, %207, %205 : tensor<i32>, !w, !w
  }
  %208 = stablehlo.constant dense<0x40000000> : !w
  %209:2 = func.call @asif_df_add_f(%195#2, %8, %13) : (!w, !w, !w) -> (!w, !w)
  %210:2 = func.call @asif_df_div(%208, %8, %209#0, %209#1) : (!w, !w, !w, !w) -> (!w, !w)
  %211:2 = func.call @asif_df_add(%191#0, %191#1, %210#0, %210#1) : (!w, !w, !w, !w) -> (!w, !w)
  %212 = stablehlo.constant dense<0x3fc00000> : !w
  %213:2 = func.call @asif_df_div(%212, %8, %211#0, %211#1) : (!w, !w, !w, !w) -> (!w, !w)
  %214:2 = func.call @asif_df_add_f(%213#0, %213#1, %13) : (!w, !w, !w) -> (!w, !w)
  %215:2 = func.call @asif_df_div(%13, %8, %214#0, %214#1) : (!w, !w, !w, !w) -> (!w, !w)
  %216:2 = func.call @asif_df_add(%191#0, %191#1, %215#0, %215#1) : (!w, !w, !w, !w) -> (!w, !w)
  %217 = stablehlo.constant dense<0x3f000000> : !w
  %218:2 = func.call @asif_df_div(%217, %8, %216#0, %216#1) : (!w, !w, !w, !w) -> (!w, !w)
  %219:2 = func.call @asif_df_add_f(%218#0, %218#1, %13) : (!w, !w, !w) -> (!w, !w)
  %220:2 = func.call @asif_df_mul_f(%219#0, %219#1, %1) : (!w, !w, !w) -> (!w, !w)
  %221:2 = func.call @asif_df_div(%177, %178, %220#0, %220#1) : (!w, !w, !w, !w) -> (!w, !w)
  %222 = func.call @soft32_add(%221#0, %221#1) : (!w, !w) -> !w
  %223 = stablehlo.select %180, %190, %222 : !b, !w
  %224 = stablehlo.compare NE, %3, %8, UNSIGNED : (!w, !w) -> !b
  %225 = stablehlo.not %224 : !b
  %226 = stablehlo.compare LE, %212, %1, UNSIGNED : (!w, !w) -> !b
  %227 = stablehlo.and %225, %226 : !b
  %228:2 = func.call @asif_df_2sum(%1, %208) : (!w, !w) -> (!w, !w)
  %229:2 = func.call @asif_df_div(%13, %8, %228#0, %228#1) : (!w, !w, !w, !w) -> (!w, !w)
  %230 = stablehlo.constant dense<0x3e400000> : !w
  %231 = stablehlo.xor %230, %2 : !w
  %232:2 = func.call @asif_df_add_f(%229#0, %229#1, %231) : (!w, !w, !w) -> (!w, !w)
  %233 = stablehlo.constant dense<0x432cacc5> : !w
  %234 = stablehlo.constant dense<0x36a6b1e8> : !w
  %235 = stablehlo.constant dense<13> : tensor<i32>
  %236:4 = stablehlo.while(%s236_0 = %192, %s236_1 = %8, %s236_2 = %233, %s236_3 = %234) : tensor<i32>, !w, !w, !w
  cond {
    %237 = stablehlo.compare LT, %s236_0, %235, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %237 : tensor<i1>
  } do {
    %238 = stablehlo.subtract %116, %s236_1 : !w
    %239 = stablehlo.constant dense<[0x3f0aa879, 0xbeb06c9b, 0xbffee019, 0xc0b72e59, 0xc1093e30, 0xbebd5b56, 0x41a88dbc, 0x41527afb, 0xc28212c3, 0xc234beae, 0x438327f3, 0x4288f607, 0xc4816593, 0x432cacc5]> : tensor<14xui32>
    %240 = stablehlo.reshape %238 : (!w) -> !w1
    %241 = "stablehlo.gather"(%239, %240) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<14xui32>, !w1) -> !w
    %242 = stablehlo.compare LT, %238, %129, UNSIGNED : (!w, !w) -> !b
    %243 = stablehlo.select %242, %241, %8 : !b, !w
    %244 = stablehlo.constant dense<[0x3276f698, 0xb11fc386, 0x32fb0caa, 0xb2895e0f, 0xb437e0e5, 0x3251fd63, 0xb56cec52, 0xb3de1979, 0x3648df1c, 0xb4dbc8ce, 0xb7614f7d, 0xb5a21bf6, 0x38422257, 0x36a6b1e8]> : tensor<14xui32>
    %245 = stablehlo.reshape %238 : (!w) -> !w1
    %246 = "stablehlo.gather"(%244, %245) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<14xui32>, !w1) -> !w
    %247 = stablehlo.compare LT, %238, %129, UNSIGNED : (!w, !w) -> !b
    %248 = stablehlo.select %247, %246, %8 : !b, !w
    %249:2 = func.call @asif_df_mul(%s236_2, %s236_3, %232#0, %232#1) : (!w, !w, !w, !w) -> (!w, !w)
    %250:2 = func.call @asif_df_add(%243, %248, %249#0, %249#1) : (!w, !w, !w, !w) -> (!w, !w)
    %251 = stablehlo.add %s236_0, %193 : tensor<i32>
    %252 = stablehlo.add %s236_1, %39 : !w
    stablehlo.return %251, %252, %250#0, %250#1 : tensor<i32>, !w, !w, !w
  }
  %253:2 = func.call @asif_df_div(%236#2, %236#3, %1, %8) : (!w, !w, !w, !w) -> (!w, !w)
  %254 = func.call @soft32_add(%253#0, %253#1) : (!w, !w) -> !w
  %255 = stablehlo.compare LT, %1, %212, UNSIGNED : (!w, !w) -> !b
  %256 = stablehlo.compare LT, %1, %217, UNSIGNED : (!w, !w) -> !b
  %257:2 = func.call @asif_df_2prod(%1, %1) : (!w, !w) -> (!w, !w)
  %258 = stablehlo.constant dense<0x327e62b9> : !w
  %259 = stablehlo.constant dense<0x23449838> : !w
  %260 = stablehlo.constant dense<10> : tensor<i32>
  %261:4 = stablehlo.while(%s261_0 = %192, %s261_1 = %8, %s261_2 = %258, %s261_3 = %259) : tensor<i32>, !w, !w, !w
  cond {
    %262 = stablehlo.compare LT, %s261_0, %260, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %262 : tensor<i1>
  } do {
    %263 = stablehlo.subtract %95, %s261_1 : !w
    %264 = stablehlo.constant dense<[0x3f906ebb, 0xbec093a3, 0x3de71791, 0xbcdc1672, 0x3bab2de7, 0xba6016da, 0x38fcd193, 0xb77a692e, 0x35dcf365, 0xb42fba17, 0x327e62b9]> : tensor<11xui32>
    %265 = stablehlo.reshape %263 : (!w) -> !w1
    %266 = "stablehlo.gather"(%264, %265) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<11xui32>, !w1) -> !w
    %267 = stablehlo.compare LT, %263, %109, UNSIGNED : (!w, !w) -> !b
    %268 = stablehlo.select %267, %266, %8 : !b, !w
    %269 = stablehlo.constant dense<[0xb37bd649, 0xb230379e, 0xb0bf7a84, 0x306d774b, 0xaf7195ac, 0xa90170b1, 0x2c79b89b, 0xa9f830bb, 0xa80e6b97, 0xa7c43e72, 0x23449838]> : tensor<11xui32>
    %270 = stablehlo.reshape %263 : (!w) -> !w1
    %271 = "stablehlo.gather"(%269, %270) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<11xui32>, !w1) -> !w
    %272 = stablehlo.compare LT, %263, %109, UNSIGNED : (!w, !w) -> !b
    %273 = stablehlo.select %272, %271, %8 : !b, !w
    %274:2 = func.call @asif_df_mul(%s261_2, %s261_3, %257#0, %257#1) : (!w, !w, !w, !w) -> (!w, !w)
    %275:2 = func.call @asif_df_add(%268, %273, %274#0, %274#1) : (!w, !w, !w, !w) -> (!w, !w)
    %276 = stablehlo.add %s261_0, %193 : tensor<i32>
    %277 = stablehlo.add %s261_1, %39 : !w
    stablehlo.return %276, %277, %275#0, %275#1 : tensor<i32>, !w, !w, !w
  }
  %278:2 = func.call @asif_df_mul_f(%261#2, %261#3, %arg0) : (!w, !w, !w) -> (!w, !w)
  %279 = stablehlo.constant dense<0x3d800000> : !w
  %280 = stablehlo.compare LT, %1, %279, UNSIGNED : (!w, !w) -> !b
  %281 = stablehlo.constant dense<0x3e2aaaab> : !w
  %282 = stablehlo.constant dense<0xb1aaaaab> : !w
  %283 = stablehlo.constant dense<0x3d2aaaab> : !w
  %284 = func.call @soft32_mul(%257#0, %283) : (!w, !w) -> !w
  %285:2 = func.call @asif_df_add_f(%281, %282, %284) : (!w, !w, !w) -> (!w, !w)
  %286:2 = func.call @asif_df_mul(%257#0, %257#1, %285#0, %285#1) : (!w, !w, !w, !w) -> (!w, !w)
  %287:2 = func.call @asif_df_add(%217, %8, %286#0, %286#1) : (!w, !w, !w, !w) -> (!w, !w)
  %288:2 = func.call @asif_df_mul(%257#0, %257#1, %287#0, %287#1) : (!w, !w, !w, !w) -> (!w, !w)
  %289:2 = func.call @asif_df_add_f(%288#0, %288#1, %13) : (!w, !w, !w) -> (!w, !w)
  %290:2 = func.call @asif_df_mul(%257#0, %257#1, %289#0, %289#1) : (!w, !w, !w, !w) -> (!w, !w)
  %291 = stablehlo.xor %278#0, %2 : !w
  %292 = stablehlo.xor %278#1, %2 : !w
  %293:2 = func.call @asif_df_add(%290#0, %290#1, %291, %292) : (!w, !w, !w, !w) -> (!w, !w)
  %294 = stablehlo.xor %278#0, %2 : !w
  %295 = stablehlo.xor %278#1, %2 : !w
  %296:2 = func.call @asif_df_mul(%294, %295, %290#0, %290#1) : (!w, !w, !w, !w) -> (!w, !w)
  %297:2 = func.call @asif_df_add(%293#0, %293#1, %296#0, %296#1) : (!w, !w, !w, !w) -> (!w, !w)
  %298:2 = func.call @asif_df_2sum(%13, %297#0) : (!w, !w) -> (!w, !w)
  %299 = func.call @asif_mc_rto_add3(%298#0, %298#1, %297#1) : (!w, !w, !w) -> !w
  %300 = stablehlo.xor %278#0, %2 : !w
  %301 = stablehlo.xor %278#1, %2 : !w
  %302:2 = func.call @asif_df_add_f(%300, %301, %13) : (!w, !w, !w) -> (!w, !w)
  %303:2 = func.call @asif_df_2prod(%1, %1) : (!w, !w) -> (!w, !w)
  %304:3 = func.call @asif_exp_df_scaled(%303#0, %303#1) : (!w, !w) -> (!w, !w, !w)
  %305:2 = func.call @asif_df_mul(%302#0, %302#1, %304#0, %304#1) : (!w, !w, !w, !w) -> (!w, !w)
  %306 = func.call @asif_mc_scale_df_pow2(%305#0, %305#1, %304#2) : (!w, !w, !w) -> !w
  %307 = stablehlo.select %280, %299, %306 : !b, !w
  %308 = func.call @soft32_mul(%1, %208) : (!w, !w) -> !w
  %309 = func.call @soft32_to_i32(%308) : (!w) -> !w
  %310 = stablehlo.subtract %309, %39 : !w
  %311 = stablehlo.bitcast_convert %310 : (!w) -> !s
  %312 = stablehlo.bitcast_convert %8 : (!w) -> !s
  %313 = stablehlo.compare LT, %311, %312, SIGNED : (!s, !s) -> !b
  %314 = stablehlo.select %313, %8, %310 : !b, !w
  %315 = stablehlo.bitcast_convert %74 : (!w) -> !s
  %316 = stablehlo.bitcast_convert %314 : (!w) -> !s
  %317 = stablehlo.compare LT, %315, %316, SIGNED : (!s, !s) -> !b
  %318 = stablehlo.select %317, %74, %314 : !b, !w
  %319 = stablehlo.constant dense<[0x3f400000, 0x3fa00000, 0x3fe00000, 0x40100000, 0x40300000, 0x40500000, 0x40700000]> : tensor<7xui32>
  %320 = stablehlo.reshape %318 : (!w) -> !w1
  %321 = "stablehlo.gather"(%319, %320) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<7xui32>, !w1) -> !w
  %322 = stablehlo.compare LT, %318, %81, UNSIGNED : (!w, !w) -> !b
  %323 = stablehlo.select %322, %321, %8 : !b, !w
  %324 = func.call @soft32_sub(%1, %323) : (!w, !w) -> !w
  %325 = stablehlo.constant dense<[0x3a1fe43b, 0xb9a46e89, 0xb711e8ac, 0x388808f5, 0xb780ae30, 0xb647051d, 0x354d2979]> : tensor<7xui32>
  %326 = stablehlo.reshape %318 : (!w) -> !w1
  %327 = "stablehlo.gather"(%325, %326) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<7xui32>, !w1) -> !w
  %328 = stablehlo.compare LT, %318, %81, UNSIGNED : (!w, !w) -> !b
  %329 = stablehlo.select %328, %327, %8 : !b, !w
  %330 = stablehlo.constant dense<[0x2de50be4, 0x2bc60751, 0xaab88684, 0x2c692ea1, 0xab375744, 0x2905961d, 0x28667752]> : tensor<7xui32>
  %331 = stablehlo.reshape %318 : (!w) -> !w1
  %332 = "stablehlo.gather"(%330, %331) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<7xui32>, !w1) -> !w
  %333 = stablehlo.compare LT, %318, %81, UNSIGNED : (!w, !w) -> !b
  %334 = stablehlo.select %333, %332, %8 : !b, !w
  %335 = stablehlo.constant dense<11> : tensor<i32>
  %336:4 = stablehlo.while(%s336_0 = %192, %s336_1 = %8, %s336_2 = %329, %s336_3 = %334) : tensor<i32>, !w, !w, !w
  cond {
    %337 = stablehlo.compare LT, %s336_0, %335, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %337 : tensor<i1>
  } do {
    %338 = stablehlo.subtract %102, %s336_1 : !w
    %339 = stablehlo.multiply %318, %116 : !w
    %340 = stablehlo.add %339, %338 : !w
    %341 = stablehlo.constant dense<[0x3f360e4c, 0x3f249721, 0xbef6e2b2, 0x3cdb742d, 0x3e1a4daf, 0xbd5a150c, 0xbcdc23d4, 0x3c97056c, 0x3b16f057, 0xbb81ffed, 0x392eb1de, 0x3a1fe43b, 0x3f6c432f, 0x3e723298, 0xbe975f9f, 0x3e2b8e81, 0xbbc9d4d3, 0xbd4140e7, 0x3cae7ff6, 0x3b6da249, 0xbbbaadb5, 0x3a65e0a5, 0x3a4d67cc, 0xb9a46e89, 0x3f7c9684, 0x3d582a98, 0xbdbd2545, 0x3db8a462, 0xbd4506d3, 0x3bd9112c, 0x3c12d9dc, 0xbbc6888d, 0x3a3f24ca, 0x3a6a76c1, 0xb9e16e7a, 0xb711e8ac, 0x3f7fa024, 0x3bea0a1d, 0xbc83a5b0, 0x3cb1f7b1, 0xbc9c54c2, 0x3c2e9d8c, 0xbb3e572f, 0xba2fc195, 0x3a830b3f, 0xb9c1a6d0, 0xb7833f1f, 0x388808f5, 0x3f7ff968, 0x3a19b066, 0xbad3528d, 0x3b34e7a3, 0xbb558614, 0x3b349acb, 0xbad93ab2, 0x3a295b27, 0xb8baa326, 0xb89570a4, 0x3865bf95, 0xb780ae30, 0x3f7fffb8, 0x37f4daf4, 0xb8c6f1e7, 0x394d5245, 0xb9963eb0, 0x39a48527, 0xb98a2a17, 0x39323fa9, 0xb8ab47b8, 0x37d970cb, 0xb60452f2, 0xb647051d, 0x3f7ffffe, 0x356c9b8f, 0xb65dd1d6, 0x3705b53e, 0xb76837ac, 0x379a1b5f, 0xb7a1abee, 0x378886e4, 0xb73aaea5, 0x36cd01a0, 0xb62fc6c4, 0x354d2979]> : tensor<84xui32>
    %342 = stablehlo.reshape %340 : (!w) -> !w1
    %343 = "stablehlo.gather"(%341, %342) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<84xui32>, !w1) -> !w
    %344 = stablehlo.compare LT, %318, %81, UNSIGNED : (!w, !w) -> !b
    %345 = stablehlo.compare LT, %338, %116, UNSIGNED : (!w, !w) -> !b
    %346 = stablehlo.and %344, %345 : !b
    %347 = stablehlo.select %346, %343, %8 : !b, !w
    %348 = stablehlo.multiply %318, %116 : !w
    %349 = stablehlo.add %348, %338 : !w
    %350 = stablehlo.constant dense<[0xb2a62f18, 0x32d78d2e, 0xb186c5a3, 0xb06148ae, 0x31c00fc7, 0xb0218835, 0xafc6c5b9, 0x305c7492, 0xae84a8b6, 0xaeb58ae9, 0x2c0cdb7b, 0x2de50be4, 0xb24ea83e, 0xb1246931, 0x314d6408, 0xb0e8a9db, 0xae9a0215, 0xafe8ee96, 0xb03c51b0, 0x2e1d1388, 0x2f0258f7, 0x2d9e4168, 0x2d61d3a3, 0x2bc60751, 0xb28072aa, 0x2fc88417, 0xb02ed38c, 0xb02a379e, 0x3082a2a5, 0x2ea5c706, 0xaff1b7eb, 0xaf69194c, 0x2dd579d8, 0x2d527cbf, 0x2d47fe75, 0xaab88684, 0xb29fce64, 0x2f1dfe99, 0xb079133c, 0xaebefa0c, 0x307e6e03, 0xaefc0878, 0xae429fdd, 0x2d956de8, 0x2dcc333c, 0x2d46b831, 0xaa25e171, 0x2c692ea1, 0xb21f7585, 0x2dd23d87, 0x2dbd78bd, 0x2e5a015d, 0x2ed63e8a, 0xad74b916, 0xae7f60b2, 0xad1b4f4c, 0xac7a62e4, 0x2bfd33e6, 0xab3a0f9e, 0xab375744, 0xb2413035, 0x2b500e07, 0x2c5b73bc, 0xab66b7d6, 0x2c77fc27, 0xad21eb8b, 0x2d7fd298, 0x2c982c32, 0x2c429dff, 0xab6954b1, 0x28a333c6, 0x2905961d, 0x31bc5c79, 0x27bfef27, 0xa92658a1, 0xaaf20666, 0x2ac19635, 0xab76b526, 0xaa529394, 0x2b07e65f, 0x2a2c4364, 0x2a06f84b, 0xa9851f41, 0x28667752]> : tensor<84xui32>
    %351 = stablehlo.reshape %349 : (!w) -> !w1
    %352 = "stablehlo.gather"(%350, %351) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<84xui32>, !w1) -> !w
    %353 = stablehlo.compare LT, %318, %81, UNSIGNED : (!w, !w) -> !b
    %354 = stablehlo.compare LT, %338, %116, UNSIGNED : (!w, !w) -> !b
    %355 = stablehlo.and %353, %354 : !b
    %356 = stablehlo.select %355, %352, %8 : !b, !w
    %357:2 = func.call @asif_df_mul_f(%s336_2, %s336_3, %324) : (!w, !w, !w) -> (!w, !w)
    %358:2 = func.call @asif_df_add(%347, %356, %357#0, %357#1) : (!w, !w, !w, !w) -> (!w, !w)
    %359 = stablehlo.add %s336_0, %193 : tensor<i32>
    %360 = stablehlo.add %s336_1, %39 : !w
    stablehlo.return %359, %360, %358#0, %358#1 : tensor<i32>, !w, !w, !w
  }
  %361 = stablehlo.compare NE, %3, %8, UNSIGNED : (!w, !w) -> !b
  %362:2 = func.call @asif_df_add_f(%336#2, %336#3, %13) : (!w, !w, !w) -> (!w, !w)
  %363 = stablehlo.xor %336#2, %2 : !w
  %364 = stablehlo.xor %336#3, %2 : !w
  %365:2 = func.call @asif_df_add_f(%363, %364, %13) : (!w, !w, !w) -> (!w, !w)
  %366 = stablehlo.select %361, %362#0, %365#0 : !b, !w
  %367 = stablehlo.select %361, %362#1, %365#1 : !b, !w
  %368:2 = func.call @asif_df_2prod(%1, %1) : (!w, !w) -> (!w, !w)
  %369:3 = func.call @asif_exp_df_scaled(%368#0, %368#1) : (!w, !w) -> (!w, !w, !w)
  %370:2 = func.call @asif_df_mul(%366, %367, %369#0, %369#1) : (!w, !w, !w, !w) -> (!w, !w)
  %371 = func.call @asif_mc_scale_df_pow2(%370#0, %370#1, %369#2) : (!w, !w, !w) -> !w
  %372 = stablehlo.select %256, %307, %371 : !b, !w
  %373:2 = func.call @asif_df_2prod(%1, %1) : (!w, !w) -> (!w, !w)
  %374:3 = func.call @asif_exp_df_scaled(%373#0, %373#1) : (!w, !w) -> (!w, !w, !w)
  %375 = stablehlo.constant dense<0x40c00000> : !w
  %376 = func.call @soft32_le(%375, %1) : (!w, !w) -> !b
  %377 = stablehlo.add %374#2, %39 : !w
  %378 = func.call @asif_mc_scale_df_pow2(%374#0, %374#1, %377) : (!w, !w, !w) -> !w
  %379:2 = func.call @asif_df_2sum(%1, %208) : (!w, !w) -> (!w, !w)
  %380:2 = func.call @asif_df_div(%13, %8, %379#0, %379#1) : (!w, !w, !w, !w) -> (!w, !w)
  %381 = stablehlo.xor %230, %2 : !w
  %382:2 = func.call @asif_df_add_f(%380#0, %380#1, %381) : (!w, !w, !w) -> (!w, !w)
  %383:4 = stablehlo.while(%s383_0 = %192, %s383_1 = %8, %s383_2 = %233, %s383_3 = %234) : tensor<i32>, !w, !w, !w
  cond {
    %384 = stablehlo.compare LT, %s383_0, %235, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %384 : tensor<i1>
  } do {
    %385 = stablehlo.subtract %116, %s383_1 : !w
    %386 = stablehlo.constant dense<[0x3f0aa879, 0xbeb06c9b, 0xbffee019, 0xc0b72e59, 0xc1093e30, 0xbebd5b56, 0x41a88dbc, 0x41527afb, 0xc28212c3, 0xc234beae, 0x438327f3, 0x4288f607, 0xc4816593, 0x432cacc5]> : tensor<14xui32>
    %387 = stablehlo.reshape %385 : (!w) -> !w1
    %388 = "stablehlo.gather"(%386, %387) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<14xui32>, !w1) -> !w
    %389 = stablehlo.compare LT, %385, %129, UNSIGNED : (!w, !w) -> !b
    %390 = stablehlo.select %389, %388, %8 : !b, !w
    %391 = stablehlo.constant dense<[0x3276f698, 0xb11fc386, 0x32fb0caa, 0xb2895e0f, 0xb437e0e5, 0x3251fd63, 0xb56cec52, 0xb3de1979, 0x3648df1c, 0xb4dbc8ce, 0xb7614f7d, 0xb5a21bf6, 0x38422257, 0x36a6b1e8]> : tensor<14xui32>
    %392 = stablehlo.reshape %385 : (!w) -> !w1
    %393 = "stablehlo.gather"(%391, %392) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<14xui32>, !w1) -> !w
    %394 = stablehlo.compare LT, %385, %129, UNSIGNED : (!w, !w) -> !b
    %395 = stablehlo.select %394, %393, %8 : !b, !w
    %396:2 = func.call @asif_df_mul(%s383_2, %s383_3, %382#0, %382#1) : (!w, !w, !w, !w) -> (!w, !w)
    %397:2 = func.call @asif_df_add(%390, %395, %396#0, %396#1) : (!w, !w, !w, !w) -> (!w, !w)
    %398 = stablehlo.add %s383_0, %193 : tensor<i32>
    %399 = stablehlo.add %s383_1, %39 : !w
    stablehlo.return %398, %399, %397#0, %397#1 : tensor<i32>, !w, !w, !w
  }
  %400:2 = func.call @asif_df_div(%383#2, %383#3, %1, %8) : (!w, !w, !w, !w) -> (!w, !w)
  %401 = stablehlo.add %374#2, %39 : !w
  %402 = stablehlo.subtract %183, %401 : !w
  %403 = stablehlo.shift_left %402, %181 : !w
  %404 = stablehlo.xor %400#0, %2 : !w
  %405 = func.call @soft32_mul(%404, %403) : (!w, !w) -> !w
  %406 = stablehlo.xor %400#1, %2 : !w
  %407 = func.call @soft32_mul(%406, %403) : (!w, !w) -> !w
  %408:2 = func.call @asif_df_add(%374#0, %374#1, %405, %407) : (!w, !w, !w, !w) -> (!w, !w)
  %409 = stablehlo.add %374#2, %39 : !w
  %410 = func.call @asif_mc_scale_df_pow2(%408#0, %408#1, %409) : (!w, !w, !w) -> !w
  %411 = stablehlo.select %376, %378, %410 : !b, !w
  %412 = stablehlo.select %255, %372, %411 : !b, !w
  %413 = stablehlo.select %227, %254, %412 : !b, !w
  %414 = stablehlo.select %176, %223, %413 : !b, !w
  %415 = stablehlo.select %170, %171, %414 : !b, !w
  %416 = stablehlo.select %36, %415, %414 : !b, !w
  %417 = stablehlo.select %18, %4, %416 : !b, !w
  %418 = stablehlo.select %12, %13, %417 : !b, !w
  %419 = stablehlo.select %7, %10, %418 : !b, !w
  %420 = stablehlo.select %5, %6, %419 : !b, !w
  return %420 : !w
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM1_ERFCINV() -> !d {
  %0 = stablehlo.constant dense<0xafa52a28080e5e96> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @ASIF_BLOOM2_ERFCINV() -> !d {
  %0 = stablehlo.constant dense<0x17528046198cd6a9> : !d
  return %0 : !d
}
"#

hlo_lift Text32 r#"func.func private @as_if_erfcinvf_cr(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.constant dense<0x40000000> : !w
  %6 = stablehlo.compare LT, %5, %arg0, UNSIGNED : (!w, !w) -> !b
  %7 = stablehlo.constant dense<0x7fc00000> : !w
  %8 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.constant dense<0xff800000> : !w
  %10 = stablehlo.constant dense<0x3f800000> : !w
  %11 = stablehlo.compare EQ, %arg0, %10, UNSIGNED : (!w, !w) -> !b
  %12 = func.call @ASIF_BLOOM1_ERFCINV() : () -> !d
  %13 = stablehlo.constant dense<0x9e3779b1> : !w
  %14 = stablehlo.multiply %arg0, %13 : !w
  %15 = stablehlo.constant dense<26> : !w
  %16 = stablehlo.shift_right_logical %14, %15 : !w
  %17 = stablehlo.convert %16 : (!w) -> !d
  %18 = stablehlo.shift_right_logical %12, %17 : !d
  %19 = func.call @ASIF_BLOOM2_ERFCINV() : () -> !d
  %20 = stablehlo.constant dense<0x85ebca6b> : !w
  %21 = stablehlo.multiply %arg0, %20 : !w
  %22 = stablehlo.shift_right_logical %21, %15 : !w
  %23 = stablehlo.convert %22 : (!w) -> !d
  %24 = stablehlo.shift_right_logical %19, %23 : !d
  %25 = stablehlo.and %18, %24 : !d
  %26 = stablehlo.constant dense<1> : !d
  %27 = stablehlo.and %25, %26 : !d
  %28 = stablehlo.constant dense<0> : !d
  %29 = stablehlo.compare NE, %27, %28, UNSIGNED : (!d, !d) -> !b
  %30 = stablehlo.constant dense<0x7bc784> : !w
  %31 = stablehlo.compare EQ, %arg0, %30, UNSIGNED : (!w, !w) -> !b
  %32 = stablehlo.constant dense<1> : !w
  %33 = stablehlo.constant dense<0x4113244d> : !w
  %34 = stablehlo.constant dense<true> : !b
  %35 = stablehlo.constant dense<false> : !b
  %36 = stablehlo.select %31, %34, %35 : !b, !b
  %37 = stablehlo.constant dense<0x1c0a915> : !w
  %38 = stablehlo.compare EQ, %arg0, %37, UNSIGNED : (!w, !w) -> !b
  %39 = stablehlo.constant dense<0x41118d3d> : !w
  %40 = stablehlo.select %38, %34, %35 : !b, !b
  %41 = stablehlo.or %36, %40 : !b
  %42 = stablehlo.select %36, %33, %39 : !b, !w
  %43 = stablehlo.constant dense<0x1fc29b5> : !w
  %44 = stablehlo.compare EQ, %arg0, %43, UNSIGNED : (!w, !w) -> !b
  %45 = stablehlo.constant dense<0x411150f5> : !w
  %46 = stablehlo.select %44, %34, %35 : !b, !b
  %47 = stablehlo.or %41, %46 : !b
  %48 = stablehlo.select %41, %42, %45 : !b, !w
  %49 = stablehlo.constant dense<0x3c4f7f5> : !w
  %50 = stablehlo.compare EQ, %arg0, %49, UNSIGNED : (!w, !w) -> !b
  %51 = stablehlo.constant dense<0x410f1687> : !w
  %52 = stablehlo.select %50, %34, %35 : !b, !b
  %53 = stablehlo.or %47, %52 : !b
  %54 = stablehlo.select %47, %48, %51 : !b, !w
  %55 = stablehlo.constant dense<0x439f257> : !w
  %56 = stablehlo.compare EQ, %arg0, %55, UNSIGNED : (!w, !w) -> !b
  %57 = stablehlo.constant dense<0x410e8597> : !w
  %58 = stablehlo.select %56, %34, %35 : !b, !b
  %59 = stablehlo.or %53, %58 : !b
  %60 = stablehlo.select %53, %54, %57 : !b, !w
  %61 = stablehlo.constant dense<0x993a93e> : !w
  %62 = stablehlo.compare EQ, %arg0, %61, UNSIGNED : (!w, !w) -> !b
  %63 = stablehlo.constant dense<0x4107c397> : !w
  %64 = stablehlo.select %62, %34, %35 : !b, !b
  %65 = stablehlo.or %59, %64 : !b
  %66 = stablehlo.select %59, %60, %63 : !b, !w
  %67 = stablehlo.constant dense<0xa741cca> : !w
  %68 = stablehlo.compare EQ, %arg0, %67, UNSIGNED : (!w, !w) -> !b
  %69 = stablehlo.constant dense<0x4106a3bf> : !w
  %70 = stablehlo.select %68, %34, %35 : !b, !b
  %71 = stablehlo.or %65, %70 : !b
  %72 = stablehlo.select %65, %66, %69 : !b, !w
  %73 = stablehlo.constant dense<0xd74ce27> : !w
  %74 = stablehlo.compare EQ, %arg0, %73, UNSIGNED : (!w, !w) -> !b
  %75 = stablehlo.constant dense<0x4102a6fb> : !w
  %76 = stablehlo.select %74, %34, %35 : !b, !b
  %77 = stablehlo.or %71, %76 : !b
  %78 = stablehlo.select %71, %72, %75 : !b, !w
  %79 = stablehlo.constant dense<8> : !w
  %80 = stablehlo.constant dense<0xee622d2> : !w
  %81 = stablehlo.compare EQ, %arg0, %80, UNSIGNED : (!w, !w) -> !b
  %82 = stablehlo.constant dense<0x4100ace3> : !w
  %83 = stablehlo.select %81, %34, %35 : !b, !b
  %84 = stablehlo.or %77, %83 : !b
  %85 = stablehlo.select %77, %78, %82 : !b, !w
  %86 = stablehlo.constant dense<0xf53a1ac> : !w
  %87 = stablehlo.compare EQ, %arg0, %86, UNSIGNED : (!w, !w) -> !b
  %88 = stablehlo.constant dense<0x41001289> : !w
  %89 = stablehlo.select %87, %34, %35 : !b, !b
  %90 = stablehlo.or %84, %89 : !b
  %91 = stablehlo.select %84, %85, %88 : !b, !w
  %92 = stablehlo.constant dense<0x1120a4fd> : !w
  %93 = stablehlo.compare EQ, %arg0, %92, UNSIGNED : (!w, !w) -> !b
  %94 = stablehlo.constant dense<0x40fb24cd> : !w
  %95 = stablehlo.select %93, %34, %35 : !b, !b
  %96 = stablehlo.or %90, %95 : !b
  %97 = stablehlo.select %90, %91, %94 : !b, !w
  %98 = stablehlo.constant dense<0x15059dca> : !w
  %99 = stablehlo.compare EQ, %arg0, %98, UNSIGNED : (!w, !w) -> !b
  %100 = stablehlo.constant dense<0x40f00f7b> : !w
  %101 = stablehlo.select %99, %34, %35 : !b, !b
  %102 = stablehlo.or %96, %101 : !b
  %103 = stablehlo.select %96, %97, %100 : !b, !w
  %104 = stablehlo.constant dense<0x154c179f> : !w
  %105 = stablehlo.compare EQ, %arg0, %104, UNSIGNED : (!w, !w) -> !b
  %106 = stablehlo.constant dense<0x40ef29c7> : !w
  %107 = stablehlo.select %105, %34, %35 : !b, !b
  %108 = stablehlo.or %102, %107 : !b
  %109 = stablehlo.select %102, %103, %106 : !b, !w
  %110 = stablehlo.constant dense<0x1d6bb018> : !w
  %111 = stablehlo.compare EQ, %arg0, %110, UNSIGNED : (!w, !w) -> !b
  %112 = stablehlo.constant dense<0x40d60661> : !w
  %113 = stablehlo.select %111, %34, %35 : !b, !b
  %114 = stablehlo.or %108, %113 : !b
  %115 = stablehlo.select %108, %109, %112 : !b, !w
  %116 = stablehlo.constant dense<0x1f50f4bd> : !w
  %117 = stablehlo.compare EQ, %arg0, %116, UNSIGNED : (!w, !w) -> !b
  %118 = stablehlo.constant dense<0x40cfa7f9> : !w
  %119 = stablehlo.select %117, %34, %35 : !b, !b
  %120 = stablehlo.or %114, %119 : !b
  %121 = stablehlo.select %114, %115, %118 : !b, !w
  %122 = stablehlo.constant dense<0x20dd7d62> : !w
  %123 = stablehlo.compare EQ, %arg0, %122, UNSIGNED : (!w, !w) -> !b
  %124 = stablehlo.constant dense<0x40ca6161> : !w
  %125 = stablehlo.select %123, %34, %35 : !b, !b
  %126 = stablehlo.or %120, %125 : !b
  %127 = stablehlo.select %120, %121, %124 : !b, !w
  %128 = stablehlo.constant dense<0x2572ea2e> : !w
  %129 = stablehlo.compare EQ, %arg0, %128, UNSIGNED : (!w, !w) -> !b
  %130 = stablehlo.constant dense<0x40b9e731> : !w
  %131 = stablehlo.select %129, %34, %35 : !b, !b
  %132 = stablehlo.or %126, %131 : !b
  %133 = stablehlo.select %126, %127, %130 : !b, !w
  %134 = stablehlo.constant dense<0x2742fab0> : !w
  %135 = stablehlo.compare EQ, %arg0, %134, UNSIGNED : (!w, !w) -> !b
  %136 = stablehlo.constant dense<0x40b2d789> : !w
  %137 = stablehlo.select %135, %34, %35 : !b, !b
  %138 = stablehlo.or %132, %137 : !b
  %139 = stablehlo.select %132, %133, %136 : !b, !w
  %140 = stablehlo.constant dense<0x27d77804> : !w
  %141 = stablehlo.compare EQ, %arg0, %140, UNSIGNED : (!w, !w) -> !b
  %142 = stablehlo.constant dense<0x40b097ad> : !w
  %143 = stablehlo.select %141, %34, %35 : !b, !b
  %144 = stablehlo.or %138, %143 : !b
  %145 = stablehlo.select %138, %139, %142 : !b, !w
  %146 = stablehlo.constant dense<0x284e2364> : !w
  %147 = stablehlo.compare EQ, %arg0, %146, UNSIGNED : (!w, !w) -> !b
  %148 = stablehlo.constant dense<0x40aebb2d> : !w
  %149 = stablehlo.select %147, %34, %35 : !b, !b
  %150 = stablehlo.or %144, %149 : !b
  %151 = stablehlo.select %144, %145, %148 : !b, !w
  %152 = stablehlo.constant dense<0x2b504980> : !w
  %153 = stablehlo.compare EQ, %arg0, %152, UNSIGNED : (!w, !w) -> !b
  %154 = stablehlo.constant dense<0x40a247b7> : !w
  %155 = stablehlo.select %153, %34, %35 : !b, !b
  %156 = stablehlo.or %150, %155 : !b
  %157 = stablehlo.select %150, %151, %154 : !b, !w
  %158 = stablehlo.constant dense<0x2bb362d7> : !w
  %159 = stablehlo.compare EQ, %arg0, %158, UNSIGNED : (!w, !w) -> !b
  %160 = stablehlo.constant dense<0x40a0966b> : !w
  %161 = stablehlo.select %159, %34, %35 : !b, !b
  %162 = stablehlo.or %156, %161 : !b
  %163 = stablehlo.select %156, %157, %160 : !b, !w
  %164 = stablehlo.constant dense<0x2f88a505> : !w
  %165 = stablehlo.compare EQ, %arg0, %164, UNSIGNED : (!w, !w) -> !b
  %166 = stablehlo.constant dense<0x408f2efd> : !w
  %167 = stablehlo.select %165, %34, %35 : !b, !b
  %168 = stablehlo.or %162, %167 : !b
  %169 = stablehlo.select %162, %163, %166 : !b, !w
  %170 = stablehlo.constant dense<23> : !w
  %171 = stablehlo.constant dense<0x2ffe22b3> : !w
  %172 = stablehlo.compare EQ, %arg0, %171, UNSIGNED : (!w, !w) -> !b
  %173 = stablehlo.constant dense<0x408d0027> : !w
  %174 = stablehlo.select %172, %34, %35 : !b, !b
  %175 = stablehlo.or %168, %174 : !b
  %176 = stablehlo.select %168, %169, %173 : !b, !w
  %177 = stablehlo.constant dense<0x302dcfed> : !w
  %178 = stablehlo.compare EQ, %arg0, %177, UNSIGNED : (!w, !w) -> !b
  %179 = stablehlo.constant dense<0x408be2dd> : !w
  %180 = stablehlo.select %178, %34, %35 : !b, !b
  %181 = stablehlo.or %175, %180 : !b
  %182 = stablehlo.select %175, %176, %179 : !b, !w
  %183 = stablehlo.constant dense<0x341ef2e1> : !w
  %184 = stablehlo.compare EQ, %arg0, %183, UNSIGNED : (!w, !w) -> !b
  %185 = stablehlo.constant dense<0x406dd04f> : !w
  %186 = stablehlo.select %184, %34, %35 : !b, !b
  %187 = stablehlo.or %181, %186 : !b
  %188 = stablehlo.select %181, %182, %185 : !b, !w
  %189 = stablehlo.constant dense<0x34247c90> : !w
  %190 = stablehlo.compare EQ, %arg0, %189, UNSIGNED : (!w, !w) -> !b
  %191 = stablehlo.constant dense<0x406d873f> : !w
  %192 = stablehlo.select %190, %34, %35 : !b, !b
  %193 = stablehlo.or %187, %192 : !b
  %194 = stablehlo.select %187, %188, %191 : !b, !w
  %195 = stablehlo.constant dense<0x35fb327c> : !w
  %196 = stablehlo.compare EQ, %arg0, %195, UNSIGNED : (!w, !w) -> !b
  %197 = stablehlo.constant dense<0x4057b8bd> : !w
  %198 = stablehlo.select %196, %34, %35 : !b, !b
  %199 = stablehlo.or %193, %198 : !b
  %200 = stablehlo.select %193, %194, %197 : !b, !w
  %201 = stablehlo.constant dense<0x3b579233> : !w
  %202 = stablehlo.compare EQ, %arg0, %201, UNSIGNED : (!w, !w) -> !b
  %203 = stablehlo.constant dense<0x400504b3> : !w
  %204 = stablehlo.select %202, %34, %35 : !b, !b
  %205 = stablehlo.or %199, %204 : !b
  %206 = stablehlo.select %199, %200, %203 : !b, !w
  %207 = stablehlo.constant dense<0x3ccf1039> : !w
  %208 = stablehlo.compare EQ, %arg0, %207, UNSIGNED : (!w, !w) -> !b
  %209 = stablehlo.constant dense<0x3fca7beb> : !w
  %210 = stablehlo.select %208, %34, %35 : !b, !b
  %211 = stablehlo.or %205, %210 : !b
  %212 = stablehlo.select %205, %206, %209 : !b, !w
  %213 = stablehlo.constant dense<0x3cd3c250> : !w
  %214 = stablehlo.compare EQ, %arg0, %213, UNSIGNED : (!w, !w) -> !b
  %215 = stablehlo.constant dense<0x3fc9b29b> : !w
  %216 = stablehlo.select %214, %34, %35 : !b, !b
  %217 = stablehlo.or %211, %216 : !b
  %218 = stablehlo.select %211, %212, %215 : !b, !w
  %219 = stablehlo.constant dense<0x3deb865c> : !w
  %220 = stablehlo.compare EQ, %arg0, %219, UNSIGNED : (!w, !w) -> !b
  %221 = stablehlo.constant dense<0x3f8ea707> : !w
  %222 = stablehlo.select %220, %34, %35 : !b, !b
  %223 = stablehlo.or %217, %222 : !b
  %224 = stablehlo.select %217, %218, %221 : !b, !w
  %225 = stablehlo.compare LT, %10, %arg0, UNSIGNED : (!w, !w) -> !b
  %226 = stablehlo.constant dense<0x80000000> : !w
  %227 = stablehlo.select %225, %226, %2 : !b, !w
  %228 = stablehlo.constant dense<0x3e800000> : !w
  %229 = stablehlo.compare LE, %228, %arg0, UNSIGNED : (!w, !w) -> !b
  %230 = stablehlo.constant dense<0x3fe00000> : !w
  %231 = stablehlo.compare LE, %arg0, %230, UNSIGNED : (!w, !w) -> !b
  %232 = stablehlo.and %229, %231 : !b
  %233 = stablehlo.compare LT, %arg0, %10, UNSIGNED : (!w, !w) -> !b
  %234 = stablehlo.xor %arg0, %226 : !w
  %235:2 = func.call @asif_df_2sum(%10, %234) : (!w, !w) -> (!w, !w)
  %236 = stablehlo.xor %10, %226 : !w
  %237:2 = func.call @asif_df_2sum(%arg0, %236) : (!w, !w) -> (!w, !w)
  %238 = stablehlo.select %233, %235#0, %237#0 : !b, !w
  %239 = stablehlo.select %233, %235#1, %237#1 : !b, !w
  %240 = stablehlo.constant dense<0x39800000> : !w
  %241 = stablehlo.compare LT, %238, %240, UNSIGNED : (!w, !w) -> !b
  %242 = stablehlo.constant dense<0x3f62dfc5> : !w
  %243 = stablehlo.constant dense<0xb2e4b109> : !w
  %244:2 = func.call @asif_df_mul(%242, %243, %238, %239) : (!w, !w, !w, !w) -> (!w, !w)
  %245 = stablehlo.constant dense<0x33000000> : !w
  %246 = stablehlo.compare LE, %245, %238, UNSIGNED : (!w, !w) -> !b
  %247 = func.call @soft32_mul(%238, %238) : (!w, !w) -> !w
  %248 = stablehlo.constant dense<0x3e860a92> : !w
  %249 = func.call @soft32_mul(%247, %248) : (!w, !w) -> !w
  %250:2 = func.call @asif_df_mul_f(%244#0, %244#1, %249) : (!w, !w, !w) -> (!w, !w)
  %251:2 = func.call @asif_df_add(%244#0, %244#1, %250#0, %250#1) : (!w, !w, !w, !w) -> (!w, !w)
  %252 = stablehlo.select %246, %251#0, %244#0 : !b, !w
  %253 = stablehlo.select %246, %251#1, %244#1 : !b, !w
  %254:2 = func.call @asif_erfinv_central_df(%238, %239) : (!w, !w) -> (!w, !w)
  %255 = stablehlo.select %241, %252, %254#0 : !b, !w
  %256 = stablehlo.select %241, %253, %254#1 : !b, !w
  %257 = func.call @soft32_add(%255, %256) : (!w, !w) -> !w
  %258 = stablehlo.or %227, %257 : !w
  %259 = stablehlo.compare LT, %arg0, %10, UNSIGNED : (!w, !w) -> !b
  %260 = func.call @soft32_sub(%5, %arg0) : (!w, !w) -> !w
  %261 = stablehlo.select %259, %arg0, %260 : !b, !w
  %262 = stablehlo.constant dense<0x800000> : !w
  %263 = stablehlo.compare LT, %261, %262, UNSIGNED : (!w, !w) -> !b
  %264 = stablehlo.or %261, %32 : !w
  %265 = stablehlo.count_leading_zeros %264 : !w
  %266 = stablehlo.subtract %265, %79 : !w
  %267 = stablehlo.constant dense<0xffffff82> : !w
  %268 = stablehlo.subtract %267, %266 : !w
  %269 = stablehlo.shift_left %261, %266 : !w
  %270 = stablehlo.constant dense<0x7fffff> : !w
  %271 = stablehlo.and %269, %270 : !w
  %272 = stablehlo.or %271, %10 : !w
  %273 = stablehlo.shift_right_logical %261, %170 : !w
  %274 = stablehlo.constant dense<127> : !w
  %275 = stablehlo.subtract %273, %274 : !w
  %276 = stablehlo.and %261, %270 : !w
  %277 = stablehlo.or %276, %10 : !w
  %278 = stablehlo.select %263, %268, %275 : !b, !w
  %279 = stablehlo.select %263, %272, %277 : !b, !w
  %280:2 = func.call @asif_erfcinv_tail_df(%279, %278) : (!w, !w) -> (!w, !w)
  %281 = func.call @soft32_add(%280#0, %280#1) : (!w, !w) -> !w
  %282 = stablehlo.or %227, %281 : !w
  %283 = stablehlo.select %232, %258, %282 : !b, !w
  %284 = stablehlo.select %223, %224, %283 : !b, !w
  %285 = stablehlo.select %29, %284, %283 : !b, !w
  %286 = stablehlo.select %11, %2, %285 : !b, !w
  %287 = stablehlo.select %8, %9, %286 : !b, !w
  %288 = stablehlo.select %6, %7, %287 : !b, !w
  %289 = stablehlo.select %3, %4, %288 : !b, !w
  return %289 : !w
}
"#

hlo_lift Text32 r#"func.func private @asif_mc_dawson_tail(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<23> : !w
  %1 = stablehlo.shift_right_logical %arg0, %0 : !w
  %2 = stablehlo.constant dense<127> : !w
  %3 = stablehlo.subtract %1, %2 : !w
  %4 = stablehlo.constant dense<24> : !w
  %5 = stablehlo.bitcast_convert %4 : (!w) -> !s
  %6 = stablehlo.bitcast_convert %3 : (!w) -> !s
  %7 = stablehlo.compare LE, %5, %6, SIGNED : (!s, !s) -> !b
  %8 = func.call @asif_mc_sig(%arg0) : (!w) -> !w
  %9 = stablehlo.constant dense<1> : !w
  %10 = func.call @asif_mc_recip_gap(%8, %arg1, %9) : (!w, !w, !w) -> !w
  %11 = stablehlo.constant dense<19> : !w
  %12 = stablehlo.shift_left %9, %11 : !w
  %13 = stablehlo.compare LE, %12, %10, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.convert %8 : (!w) -> !d
  %15 = stablehlo.convert %8 : (!w) -> !d
  %16 = stablehlo.multiply %14, %15 : !d
  %17 = stablehlo.convert %10 : (!w) -> !d
  %18 = stablehlo.constant dense<4> : !d
  %19 = stablehlo.shift_right_logical %16, %18 : !d
  %20 = stablehlo.multiply %17, %19 : !d
  %21 = stablehlo.convert %10 : (!w) -> !d
  %22 = stablehlo.constant dense<15> : !w
  %23 = stablehlo.convert %22 : (!w) -> !d
  %24 = stablehlo.and %16, %23 : !d
  %25 = stablehlo.multiply %21, %24 : !d
  %26 = stablehlo.shift_right_logical %25, %18 : !d
  %27 = stablehlo.add %20, %26 : !d
  %28 = stablehlo.bitcast_convert %9 : (!w) -> !s
  %29 = stablehlo.convert %28 : (!s) -> !l
  %30 = stablehlo.bitcast_convert %29 : (!l) -> !d
  %31 = stablehlo.constant dense<89> : !w
  %32 = stablehlo.constant dense<2> : !w
  %33 = stablehlo.multiply %32, %3 : !w
  %34 = stablehlo.subtract %31, %33 : !w
  %35 = stablehlo.convert %34 : (!w) -> !d
  %36 = stablehlo.shift_left %30, %35 : !d
  %37 = stablehlo.compare LT, %27, %36, UNSIGNED : (!d, !d) -> !b
  %38 = stablehlo.convert %37 : (!b) -> !w
  %39 = stablehlo.add %arg1, %38 : !w
  %40 = stablehlo.select %13, %arg1, %39 : !b, !w
  %41 = stablehlo.select %7, %arg1, %40 : !b, !w
  return %41 : !w
}
"#

hlo_lift Text32 r#"func.func private @asif_dawsn_eval_df_poly_ASIF_DAWSN_M0_20(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.constant dense<0x1fbccf62> : !w
  %2 = stablehlo.constant dense<1> : !w
  %3 = stablehlo.constant dense<19> : !w
  %4 = stablehlo.constant dense<0> : tensor<i32>
  %5 = stablehlo.constant dense<1> : tensor<i32>
  %6 = stablehlo.constant dense<10> : tensor<i32>
  %7:3 = stablehlo.while(%s7_0 = %4, %s7_1 = %0, %s7_2 = %1) : tensor<i32>, !w, !w
  cond {
    %8 = stablehlo.compare LT, %s7_0, %6, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %8 : tensor<i1>
  } do {
    %9 = stablehlo.subtract %3, %s7_1 : !w
    %10 = stablehlo.constant dense<[0x3f800000, 0xbf2aaaab, 0x3e888889, 0xbd9c09c1, 0x3c8ab356, 0xbb49bf09, 0x39f84d94, 0xb8846da4, 0x36f946db, 0xb551ead4, 0x339fefde, 0xb1de8562, 0x300e69d8, 0xae28c94c, 0x2c3a3f39, 0xaa404143, 0x283a6dd5, 0xa62a730c, 0x24136a6b, 0xa1f1e9b6, 0x1fbccf62]> : tensor<21xui32>
    %11 = stablehlo.reshape %9 : (!w) -> !w1
    %12 = "stablehlo.gather"(%10, %11) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<21xui32>, !w1) -> !w
    %13 = stablehlo.constant dense<21> : !w
    %14 = stablehlo.compare LT, %9, %13, UNSIGNED : (!w, !w) -> !b
    %15 = stablehlo.select %14, %12, %0 : !b, !w
    %16 = func.call @soft32_fma(%s7_2, %arg0, %15) : (!w, !w, !w) -> !w
    %17 = stablehlo.add %s7_0, %5 : tensor<i32>
    %18 = stablehlo.add %s7_1, %2 : !w
    stablehlo.return %17, %18, %16 : tensor<i32>, !w, !w
  }
  %19:4 = stablehlo.while(%s19_0 = %4, %s19_1 = %0, %s19_2 = %7#2, %s19_3 = %0) : tensor<i32>, !w, !w, !w
  cond {
    %20 = stablehlo.compare LT, %s19_0, %6, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %20 : tensor<i1>
  } do {
    %21 = stablehlo.constant dense<9> : !w
    %22 = stablehlo.subtract %21, %s19_1 : !w
    %23:2 = func.call @asif_df_mul(%s19_2, %s19_3, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
    %24 = stablehlo.constant dense<[0x3f800000, 0xbf2aaaab, 0x3e888889, 0xbd9c09c1, 0x3c8ab356, 0xbb49bf09, 0x39f84d94, 0xb8846da4, 0x36f946db, 0xb551ead4, 0x339fefde, 0xb1de8562, 0x300e69d8, 0xae28c94c, 0x2c3a3f39, 0xaa404143, 0x283a6dd5, 0xa62a730c, 0x24136a6b, 0xa1f1e9b6, 0x1fbccf62]> : tensor<21xui32>
    %25 = stablehlo.reshape %22 : (!w) -> !w1
    %26 = "stablehlo.gather"(%24, %25) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<21xui32>, !w1) -> !w
    %27 = stablehlo.constant dense<21> : !w
    %28 = stablehlo.compare LT, %22, %27, UNSIGNED : (!w, !w) -> !b
    %29 = stablehlo.select %28, %26, %0 : !b, !w
    %30 = stablehlo.constant dense<[0, 0x32aaaaab, 0xb26eeeef, 0x3147ec7f, 0xaf7fbaa6, 0x2ee8a0f7, 0x2d3a4d95, 0xac6be51c, 0x29e17ca7, 0x28e46d33, 0x268b8a5d, 0x2556949e, 0x22541152, 0x20b1bcd9, 0x1f912d02, 0x9dc76844, 0x9b84741b, 0x19b39d5b, 0x96766a3b, 0x93e1c7d4, 0x1344db4d]> : tensor<21xui32>
    %31 = stablehlo.reshape %22 : (!w) -> !w1
    %32 = "stablehlo.gather"(%30, %31) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<21xui32>, !w1) -> !w
    %33 = stablehlo.compare LT, %22, %27, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %32, %0 : !b, !w
    %35:2 = func.call @asif_df_add(%23#0, %23#1, %29, %34) : (!w, !w, !w, !w) -> (!w, !w)
    %36 = stablehlo.add %s19_0, %5 : tensor<i32>
    %37 = stablehlo.add %s19_1, %2 : !w
    stablehlo.return %36, %37, %35#0, %35#1 : tensor<i32>, !w, !w, !w
  }
  return %19#2, %19#3 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_dawsn_eval_df_poly_ASIF_DAWSN_P1_18(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.constant dense<0xb4ca1af3> : !w
  %2 = stablehlo.constant dense<1> : !w
  %3 = stablehlo.constant dense<17> : !w
  %4 = stablehlo.constant dense<0> : tensor<i32>
  %5 = stablehlo.constant dense<1> : tensor<i32>
  %6 = stablehlo.constant dense<8> : tensor<i32>
  %7:3 = stablehlo.while(%s7_0 = %4, %s7_1 = %0, %s7_2 = %1) : tensor<i32>, !w, !w
  cond {
    %8 = stablehlo.compare LT, %s7_0, %6, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %8 : tensor<i1>
  } do {
    %9 = stablehlo.subtract %3, %s7_1 : !w
    %10 = stablehlo.constant dense<[0x3eb8080d, 0xbe841c2d, 0x3dbca509, 0x3d843543, 0xbdd20120, 0x3d3c3d5d, 0x3bf1924c, 0xbc89c312, 0x3bb4b0dc, 0x3ad0bfa9, 0xbad99fa6, 0x397a2992, 0x39599004, 0xb8c0fd95, 0xb6fec35e, 0x375a128b, 0xb523286c, 0xb50f5111, 0xb4ca1af3]> : tensor<19xui32>
    %11 = stablehlo.reshape %9 : (!w) -> !w1
    %12 = "stablehlo.gather"(%10, %11) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %13 = stablehlo.constant dense<19> : !w
    %14 = stablehlo.compare LT, %9, %13, UNSIGNED : (!w, !w) -> !b
    %15 = stablehlo.select %14, %12, %0 : !b, !w
    %16 = func.call @soft32_fma(%s7_2, %arg0, %15) : (!w, !w, !w) -> !w
    %17 = stablehlo.add %s7_0, %5 : tensor<i32>
    %18 = stablehlo.add %s7_1, %2 : !w
    stablehlo.return %17, %18, %16 : tensor<i32>, !w, !w
  }
  %19 = stablehlo.constant dense<10> : tensor<i32>
  %20:4 = stablehlo.while(%s20_0 = %4, %s20_1 = %0, %s20_2 = %7#2, %s20_3 = %0) : tensor<i32>, !w, !w, !w
  cond {
    %21 = stablehlo.compare LT, %s20_0, %19, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %21 : tensor<i1>
  } do {
    %22 = stablehlo.constant dense<9> : !w
    %23 = stablehlo.subtract %22, %s20_1 : !w
    %24:2 = func.call @asif_df_mul(%s20_2, %s20_3, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
    %25 = stablehlo.constant dense<[0x3eb8080d, 0xbe841c2d, 0x3dbca509, 0x3d843543, 0xbdd20120, 0x3d3c3d5d, 0x3bf1924c, 0xbc89c312, 0x3bb4b0dc, 0x3ad0bfa9, 0xbad99fa6, 0x397a2992, 0x39599004, 0xb8c0fd95, 0xb6fec35e, 0x375a128b, 0xb523286c, 0xb50f5111, 0xb4ca1af3]> : tensor<19xui32>
    %26 = stablehlo.reshape %23 : (!w) -> !w1
    %27 = "stablehlo.gather"(%25, %26) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %28 = stablehlo.constant dense<19> : !w
    %29 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %27, %0 : !b, !w
    %31 = stablehlo.constant dense<[0xb10393ba, 0xb20cdeba, 0x30bb50c6, 0x3134f600, 0x3173bae3, 0xb0a7cf71, 0x2d407944, 0x2ff93ede, 0x2ed186bd, 0x2ded4802, 0xada1af28, 0xab53c90c, 0x2c579436, 0x2c6c598d, 0xaa21af28, 0xaab45ce4, 0x28579436, 0x2892ecbc, 0x287286bd]> : tensor<19xui32>
    %32 = stablehlo.reshape %23 : (!w) -> !w1
    %33 = "stablehlo.gather"(%31, %32) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %34 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %33, %0 : !b, !w
    %36:2 = func.call @asif_df_add(%24#0, %24#1, %30, %35) : (!w, !w, !w, !w) -> (!w, !w)
    %37 = stablehlo.add %s20_0, %5 : tensor<i32>
    %38 = stablehlo.add %s20_1, %2 : !w
    stablehlo.return %37, %38, %36#0, %36#1 : tensor<i32>, !w, !w, !w
  }
  return %20#2, %20#3 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_dawsn_eval_df_poly_ASIF_DAWSN_P2_18(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.constant dense<0x32cbe294> : !w
  %2 = stablehlo.constant dense<1> : !w
  %3 = stablehlo.constant dense<17> : !w
  %4 = stablehlo.constant dense<0> : tensor<i32>
  %5 = stablehlo.constant dense<1> : tensor<i32>
  %6 = stablehlo.constant dense<8> : tensor<i32>
  %7:3 = stablehlo.while(%s7_0 = %4, %s7_1 = %0, %s7_2 = %1) : tensor<i32>, !w, !w
  cond {
    %8 = stablehlo.compare LT, %s7_0, %6, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %8 : tensor<i1>
  } do {
    %9 = stablehlo.subtract %3, %s7_1 : !w
    %10 = stablehlo.constant dense<[0x3e3ffb99, 0xbd9fcd5c, 0x3d16ee6f, 0xbc986e5e, 0x3c086071, 0xbb0b8da8, 0xba406359, 0x3a9ec2e3, 0xba341f45, 0x3932125e, 0x3826cf80, 0xb858bc4e, 0x37983333, 0xb371dfd1, 0xb62dcc45, 0x3582ddcb, 0xb203387e, 0xb3cee131, 0x32cbe294]> : tensor<19xui32>
    %11 = stablehlo.reshape %9 : (!w) -> !w1
    %12 = "stablehlo.gather"(%10, %11) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %13 = stablehlo.constant dense<19> : !w
    %14 = stablehlo.compare LT, %9, %13, UNSIGNED : (!w, !w) -> !b
    %15 = stablehlo.select %14, %12, %0 : !b, !w
    %16 = func.call @soft32_fma(%s7_2, %arg0, %15) : (!w, !w, !w) -> !w
    %17 = stablehlo.add %s7_0, %5 : tensor<i32>
    %18 = stablehlo.add %s7_1, %2 : !w
    stablehlo.return %17, %18, %16 : tensor<i32>, !w, !w
  }
  %19 = stablehlo.constant dense<10> : tensor<i32>
  %20:4 = stablehlo.while(%s20_0 = %4, %s20_1 = %0, %s20_2 = %7#2, %s20_3 = %0) : tensor<i32>, !w, !w, !w
  cond {
    %21 = stablehlo.compare LT, %s20_0, %19, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %21 : tensor<i1>
  } do {
    %22 = stablehlo.constant dense<9> : !w
    %23 = stablehlo.subtract %22, %s20_1 : !w
    %24:2 = func.call @asif_df_mul(%s20_2, %s20_3, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
    %25 = stablehlo.constant dense<[0x3e3ffb99, 0xbd9fcd5c, 0x3d16ee6f, 0xbc986e5e, 0x3c086071, 0xbb0b8da8, 0xba406359, 0x3a9ec2e3, 0xba341f45, 0x3932125e, 0x3826cf80, 0xb858bc4e, 0x37983333, 0xb371dfd1, 0xb62dcc45, 0x3582ddcb, 0xb203387e, 0xb3cee131, 0x32cbe294]> : tensor<19xui32>
    %26 = stablehlo.reshape %23 : (!w) -> !w1
    %27 = "stablehlo.gather"(%25, %26) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %28 = stablehlo.constant dense<19> : !w
    %29 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %27, %0 : !b, !w
    %31 = stablehlo.constant dense<[0xb195a662, 0xb08e0d2f, 0xaf0812c2, 0xb02c29ca, 0x2f928d98, 0x2cb88497, 0xada52264, 0xae146c9d, 0x2dc0dce4, 0x2be1f0e0, 0x2b1e86a6, 0x2b6b5184, 0x2b63fba8, 0xa6aabc72, 0x29bbd1e0, 0x28be15b9, 0x24b674d3, 0xa6a1f400, 0xa61e79bc]> : tensor<19xui32>
    %32 = stablehlo.reshape %23 : (!w) -> !w1
    %33 = "stablehlo.gather"(%31, %32) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %34 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %33, %0 : !b, !w
    %36:2 = func.call @asif_df_add(%24#0, %24#1, %30, %35) : (!w, !w, !w, !w) -> (!w, !w)
    %37 = stablehlo.add %s20_0, %5 : tensor<i32>
    %38 = stablehlo.add %s20_1, %2 : !w
    stablehlo.return %37, %38, %36#0, %36#1 : tensor<i32>, !w, !w, !w
  }
  return %20#2, %20#3 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_dawsn_eval_df_poly_ASIF_DAWSN_P3_18(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.constant dense<0x2f4c1329> : !w
  %2 = stablehlo.constant dense<1> : !w
  %3 = stablehlo.constant dense<17> : !w
  %4 = stablehlo.constant dense<0> : tensor<i32>
  %5 = stablehlo.constant dense<1> : tensor<i32>
  %6 = stablehlo.constant dense<8> : tensor<i32>
  %7:3 = stablehlo.while(%s7_0 = %4, %s7_1 = %0, %s7_2 = %1) : tensor<i32>, !w, !w
  cond {
    %8 = stablehlo.compare LT, %s7_0, %6, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %8 : tensor<i1>
  } do {
    %9 = stablehlo.subtract %3, %s7_1 : !w
    %10 = stablehlo.constant dense<[0x3df0ba78, 0xbce97e74, 0x3bea7d66, 0xbaf51cd1, 0x3a06687c, 0xb91c7f2d, 0x38440def, 0xb7846de3, 0x36bb451d, 0xb600b445, 0x3516cf31, 0xb3d2f054, 0xb2bb9d04, 0x32ffad47, 0xb286ccf4, 0x31b769ba, 0xb05a0df7, 0xafc77149, 0x2f4c1329]> : tensor<19xui32>
    %11 = stablehlo.reshape %9 : (!w) -> !w1
    %12 = "stablehlo.gather"(%10, %11) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %13 = stablehlo.constant dense<19> : !w
    %14 = stablehlo.compare LT, %9, %13, UNSIGNED : (!w, !w) -> !b
    %15 = stablehlo.select %14, %12, %0 : !b, !w
    %16 = func.call @soft32_fma(%s7_2, %arg0, %15) : (!w, !w, !w) -> !w
    %17 = stablehlo.add %s7_0, %5 : tensor<i32>
    %18 = stablehlo.add %s7_1, %2 : !w
    stablehlo.return %17, %18, %16 : tensor<i32>, !w, !w
  }
  %19 = stablehlo.constant dense<10> : tensor<i32>
  %20:4 = stablehlo.while(%s20_0 = %4, %s20_1 = %0, %s20_2 = %7#2, %s20_3 = %0) : tensor<i32>, !w, !w, !w
  cond {
    %21 = stablehlo.compare LT, %s20_0, %19, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %21 : tensor<i1>
  } do {
    %22 = stablehlo.constant dense<9> : !w
    %23 = stablehlo.subtract %22, %s20_1 : !w
    %24:2 = func.call @asif_df_mul(%s20_2, %s20_3, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
    %25 = stablehlo.constant dense<[0x3df0ba78, 0xbce97e74, 0x3bea7d66, 0xbaf51cd1, 0x3a06687c, 0xb91c7f2d, 0x38440def, 0xb7846de3, 0x36bb451d, 0xb600b445, 0x3516cf31, 0xb3d2f054, 0xb2bb9d04, 0x32ffad47, 0xb286ccf4, 0x31b769ba, 0xb05a0df7, 0xafc77149, 0x2f4c1329]> : tensor<19xui32>
    %26 = stablehlo.reshape %23 : (!w) -> !w1
    %27 = "stablehlo.gather"(%25, %26) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %28 = stablehlo.constant dense<19> : !w
    %29 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %27, %0 : !b, !w
    %31 = stablehlo.constant dense<[0x312d4fe6, 0x2f9c2715, 0xae2d6331, 0xae1cd23f, 0x2c7a0566, 0x2b78c836, 0x2b425571, 0x2adf7afb, 0xaa31d31d, 0x29ff7efe, 0x28a708bb, 0x26d566d7, 0xa4cd6cae, 0x266712cc, 0xa5c24a79, 0xa5326c80, 0xa307e27c, 0xa1aff938, 0xa25ce206]> : tensor<19xui32>
    %32 = stablehlo.reshape %23 : (!w) -> !w1
    %33 = "stablehlo.gather"(%31, %32) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %34 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %33, %0 : !b, !w
    %36:2 = func.call @asif_df_add(%24#0, %24#1, %30, %35) : (!w, !w, !w, !w) -> (!w, !w)
    %37 = stablehlo.add %s20_0, %5 : tensor<i32>
    %38 = stablehlo.add %s20_1, %2 : !w
    stablehlo.return %37, %38, %36#0, %36#1 : tensor<i32>, !w, !w, !w
  }
  return %20#2, %20#3 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @asif_dawsn_eval_df_poly_ASIF_DAWSN_P4_18(%arg0: !w, %arg1: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.constant dense<0x278350bd> : !w
  %2 = stablehlo.constant dense<1> : !w
  %3 = stablehlo.constant dense<17> : !w
  %4 = stablehlo.constant dense<0> : tensor<i32>
  %5 = stablehlo.constant dense<1> : tensor<i32>
  %6 = stablehlo.constant dense<8> : tensor<i32>
  %7:3 = stablehlo.while(%s7_0 = %4, %s7_1 = %0, %s7_2 = %1) : tensor<i32>, !w, !w
  cond {
    %8 = stablehlo.compare LT, %s7_0, %6, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %8 : tensor<i1>
  } do {
    %9 = stablehlo.subtract %3, %s7_1 : !w
    %10 = stablehlo.constant dense<[0x3d9c6409, 0xbc416b97, 0x3af2442f, 0xb999bd42, 0x3845d46a, 0xb70121e7, 0x35ab27da, 0xb4668207, 0x331dde94, 0xb1dc2573, 0x309c6b7f, 0xaf6387cc, 0x2e2a57bf, 0xacfc38e4, 0x2bb68a09, 0xaaab6977, 0x29b17e5b, 0xa8995d9f, 0x278350bd]> : tensor<19xui32>
    %11 = stablehlo.reshape %9 : (!w) -> !w1
    %12 = "stablehlo.gather"(%10, %11) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %13 = stablehlo.constant dense<19> : !w
    %14 = stablehlo.compare LT, %9, %13, UNSIGNED : (!w, !w) -> !b
    %15 = stablehlo.select %14, %12, %0 : !b, !w
    %16 = func.call @soft32_fma(%s7_2, %arg0, %15) : (!w, !w, !w) -> !w
    %17 = stablehlo.add %s7_0, %5 : tensor<i32>
    %18 = stablehlo.add %s7_1, %2 : !w
    stablehlo.return %17, %18, %16 : tensor<i32>, !w, !w
  }
  %19 = stablehlo.constant dense<10> : tensor<i32>
  %20:4 = stablehlo.while(%s20_0 = %4, %s20_1 = %0, %s20_2 = %7#2, %s20_3 = %0) : tensor<i32>, !w, !w, !w
  cond {
    %21 = stablehlo.compare LT, %s20_0, %19, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %21 : tensor<i1>
  } do {
    %22 = stablehlo.constant dense<9> : !w
    %23 = stablehlo.subtract %22, %s20_1 : !w
    %24:2 = func.call @asif_df_mul(%s20_2, %s20_3, %arg0, %arg1) : (!w, !w, !w, !w) -> (!w, !w)
    %25 = stablehlo.constant dense<[0x3d9c6409, 0xbc416b97, 0x3af2442f, 0xb999bd42, 0x3845d46a, 0xb70121e7, 0x35ab27da, 0xb4668207, 0x331dde94, 0xb1dc2573, 0x309c6b7f, 0xaf6387cc, 0x2e2a57bf, 0xacfc38e4, 0x2bb68a09, 0xaaab6977, 0x29b17e5b, 0xa8995d9f, 0x278350bd]> : tensor<19xui32>
    %26 = stablehlo.reshape %23 : (!w) -> !w1
    %27 = "stablehlo.gather"(%25, %26) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %28 = stablehlo.constant dense<19> : !w
    %29 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %27, %0 : !b, !w
    %31 = stablehlo.constant dense<[0xb126fe61, 0xafdaabe7, 0xae7ad3ab, 0x2c49b33e, 0x2b6c912e, 0xa9894ad7, 0x2922f6cd, 0x2746fe28, 0x26fbfec2, 0xa4529677, 0xa40c1baa, 0xa2dcf5d2, 0xa12c5997, 0xa06b80f6, 0x1e611c1d, 0x9df90bbd, 0x1b7c6144, 0x1c366b3d, 0x1b5aee99]> : tensor<19xui32>
    %32 = stablehlo.reshape %23 : (!w) -> !w1
    %33 = "stablehlo.gather"(%31, %32) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<19xui32>, !w1) -> !w
    %34 = stablehlo.compare LT, %23, %28, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %33, %0 : !b, !w
    %36:2 = func.call @asif_df_add(%24#0, %24#1, %30, %35) : (!w, !w, !w, !w) -> (!w, !w)
    %37 = stablehlo.add %s20_0, %5 : tensor<i32>
    %38 = stablehlo.add %s20_1, %2 : !w
    stablehlo.return %37, %38, %36#0, %36#1 : tensor<i32>, !w, !w, !w
  }
  return %20#2, %20#3 : !w, !w
}
"#

hlo_lift Text32 r#"func.func private @as_if_dawsnf_cr(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x80000000> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LT, %4, %1, UNSIGNED : (!w, !w) -> !b
  %6 = func.call @soft32_add(%arg0, %arg0) : (!w, !w) -> !w
  %7 = stablehlo.constant dense<0> : !w
  %8 = stablehlo.compare EQ, %1, %7, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0x39000000> : !w
  %11 = stablehlo.compare LT, %1, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.constant dense<0x46800000> : !w
  %13 = stablehlo.compare LE, %12, %1, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.constant dense<0x7e000000> : !w
  %15 = stablehlo.compare LT, %1, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.constant dense<0x3f000000> : !w
  %17 = func.call @soft32_div(%16, %1) : (!w, !w) -> !w
  %18 = func.call @asif_mc_dawson_tail(%1, %17) : (!w, !w) -> !w
  %19 = stablehlo.or %3, %18 : !w
  %20 = stablehlo.constant dense<23> : !w
  %21 = stablehlo.shift_right_logical %1, %20 : !w
  %22 = stablehlo.constant dense<127> : !w
  %23 = stablehlo.subtract %21, %22 : !w
  %24 = stablehlo.shift_left %22, %20 : !w
  %25 = stablehlo.constant dense<0x7fffff> : !w
  %26 = stablehlo.and %1, %25 : !w
  %27 = stablehlo.or %24, %26 : !w
  %28 = stablehlo.constant dense<0x3f800000> : !w
  %29:2 = func.call @asif_df_div(%28, %7, %27, %7) : (!w, !w, !w, !w) -> (!w, !w)
  %30 = stablehlo.subtract %7, %23 : !w
  %31 = stablehlo.constant dense<1> : !w
  %32 = stablehlo.subtract %30, %31 : !w
  %33 = func.call @asif_mc_scale_df_pow2(%29#0, %29#1, %32) : (!w, !w, !w) -> !w
  %34 = stablehlo.or %3, %33 : !w
  %35 = stablehlo.select %15, %19, %34 : !b, !w
  %36 = stablehlo.constant dense<0x9e3779b1> : !w
  %37 = stablehlo.multiply %arg0, %36 : !w
  %38 = stablehlo.constant dense<24> : !w
  %39 = stablehlo.shift_right_logical %37, %38 : !w
  %40 = stablehlo.constant dense<0x85ebca6b> : !w
  %41 = stablehlo.multiply %arg0, %40 : !w
  %42 = stablehlo.shift_right_logical %41, %38 : !w
  %43 = stablehlo.constant dense<5> : !w
  %44 = stablehlo.shift_right_logical %39, %43 : !w
  %45 = stablehlo.constant dense<[0x2000, 0xe406020, 0x1000004, 0x8800808, 0x2000, 0xe406020, 0x1000004, 0x8800808]> : tensor<8xui32>
  %46 = stablehlo.reshape %44 : (!w) -> !w1
  %47 = "stablehlo.gather"(%45, %46) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<8xui32>, !w1) -> !w
  %48 = stablehlo.constant dense<8> : !w
  %49 = stablehlo.compare LT, %44, %48, UNSIGNED : (!w, !w) -> !b
  %50 = stablehlo.select %49, %47, %7 : !b, !w
  %51 = stablehlo.constant dense<31> : !w
  %52 = stablehlo.and %39, %51 : !w
  %53 = stablehlo.shift_right_logical %50, %52 : !w
  %54 = stablehlo.shift_right_logical %42, %43 : !w
  %55 = stablehlo.constant dense<[0x480100, 0x50010500, 0x80a00400, 0x30000000, 0x480100, 0x50010500, 0x80a00400, 0x30000000]> : tensor<8xui32>
  %56 = stablehlo.reshape %54 : (!w) -> !w1
  %57 = "stablehlo.gather"(%55, %56) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<8xui32>, !w1) -> !w
  %58 = stablehlo.compare LT, %54, %48, UNSIGNED : (!w, !w) -> !b
  %59 = stablehlo.select %58, %57, %7 : !b, !w
  %60 = stablehlo.and %42, %51 : !w
  %61 = stablehlo.shift_right_logical %59, %60 : !w
  %62 = stablehlo.and %53, %61 : !w
  %63 = stablehlo.and %62, %31 : !w
  %64 = stablehlo.compare NE, %63, %7, UNSIGNED : (!w, !w) -> !b
  %65 = stablehlo.constant dense<0x399285ff> : !w
  %66 = stablehlo.compare EQ, %arg0, %65, UNSIGNED : (!w, !w) -> !b
  %67 = stablehlo.constant dense<true> : !b
  %68 = stablehlo.constant dense<false> : !b
  %69 = stablehlo.select %66, %67, %68 : !b, !b
  %70 = stablehlo.constant dense<0x39d352c7> : !w
  %71 = stablehlo.compare EQ, %arg0, %70, UNSIGNED : (!w, !w) -> !b
  %72 = stablehlo.constant dense<0x39d352c5> : !w
  %73 = stablehlo.select %71, %67, %68 : !b, !b
  %74 = stablehlo.or %69, %73 : !b
  %75 = stablehlo.select %69, %65, %72 : !b, !w
  %76 = stablehlo.constant dense<2> : !w
  %77 = stablehlo.constant dense<0x3a59099d> : !w
  %78 = stablehlo.compare EQ, %arg0, %77, UNSIGNED : (!w, !w) -> !b
  %79 = stablehlo.constant dense<0x3a590997> : !w
  %80 = stablehlo.select %78, %67, %68 : !b, !b
  %81 = stablehlo.or %74, %80 : !b
  %82 = stablehlo.select %74, %75, %79 : !b, !w
  %83 = stablehlo.constant dense<0x3a88b9a0> : !w
  %84 = stablehlo.compare EQ, %arg0, %83, UNSIGNED : (!w, !w) -> !b
  %85 = stablehlo.constant dense<0x3a88b999> : !w
  %86 = stablehlo.select %84, %67, %68 : !b, !b
  %87 = stablehlo.or %81, %86 : !b
  %88 = stablehlo.select %81, %82, %85 : !b, !w
  %89 = stablehlo.constant dense<0x3b50b93e> : !w
  %90 = stablehlo.compare EQ, %arg0, %89, UNSIGNED : (!w, !w) -> !b
  %91 = stablehlo.constant dense<0x3b50b8e1> : !w
  %92 = stablehlo.select %90, %67, %68 : !b, !b
  %93 = stablehlo.or %87, %92 : !b
  %94 = stablehlo.select %87, %88, %91 : !b, !w
  %95 = stablehlo.constant dense<0x3d63612a> : !w
  %96 = stablehlo.compare EQ, %arg0, %95, UNSIGNED : (!w, !w) -> !b
  %97 = stablehlo.constant dense<0x3d62e9b9> : !w
  %98 = stablehlo.select %96, %67, %68 : !b, !b
  %99 = stablehlo.or %93, %98 : !b
  %100 = stablehlo.select %93, %94, %97 : !b, !w
  %101 = stablehlo.constant dense<0x3da0bfd4> : !w
  %102 = stablehlo.compare EQ, %arg0, %101, UNSIGNED : (!w, !w) -> !b
  %103 = stablehlo.constant dense<0x3da01739> : !w
  %104 = stablehlo.select %102, %67, %68 : !b, !b
  %105 = stablehlo.or %99, %104 : !b
  %106 = stablehlo.select %99, %100, %103 : !b, !w
  %107 = stablehlo.constant dense<0x3f365150> : !w
  %108 = stablehlo.compare EQ, %arg0, %107, UNSIGNED : (!w, !w) -> !b
  %109 = stablehlo.constant dense<0x3f038d35> : !w
  %110 = stablehlo.select %108, %67, %68 : !b, !b
  %111 = stablehlo.or %105, %110 : !b
  %112 = stablehlo.select %105, %106, %109 : !b, !w
  %113 = stablehlo.constant dense<0x3f9912c7> : !w
  %114 = stablehlo.compare EQ, %arg0, %113, UNSIGNED : (!w, !w) -> !b
  %115 = stablehlo.constant dense<0x3f021709> : !w
  %116 = stablehlo.select %114, %67, %68 : !b, !b
  %117 = stablehlo.or %111, %116 : !b
  %118 = stablehlo.select %111, %112, %115 : !b, !w
  %119 = stablehlo.constant dense<0x40a8eba0> : !w
  %120 = stablehlo.compare EQ, %arg0, %119, UNSIGNED : (!w, !w) -> !b
  %121 = stablehlo.constant dense<0x3dc5ac1d> : !w
  %122 = stablehlo.select %120, %67, %68 : !b, !b
  %123 = stablehlo.or %117, %122 : !b
  %124 = stablehlo.select %117, %118, %121 : !b, !w
  %125 = stablehlo.constant dense<0x411e78d5> : !w
  %126 = stablehlo.compare EQ, %arg0, %125, UNSIGNED : (!w, !w) -> !b
  %127 = stablehlo.constant dense<0x3d4fd85c> : !w
  %128 = stablehlo.select %126, %67, %68 : !b, !b
  %129 = stablehlo.or %123, %128 : !b
  %130 = stablehlo.select %123, %124, %127 : !b, !w
  %131 = stablehlo.constant dense<0x417f799e> : !w
  %132 = stablehlo.compare EQ, %arg0, %131, UNSIGNED : (!w, !w) -> !b
  %133 = stablehlo.constant dense<0x3d00841b> : !w
  %134 = stablehlo.select %132, %67, %68 : !b, !b
  %135 = stablehlo.or %129, %134 : !b
  %136 = stablehlo.select %129, %130, %133 : !b, !w
  %137 = stablehlo.constant dense<0x42b5df40> : !w
  %138 = stablehlo.compare EQ, %arg0, %137, UNSIGNED : (!w, !w) -> !b
  %139 = stablehlo.constant dense<0x3bb42e77> : !w
  %140 = stablehlo.select %138, %67, %68 : !b, !b
  %141 = stablehlo.or %135, %140 : !b
  %142 = stablehlo.select %135, %136, %139 : !b, !w
  %143 = stablehlo.constant dense<0x4405fa2c> : !w
  %144 = stablehlo.compare EQ, %arg0, %143, UNSIGNED : (!w, !w) -> !b
  %145 = stablehlo.constant dense<0x3a74944d> : !w
  %146 = stablehlo.select %144, %67, %68 : !b, !b
  %147 = stablehlo.or %141, %146 : !b
  %148 = stablehlo.select %141, %142, %145 : !b, !w
  %149 = stablehlo.constant dense<0x4618e832> : !w
  %150 = stablehlo.compare EQ, %arg0, %149, UNSIGNED : (!w, !w) -> !b
  %151 = stablehlo.constant dense<0x38564cd9> : !w
  %152 = stablehlo.select %150, %67, %68 : !b, !b
  %153 = stablehlo.or %147, %152 : !b
  %154 = stablehlo.select %147, %148, %151 : !b, !w
  %155 = stablehlo.constant dense<0xb99285ff> : !w
  %156 = stablehlo.compare EQ, %arg0, %155, UNSIGNED : (!w, !w) -> !b
  %157 = stablehlo.select %156, %67, %68 : !b, !b
  %158 = stablehlo.or %153, %157 : !b
  %159 = stablehlo.select %153, %154, %155 : !b, !w
  %160 = stablehlo.constant dense<0xb9d352c7> : !w
  %161 = stablehlo.compare EQ, %arg0, %160, UNSIGNED : (!w, !w) -> !b
  %162 = stablehlo.constant dense<0xb9d352c5> : !w
  %163 = stablehlo.select %161, %67, %68 : !b, !b
  %164 = stablehlo.or %158, %163 : !b
  %165 = stablehlo.select %158, %159, %162 : !b, !w
  %166 = stablehlo.constant dense<0xba59099d> : !w
  %167 = stablehlo.compare EQ, %arg0, %166, UNSIGNED : (!w, !w) -> !b
  %168 = stablehlo.constant dense<0xba590997> : !w
  %169 = stablehlo.select %167, %67, %68 : !b, !b
  %170 = stablehlo.or %164, %169 : !b
  %171 = stablehlo.select %164, %165, %168 : !b, !w
  %172 = stablehlo.constant dense<0xba88b9a0> : !w
  %173 = stablehlo.compare EQ, %arg0, %172, UNSIGNED : (!w, !w) -> !b
  %174 = stablehlo.constant dense<0xba88b999> : !w
  %175 = stablehlo.select %173, %67, %68 : !b, !b
  %176 = stablehlo.or %170, %175 : !b
  %177 = stablehlo.select %170, %171, %174 : !b, !w
  %178 = stablehlo.constant dense<0xbb50b93e> : !w
  %179 = stablehlo.compare EQ, %arg0, %178, UNSIGNED : (!w, !w) -> !b
  %180 = stablehlo.constant dense<0xbb50b8e1> : !w
  %181 = stablehlo.select %179, %67, %68 : !b, !b
  %182 = stablehlo.or %176, %181 : !b
  %183 = stablehlo.select %176, %177, %180 : !b, !w
  %184 = stablehlo.constant dense<0xbd63612a> : !w
  %185 = stablehlo.compare EQ, %arg0, %184, UNSIGNED : (!w, !w) -> !b
  %186 = stablehlo.constant dense<0xbd62e9b9> : !w
  %187 = stablehlo.select %185, %67, %68 : !b, !b
  %188 = stablehlo.or %182, %187 : !b
  %189 = stablehlo.select %182, %183, %186 : !b, !w
  %190 = stablehlo.constant dense<0xbda0bfd4> : !w
  %191 = stablehlo.compare EQ, %arg0, %190, UNSIGNED : (!w, !w) -> !b
  %192 = stablehlo.constant dense<0xbda01739> : !w
  %193 = stablehlo.select %191, %67, %68 : !b, !b
  %194 = stablehlo.or %188, %193 : !b
  %195 = stablehlo.select %188, %189, %192 : !b, !w
  %196 = stablehlo.constant dense<0xbf365150> : !w
  %197 = stablehlo.compare EQ, %arg0, %196, UNSIGNED : (!w, !w) -> !b
  %198 = stablehlo.constant dense<0xbf038d35> : !w
  %199 = stablehlo.select %197, %67, %68 : !b, !b
  %200 = stablehlo.or %194, %199 : !b
  %201 = stablehlo.select %194, %195, %198 : !b, !w
  %202 = stablehlo.constant dense<0xbf9912c7> : !w
  %203 = stablehlo.compare EQ, %arg0, %202, UNSIGNED : (!w, !w) -> !b
  %204 = stablehlo.constant dense<0xbf021709> : !w
  %205 = stablehlo.select %203, %67, %68 : !b, !b
  %206 = stablehlo.or %200, %205 : !b
  %207 = stablehlo.select %200, %201, %204 : !b, !w
  %208 = stablehlo.constant dense<0xc0a8eba0> : !w
  %209 = stablehlo.compare EQ, %arg0, %208, UNSIGNED : (!w, !w) -> !b
  %210 = stablehlo.constant dense<0xbdc5ac1d> : !w
  %211 = stablehlo.select %209, %67, %68 : !b, !b
  %212 = stablehlo.or %206, %211 : !b
  %213 = stablehlo.select %206, %207, %210 : !b, !w
  %214 = stablehlo.constant dense<0xc11e78d5> : !w
  %215 = stablehlo.compare EQ, %arg0, %214, UNSIGNED : (!w, !w) -> !b
  %216 = stablehlo.constant dense<0xbd4fd85c> : !w
  %217 = stablehlo.select %215, %67, %68 : !b, !b
  %218 = stablehlo.or %212, %217 : !b
  %219 = stablehlo.select %212, %213, %216 : !b, !w
  %220 = stablehlo.constant dense<0xc17f799e> : !w
  %221 = stablehlo.compare EQ, %arg0, %220, UNSIGNED : (!w, !w) -> !b
  %222 = stablehlo.constant dense<0xbd00841b> : !w
  %223 = stablehlo.select %221, %67, %68 : !b, !b
  %224 = stablehlo.or %218, %223 : !b
  %225 = stablehlo.select %218, %219, %222 : !b, !w
  %226 = stablehlo.constant dense<0xc2b5df40> : !w
  %227 = stablehlo.compare EQ, %arg0, %226, UNSIGNED : (!w, !w) -> !b
  %228 = stablehlo.constant dense<0xbbb42e77> : !w
  %229 = stablehlo.select %227, %67, %68 : !b, !b
  %230 = stablehlo.or %224, %229 : !b
  %231 = stablehlo.select %224, %225, %228 : !b, !w
  %232 = stablehlo.constant dense<0xc405fa2c> : !w
  %233 = stablehlo.compare EQ, %arg0, %232, UNSIGNED : (!w, !w) -> !b
  %234 = stablehlo.constant dense<0xba74944d> : !w
  %235 = stablehlo.select %233, %67, %68 : !b, !b
  %236 = stablehlo.or %230, %235 : !b
  %237 = stablehlo.select %230, %231, %234 : !b, !w
  %238 = stablehlo.constant dense<0xc618e832> : !w
  %239 = stablehlo.compare EQ, %arg0, %238, UNSIGNED : (!w, !w) -> !b
  %240 = stablehlo.constant dense<0xb8564cd9> : !w
  %241 = stablehlo.select %239, %67, %68 : !b, !b
  %242 = stablehlo.or %236, %241 : !b
  %243 = stablehlo.select %236, %237, %240 : !b, !w
  %244 = stablehlo.constant dense<0x3fa00000> : !w
  %245 = func.call @soft32_le(%1, %244) : (!w, !w) -> !b
  %246:2 = func.call @asif_df_2prod(%1, %1) : (!w, !w) -> (!w, !w)
  %247:2 = func.call @asif_dawsn_eval_df_poly_ASIF_DAWSN_M0_20(%246#0, %246#1) : (!w, !w) -> (!w, !w)
  %248:2 = func.call @asif_df_mul_f(%247#0, %247#1, %1) : (!w, !w, !w) -> (!w, !w)
  %249 = stablehlo.constant dense<0x40100000> : !w
  %250 = func.call @soft32_lt(%1, %249) : (!w, !w) -> !b
  %251 = stablehlo.constant dense<0x3fe00000> : !w
  %252 = func.call @soft32_sub(%1, %251) : (!w, !w) -> !w
  %253:2 = func.call @asif_dawsn_eval_df_poly_ASIF_DAWSN_P1_18(%252, %7) : (!w, !w) -> (!w, !w)
  %254 = stablehlo.constant dense<0x40600000> : !w
  %255 = func.call @soft32_lt(%1, %254) : (!w, !w) -> !b
  %256 = stablehlo.constant dense<0x40380000> : !w
  %257 = func.call @soft32_sub(%1, %256) : (!w, !w) -> !w
  %258:2 = func.call @asif_dawsn_eval_df_poly_ASIF_DAWSN_P2_18(%257, %7) : (!w, !w) -> (!w, !w)
  %259 = stablehlo.constant dense<0x40a80000> : !w
  %260 = func.call @soft32_lt(%1, %259) : (!w, !w) -> !b
  %261 = stablehlo.constant dense<0x408c0000> : !w
  %262 = func.call @soft32_sub(%1, %261) : (!w, !w) -> !w
  %263:2 = func.call @asif_dawsn_eval_df_poly_ASIF_DAWSN_P3_18(%262, %7) : (!w, !w) -> (!w, !w)
  %264 = stablehlo.constant dense<0x41000000> : !w
  %265 = func.call @soft32_lt(%1, %264) : (!w, !w) -> !b
  %266 = stablehlo.constant dense<0x40d40000> : !w
  %267 = func.call @soft32_sub(%1, %266) : (!w, !w) -> !w
  %268:2 = func.call @asif_dawsn_eval_df_poly_ASIF_DAWSN_P4_18(%267, %7) : (!w, !w) -> (!w, !w)
  %269:2 = func.call @asif_df_2prod(%1, %1) : (!w, !w) -> (!w, !w)
  %270:2 = func.call @asif_df_div(%16, %7, %269#0, %269#1) : (!w, !w, !w, !w) -> (!w, !w)
  %271 = stablehlo.constant dense<0> : tensor<i32>
  %272 = stablehlo.constant dense<1> : tensor<i32>
  %273 = stablehlo.constant dense<15> : tensor<i32>
  %274:6 = stablehlo.while(%s274_0 = %271, %s274_1 = %7, %s274_2 = %28, %s274_3 = %7, %s274_4 = %28, %s274_5 = %7) : tensor<i32>, !w, !w, !w, !w, !w
  cond {
    %275 = stablehlo.compare LT, %s274_0, %273, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %275 : tensor<i1>
  } do {
    %276 = stablehlo.add %31, %s274_1 : !w
    %277:2 = func.call @asif_df_mul(%s274_2, %s274_3, %270#0, %270#1) : (!w, !w, !w, !w) -> (!w, !w)
    %278 = stablehlo.multiply %76, %276 : !w
    %279 = stablehlo.subtract %278, %31 : !w
    %280 = func.call @soft32_of_i32(%279) : (!w) -> !w
    %281:2 = func.call @asif_df_mul_f(%277#0, %277#1, %280) : (!w, !w, !w) -> (!w, !w)
    %282:2 = func.call @asif_df_add(%s274_4, %s274_5, %281#0, %281#1) : (!w, !w, !w, !w) -> (!w, !w)
    %283 = stablehlo.add %s274_0, %272 : tensor<i32>
    %284 = stablehlo.add %s274_1, %31 : !w
    stablehlo.return %283, %284, %281#0, %281#1, %282#0, %282#1 : tensor<i32>, !w, !w, !w, !w, !w
  }
  %285 = stablehlo.constant dense<0x40000000> : !w
  %286 = func.call @soft32_mul(%285, %1) : (!w, !w) -> !w
  %287:2 = func.call @asif_df_div(%274#4, %274#5, %286, %7) : (!w, !w, !w, !w) -> (!w, !w)
  %288 = stablehlo.select %265, %268#0, %287#0 : !b, !w
  %289 = stablehlo.select %265, %268#1, %287#1 : !b, !w
  %290 = stablehlo.select %260, %263#0, %288 : !b, !w
  %291 = stablehlo.select %260, %263#1, %289 : !b, !w
  %292 = stablehlo.select %255, %258#0, %290 : !b, !w
  %293 = stablehlo.select %255, %258#1, %291 : !b, !w
  %294 = stablehlo.select %250, %253#0, %292 : !b, !w
  %295 = stablehlo.select %250, %253#1, %293 : !b, !w
  %296 = stablehlo.select %245, %248#0, %294 : !b, !w
  %297 = stablehlo.select %245, %248#1, %295 : !b, !w
  %298 = func.call @soft32_add(%296, %297) : (!w, !w) -> !w
  %299 = stablehlo.or %3, %298 : !w
  %300 = stablehlo.select %242, %243, %299 : !b, !w
  %301 = stablehlo.select %64, %300, %299 : !b, !w
  %302 = stablehlo.select %13, %35, %301 : !b, !w
  %303 = stablehlo.select %11, %arg0, %302 : !b, !w
  %304 = stablehlo.select %9, %3, %303 : !b, !w
  %305 = stablehlo.select %8, %arg0, %304 : !b, !w
  %306 = stablehlo.select %5, %6, %305 : !b, !w
  return %306 : !w
}
"#

hlo_lift Text32 r#"func.func private @as_if_laplace_cdff_cr(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x7f800000> : !w
  %3 = stablehlo.compare LT, %2, %1, UNSIGNED : (!w, !w) -> !b
  %4 = func.call @soft32_add(%arg0, %arg0) : (!w, !w) -> !w
  %5 = stablehlo.constant dense<31> : !w
  %6 = stablehlo.shift_right_logical %arg0, %5 : !w
  %7 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare NE, %6, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0x3f800000> : !w
  %11 = stablehlo.select %9, %8, %10 : !b, !w
  %12 = stablehlo.constant dense<0x33000000> : !w
  %13 = stablehlo.compare LT, %1, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.constant dense<0x3f000000> : !w
  %15 = stablehlo.compare NE, %6, %8, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.not %15 : !b
  %17 = stablehlo.constant dense<0x41a00000> : !w
  %18 = stablehlo.compare LE, %17, %1, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.and %16, %18 : !b
  %20 = stablehlo.compare NE, %6, %8, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.constant dense<0x42d40000> : !w
  %22 = stablehlo.compare LE, %21, %1, UNSIGNED : (!w, !w) -> !b
  %23 = stablehlo.and %20, %22 : !b
  %24 = stablehlo.constant dense<0x9e3779b1> : !w
  %25 = stablehlo.multiply %arg0, %24 : !w
  %26 = stablehlo.constant dense<24> : !w
  %27 = stablehlo.shift_right_logical %25, %26 : !w
  %28 = stablehlo.constant dense<0x85ebca6b> : !w
  %29 = stablehlo.multiply %arg0, %28 : !w
  %30 = stablehlo.shift_right_logical %29, %26 : !w
  %31 = stablehlo.constant dense<5> : !w
  %32 = stablehlo.shift_right_logical %27, %31 : !w
  %33 = stablehlo.constant dense<[0x2000028, 0x41202100, 0x400204, 0x110000, 0x20268000, 0x11004000, 0x2082000, 0x40080508]> : tensor<8xui32>
  %34 = stablehlo.reshape %32 : (!w) -> !w1
  %35 = "stablehlo.gather"(%33, %34) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<8xui32>, !w1) -> !w
  %36 = stablehlo.constant dense<8> : !w
  %37 = stablehlo.compare LT, %32, %36, UNSIGNED : (!w, !w) -> !b
  %38 = stablehlo.select %37, %35, %8 : !b, !w
  %39 = stablehlo.and %27, %5 : !w
  %40 = stablehlo.shift_right_logical %38, %39 : !w
  %41 = stablehlo.shift_right_logical %30, %31 : !w
  %42 = stablehlo.constant dense<[0x820090, 0x4420, 0xa0020480, 0xc9000800, 0x40000e, 0x100800, 0x19200000, 0x8040000]> : tensor<8xui32>
  %43 = stablehlo.reshape %41 : (!w) -> !w1
  %44 = "stablehlo.gather"(%42, %43) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<8xui32>, !w1) -> !w
  %45 = stablehlo.compare LT, %41, %36, UNSIGNED : (!w, !w) -> !b
  %46 = stablehlo.select %45, %44, %8 : !b, !w
  %47 = stablehlo.and %30, %5 : !w
  %48 = stablehlo.shift_right_logical %46, %47 : !w
  %49 = stablehlo.and %40, %48 : !w
  %50 = stablehlo.constant dense<1> : !w
  %51 = stablehlo.and %49, %50 : !w
  %52 = stablehlo.compare NE, %51, %8, UNSIGNED : (!w, !w) -> !b
  %53 = stablehlo.constant dense<0x34400001> : !w
  %54 = stablehlo.compare EQ, %arg0, %53, UNSIGNED : (!w, !w) -> !b
  %55 = stablehlo.constant dense<0x3f000001> : !w
  %56 = stablehlo.constant dense<true> : !b
  %57 = stablehlo.constant dense<false> : !b
  %58 = stablehlo.select %54, %56, %57 : !b, !b
  %59 = stablehlo.constant dense<0x34e00003> : !w
  %60 = stablehlo.compare EQ, %arg0, %59, UNSIGNED : (!w, !w) -> !b
  %61 = stablehlo.constant dense<0x3f000003> : !w
  %62 = stablehlo.select %60, %56, %57 : !b, !b
  %63 = stablehlo.or %58, %62 : !b
  %64 = stablehlo.select %58, %55, %61 : !b, !w
  %65 = stablehlo.constant dense<0x35700007> : !w
  %66 = stablehlo.compare EQ, %arg0, %65, UNSIGNED : (!w, !w) -> !b
  %67 = stablehlo.constant dense<0x3f000007> : !w
  %68 = stablehlo.select %66, %56, %57 : !b, !b
  %69 = stablehlo.or %63, %68 : !b
  %70 = stablehlo.select %63, %64, %67 : !b, !w
  %71 = stablehlo.constant dense<0x35f8000f> : !w
  %72 = stablehlo.compare EQ, %arg0, %71, UNSIGNED : (!w, !w) -> !b
  %73 = stablehlo.constant dense<0x3f00000f> : !w
  %74 = stablehlo.select %72, %56, %57 : !b, !b
  %75 = stablehlo.or %69, %74 : !b
  %76 = stablehlo.select %69, %70, %73 : !b, !w
  %77 = stablehlo.constant dense<0x367c001f> : !w
  %78 = stablehlo.compare EQ, %arg0, %77, UNSIGNED : (!w, !w) -> !b
  %79 = stablehlo.constant dense<0x3f00001f> : !w
  %80 = stablehlo.select %78, %56, %57 : !b, !b
  %81 = stablehlo.or %75, %80 : !b
  %82 = stablehlo.select %75, %76, %79 : !b, !w
  %83 = stablehlo.constant dense<0x36fe003f> : !w
  %84 = stablehlo.compare EQ, %arg0, %83, UNSIGNED : (!w, !w) -> !b
  %85 = stablehlo.constant dense<0x3f00003f> : !w
  %86 = stablehlo.select %84, %56, %57 : !b, !b
  %87 = stablehlo.or %81, %86 : !b
  %88 = stablehlo.select %81, %82, %85 : !b, !w
  %89 = stablehlo.constant dense<0x377f007f> : !w
  %90 = stablehlo.compare EQ, %arg0, %89, UNSIGNED : (!w, !w) -> !b
  %91 = stablehlo.constant dense<0x3f00007f> : !w
  %92 = stablehlo.select %90, %56, %57 : !b, !b
  %93 = stablehlo.or %87, %92 : !b
  %94 = stablehlo.select %87, %88, %91 : !b, !w
  %95 = stablehlo.constant dense<0x39f8470c> : !w
  %96 = stablehlo.compare EQ, %arg0, %95, UNSIGNED : (!w, !w) -> !b
  %97 = stablehlo.constant dense<0x3f000f83> : !w
  %98 = stablehlo.select %96, %56, %57 : !b, !b
  %99 = stablehlo.or %93, %98 : !b
  %100 = stablehlo.select %93, %94, %97 : !b, !w
  %101 = stablehlo.constant dense<0x3ab1e4e4> : !w
  %102 = stablehlo.compare EQ, %arg0, %101, UNSIGNED : (!w, !w) -> !b
  %103 = stablehlo.constant dense<0x3f002c71> : !w
  %104 = stablehlo.select %102, %56, %57 : !b, !b
  %105 = stablehlo.or %99, %104 : !b
  %106 = stablehlo.select %99, %100, %103 : !b, !w
  %107 = stablehlo.constant dense<0x3b32cf64> : !w
  %108 = stablehlo.compare EQ, %arg0, %107, UNSIGNED : (!w, !w) -> !b
  %109 = stablehlo.constant dense<0x3f005949> : !w
  %110 = stablehlo.select %108, %56, %57 : !b, !b
  %111 = stablehlo.or %105, %110 : !b
  %112 = stablehlo.select %105, %106, %109 : !b, !w
  %113 = stablehlo.constant dense<0x3e7a6ac5> : !w
  %114 = stablehlo.compare EQ, %arg0, %113, UNSIGNED : (!w, !w) -> !b
  %115 = stablehlo.constant dense<0x3f1bc4bd> : !w
  %116 = stablehlo.select %114, %56, %57 : !b, !b
  %117 = stablehlo.or %111, %116 : !b
  %118 = stablehlo.select %111, %112, %115 : !b, !w
  %119 = stablehlo.constant dense<0x3f4677b7> : !w
  %120 = stablehlo.compare EQ, %arg0, %119, UNSIGNED : (!w, !w) -> !b
  %121 = stablehlo.constant dense<0x3f450ba5> : !w
  %122 = stablehlo.select %120, %56, %57 : !b, !b
  %123 = stablehlo.or %117, %122 : !b
  %124 = stablehlo.select %117, %118, %121 : !b, !w
  %125 = stablehlo.constant dense<0x3fbd612e> : !w
  %126 = stablehlo.compare EQ, %arg0, %125, UNSIGNED : (!w, !w) -> !b
  %127 = stablehlo.constant dense<0x3f62d93f> : !w
  %128 = stablehlo.select %126, %56, %57 : !b, !b
  %129 = stablehlo.or %123, %128 : !b
  %130 = stablehlo.select %123, %124, %127 : !b, !w
  %131 = stablehlo.constant dense<0x40d10e3f> : !w
  %132 = stablehlo.compare EQ, %arg0, %131, UNSIGNED : (!w, !w) -> !b
  %133 = stablehlo.constant dense<0x3f7fd055> : !w
  %134 = stablehlo.select %132, %56, %57 : !b, !b
  %135 = stablehlo.or %129, %134 : !b
  %136 = stablehlo.select %129, %130, %133 : !b, !w
  %137 = stablehlo.constant dense<0x40e16ec4> : !w
  %138 = stablehlo.compare EQ, %arg0, %137, UNSIGNED : (!w, !w) -> !b
  %139 = stablehlo.constant dense<0x3f7fe36d> : !w
  %140 = stablehlo.select %138, %56, %57 : !b, !b
  %141 = stablehlo.or %135, %140 : !b
  %142 = stablehlo.select %135, %136, %139 : !b, !w
  %143 = stablehlo.constant dense<0xbae0e25c> : !w
  %144 = stablehlo.compare EQ, %arg0, %143, UNSIGNED : (!w, !w) -> !b
  %145 = stablehlo.constant dense<0x3eff8fa7> : !w
  %146 = stablehlo.select %144, %56, %57 : !b, !b
  %147 = stablehlo.or %141, %146 : !b
  %148 = stablehlo.select %141, %142, %145 : !b, !w
  %149 = stablehlo.constant dense<0xbbf0edf1> : !w
  %150 = stablehlo.compare EQ, %arg0, %149, UNSIGNED : (!w, !w) -> !b
  %151 = stablehlo.constant dense<0x3efe1fe9> : !w
  %152 = stablehlo.select %150, %56, %57 : !b, !b
  %153 = stablehlo.or %147, %152 : !b
  %154 = stablehlo.select %147, %148, %151 : !b, !w
  %155 = stablehlo.constant dense<0xbce017bb> : !w
  %156 = stablehlo.compare EQ, %arg0, %155, UNSIGNED : (!w, !w) -> !b
  %157 = stablehlo.constant dense<0x3ef9178f> : !w
  %158 = stablehlo.select %156, %56, %57 : !b, !b
  %159 = stablehlo.or %153, %158 : !b
  %160 = stablehlo.select %153, %154, %157 : !b, !w
  %161 = stablehlo.constant dense<0xbf81eadf> : !w
  %162 = stablehlo.compare EQ, %arg0, %161, UNSIGNED : (!w, !w) -> !b
  %163 = stablehlo.constant dense<0x3e398dc1> : !w
  %164 = stablehlo.select %162, %56, %57 : !b, !b
  %165 = stablehlo.or %159, %164 : !b
  %166 = stablehlo.select %159, %160, %163 : !b, !w
  %167 = stablehlo.constant dense<0xc13d6631> : !w
  %168 = stablehlo.compare EQ, %arg0, %167, UNSIGNED : (!w, !w) -> !b
  %169 = stablehlo.constant dense<0x36728e33> : !w
  %170 = stablehlo.select %168, %56, %57 : !b, !b
  %171 = stablehlo.or %165, %170 : !b
  %172 = stablehlo.select %165, %166, %169 : !b, !w
  %173 = stablehlo.constant dense<0xc16912cd> : !w
  %174 = stablehlo.compare EQ, %arg0, %173, UNSIGNED : (!w, !w) -> !b
  %175 = stablehlo.constant dense<0x347d331b> : !w
  %176 = stablehlo.select %174, %56, %57 : !b, !b
  %177 = stablehlo.or %171, %176 : !b
  %178 = stablehlo.select %171, %172, %175 : !b, !w
  %179 = stablehlo.constant dense<0xc176581c> : !w
  %180 = stablehlo.compare EQ, %arg0, %179, UNSIGNED : (!w, !w) -> !b
  %181 = stablehlo.constant dense<0x33dcf162> : !w
  %182 = stablehlo.select %180, %56, %57 : !b, !b
  %183 = stablehlo.or %177, %182 : !b
  %184 = stablehlo.select %177, %178, %181 : !b, !w
  %185 = stablehlo.constant dense<0xc1c2873d> : !w
  %186 = stablehlo.compare EQ, %arg0, %185, UNSIGNED : (!w, !w) -> !b
  %187 = stablehlo.constant dense<0x2d72161b> : !w
  %188 = stablehlo.select %186, %56, %57 : !b, !b
  %189 = stablehlo.or %183, %188 : !b
  %190 = stablehlo.select %183, %184, %187 : !b, !w
  %191 = stablehlo.constant dense<23> : !w
  %192 = stablehlo.constant dense<0xc1f64b8c> : !w
  %193 = stablehlo.compare EQ, %arg0, %192, UNSIGNED : (!w, !w) -> !b
  %194 = stablehlo.constant dense<0x28bfdc20> : !w
  %195 = stablehlo.select %193, %56, %57 : !b, !b
  %196 = stablehlo.or %189, %195 : !b
  %197 = stablehlo.select %189, %190, %194 : !b, !w
  %198 = stablehlo.constant dense<0xc233e0f0> : !w
  %199 = stablehlo.compare EQ, %arg0, %198, UNSIGNED : (!w, !w) -> !b
  %200 = stablehlo.constant dense<0x1e8b578e> : !w
  %201 = stablehlo.select %199, %56, %57 : !b, !b
  %202 = stablehlo.or %196, %201 : !b
  %203 = stablehlo.select %196, %197, %200 : !b, !w
  %204 = stablehlo.constant dense<0xc236e4b4> : !w
  %205 = stablehlo.compare EQ, %arg0, %204, UNSIGNED : (!w, !w) -> !b
  %206 = stablehlo.constant dense<0x1e032866> : !w
  %207 = stablehlo.select %205, %56, %57 : !b, !b
  %208 = stablehlo.or %202, %207 : !b
  %209 = stablehlo.select %202, %203, %206 : !b, !w
  %210 = stablehlo.constant dense<0xc27d58d9> : !w
  %211 = stablehlo.compare EQ, %arg0, %210, UNSIGNED : (!w, !w) -> !b
  %212 = stablehlo.constant dense<0x114550d9> : !w
  %213 = stablehlo.select %211, %56, %57 : !b, !b
  %214 = stablehlo.or %208, %213 : !b
  %215 = stablehlo.select %208, %209, %212 : !b, !w
  %216 = stablehlo.constant dense<0xc29749e5> : !w
  %217 = stablehlo.compare EQ, %arg0, %216, UNSIGNED : (!w, !w) -> !b
  %218 = stablehlo.constant dense<0x869aaa0> : !w
  %219 = stablehlo.select %217, %56, %57 : !b, !b
  %220 = stablehlo.or %214, %219 : !b
  %221 = stablehlo.select %214, %215, %218 : !b, !w
  %222 = stablehlo.constant dense<0xc2abb454> : !w
  %223 = stablehlo.compare EQ, %arg0, %222, UNSIGNED : (!w, !w) -> !b
  %224 = stablehlo.constant dense<0x10d2f96> : !w
  %225 = stablehlo.select %223, %56, %57 : !b, !b
  %226 = stablehlo.or %220, %225 : !b
  %227 = stablehlo.select %220, %221, %224 : !b, !w
  %228 = stablehlo.constant dense<0xc2ac0052> : !w
  %229 = stablehlo.compare EQ, %arg0, %228, UNSIGNED : (!w, !w) -> !b
  %230 = stablehlo.constant dense<0xf36c63> : !w
  %231 = stablehlo.select %229, %56, %57 : !b, !b
  %232 = stablehlo.or %226, %231 : !b
  %233 = stablehlo.select %226, %227, %230 : !b, !w
  %234 = stablehlo.constant dense<0x80000000> : !w
  %235 = stablehlo.xor %1, %234 : !w
  %236:3 = func.call @asif_exp_df_scaled(%235, %8) : (!w, !w) -> (!w, !w, !w)
  %237 = stablehlo.compare NE, %6, %8, UNSIGNED : (!w, !w) -> !b
  %238 = stablehlo.subtract %236#2, %50 : !w
  %239 = func.call @asif_mc_scale_df_pow2(%236#0, %236#1, %238) : (!w, !w, !w) -> !w
  %240 = stablehlo.subtract %236#2, %50 : !w
  %241 = stablehlo.constant dense<127> : !w
  %242 = stablehlo.add %240, %241 : !w
  %243 = stablehlo.shift_left %242, %191 : !w
  %244 = stablehlo.xor %236#0, %234 : !w
  %245 = func.call @soft32_mul(%244, %243) : (!w, !w) -> !w
  %246 = stablehlo.xor %236#1, %234 : !w
  %247 = func.call @soft32_mul(%246, %243) : (!w, !w) -> !w
  %248:2 = func.call @asif_df_add_f(%245, %247, %10) : (!w, !w, !w) -> (!w, !w)
  %249 = func.call @soft32_add(%248#0, %248#1) : (!w, !w) -> !w
  %250 = stablehlo.select %237, %239, %249 : !b, !w
  %251 = stablehlo.select %232, %233, %250 : !b, !w
  %252 = stablehlo.select %52, %251, %250 : !b, !w
  %253 = stablehlo.select %23, %8, %252 : !b, !w
  %254 = stablehlo.select %19, %10, %253 : !b, !w
  %255 = stablehlo.select %13, %14, %254 : !b, !w
  %256 = stablehlo.select %7, %11, %255 : !b, !w
  %257 = stablehlo.select %3, %4, %256 : !b, !w
  return %257 : !w
}
"#

end AsIf.TPU.HLO
