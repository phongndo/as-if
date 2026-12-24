import AsIf.Math64.Source.Limbs
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_mul_limb_32(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d, %arg14: !d, %arg15: !d, %arg16: !d, %arg17: !d, %arg18: !d, %arg19: !d, %arg20: !d, %arg21: !d, %arg22: !d, %arg23: !d, %arg24: !d, %arg25: !d, %arg26: !d, %arg27: !d, %arg28: !d, %arg29: !d, %arg30: !d, %arg31: !d, %arg32: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<32> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:35 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %arg7, %s5_10 = %arg8, %s5_11 = %arg9, %s5_12 = %arg10, %s5_13 = %arg11, %s5_14 = %arg12, %s5_15 = %arg13, %s5_16 = %arg14, %s5_17 = %arg15, %s5_18 = %arg16, %s5_19 = %arg17, %s5_20 = %arg18, %s5_21 = %arg19, %s5_22 = %arg20, %s5_23 = %arg21, %s5_24 = %arg22, %s5_25 = %arg23, %s5_26 = %arg24, %s5_27 = %arg25, %s5_28 = %arg26, %s5_29 = %arg27, %s5_30 = %arg28, %s5_31 = %arg29, %s5_32 = %arg30, %s5_33 = %arg31, %s5_34 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.constant dense<7> : !w
    %28 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %29 = stablehlo.select %28, %s5_9, %26 : !b, !d
    %30 = stablehlo.constant dense<8> : !w
    %31 = stablehlo.compare EQ, %s5_1, %30, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %s5_10, %29 : !b, !d
    %33 = stablehlo.constant dense<9> : !w
    %34 = stablehlo.compare EQ, %s5_1, %33, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %s5_11, %32 : !b, !d
    %36 = stablehlo.constant dense<10> : !w
    %37 = stablehlo.compare EQ, %s5_1, %36, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %s5_12, %35 : !b, !d
    %39 = stablehlo.constant dense<11> : !w
    %40 = stablehlo.compare EQ, %s5_1, %39, UNSIGNED : (!w, !w) -> !b
    %41 = stablehlo.select %40, %s5_13, %38 : !b, !d
    %42 = stablehlo.constant dense<12> : !w
    %43 = stablehlo.compare EQ, %s5_1, %42, UNSIGNED : (!w, !w) -> !b
    %44 = stablehlo.select %43, %s5_14, %41 : !b, !d
    %45 = stablehlo.constant dense<13> : !w
    %46 = stablehlo.compare EQ, %s5_1, %45, UNSIGNED : (!w, !w) -> !b
    %47 = stablehlo.select %46, %s5_15, %44 : !b, !d
    %48 = stablehlo.constant dense<14> : !w
    %49 = stablehlo.compare EQ, %s5_1, %48, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %s5_16, %47 : !b, !d
    %51 = stablehlo.constant dense<15> : !w
    %52 = stablehlo.compare EQ, %s5_1, %51, UNSIGNED : (!w, !w) -> !b
    %53 = stablehlo.select %52, %s5_17, %50 : !b, !d
    %54 = stablehlo.constant dense<16> : !w
    %55 = stablehlo.compare EQ, %s5_1, %54, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.select %55, %s5_18, %53 : !b, !d
    %57 = stablehlo.constant dense<17> : !w
    %58 = stablehlo.compare EQ, %s5_1, %57, UNSIGNED : (!w, !w) -> !b
    %59 = stablehlo.select %58, %s5_19, %56 : !b, !d
    %60 = stablehlo.constant dense<18> : !w
    %61 = stablehlo.compare EQ, %s5_1, %60, UNSIGNED : (!w, !w) -> !b
    %62 = stablehlo.select %61, %s5_20, %59 : !b, !d
    %63 = stablehlo.constant dense<19> : !w
    %64 = stablehlo.compare EQ, %s5_1, %63, UNSIGNED : (!w, !w) -> !b
    %65 = stablehlo.select %64, %s5_21, %62 : !b, !d
    %66 = stablehlo.constant dense<20> : !w
    %67 = stablehlo.compare EQ, %s5_1, %66, UNSIGNED : (!w, !w) -> !b
    %68 = stablehlo.select %67, %s5_22, %65 : !b, !d
    %69 = stablehlo.constant dense<21> : !w
    %70 = stablehlo.compare EQ, %s5_1, %69, UNSIGNED : (!w, !w) -> !b
    %71 = stablehlo.select %70, %s5_23, %68 : !b, !d
    %72 = stablehlo.constant dense<22> : !w
    %73 = stablehlo.compare EQ, %s5_1, %72, UNSIGNED : (!w, !w) -> !b
    %74 = stablehlo.select %73, %s5_24, %71 : !b, !d
    %75 = stablehlo.constant dense<23> : !w
    %76 = stablehlo.compare EQ, %s5_1, %75, UNSIGNED : (!w, !w) -> !b
    %77 = stablehlo.select %76, %s5_25, %74 : !b, !d
    %78 = stablehlo.constant dense<24> : !w
    %79 = stablehlo.compare EQ, %s5_1, %78, UNSIGNED : (!w, !w) -> !b
    %80 = stablehlo.select %79, %s5_26, %77 : !b, !d
    %81 = stablehlo.constant dense<25> : !w
    %82 = stablehlo.compare EQ, %s5_1, %81, UNSIGNED : (!w, !w) -> !b
    %83 = stablehlo.select %82, %s5_27, %80 : !b, !d
    %84 = stablehlo.constant dense<26> : !w
    %85 = stablehlo.compare EQ, %s5_1, %84, UNSIGNED : (!w, !w) -> !b
    %86 = stablehlo.select %85, %s5_28, %83 : !b, !d
    %87 = stablehlo.constant dense<27> : !w
    %88 = stablehlo.compare EQ, %s5_1, %87, UNSIGNED : (!w, !w) -> !b
    %89 = stablehlo.select %88, %s5_29, %86 : !b, !d
    %90 = stablehlo.constant dense<28> : !w
    %91 = stablehlo.compare EQ, %s5_1, %90, UNSIGNED : (!w, !w) -> !b
    %92 = stablehlo.select %91, %s5_30, %89 : !b, !d
    %93 = stablehlo.constant dense<29> : !w
    %94 = stablehlo.compare EQ, %s5_1, %93, UNSIGNED : (!w, !w) -> !b
    %95 = stablehlo.select %94, %s5_31, %92 : !b, !d
    %96 = stablehlo.constant dense<30> : !w
    %97 = stablehlo.compare EQ, %s5_1, %96, UNSIGNED : (!w, !w) -> !b
    %98 = stablehlo.select %97, %s5_32, %95 : !b, !d
    %99 = stablehlo.constant dense<31> : !w
    %100 = stablehlo.compare EQ, %s5_1, %99, UNSIGNED : (!w, !w) -> !b
    %101 = stablehlo.select %100, %s5_33, %98 : !b, !d
    %102:2 = func.call @u64_mul_wide(%101, %arg32) : (!d, !d) -> (!d, !d)
    %103:2 = func.call @u128_add(%102#0, %102#1, %0, %s5_34) : (!d, !d, !d, !d) -> (!d, !d)
    %104 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %105 = stablehlo.select %104, %103#1, %s5_2 : !b, !d
    %106 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %107 = stablehlo.select %106, %103#1, %s5_3 : !b, !d
    %108 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %109 = stablehlo.select %108, %103#1, %s5_4 : !b, !d
    %110 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %111 = stablehlo.select %110, %103#1, %s5_5 : !b, !d
    %112 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %113 = stablehlo.select %112, %103#1, %s5_6 : !b, !d
    %114 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %115 = stablehlo.select %114, %103#1, %s5_7 : !b, !d
    %116 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %117 = stablehlo.select %116, %103#1, %s5_8 : !b, !d
    %118 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %119 = stablehlo.select %118, %103#1, %s5_9 : !b, !d
    %120 = stablehlo.compare EQ, %s5_1, %30, UNSIGNED : (!w, !w) -> !b
    %121 = stablehlo.select %120, %103#1, %s5_10 : !b, !d
    %122 = stablehlo.compare EQ, %s5_1, %33, UNSIGNED : (!w, !w) -> !b
    %123 = stablehlo.select %122, %103#1, %s5_11 : !b, !d
    %124 = stablehlo.compare EQ, %s5_1, %36, UNSIGNED : (!w, !w) -> !b
    %125 = stablehlo.select %124, %103#1, %s5_12 : !b, !d
    %126 = stablehlo.compare EQ, %s5_1, %39, UNSIGNED : (!w, !w) -> !b
    %127 = stablehlo.select %126, %103#1, %s5_13 : !b, !d
    %128 = stablehlo.compare EQ, %s5_1, %42, UNSIGNED : (!w, !w) -> !b
    %129 = stablehlo.select %128, %103#1, %s5_14 : !b, !d
    %130 = stablehlo.compare EQ, %s5_1, %45, UNSIGNED : (!w, !w) -> !b
    %131 = stablehlo.select %130, %103#1, %s5_15 : !b, !d
    %132 = stablehlo.compare EQ, %s5_1, %48, UNSIGNED : (!w, !w) -> !b
    %133 = stablehlo.select %132, %103#1, %s5_16 : !b, !d
    %134 = stablehlo.compare EQ, %s5_1, %51, UNSIGNED : (!w, !w) -> !b
    %135 = stablehlo.select %134, %103#1, %s5_17 : !b, !d
    %136 = stablehlo.compare EQ, %s5_1, %54, UNSIGNED : (!w, !w) -> !b
    %137 = stablehlo.select %136, %103#1, %s5_18 : !b, !d
    %138 = stablehlo.compare EQ, %s5_1, %57, UNSIGNED : (!w, !w) -> !b
    %139 = stablehlo.select %138, %103#1, %s5_19 : !b, !d
    %140 = stablehlo.compare EQ, %s5_1, %60, UNSIGNED : (!w, !w) -> !b
    %141 = stablehlo.select %140, %103#1, %s5_20 : !b, !d
    %142 = stablehlo.compare EQ, %s5_1, %63, UNSIGNED : (!w, !w) -> !b
    %143 = stablehlo.select %142, %103#1, %s5_21 : !b, !d
    %144 = stablehlo.compare EQ, %s5_1, %66, UNSIGNED : (!w, !w) -> !b
    %145 = stablehlo.select %144, %103#1, %s5_22 : !b, !d
    %146 = stablehlo.compare EQ, %s5_1, %69, UNSIGNED : (!w, !w) -> !b
    %147 = stablehlo.select %146, %103#1, %s5_23 : !b, !d
    %148 = stablehlo.compare EQ, %s5_1, %72, UNSIGNED : (!w, !w) -> !b
    %149 = stablehlo.select %148, %103#1, %s5_24 : !b, !d
    %150 = stablehlo.compare EQ, %s5_1, %75, UNSIGNED : (!w, !w) -> !b
    %151 = stablehlo.select %150, %103#1, %s5_25 : !b, !d
    %152 = stablehlo.compare EQ, %s5_1, %78, UNSIGNED : (!w, !w) -> !b
    %153 = stablehlo.select %152, %103#1, %s5_26 : !b, !d
    %154 = stablehlo.compare EQ, %s5_1, %81, UNSIGNED : (!w, !w) -> !b
    %155 = stablehlo.select %154, %103#1, %s5_27 : !b, !d
    %156 = stablehlo.compare EQ, %s5_1, %84, UNSIGNED : (!w, !w) -> !b
    %157 = stablehlo.select %156, %103#1, %s5_28 : !b, !d
    %158 = stablehlo.compare EQ, %s5_1, %87, UNSIGNED : (!w, !w) -> !b
    %159 = stablehlo.select %158, %103#1, %s5_29 : !b, !d
    %160 = stablehlo.compare EQ, %s5_1, %90, UNSIGNED : (!w, !w) -> !b
    %161 = stablehlo.select %160, %103#1, %s5_30 : !b, !d
    %162 = stablehlo.compare EQ, %s5_1, %93, UNSIGNED : (!w, !w) -> !b
    %163 = stablehlo.select %162, %103#1, %s5_31 : !b, !d
    %164 = stablehlo.compare EQ, %s5_1, %96, UNSIGNED : (!w, !w) -> !b
    %165 = stablehlo.select %164, %103#1, %s5_32 : !b, !d
    %166 = stablehlo.compare EQ, %s5_1, %99, UNSIGNED : (!w, !w) -> !b
    %167 = stablehlo.select %166, %103#1, %s5_33 : !b, !d
    %168 = stablehlo.add %s5_0, %2 : tensor<i32>
    %169 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %168, %169, %105, %107, %109, %111, %113, %115, %117, %119, %121, %123, %125, %127, %129, %131, %133, %135, %137, %139, %141, %143, %145, %147, %149, %151, %153, %155, %157, %159, %161, %163, %165, %167, %103#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#34, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8, %5#9, %5#10, %5#11, %5#12, %5#13, %5#14, %5#15, %5#16, %5#17, %5#18, %5#19, %5#20, %5#21, %5#22, %5#23, %5#24, %5#25, %5#26, %5#27, %5#28, %5#29, %5#30, %5#31, %5#32, %5#33 : !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_mul_limb_8(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<8> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:11 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %arg7, %s5_10 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.constant dense<7> : !w
    %28 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %29 = stablehlo.select %28, %s5_9, %26 : !b, !d
    %30:2 = func.call @u64_mul_wide(%29, %arg8) : (!d, !d) -> (!d, !d)
    %31:2 = func.call @u128_add(%30#0, %30#1, %0, %s5_10) : (!d, !d, !d, !d) -> (!d, !d)
    %32 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %33 = stablehlo.select %32, %31#1, %s5_2 : !b, !d
    %34 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %31#1, %s5_3 : !b, !d
    %36 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %37 = stablehlo.select %36, %31#1, %s5_4 : !b, !d
    %38 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %39 = stablehlo.select %38, %31#1, %s5_5 : !b, !d
    %40 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %41 = stablehlo.select %40, %31#1, %s5_6 : !b, !d
    %42 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %43 = stablehlo.select %42, %31#1, %s5_7 : !b, !d
    %44 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %45 = stablehlo.select %44, %31#1, %s5_8 : !b, !d
    %46 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %47 = stablehlo.select %46, %31#1, %s5_9 : !b, !d
    %48 = stablehlo.add %s5_0, %2 : tensor<i32>
    %49 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %48, %49, %33, %35, %37, %39, %41, %43, %45, %47, %31#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#10, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8, %5#9 : !d, !d, !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_div_limb_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.or %0, %0 : !d
  %2 = stablehlo.or %0, %arg6 : !d
  %3:3 = func.call @u128_divide(%1, %2, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %4:3 = func.call @u128_divide(%1, %2, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %5 = stablehlo.or %4#2, %0 : !d
  %6 = stablehlo.or %0, %arg5 : !d
  %7:3 = func.call @u128_divide(%5, %6, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %8:3 = func.call @u128_divide(%5, %6, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %9 = stablehlo.or %8#2, %0 : !d
  %10 = stablehlo.or %0, %arg4 : !d
  %11:3 = func.call @u128_divide(%9, %10, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %12:3 = func.call @u128_divide(%9, %10, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %13 = stablehlo.or %12#2, %0 : !d
  %14 = stablehlo.or %0, %arg3 : !d
  %15:3 = func.call @u128_divide(%13, %14, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %16:3 = func.call @u128_divide(%13, %14, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %17 = stablehlo.or %16#2, %0 : !d
  %18 = stablehlo.or %0, %arg2 : !d
  %19:3 = func.call @u128_divide(%17, %18, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %20:3 = func.call @u128_divide(%17, %18, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %21 = stablehlo.or %20#2, %0 : !d
  %22 = stablehlo.or %0, %arg1 : !d
  %23:3 = func.call @u128_divide(%21, %22, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %24:3 = func.call @u128_divide(%21, %22, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %25 = stablehlo.or %24#2, %0 : !d
  %26 = stablehlo.or %0, %arg0 : !d
  %27:3 = func.call @u128_divide(%25, %26, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %28:3 = func.call @u128_divide(%25, %26, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  return %28#2, %27#1, %23#1, %19#1, %15#1, %11#1, %7#1, %3#1 : !d, !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_mul_limb_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<7> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:10 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27:2 = func.call @u64_mul_wide(%26, %arg7) : (!d, !d) -> (!d, !d)
    %28:2 = func.call @u128_add(%27#0, %27#1, %0, %s5_9) : (!d, !d, !d, !d) -> (!d, !d)
    %29 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %28#1, %s5_2 : !b, !d
    %31 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %28#1, %s5_3 : !b, !d
    %33 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %28#1, %s5_4 : !b, !d
    %35 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %28#1, %s5_5 : !b, !d
    %37 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %28#1, %s5_6 : !b, !d
    %39 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %28#1, %s5_7 : !b, !d
    %41 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %42 = stablehlo.select %41, %28#1, %s5_8 : !b, !d
    %43 = stablehlo.add %s5_0, %2 : tensor<i32>
    %44 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %43, %44, %30, %32, %34, %36, %38, %40, %42, %28#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#9, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8 : !d, !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_copy_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : tensor<i32>
  %1 = stablehlo.constant dense<1> : tensor<i32>
  %2 = stablehlo.constant dense<7> : tensor<i32>
  %3 = stablehlo.constant dense<0> : !w
  %4:9 = stablehlo.while(%s4_0 = %0, %s4_1 = %3, %s4_2 = %arg0, %s4_3 = %arg1, %s4_4 = %arg2, %s4_5 = %arg3, %s4_6 = %arg4, %s4_7 = %arg5, %s4_8 = %arg6) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  cond {
    %5 = stablehlo.compare LT, %s4_0, %2, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %5 : tensor<i1>
  } do {
    %6 = stablehlo.constant dense<0> : !d
    %7 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %arg7, %6 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s4_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %arg8, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s4_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %arg9, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s4_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %arg10, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s4_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %arg11, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s4_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %arg12, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s4_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %arg13, %23 : !b, !d
    %27 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %26, %s4_2 : !b, !d
    %29 = stablehlo.compare EQ, %s4_1, %9, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %26, %s4_3 : !b, !d
    %31 = stablehlo.compare EQ, %s4_1, %12, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %26, %s4_4 : !b, !d
    %33 = stablehlo.compare EQ, %s4_1, %15, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %26, %s4_5 : !b, !d
    %35 = stablehlo.compare EQ, %s4_1, %18, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %26, %s4_6 : !b, !d
    %37 = stablehlo.compare EQ, %s4_1, %21, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %26, %s4_7 : !b, !d
    %39 = stablehlo.compare EQ, %s4_1, %24, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %26, %s4_8 : !b, !d
    %41 = stablehlo.add %s4_0, %1 : tensor<i32>
    %42 = stablehlo.add %s4_1, %9 : !w
    stablehlo.return %41, %42, %28, %30, %32, %34, %36, %38, %40 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  }
  return %4#2, %4#3, %4#4, %4#5, %4#6, %4#7, %4#8 : !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_add_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<7> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:10 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %arg7, %0 : !b, !d
    %29 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %arg8, %28 : !b, !d
    %31 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %arg9, %30 : !b, !d
    %33 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %arg10, %32 : !b, !d
    %35 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %arg11, %34 : !b, !d
    %37 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %arg12, %36 : !b, !d
    %39 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %arg13, %38 : !b, !d
    %41:2 = func.call @u128_add(%0, %26, %0, %40) : (!d, !d, !d, !d) -> (!d, !d)
    %42:2 = func.call @u128_add(%41#0, %41#1, %0, %s5_9) : (!d, !d, !d, !d) -> (!d, !d)
    %43 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %44 = stablehlo.select %43, %42#1, %s5_2 : !b, !d
    %45 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %46 = stablehlo.select %45, %42#1, %s5_3 : !b, !d
    %47 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %48 = stablehlo.select %47, %42#1, %s5_4 : !b, !d
    %49 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %42#1, %s5_5 : !b, !d
    %51 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %52 = stablehlo.select %51, %42#1, %s5_6 : !b, !d
    %53 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %54 = stablehlo.select %53, %42#1, %s5_7 : !b, !d
    %55 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.select %55, %42#1, %s5_8 : !b, !d
    %57 = stablehlo.add %s5_0, %2 : tensor<i32>
    %58 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %57, %58, %44, %46, %48, %50, %52, %54, %56, %42#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#9, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8 : !d, !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_mul_5(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d, %arg14: !d, %arg15: !d, %arg16: !d, %arg17: !d, %arg18: !d, %arg19: !d, %arg20: !d, %arg21: !d, %arg22: !d, %arg23: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : tensor<i32>
  %1 = stablehlo.constant dense<1> : tensor<i32>
  %2 = stablehlo.constant dense<10> : tensor<i32>
  %3 = stablehlo.constant dense<0> : !w
  %4:12 = stablehlo.while(%s4_0 = %0, %s4_1 = %3, %s4_2 = %arg0, %s4_3 = %arg1, %s4_4 = %arg2, %s4_5 = %arg3, %s4_6 = %arg4, %s4_7 = %arg5, %s4_8 = %arg6, %s4_9 = %arg7, %s4_10 = %arg8, %s4_11 = %arg9) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %5 = stablehlo.compare LT, %s4_0, %2, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %5 : tensor<i1>
  } do {
    %6 = stablehlo.constant dense<0> : !d
    %7 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %6, %s4_2 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s4_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %6, %s4_3 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s4_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %6, %s4_4 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s4_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %6, %s4_5 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s4_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %6, %s4_6 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s4_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %6, %s4_7 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s4_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %6, %s4_8 : !b, !d
    %27 = stablehlo.constant dense<7> : !w
    %28 = stablehlo.compare EQ, %s4_1, %27, UNSIGNED : (!w, !w) -> !b
    %29 = stablehlo.select %28, %6, %s4_9 : !b, !d
    %30 = stablehlo.constant dense<8> : !w
    %31 = stablehlo.compare EQ, %s4_1, %30, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %6, %s4_10 : !b, !d
    %33 = stablehlo.constant dense<9> : !w
    %34 = stablehlo.compare EQ, %s4_1, %33, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %6, %s4_11 : !b, !d
    %36 = stablehlo.add %s4_0, %1 : tensor<i32>
    %37 = stablehlo.add %s4_1, %9 : !w
    stablehlo.return %36, %37, %8, %11, %14, %17, %20, %23, %26, %29, %32, %35 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  %38 = stablehlo.constant dense<5> : tensor<i32>
  %39:12 = stablehlo.while(%s39_0 = %0, %s39_1 = %3, %s39_2 = %4#2, %s39_3 = %4#3, %s39_4 = %4#4, %s39_5 = %4#5, %s39_6 = %4#6, %s39_7 = %4#7, %s39_8 = %4#8, %s39_9 = %4#9, %s39_10 = %4#10, %s39_11 = %4#11) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %40 = stablehlo.compare LT, %s39_0, %38, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %40 : tensor<i1>
  } do {
    %41 = stablehlo.constant dense<0> : !d
    %42:13 = stablehlo.while(%s42_0 = %0, %s42_1 = %3, %s42_2 = %s39_2, %s42_3 = %s39_3, %s42_4 = %s39_4, %s42_5 = %s39_5, %s42_6 = %s39_6, %s42_7 = %s39_7, %s42_8 = %s39_8, %s42_9 = %s39_9, %s42_10 = %s39_10, %s42_11 = %s39_11, %s42_12 = %41) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
    cond {
      %43 = stablehlo.compare LT, %s42_0, %38, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
      stablehlo.return %43 : tensor<i1>
    } do {
      %44 = stablehlo.compare EQ, %s39_1, %3, UNSIGNED : (!w, !w) -> !b
      %45 = stablehlo.select %44, %arg10, %41 : !b, !d
      %46 = stablehlo.constant dense<1> : !w
      %47 = stablehlo.compare EQ, %s39_1, %46, UNSIGNED : (!w, !w) -> !b
      %48 = stablehlo.select %47, %arg11, %45 : !b, !d
      %49 = stablehlo.constant dense<2> : !w
      %50 = stablehlo.compare EQ, %s39_1, %49, UNSIGNED : (!w, !w) -> !b
      %51 = stablehlo.select %50, %arg12, %48 : !b, !d
      %52 = stablehlo.constant dense<3> : !w
      %53 = stablehlo.compare EQ, %s39_1, %52, UNSIGNED : (!w, !w) -> !b
      %54 = stablehlo.select %53, %arg13, %51 : !b, !d
      %55 = stablehlo.constant dense<4> : !w
      %56 = stablehlo.compare EQ, %s39_1, %55, UNSIGNED : (!w, !w) -> !b
      %57 = stablehlo.select %56, %arg14, %54 : !b, !d
      %58 = stablehlo.constant dense<5> : !w
      %59 = stablehlo.compare EQ, %s39_1, %58, UNSIGNED : (!w, !w) -> !b
      %60 = stablehlo.select %59, %arg15, %57 : !b, !d
      %61 = stablehlo.constant dense<6> : !w
      %62 = stablehlo.compare EQ, %s39_1, %61, UNSIGNED : (!w, !w) -> !b
      %63 = stablehlo.select %62, %arg16, %60 : !b, !d
      %64 = stablehlo.compare EQ, %s42_1, %3, UNSIGNED : (!w, !w) -> !b
      %65 = stablehlo.select %64, %arg17, %41 : !b, !d
      %66 = stablehlo.compare EQ, %s42_1, %46, UNSIGNED : (!w, !w) -> !b
      %67 = stablehlo.select %66, %arg18, %65 : !b, !d
      %68 = stablehlo.compare EQ, %s42_1, %49, UNSIGNED : (!w, !w) -> !b
      %69 = stablehlo.select %68, %arg19, %67 : !b, !d
      %70 = stablehlo.compare EQ, %s42_1, %52, UNSIGNED : (!w, !w) -> !b
      %71 = stablehlo.select %70, %arg20, %69 : !b, !d
      %72 = stablehlo.compare EQ, %s42_1, %55, UNSIGNED : (!w, !w) -> !b
      %73 = stablehlo.select %72, %arg21, %71 : !b, !d
      %74 = stablehlo.compare EQ, %s42_1, %58, UNSIGNED : (!w, !w) -> !b
      %75 = stablehlo.select %74, %arg22, %73 : !b, !d
      %76 = stablehlo.compare EQ, %s42_1, %61, UNSIGNED : (!w, !w) -> !b
      %77 = stablehlo.select %76, %arg23, %75 : !b, !d
      %78:2 = func.call @u64_mul_wide(%63, %77) : (!d, !d) -> (!d, !d)
      %79 = stablehlo.add %s39_1, %s42_1 : !w
      %80 = stablehlo.compare EQ, %79, %3, UNSIGNED : (!w, !w) -> !b
      %81 = stablehlo.select %80, %s42_2, %41 : !b, !d
      %82 = stablehlo.compare EQ, %79, %46, UNSIGNED : (!w, !w) -> !b
      %83 = stablehlo.select %82, %s42_3, %81 : !b, !d
      %84 = stablehlo.compare EQ, %79, %49, UNSIGNED : (!w, !w) -> !b
      %85 = stablehlo.select %84, %s42_4, %83 : !b, !d
      %86 = stablehlo.compare EQ, %79, %52, UNSIGNED : (!w, !w) -> !b
      %87 = stablehlo.select %86, %s42_5, %85 : !b, !d
      %88 = stablehlo.compare EQ, %79, %55, UNSIGNED : (!w, !w) -> !b
      %89 = stablehlo.select %88, %s42_6, %87 : !b, !d
      %90 = stablehlo.compare EQ, %79, %58, UNSIGNED : (!w, !w) -> !b
      %91 = stablehlo.select %90, %s42_7, %89 : !b, !d
      %92 = stablehlo.compare EQ, %79, %61, UNSIGNED : (!w, !w) -> !b
      %93 = stablehlo.select %92, %s42_8, %91 : !b, !d
      %94 = stablehlo.constant dense<7> : !w
      %95 = stablehlo.compare EQ, %79, %94, UNSIGNED : (!w, !w) -> !b
      %96 = stablehlo.select %95, %s42_9, %93 : !b, !d
      %97 = stablehlo.constant dense<8> : !w
      %98 = stablehlo.compare EQ, %79, %97, UNSIGNED : (!w, !w) -> !b
      %99 = stablehlo.select %98, %s42_10, %96 : !b, !d
      %100 = stablehlo.constant dense<9> : !w
      %101 = stablehlo.compare EQ, %79, %100, UNSIGNED : (!w, !w) -> !b
      %102 = stablehlo.select %101, %s42_11, %99 : !b, !d
      %103:2 = func.call @u128_add(%78#0, %78#1, %41, %102) : (!d, !d, !d, !d) -> (!d, !d)
      %104:2 = func.call @u128_add(%103#0, %103#1, %41, %s42_12) : (!d, !d, !d, !d) -> (!d, !d)
      %105 = stablehlo.add %s39_1, %s42_1 : !w
      %106 = stablehlo.compare EQ, %105, %3, UNSIGNED : (!w, !w) -> !b
      %107 = stablehlo.select %106, %104#1, %s42_2 : !b, !d
      %108 = stablehlo.compare EQ, %105, %46, UNSIGNED : (!w, !w) -> !b
      %109 = stablehlo.select %108, %104#1, %s42_3 : !b, !d
      %110 = stablehlo.compare EQ, %105, %49, UNSIGNED : (!w, !w) -> !b
      %111 = stablehlo.select %110, %104#1, %s42_4 : !b, !d
      %112 = stablehlo.compare EQ, %105, %52, UNSIGNED : (!w, !w) -> !b
      %113 = stablehlo.select %112, %104#1, %s42_5 : !b, !d
      %114 = stablehlo.compare EQ, %105, %55, UNSIGNED : (!w, !w) -> !b
      %115 = stablehlo.select %114, %104#1, %s42_6 : !b, !d
      %116 = stablehlo.compare EQ, %105, %58, UNSIGNED : (!w, !w) -> !b
      %117 = stablehlo.select %116, %104#1, %s42_7 : !b, !d
      %118 = stablehlo.compare EQ, %105, %61, UNSIGNED : (!w, !w) -> !b
      %119 = stablehlo.select %118, %104#1, %s42_8 : !b, !d
      %120 = stablehlo.compare EQ, %105, %94, UNSIGNED : (!w, !w) -> !b
      %121 = stablehlo.select %120, %104#1, %s42_9 : !b, !d
      %122 = stablehlo.compare EQ, %105, %97, UNSIGNED : (!w, !w) -> !b
      %123 = stablehlo.select %122, %104#1, %s42_10 : !b, !d
      %124 = stablehlo.compare EQ, %105, %100, UNSIGNED : (!w, !w) -> !b
      %125 = stablehlo.select %124, %104#1, %s42_11 : !b, !d
      %126 = stablehlo.add %s42_0, %1 : tensor<i32>
      %127 = stablehlo.add %s42_1, %46 : !w
      stablehlo.return %126, %127, %107, %109, %111, %113, %115, %117, %119, %121, %123, %125, %104#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
    }
    %128 = stablehlo.constant dense<5> : !w
    %129 = stablehlo.add %s39_1, %128 : !w
    %130 = stablehlo.compare EQ, %129, %3, UNSIGNED : (!w, !w) -> !b
    %131 = stablehlo.select %130, %42#12, %42#2 : !b, !d
    %132 = stablehlo.constant dense<1> : !w
    %133 = stablehlo.compare EQ, %129, %132, UNSIGNED : (!w, !w) -> !b
    %134 = stablehlo.select %133, %42#12, %42#3 : !b, !d
    %135 = stablehlo.constant dense<2> : !w
    %136 = stablehlo.compare EQ, %129, %135, UNSIGNED : (!w, !w) -> !b
    %137 = stablehlo.select %136, %42#12, %42#4 : !b, !d
    %138 = stablehlo.constant dense<3> : !w
    %139 = stablehlo.compare EQ, %129, %138, UNSIGNED : (!w, !w) -> !b
    %140 = stablehlo.select %139, %42#12, %42#5 : !b, !d
    %141 = stablehlo.constant dense<4> : !w
    %142 = stablehlo.compare EQ, %129, %141, UNSIGNED : (!w, !w) -> !b
    %143 = stablehlo.select %142, %42#12, %42#6 : !b, !d
    %144 = stablehlo.compare EQ, %129, %128, UNSIGNED : (!w, !w) -> !b
    %145 = stablehlo.select %144, %42#12, %42#7 : !b, !d
    %146 = stablehlo.constant dense<6> : !w
    %147 = stablehlo.compare EQ, %129, %146, UNSIGNED : (!w, !w) -> !b
    %148 = stablehlo.select %147, %42#12, %42#8 : !b, !d
    %149 = stablehlo.constant dense<7> : !w
    %150 = stablehlo.compare EQ, %129, %149, UNSIGNED : (!w, !w) -> !b
    %151 = stablehlo.select %150, %42#12, %42#9 : !b, !d
    %152 = stablehlo.constant dense<8> : !w
    %153 = stablehlo.compare EQ, %129, %152, UNSIGNED : (!w, !w) -> !b
    %154 = stablehlo.select %153, %42#12, %42#10 : !b, !d
    %155 = stablehlo.constant dense<9> : !w
    %156 = stablehlo.compare EQ, %129, %155, UNSIGNED : (!w, !w) -> !b
    %157 = stablehlo.select %156, %42#12, %42#11 : !b, !d
    %158 = stablehlo.add %s39_0, %1 : tensor<i32>
    %159 = stablehlo.add %s39_1, %132 : !w
    stablehlo.return %158, %159, %131, %134, %137, %140, %143, %145, %148, %151, %154, %157 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %39#2, %39#3, %39#4, %39#5, %39#6, %39#7, %39#8, %39#9, %39#10, %39#11 : !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_shr_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !w) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<64> : !w
  %1 = stablehlo.divide %arg7, %0 : !w
  %2 = stablehlo.remainder %arg7, %0 : !w
  %3 = stablehlo.constant dense<0> : tensor<i32>
  %4 = stablehlo.constant dense<1> : tensor<i32>
  %5 = stablehlo.constant dense<7> : tensor<i32>
  %6 = stablehlo.constant dense<0> : !w
  %7:9 = stablehlo.while(%s7_0 = %3, %s7_1 = %6, %s7_2 = %arg0, %s7_3 = %arg1, %s7_4 = %arg2, %s7_5 = %arg3, %s7_6 = %arg4, %s7_7 = %arg5, %s7_8 = %arg6) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  cond {
    %8 = stablehlo.compare LT, %s7_0, %5, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %8 : tensor<i1>
  } do {
    %9 = stablehlo.add %s7_1, %1 : !w
    %10 = stablehlo.constant dense<7> : !w
    %11 = stablehlo.compare LT, %9, %10, UNSIGNED : (!w, !w) -> !b
    %12 = stablehlo.add %s7_1, %1 : !w
    %13 = stablehlo.constant dense<0> : !d
    %14 = stablehlo.compare EQ, %12, %6, UNSIGNED : (!w, !w) -> !b
    %15 = stablehlo.select %14, %s7_2, %13 : !b, !d
    %16 = stablehlo.constant dense<1> : !w
    %17 = stablehlo.compare EQ, %12, %16, UNSIGNED : (!w, !w) -> !b
    %18 = stablehlo.select %17, %s7_3, %15 : !b, !d
    %19 = stablehlo.constant dense<2> : !w
    %20 = stablehlo.compare EQ, %12, %19, UNSIGNED : (!w, !w) -> !b
    %21 = stablehlo.select %20, %s7_4, %18 : !b, !d
    %22 = stablehlo.constant dense<3> : !w
    %23 = stablehlo.compare EQ, %12, %22, UNSIGNED : (!w, !w) -> !b
    %24 = stablehlo.select %23, %s7_5, %21 : !b, !d
    %25 = stablehlo.constant dense<4> : !w
    %26 = stablehlo.compare EQ, %12, %25, UNSIGNED : (!w, !w) -> !b
    %27 = stablehlo.select %26, %s7_6, %24 : !b, !d
    %28 = stablehlo.constant dense<5> : !w
    %29 = stablehlo.compare EQ, %12, %28, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %s7_7, %27 : !b, !d
    %31 = stablehlo.constant dense<6> : !w
    %32 = stablehlo.compare EQ, %12, %31, UNSIGNED : (!w, !w) -> !b
    %33 = stablehlo.select %32, %s7_8, %30 : !b, !d
    %34 = stablehlo.select %11, %33, %13 : !b, !d
    %35 = stablehlo.add %s7_1, %1 : !w
    %36 = stablehlo.add %35, %16 : !w
    %37 = stablehlo.compare LT, %36, %10, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.add %s7_1, %1 : !w
    %39 = stablehlo.add %38, %16 : !w
    %40 = stablehlo.compare EQ, %39, %6, UNSIGNED : (!w, !w) -> !b
    %41 = stablehlo.select %40, %s7_2, %13 : !b, !d
    %42 = stablehlo.compare EQ, %39, %16, UNSIGNED : (!w, !w) -> !b
    %43 = stablehlo.select %42, %s7_3, %41 : !b, !d
    %44 = stablehlo.compare EQ, %39, %19, UNSIGNED : (!w, !w) -> !b
    %45 = stablehlo.select %44, %s7_4, %43 : !b, !d
    %46 = stablehlo.compare EQ, %39, %22, UNSIGNED : (!w, !w) -> !b
    %47 = stablehlo.select %46, %s7_5, %45 : !b, !d
    %48 = stablehlo.compare EQ, %39, %25, UNSIGNED : (!w, !w) -> !b
    %49 = stablehlo.select %48, %s7_6, %47 : !b, !d
    %50 = stablehlo.compare EQ, %39, %28, UNSIGNED : (!w, !w) -> !b
    %51 = stablehlo.select %50, %s7_7, %49 : !b, !d
    %52 = stablehlo.compare EQ, %39, %31, UNSIGNED : (!w, !w) -> !b
    %53 = stablehlo.select %52, %s7_8, %51 : !b, !d
    %54 = stablehlo.select %37, %53, %13 : !b, !d
    %55 = stablehlo.compare EQ, %2, %6, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.convert %2 : (!w) -> !d
    %57 = stablehlo.shift_right_logical %34, %56 : !d
    %58 = stablehlo.subtract %0, %2 : !w
    %59 = stablehlo.convert %58 : (!w) -> !d
    %60 = stablehlo.shift_left %54, %59 : !d
    %61 = stablehlo.or %57, %60 : !d
    %62 = stablehlo.select %55, %34, %61 : !b, !d
    %63 = stablehlo.compare EQ, %s7_1, %6, UNSIGNED : (!w, !w) -> !b
    %64 = stablehlo.select %63, %62, %s7_2 : !b, !d
    %65 = stablehlo.compare EQ, %s7_1, %16, UNSIGNED : (!w, !w) -> !b
    %66 = stablehlo.select %65, %62, %s7_3 : !b, !d
    %67 = stablehlo.compare EQ, %s7_1, %19, UNSIGNED : (!w, !w) -> !b
    %68 = stablehlo.select %67, %62, %s7_4 : !b, !d
    %69 = stablehlo.compare EQ, %s7_1, %22, UNSIGNED : (!w, !w) -> !b
    %70 = stablehlo.select %69, %62, %s7_5 : !b, !d
    %71 = stablehlo.compare EQ, %s7_1, %25, UNSIGNED : (!w, !w) -> !b
    %72 = stablehlo.select %71, %62, %s7_6 : !b, !d
    %73 = stablehlo.compare EQ, %s7_1, %28, UNSIGNED : (!w, !w) -> !b
    %74 = stablehlo.select %73, %62, %s7_7 : !b, !d
    %75 = stablehlo.compare EQ, %s7_1, %31, UNSIGNED : (!w, !w) -> !b
    %76 = stablehlo.select %75, %62, %s7_8 : !b, !d
    %77 = stablehlo.add %s7_0, %4 : tensor<i32>
    %78 = stablehlo.add %s7_1, %16 : !w
    stablehlo.return %77, %78, %64, %66, %68, %70, %72, %74, %76 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  }
  return %7#2, %7#3, %7#4, %7#5, %7#6, %7#7, %7#8 : !d, !d, !d, !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_sub_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<7> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:10 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %arg7, %0 : !b, !d
    %29 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %arg8, %28 : !b, !d
    %31 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %arg9, %30 : !b, !d
    %33 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %arg10, %32 : !b, !d
    %35 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %arg11, %34 : !b, !d
    %37 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %arg12, %36 : !b, !d
    %39 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %arg13, %38 : !b, !d
    %41:2 = func.call @u128_sub(%0, %26, %0, %40) : (!d, !d, !d, !d) -> (!d, !d)
    %42:2 = func.call @u128_sub(%41#0, %41#1, %0, %s5_9) : (!d, !d, !d, !d) -> (!d, !d)
    %43 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %44 = stablehlo.select %43, %42#1, %s5_2 : !b, !d
    %45 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %46 = stablehlo.select %45, %42#1, %s5_3 : !b, !d
    %47 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %48 = stablehlo.select %47, %42#1, %s5_4 : !b, !d
    %49 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %42#1, %s5_5 : !b, !d
    %51 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %52 = stablehlo.select %51, %42#1, %s5_6 : !b, !d
    %53 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %54 = stablehlo.select %53, %42#1, %s5_7 : !b, !d
    %55 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.select %55, %42#1, %s5_8 : !b, !d
    %57 = stablehlo.constant dense<1> : !d
    %58 = stablehlo.and %42#0, %57 : !d
    %59 = stablehlo.add %s5_0, %2 : tensor<i32>
    %60 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %59, %60, %44, %46, %48, %50, %52, %54, %56, %58 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#9, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8 : !d, !d, !d, !d, !d, !d, !d, !d
}
"#

end AsIf.TPU.HLO
