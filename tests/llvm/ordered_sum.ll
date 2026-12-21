; Wide product. The test driver also substitutes a single input, a
; binary32 product and a contractible multiply and add at this site.
target triple = "x86_64-unknown-linux-gnu"

declare double @llvm.fmuladd.f64(double, double, double)

define float @test(ptr noundef %a, ptr noundef %b, i64 noundef %n) "target-features"="+sse,+sse2" {
entry:
  %zero = icmp eq i64 %n, 0
  br i1 %zero, label %empty, label %pre
empty:
  ret float 0.0
pre:
  br label %loop
loop:
  %i = phi i64 [ 0, %pre ], [ %next, %loop ]
  %s = phi double [ 0.0, %pre ], [ %sum, %loop ]
  %p = getelementptr inbounds float, ptr %a, i64 %i
  %x = load float, ptr %p, align 1
  %q = getelementptr inbounds float, ptr %b, i64 %i
  %y = load float, ptr %q, align 1
  %u = fpext float %x to double
  %v = fpext float %y to double
  %term = fmul double %u, %v
  %sum = fadd double %s, %term
  %next = add i64 %i, 1
  %done = icmp eq i64 %next, %n
  br i1 %done, label %end, label %loop
end:
  %live = phi double [ %sum, %loop ]
  %result = fptrunc double %live to float
  ret float %result
}

!0 = !{float 2.500000e+00}
!1 = distinct !{!1, !2}
!2 = !{!"llvm.loop.vectorize.enable", i1 false}
