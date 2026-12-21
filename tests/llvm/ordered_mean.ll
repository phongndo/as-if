; The positive control. tests/kernels/ordered_llvm.py constructs near misses from this.
target triple = "x86_64-unknown-linux-gnu"

define float @test(ptr noundef %p, i64 noundef %n, i64 noundef %other) "target-features"="+sse,+sse2" {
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
  %addr = getelementptr inbounds float, ptr %p, i64 %i
  %x = load float, ptr %addr, align 4
  %xx = fmul float %x, %x
  %term = fpext float %xx to double
  %sum = fadd double %s, %term
  %next = add i64 %i, 1
  %done = icmp eq i64 %next, %n
  br i1 %done, label %end, label %loop
end:
  %live = phi double [ %sum, %loop ]
  %d = uitofp i64 %n to double
  %q = fdiv double %live, %d
  %result = fptrunc double %q to float
  ret float %result
}

!0 = !{float 2.500000e+00}
