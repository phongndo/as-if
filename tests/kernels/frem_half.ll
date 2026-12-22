; y[i] = frem(x[i], c) over binary16. opt vectorizes it between the two passes.
target triple = "x86_64-unknown-linux-gnu"

define void @half_loop(ptr noalias %y, ptr noalias %x, half %c, i64 %n) {
entry:
  %e = icmp eq i64 %n, 0
  br i1 %e, label %exit, label %body
body:
  %i = phi i64 [ 0, %entry ], [ %j, %body ]
  %p = getelementptr inbounds half, ptr %x, i64 %i
  %a = load half, ptr %p, align 2
  %r = frem half %a, %c
  %q = getelementptr inbounds half, ptr %y, i64 %i
  store half %r, ptr %q, align 2
  %j = add nuw i64 %i, 1
  %d = icmp eq i64 %j, %n
  br i1 %d, label %exit, label %body
exit:
  ret void
}
