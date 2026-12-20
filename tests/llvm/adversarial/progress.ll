; No mustprogress or willreturn. The call may diverge despite memory(none).
define internal float @sechf(float %x) nounwind memory(none) {
  br label %forever
forever:
  br label %forever
}

define i32 @main() {
  %y = call float @sechf(float 0.0)
  %c = fcmp ogt float %y, 1.0
  %r = zext i1 %c to i32
  ret i32 %r
}
