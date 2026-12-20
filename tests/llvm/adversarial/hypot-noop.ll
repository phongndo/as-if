declare double @hypot(double, double) nounwind willreturn memory(none)
define i1 @refuse(double %x, double %y) {
  %h = call double @hypot(double %x, double %y) "as-if-math"="rne-v1"
  %c = fcmp olt double %h, -1.0
  ret i1 %c
}
