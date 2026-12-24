/* The functions of <math.h> that kernels/math64 uses. Clang makes one instruction of each. */
#ifndef ASIF_MATH64_IMAGE_MATH_H
#define ASIF_MATH64_IMAGE_MATH_H
double fabs(double);
double fma(double, double, double);
double floor(double);
double rint(double);
double sqrt(double);
double trunc(double);
#endif
