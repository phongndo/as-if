// What kmeans.c of R needs from R's own headers
#include <math.h>
#include <stdbool.h>
#define R_PosInf INFINITY
#define _(text) text
#define F77_SUB(name) name##_
void error(const char *, ...);
void warning(const char *, ...);
void Rprintf(const char *, ...);
