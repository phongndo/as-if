# Vector math against SLEEF, libmvec and glibc's scalar functions. See
# vmath-plan.md. SLEEF_DIR is an installed SLEEF 3.9.0: include/ and
# lib/libsleef.a. The kernels have the flags of `make vmath`.
build/vmath/scalar-pic.o: tests/oracle/candidate.c tests/oracle/functions.inc kernels/x86_64/math_core_cr.h tests/oracle/targets.mk benchmarks/vmath.mk | build/vmath
	clang -std=c11 $(ORACLE_FLAGS) -mfma -fPIC -c $< -o $@
build/vmath/scalar-loop.o: benchmarks/vmath_scalar.c $(VMATH)/functions.h tests/oracle/functions.inc benchmarks/vmath.mk | build/vmath
	clang $(VMATH_FLAGS) -fPIC -c $< -o $@
build/vmath/loops-%.o: benchmarks/vmath.c benchmarks/clock.h $(VMATH_HEADERS) kernels/x86_64/math_core_avx512.h kernels/x86_64/math_core_cr.h $(VMATH)/targets.mk benchmarks/vmath.mk | build/vmath
	clang $(subst c11,gnu11,$(VMATH_FLAGS)) -Wno-unknown-pragmas -Wno-unused-function -march=$(VMATH_$*) -fno-math-errno -fPIC -I$(SLEEF_DIR)/include -c $< -o $@

VMATH_LIBS := $(SLEEF_DIR)/lib/libsleef.a -lmvec -lm
build/bench-vmath.so: build/vmath/loops-avx2.o build/vmath/loops-avx512.o build/vmath/scalar-loop.o build/vmath/scalar-pic.o
	clang -shared $^ $(VMATH_LIBS) -o $@
build/bench-vmath-alt.so: build/vmath/scalar-pic.o build/vmath/scalar-loop.o build/vmath/loops-avx512.o build/vmath/loops-avx2.o
	clang -shared $^ $(VMATH_LIBS) -o $@

.PHONY: bench-vmath
bench-vmath: build/bench-vmath.so build/bench-vmath-alt.so
	python3 -B benchmarks/vmath.py --check
