build/cross-mpfr: tests/cross/mpfr.c tests/cross/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

.PHONY: cross-reference
cross-reference: build/cross-mpfr
	python3 -B tests/cross/check_binary32.py $<

build/tiny-sine: tests/cross/tiny.c kernels/x86_64/math_core_cr.h tests/cross/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $(if $(filter x86_64,$(ARCH)),-mfma,) -Ikernels/x86_64 $< -lm -o $@
