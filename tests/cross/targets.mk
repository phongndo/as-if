build/cross-mpfr: tests/cross/mpfr.c tests/cross/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

.PHONY: cross-reference
cross-reference: build/cross-mpfr
	python3 -B tests/cross/check_binary32.py $<

build/tiny-sine: tests/cross/tiny.c kernels/x86_64/math_core_cr.h tests/cross/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $(if $(filter x86_64,$(ARCH)),-mfma,) -Ikernels/x86_64 $< -lm -o $@

ROOT_DEPS := tests/cross/roots.c kernels/cuda/root_check.h kernels/cuda/asif_cuda_math.h tests/cross/targets.mk
build/root-probe: $(ROOT_DEPS) | build
	$(ROW_CC) $< -lm -o $@

build/root-mpfr: $(ROOT_DEPS) | build
	$(ROW_CC) -DROOT_MPFR $< $$(pkg-config --cflags --libs mpfr) -lm -o $@

.PHONY: root-probe root-mpfr
check: root-probe
root-probe: build/root-probe
	$<
root-mpfr: build/root-mpfr
	$<

build/split-root: tests/cross/split_root.c tests/cross/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $< -o $@

.PHONY: cuda-pilot-record
check: cuda-pilot-record
cuda-pilot-record: build/split-root
	python3 -B tests/colab/evidence.py
