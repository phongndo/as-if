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

STAGED_X86 := kernels/x86_64/staged_root.h kernels/x86_64/up_inverse.h
STAGED_TESTS := tests/cross/staged_root.c tests/cross/staged_baseline.c
build/staged-root: $(STAGED_TESTS) $(STAGED_X86) tests/cross/targets.mk Makefile | build
	clang $(FLAGS) -mavx512f -Ikernels/x86_64 $(STAGED_TESTS) -lm -o $@

build/up-inverse: tests/cross/up_inverse.c tests/cross/staged_baseline.c $(STAGED_X86) tests/cross/targets.mk Makefile | build
	clang $(FLAGS) -mavx512f -Ikernels/x86_64 $< tests/cross/staged_baseline.c -lm -o $@

.PHONY: staged-grid staged-root staged-full
check: staged-root
staged-grid:
	python3 -BO tests/cross/staged_grid.py
	python3 -BO tests/cross/cubic_grid.py
staged-root: build/staged-root build/up-inverse
	$<
	build/up-inverse
staged-full: build/staged-root build/up-inverse
	$< --full
	build/up-inverse --full

build/lift-root: tests/cross/lift_root.c tests/cross/staged_baseline.c kernels/x86_64/lift_root.h $(STAGED_X86) tests/cross/targets.mk Makefile | build
	clang $(FLAGS) -mavx512f -Ikernels/x86_64 $< tests/cross/staged_baseline.c -lm -o $@

.PHONY: lift-root lift-full
check: lift-root
lift-root: build/lift-root
	$<
lift-full: build/lift-root
	$< --full

build/head-orders: tests/inference/qwen/order.c tests/cross/targets.mk Makefile | build
	clang $(FLAGS) $< -lm -o $@

.PHONY: reduction-order
check: reduction-order
reduction-order: build/head-orders
	python3 -BO tests/cross/trees.py --driver $<
