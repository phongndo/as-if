ORACLE := tests/oracle
ORACLE_FLAGS := -O2 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -fno-lto
build/oracle-candidate.o: $(ORACLE)/candidate.c $(ORACLE)/functions.inc kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -mfma -c $< -o $@

ORACLE_REF := $(ORACLE)/check.cpp $(ORACLE)/functions.inc $(ORACLE)/domain.h $(ORACLE)/reference.h $(ORACLE)/ball.h $(ORACLE)/targets.mk
build/oracle: $(ORACLE_REF) build/oracle-candidate.o | build
	clang++ -std=c++20 $(ORACLE_FLAGS) $< build/oracle-candidate.o $$(pkg-config --cflags --libs flint) -lm -o $@

# No FMA ISA requirement on the portable diagnostic path.
build/oracle-portable.o: $(ORACLE)/candidate.c $(ORACLE)/functions.inc kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -c $< -o $@

build/oracle-trace build/oracle-log-control: $(ORACLE_REF) build/oracle-portable.o | build
	clang++ -std=c++20 $(ORACLE_FLAGS) $(if $(filter build/oracle-log-control,$@),-DAS_IF_LOG_POWER_CONTROL) $< build/oracle-portable.o $$(pkg-config --cflags --libs flint) -lm -o $@

.PHONY: oracle-trace
check portable-kernels: oracle-trace
oracle-trace: build/oracle-trace build/oracle-log-control
	python3 -BO $(ORACLE)/trace_midpoints.py build/oracle-trace
	python3 -BO $(ORACLE)/trace_midpoints.py build/oracle-log-control --wide

build/oracle-orders: $(ORACLE)/orders.c $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

.PHONY: oracle-cases oracle-orders
oracle-cases: build/oracle
	python3 tests/oracle/cases.py | ./build/oracle

oracle-orders: build/oracle build/oracle-orders
	./build/oracle exp2f 3b429d37
	./build/oracle exp2f bcf3a937
	./build/oracle softplusf 39ea41d0
	./build/oracle logsigmoidf b9ea41d0
	./build/oracle mishf b3a00000
	./build/oracle normcdff 33a06c99
	./build/oracle normcdff b3206c99
	./build/oracle logndtrf d8800800
	./build/oracle logndtrf c481d7e3
	./build/oracle-orders

build/no-tables.h: $(ORACLE)/tables.py kernels/x86_64/math_core_cr.h | build
	python3 -B tests/oracle/tables.py --generate

build/oracle-no-tables: build/oracle build/no-tables.h
	clang -std=c11 $(ORACLE_FLAGS) -mfma -DNO_TABLES -Ibuild -c $(ORACLE)/candidate.c -o build/no-tables.o
	clang++ -std=c++20 $(ORACLE_FLAGS) $(ORACLE)/check.cpp build/no-tables.o $$(pkg-config --cflags --libs flint) -lm -o $@

.PHONY: oracle-tables
oracle-tables: build/oracle-no-tables
	python3 -B tests/oracle/tables.py

build/oracle-tails: $(ORACLE)/tails.c build/oracle-candidate.o
	clang -std=c11 $(ORACLE_FLAGS) $^ -lm -o $@

.PHONY: oracle-tails
oracle-tails: build/oracle-tails
	./build/oracle-tails

build/oracle.vectors: build/oracle $(ORACLE)/cases.py $(ORACLE)/tables.py $(ORACLE)/targets.mk
	python3 -B $(ORACLE)/cases.py | ./build/oracle --vectors >$@

build/oracle-avx512: $(ORACLE)/simd.c $(ORACLE)/vectors.h $(ORACLE)/functions.inc kernels/x86_64/math_core_avx512.h kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -march=x86-64-v4 $< -lm -o $@

# For an archived run use vector_record.py --sweep N to build and run in isolation.
build/oracle-vector-sweep: $(ORACLE)/vector_sweep.c build/oracle-candidate.o $(ORACLE)/functions.inc kernels/x86_64/math_core_avx512.h kernels/x86_64/math_core_cr.h tests/sweep_threads.h $(ORACLE)/targets.mk
	clang -std=c11 $(ORACLE_FLAGS) -march=x86-64-v4 -pthread $< build/oracle-candidate.o -lm -o $@

# The other processors' runs. Archive the logs with ports_record.py. The Arm
# build of this file sweeps NEON, and the x86-64 build prints the reference
# digests only. docs/running.md has the Metal and CUDA commands.
build/oracle-port-sweep: $(ORACLE)/neon_sweep.c build/oracle-candidate.o $(ORACLE)/functions.inc kernels/aarch64/math_core_neon.h kernels/x86_64/math_core_cr.h tests/sweep_threads.h $(ORACLE)/targets.mk
	clang -std=c11 $(ORACLE_FLAGS) -pthread $< build/oracle-candidate.o -lm -o $@

.PHONY: oracle-port-sweep
oracle-port-sweep: build/oracle-port-sweep
	./build/oracle-port-sweep $$(nproc)

# A second reference, from MPFR and other identities, for the 64 functions that
# CORE-MATH lacks. The first program runs anywhere, the second does the sweep.
build/oracle-second: build/oracle-portable.o
build/oracle-second-v4: SECOND_ISA := -march=x86-64-v4
build/oracle-second-v4: build/oracle-candidate.o
build/oracle-second build/oracle-second-v4: $(ORACLE)/second.cpp $(ORACLE)/second.h $(ORACLE)/second_bounds.h $(ORACLE)/functions.inc tests/sweep_threads.h $(ORACLE)/targets.mk
	clang++ -std=c++20 $(ORACLE_FLAGS) -O3 $(SECOND_ISA) -pthread $< $(filter %.o,$^) $$(pkg-config --cflags --libs mpfr gmp) -lm -o $@

.PHONY: oracle-second oracle-second-sweep
ifeq ($(shell uname -sm),Linux x86_64)
check portable-kernels: oracle-second
endif
oracle-second: build/oracle-second
	python3 -BO $(ORACLE)/second_record.py --quick

.PHONY: oracle-midpoints
oracle-midpoints: build/oracle-second
	python3 -BO $(ORACLE)/second_record.py --panel

# About half an hour on 32 threads.
oracle-second-sweep: build/oracle-second-v4
	python3 -BO $(ORACLE)/second_record.py --sweep

.PHONY: oracle-avx512 oracle-vector-sweep oracle-vector-controls
check: oracle-vector-controls
oracle-vector-controls:
	python3 -BO $(ORACLE)/vector_controls.py

oracle-vector-sweep: build/oracle-vector-sweep
	./build/oracle-vector-sweep $$(nproc)

oracle-avx512: build/oracle-avx512 build/oracle.vectors
	./build/oracle-avx512 <build/oracle.vectors

# This small fixed corpus can be run without FLINT in the default shell.
build/oracle-scalar: $(ORACLE)/simd.c $(ORACLE)/vectors.h $(ORACLE)/functions.inc kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -DSCALAR $< -lm -o $@

.PHONY: oracle-regression oracle-recheck
build/oracle-exp2-row: $(ORACLE)/exp2_row.c kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -Ikernels/x86_64 $< -lm -o $@

check: oracle-regression
.PHONY: oracle-scalar-regression oracle-vector-regression
oracle-regression: oracle-scalar-regression $(if $(filter x86_64,$(ARCH)),oracle-vector-regression)
oracle-scalar-regression: build/oracle-exp2-row build/oracle-scalar
	./build/oracle-exp2-row
	python3 -BO $(ORACLE)/regression.py build/oracle-scalar --lanes 1

oracle-vector-regression: build/oracle-avx512
	python3 -BO $(ORACLE)/regression.py build/oracle-avx512 --lanes 16
	python3 -BO $(ORACLE)/vector_fault.py --check-driver build/oracle-avx512

oracle-recheck: build/oracle
	awk '$$1 != "end" {print $$1, $$2}' $(ORACLE)/regression.vectors | ./build/oracle --vectors | cmp - $(ORACLE)/regression.vectors

.PHONY: oracle-coverage
check portable-kernels: oracle-coverage oracle-filters oracle-lean-source

# The Lean proofs are about definitions generated from the C source.
.PHONY: oracle-lean-source oracle-lean-core
oracle-lean-source:
	python3 -B $(ORACLE)/lean_core.py
	python3 -BO $(ORACLE)/checked32.py

check portable-proof: oracle-lean-core
oracle-lean-core: proof
	python3 -B tools/lean_build.py core-run
	python3 -B $(ORACLE)/lean_core_run.py

# The same for kernels/math64, and its tests against MPFR.
.PHONY: oracle-lean-source64 oracle-lean-core64 oracle-lean-defined64 oracle-math64 oracle-math64-defects
.PHONY: portable-math64 oracle-math64-sanitize oracle-math64-modes oracle-mode-controls
# Local entry points retain the complete suite. Hosted CI schedules this
# group once, independently of the architecture of the proofs runner.
check portable-kernels: oracle-lean-source64 portable-math64 oracle-mode-controls
portable-math64: oracle-math64 oracle-math64-defects oracle-math64-sanitize oracle-math64-modes
oracle-mode-controls:
	python3 -B tests/kernels/math64/mode_controls.py

oracle-lean-source64:
	python3 -B $(ORACLE)/lean_core64.py
	python3 -B benchmarks/unit.py --suite lean_core64

check portable-proof: oracle-lean-core64 oracle-lean-defined64
oracle-lean-core64: proof
	python3 -B tools/lean_build.py core64-run
	python3 -B $(ORACLE)/lean_core64_run.py

oracle-lean-defined64: proof
	python3 -B $(ORACLE)/lean_defined64.py
	python3 -B benchmarks/unit.py --suite lean_defined64

oracle-math64:
	python3 -B tests/kernels/math64/run.py

oracle-math64-defects:
	python3 -B tests/kernels/math64/run.py --defects

# Undefined operations of C, which the Lean model does not see.
oracle-math64-sanitize:
	python3 -B tests/kernels/math64/run.py --sanitize
	python3 -B tests/kernels/math64/run.py --sanitize --defects

# A caller may have changed the rounding mode, or flush subnormal numbers to zero.
oracle-math64-modes:
	python3 -B tests/kernels/math64/run.py --modes
	python3 -B tests/kernels/math64/run.py --modes --defects

.PHONY: oracle-filters
oracle-filters:
	python3 -B tests/oracle/filters.py
	python3 -B tests/oracle/certificates.py

oracle-coverage:
	python3 -BO benchmarks/unit.py --suite sweep
	python3 -B tests/oracle/ledgers.py
	python3 -BO $(ORACLE)/revisions.py --sources-only
	python3 -BO $(ORACLE)/crosscheck.py --archived
	python3 -B $(ORACLE)/vector_record.py
	python3 -B $(ORACLE)/ports_record.py
	python3 -BO benchmarks/unit.py --suite vector_fault
	python3 -BO $(ORACLE)/vector_fault.py
	python3 -BO benchmarks/unit.py --suite second_record
	python3 -BO $(ORACLE)/second_record.py
	python3 -BO benchmarks/unit.py --suite norm_record
	python3 -BO $(ORACLE)/norm_record.py
	python3 -BO benchmarks/unit.py --suite reduction_record
	python3 -BO $(ORACLE)/reduction_record.py
	python3 -BO benchmarks/unit.py --suite apple_direct
	python3 -BO benchmarks/unit.py --suite cuda_words
	python3 -BO benchmarks/unit.py --suite scalar_record
	python3 -BO $(ORACLE)/scalar_record.py
	python3 -BO benchmarks/unit.py --suite shift_record
	python3 -BO $(ORACLE)/shift_record.py
	python3 -BO $(ORACLE)/shift_tests.py
	python3 -BO benchmarks/unit.py --suite shift_costs
	python3 -BO $(ORACLE)/shift_costs.py
	python3 -BO $(ORACLE)/shift_layers.py
	python3 -BO $(ORACLE)/shift_vector_plan.py
	python3 -BO $(ORACLE)/apple_direct.py
	python3 -BO $(ORACLE)/cuda_words.py
	python3 -BO benchmarks/unit.py --suite packet_record
	python3 -BO $(ORACLE)/packet_record.py

# The image, runtime mapping check and sanitizer controls use Linux x86-64.
ifeq ($(shell uname -sm),Linux x86_64)
.PHONY: oracle-scalar-sample
check: oracle-scalar-sample
oracle-scalar-sample:
	python3 -BO $(ORACLE)/scalar_sample.py
	python3 -BO $(ORACLE)/shift_cases.py
endif

# Run the CPU comparison code with synthetic pairs. Offline capture
# replay above checks the physical devices without requiring their SDKs.
ifeq ($(ARCH),x86_64)
.PHONY: oracle-port-controls
check portable-kernels: oracle-port-controls
oracle-port-controls: build/oracle-portable.o
	clang -std=c11 $(ORACLE_FLAGS) -pthread $(ORACLE)/neon_sweep.c $< -lm -o build/check-port
	./build/check-port --controls
	clang++ -std=c++17 $(ORACLE_FLAGS) -I$(ORACLE) -x c++ tests/colab/nan_words.cu -x none $< -lm -o build/check-cuda-words
	./build/check-cuda-words >build/cuda-words.host
	python3 -BO $(ORACLE)/cuda_words.py --host build/cuda-words.host
endif

# The object comparison in the shift regression targets the Linux build.
ifeq ($(shell uname -sm),Linux x86_64)
.PHONY: oracle-cbrt-shift
check portable-kernels: oracle-cbrt-shift
oracle-cbrt-shift:
	python3 -BO $(ORACLE)/cbrt_shift.py
endif

ifeq ($(ARCH),x86_64)
.PHONY: oracle-compare-control
check portable-kernels: oracle-compare-control
oracle-compare-control: | build
	clang -std=c11 $(ORACLE_FLAGS) $(ORACLE)/compare.c $(ORACLE)/compare_control.c -lm -o build/compare-control
	python3 -BO $(ORACLE)/compare_control.py build/compare-control
endif

include $(ORACLE)/norm.mk

.PHONY: reduction-windows reduction-windows-full
check portable-kernels: reduction-windows

reduction-windows: | build
	python3 -BO $(ORACLE)/reduction_run.py

reduction-windows-full: | build
	python3 -BO $(ORACLE)/reduction_run.py --output build/reduction-windows.json

.PHONY: norm-cells norm-cells-live norm-cells-full
ifeq ($(shell uname -sm),Linux x86_64)
check portable-kernels: norm-cells
check: norm-cells-live
endif
norm-cells: build/norm-cells build/norm-view build/norm-mpfr
	python3 -BO $(ORACLE)/norm_quick.py

norm-cells-live: build/norm-live build/norm-cross
	python3 -BO $(ORACLE)/norm_quick.py --live

norm-cells-full: build/norm-cells build/norm-view build/norm-mpfr build/norm-live build/norm-cross
	python3 -BO $(ORACLE)/norm_run.py --jobs $$(nproc) --output build/norm-cells.json

# Exact integer norms. Test native scalar and vector paths without a libm oracle.
build/hypot-midpoint: tests/kernels/hypot_midpoint.c kernels/hypot_midpoint.h kernels/x86_64/hypot.h $(ORACLE)/targets.mk | build
	clang $(FLAGS) $(if $(filter x86_64,$(ARCH)),-march=x86-64-v4 -DLEGACY,) $< -lm -o $@

build/hypot-midpoint-scalar: tests/kernels/hypot_midpoint.c kernels/hypot_midpoint.h $(ORACLE)/targets.mk Makefile | build
	clang $(FLAGS) $< -lm -o $@

.PHONY: hypot-midpoint hypot-midpoint-scalar hypot-midpoint-full residual3
check: hypot-midpoint residual3
residual3:
	python3 -BO tests/oracle/residual3.py

hypot-midpoint-scalar: build/hypot-midpoint-scalar
	python3 -BO tests/oracle/norms.py --samples 1024 | ./$<

hypot-midpoint: build/hypot-midpoint
	python3 -B tests/oracle/norms.py --samples 1024 >build/hypot-quick
	./$< <build/hypot-quick

hypot-midpoint-full: build/hypot-midpoint
	python3 -B tests/oracle/norms.py >build/hypot-vectors.tmp
	mv build/hypot-vectors.tmp build/hypot-vectors
	./$< <build/hypot-vectors

# GNU-compatible linkers can inject failures into the real scalar driver.
ifeq ($(shell uname -sm),Linux x86_64)
check: oracle-thread-errors
.PHONY: oracle-thread-errors
build/fail-threads: tests/oracle/fail_threads.c tests/kernels/math_core_cr.c tests/sweep_threads.h kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	$(ROW_CC) -pthread $< tests/kernels/math_core_cr.c -Wl,--wrap=pthread_create,--wrap=pthread_join,--wrap=clock_gettime -lm -o $@

build/thread-control: $(ORACLE)/thread_control.c tests/sweep_threads.h $(ORACLE)/targets.mk | build
	clang $(FLAGS) -pthread $< -o $@

# The same driver as rsqrt-native. The fault occurs before the first
# comparison, so these kernels need no plugin or vector ISA.
build/absent-workers: tests/llvm/rsqrt_native.c tests/llvm/adversarial/skip_workers.c tests/llvm/sweep_domain.h tests/sweep_threads.h $(ORACLE)/targets.mk | build
	clang $(FLAGS) -fno-math-errno -DBUILD_KERNELS -c $< -o $@.o
	clang $(FLAGS) -fno-math-errno -pthread $< $@.o tests/llvm/adversarial/skip_workers.c -Wl,--wrap=pthread_create,--wrap=pthread_join -lm -o $@

build/sweep-domain-control: tests/llvm/sweep_domain_control.c tests/llvm/sweep_domain.h tests/sweep_threads.h $(ORACLE)/targets.mk | build
	clang $(FLAGS) -pthread $< -o $@

oracle-thread-errors: build/fail-threads build/thread-control build/absent-workers build/sweep-domain-control
	python3 -BO $(ORACLE)/threads.py
	./build/sweep-domain-control
endif

build/scale-df: $(ORACLE)/scale_df.c kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -Ikernels/x86_64 $< -lm -o $@

build/scale-pairs: $(ORACLE)/scale_pairs.c $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

build/scale.pairs: build/scale-pairs
	./$< >$@

build/test-pairs: $(ORACLE)/run_pairs.c $(ORACLE)/read_pairs.h kernels/x86_64/math_core_cr.h $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) -Ikernels/x86_64 $< -lm -o $@

.PHONY: scale-df oracle-pairs
scale-df: build/scale-df
	./$<

oracle-pairs: build/test-pairs build/scale.pairs
	./$< <build/scale.pairs

check: scale-df

build/oracle-inverse: $(ORACLE)/inverse.c $(ORACLE)/targets.mk | build
	clang -std=c11 $(ORACLE_FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

.PHONY: oracle-inverse
oracle-inverse: build/oracle-inverse
	PYTHONPATH=tests/oracle python3 -B -c 'from cases import SOURCE, corrections; [print(f, hex(x), hex(y)) for f,x,y in corrections(SOURCE.read_text()) if f in ("erfinvf","erfcinvf","normcdfinvf")]' | ./build/oracle-inverse

oracle-tables: oracle-inverse

SHIFTED_INPUTS := tests/oracle/shifted.c kernels/shifted_counts.h tests/oracle/targets.mk Makefile
build/shifted: $(SHIFTED_INPUTS) | build
	clang $(FLAGS) $< $$(pkg-config --cflags --libs mpfr) -lm -o $@

build/shifted-avx512: $(SHIFTED_INPUTS) | build
	clang $(FLAGS) -march=x86-64-v4 $< $$(pkg-config --cflags --libs mpfr) -lm -o $@

.PHONY: shifted shifted-directed shifted-full
check: shifted
ifeq ($(shell uname -sm),Linux x86_64)
check: shifted-directed
endif
shifted: build/shifted
	$<
	python3 -BO tests/oracle/shifted.py $<

shifted-directed: build/shifted-avx512
	$<
	python3 -BO tests/oracle/shifted.py $<
	llvm-objdump -d $< >$<.dis
	grep -E 'vfmadd[0-9]+ps.*\{ru-sae\}' $<.dis >/dev/null
	grep -E 'vfmadd[0-9]+ps.*\{rd-sae\}' $<.dis >/dev/null

shifted-full: shifted-directed
	./build/shifted-avx512 --full

NORM3_INPUTS := tests/kernels/norm3.c kernels/norm3.h $(ORACLE)/targets.mk Makefile
build/norm3: $(NORM3_INPUTS) | build
	clang $(FLAGS) $< -lm -o $@
build/norm3-avx512: $(NORM3_INPUTS) kernels/x86_64/norm3.h kernels/x86_64/hypot.h | build
	clang $(FLAGS) -DLEGACY -march=x86-64-v4 $< -lm -o $@

.PHONY: norm3-vectors norm3-scalar norm3-avx512 norm3-extended
check: norm3-scalar
ifeq ($(shell uname -sm),Linux x86_64)
check: norm3-avx512
endif
norm3-vectors: | build
	python3 -BO tests/oracle/norm3.py >build/norm3.vectors
	echo 'c93a80efd16d9a23397bc69e3f47907f7983f7b2a88602f69684a8f9d297243c  build/norm3.vectors' | sha256sum -c -
norm3-scalar: build/norm3 norm3-vectors
	./$< 105402 <build/norm3.vectors
norm3-avx512: build/norm3-avx512 norm3-vectors
	./$< 105402 <build/norm3.vectors
norm3-extended: build/norm3 build/norm3-avx512
	python3 -BO tests/oracle/norm3.py --samples 1048576 >build/norm3.large
	echo '4c3029cc8b58a31660abaf58c6be27a94089a667c58dae419b6d9bde1803078c  build/norm3.large' | sha256sum -c -
	./build/norm3 1149882 <build/norm3.large
	./build/norm3-avx512 1149882 <build/norm3.large

build/direct-root-integer: $(ORACLE)/direct_root.c $(ORACLE)/targets.mk Makefile | build
	clang $(FLAGS) $< -o $@

.PHONY: direct-correction
check: direct-correction
direct-correction: build/direct-root-integer
	./$< >build/direct-correction.log
	echo '8e49256cd7bb229f0fcaa0b40de6b07eeb79c0a32458dcd26240e5923a31edb4  build/direct-correction.log' | sha256sum -c -
	tail -1 build/direct-correction.log

build/direct-mpfr: $(ORACLE)/direct_mpfr.c $(ORACLE)/linear_witness.h $(ORACLE)/targets.mk Makefile | build
	clang $(FLAGS) $< $$(pkg-config --cflags --libs mpfr) -o $@

.PHONY: direct-mpfr
check: direct-mpfr
direct-mpfr: build/direct-mpfr
	./$<

.PHONY: direct-seeds direct-midpoint-scan
check: direct-seeds
direct-seeds:
	python3 -BO $(ORACLE)/midpoint_lean.py --check AsIf/Optimizations/MidpointTables.lean
	python3 -BO $(ORACLE)/direct_seeds.py
	python3 -BO $(ORACLE)/direct_finish.py

direct-midpoint-scan:
	python3 -BO $(ORACLE)/midpoint_strips.py --cutoff 600 --scan
	python3 -BO $(ORACLE)/midpoint_strips.py --cutoff 300 --scan

build/rsqrt-split: $(ORACLE)/rsqrt_split.c $(ORACLE)/targets.mk Makefile | build
	clang $(FLAGS) $< -lm -o $@
.PHONY: rsqrt-split
check: rsqrt-split
rsqrt-split: build/rsqrt-split
	./$<

DIRECT_INPUTS := tests/kernels/rsqrt_cr.c kernels/x86_64/direct_root.h $(ORACLE)/targets.mk Makefile
build/direct8: $(DIRECT_INPUTS) | build
	clang $(FLAGS) -march=x86-64-v3 -DDIRECT_ROOT=8 $< -lm -o $@
build/direct16: $(DIRECT_INPUTS) | build
	clang $(FLAGS) -march=x86-64-v4 -DDIRECT_ROOT=16 $< -lm -o $@

.PHONY: direct8 direct16 direct-full
ifeq ($(ARCH),x86_64)
check: direct8 direct16
endif
direct8: build/direct8
	./$<
direct16: build/direct16
	./$<
direct-full: build/direct8 build/direct16
	./build/direct8 --full
	./build/direct16 --full

.PHONY: unscaled8 unscaled16 unscaled-full converted8 subtracted8 direct-lifts-full
ifeq ($(ARCH),x86_64)
check: unscaled8 unscaled16 converted8 subtracted8
endif
build/unscaled8: $(DIRECT_INPUTS) tests/kernels/direct_seed.h | build
	clang $(FLAGS) -march=x86-64-v3 -DUNSCALED -DDIRECT_ROOT=8 $< -lm -o $@
build/unscaled16: $(DIRECT_INPUTS) tests/kernels/direct_seed.h | build
	clang $(FLAGS) -march=x86-64-v4 -DUNSCALED -DDIRECT_ROOT=16 $< -lm -o $@
build/converted8: $(DIRECT_INPUTS) tests/kernels/direct_seed.h | build
	clang $(FLAGS) -march=x86-64-v3 -DUNSCALED -DDIRECT_ROOT=8 -DROOT8_CONVERT $< -lm -o $@
build/subtracted8: $(DIRECT_INPUTS) tests/kernels/direct_seed.h | build
	clang $(FLAGS) -march=x86-64-v3 -DUNSCALED -DDIRECT_ROOT=8 -DROOT8_SUBTRACT $< -lm -o $@
direct-lifts-full: build/converted8 build/subtracted8
	./build/converted8 --full
	./build/subtracted8 --full
converted8: build/converted8
	./$<
subtracted8: build/subtracted8
	./$<
unscaled8: build/unscaled8
	./$<
unscaled16: build/unscaled16
	./$<
unscaled-full: build/unscaled8 build/unscaled16
	./build/unscaled8 --full
	./build/unscaled16 --full

.PHONY: direct-oracle
check portable-kernels: direct-oracle
direct-oracle: tests/colab/test_root_oracle.cpp tests/kernels/direct_seed.h tests/colab/root_oracle.h tests/oracle/direct_count.cpp | build
	clang++ -std=c++17 $(ORACLE_FLAGS) $< -lmpfr -lgmp -o build/test-root-oracle
	./build/test-root-oracle
	clang++ -std=c++17 $(ORACLE_FLAGS) tests/oracle/direct_count.cpp -o build/direct-count
	./build/direct-count
	python3 -BO tests/colab/test_direct.py

.PHONY: force-sample force-full
check portable-kernels: force-sample

build/force-cpu: tests/oracle/force_reference.cpp tests/colab/force_inputs.h tests/colab/root_oracle.h tests/oracle/linear_witness.h tests/oracle/targets.mk | build
	clang++ -std=c++17 $(ORACLE_FLAGS) -fno-math-errno -Itests/oracle $< -o $@

force-sample: build/force-cpu
	./$< --sample build/force-sample.vec
	printf '%s  %s\n' bc17fdad7e2ef361fecf500af7534f30d134d5a89d5cf52f9e5deda204924177 build/force-sample.vec | sha256sum -c -
	python3 -BO benchmarks/force_cuda.py --sample build/force-sample.vec

force-full: build/force-cpu
	./$< --full build/force-full.vec
	printf '%s  %s\n' 0072a4b32e0fe3848fad4d2fa428e3b63e9aac20cd2116fa649b670fe9a8b01c build/force-full.vec | sha256sum -c -
	python3 -BO benchmarks/force_cuda.py --full build/force-full.vec
