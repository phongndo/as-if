SMOL_HEADERS := $(wildcard kernels/x86_64/llm_*.h) kernels/x86_64/scale_down.h
SMOL_OBJECT := $(if $(filter x86_64,$(ARCH)),build/rmsnorm-x86_64.o)
build/smol-words: tests/inference/trace.c tests/inference/request.h $(SMOL_HEADERS) $(SMOL_OBJECT) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< $(SMOL_OBJECT) -lm -o $@

.PHONY: smol-weights
smol-weights:
	python3 -BO -c 'import sys; sys.path.insert(0,"tests/inference"); import replay; replay.check_weight(replay.MODEL)'

.PHONY: inference-vulkan inference-soft inference-strict gpu-llm-strict
inference-vulkan inference-soft: $(AR_SPV)
inference-strict: llm-spirv-strict
# Only publish a trace after comparing this invocation's private output.
inference-vulkan inference-soft inference-strict: smol-weights build/smol-words build/test-vulkan-llm-smol
	@set -eu; d=$$(mktemp -d build/$@.XXXXXXXX); trap 'rm -f "$$d/trace"; rmdir "$$d"' EXIT; \
	 $(if $(filter inference-soft,$@),LP_NUM_THREADS=$${LP_NUM_THREADS:-1}) \
	    AS_IF_VK_STRICT=$(if $(filter inference-strict,$@),1,0) \
	    VK_DRIVER_FILES=$(call ICD,$(if $(filter inference-soft,$@),lvp,radeon)) \
	    build/test-vulkan-llm-smol .local/refs/smol-q4_0.gguf --trace "$$d/trace" $(if $(filter inference-soft,$@),--software); \
	 test -s "$$d/trace" || { echo "missing fresh SmolLM2 trace" >&2; exit 1; }; \
	 python3 -BO tests/inference/replay.py --compare "$$d/trace"; \
	 mv -T "$$d/trace" build/$@.words

gpu-llm-strict: llm-spirv-strict $(addprefix build/test-vulkan-llm-,rmsnorm q4-q8 softmax transformer autoreg)
	@set -eu; export AS_IF_VK_STRICT=1 VK_DRIVER_FILES=$(call ICD,radeon); \
	    build/test-vulkan-llm-rmsnorm; \
	    python3 -B tests/cross/rms_rows.py build/test-vulkan-llm-rmsnorm build/llm_rmsnorm_32.strict.spv; \
	    build/test-vulkan-llm-q4-q8 build/llm_q4_q8.strict.spv; \
	    build/test-vulkan-llm-softmax; \
	    build/test-vulkan-llm-transformer; \
	    build/test-vulkan-llm-autoreg

.PHONY: smol-alias
.PHONY: smol-trace-controls
check: smol-alias smol-trace-controls
smol-trace-controls: | build
	python3 -BO tests/inference/corrupt.py
	python3 -BO tests/inference/test_smol_gate.py
smol-alias:
	gcc -std=c11 -D_POSIX_C_SOURCE=200809L -O3 -Werror=restrict -fno-fast-math -ffp-contract=off -fsyntax-only tests/kernels/llm_smol.c

build/smol-resume: tests/inference/resume.c $(SMOL_HEADERS) $(SMOL_OBJECT) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< $(SMOL_OBJECT) -lm -o $@

# Contraction is the experimental variable. Never use this binary as the reference.
build/smol-fast: tests/inference/trace.c tests/inference/request.h $(SMOL_HEADERS) $(SMOL_OBJECT) tests/inference/targets.mk | build
	$(ROW_CC) -ffp-contract=fast -pthread $< $(SMOL_OBJECT) -lm -o $@

build/smol-intervene: tests/inference/intervene.c tests/inference/trace.c tests/inference/request.h $(SMOL_HEADERS) $(SMOL_OBJECT) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< $(SMOL_OBJECT) -lm -o $@

.PHONY: smol-intervention smol-contraction
smol-intervention: build/smol-words build/smol-resume build/smol-intervene
	python3 -BO tests/inference/intervention.py
smol-contraction: build/smol-words build/smol-resume build/smol-intervene build/smol-fast build/smol-ifast
	python3 -BO tests/inference/intervention.py --fast zen5 --search

build/smol-ifast: tests/inference/intervene.c tests/inference/trace.c tests/inference/request.h $(SMOL_HEADERS) $(SMOL_OBJECT) tests/inference/targets.mk | build
	$(ROW_CC) -ffp-contract=fast -pthread $< $(SMOL_OBJECT) -lm -o $@

build/bf16-readout: tests/inference/qwen/readout.c tests/inference/targets.mk | build
	$(ROW_CC) $< -o $@

.PHONY: check-dot16
check: check-dot16
check-dot16: build/bf16-readout
	python3 -BO tests/inference/qwen/check_dot.py

.PHONY: qwen-ledger
check: qwen-ledger
qwen-ledger:
	python3 -BO tests/inference/qwen/ledger.py

HEAD_SRC := tests/inference/qwen/screen.c kernels/head.h kernels/head_first.h tests/inference/targets.mk
build/head-screen: $(HEAD_SRC) | build
	$(ROW_CC) $< -o $@

build/head-scalar: $(HEAD_SRC) | build
	$(ROW_CC) -DASIF_HEAD_PORTABLE -fno-vectorize -fno-slp-vectorize $< -o $@

build/head-byte: tests/colab/head.cu kernels/cuda/head.cuh kernels/head.h tests/inference/targets.mk | build
	clang++ -x c++ -std=c++17 -Wall -Wextra -Werror -O3 -DASIF_HEAD_HOST -I kernels -I kernels/cuda $< -o $@

.PHONY: head-bytes
head-test: head-bytes
head-bytes: build/head-byte build/head-scalar build/bf16-readout
	python3 -BO tests/inference/qwen/head_cases.py

.PHONY: head-test
check: head-test
head-test: build/head-screen build/head-scalar
	python3 -BO tests/inference/qwen/screen.py
	python3 -BO tests/inference/qwen/adaptive.py

build/head-trace: tests/inference/qwen/trace3.c tests/inference/targets.mk | build
	$(ROW_CC) $< -lm -o $@

.PHONY: trace-limit
head-test: trace-limit
trace-limit: build/head-trace
	python3 -BO tests/inference/qwen/trace3.py $<

build/smol-coupled: tests/inference/coupled.c $(SMOL_HEADERS) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< -lm -o $@

.PHONY: smol-coupled
check: smol-coupled
smol-coupled: build/smol-coupled
	python3 -BO tests/inference/coupled.py $<

build/smol-law: tests/inference/law.c $(SMOL_HEADERS) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< -lm -o $@

.PHONY: smol-law
check: smol-law
smol-law: build/smol-law
	python3 -BO tests/inference/law.py
	python3 -BO benchmarks/unit.py --suite joint

build/smol-seeds: tests/inference/seeds.c $(SMOL_HEADERS) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< -lm -o $@

.PHONY: smol-seeds
check: smol-seeds
smol-seeds: build/smol-seeds
	python3 -BO tests/inference/seeds.py

build/smol-translation: tests/inference/translation.c $(SMOL_HEADERS) tests/inference/targets.mk | build
	$(ROW_CC) -pthread $< -lm -o $@

build/smol-translation-ref: tests/inference/translation.c tests/inference/translation_ref.c $(SMOL_HEADERS) tests/inference/targets.mk | build
	$(ROW_CC) -pthread -DTRANSLATION_REF $< tests/inference/translation_ref.c $$(pkg-config --cflags --libs mpfr) -lm -o $@

.PHONY: smol-translation translation-all translation-mpfr
check: smol-translation
smol-translation translation-all: build/smol-translation build/smol-law
	python3 -BO tests/inference/translation.py $(if $(filter translation-all,$@),--full)

translation-mpfr: build/smol-translation-ref build/smol-translation build/smol-law
	python3 -BO tests/inference/translation.py --mpfr

build/smol-cuda-trace: tests/inference/cuda_trace.cpp kernels/cuda/asif_smol_cuda.cu tests/inference/targets.mk | build
	clang++ -std=c++17 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off $< -lm -o $@

.PHONY: smol-cuda-controls smol-cuda-host
check: smol-cuda-controls
smol-cuda-controls: build/smol-cuda-trace
	$< >build/smol-cuda-controls.log 2>&1
	grep -F 'first scores[0] serial=c02f6561 batched=c02f6560' build/smol-cuda-controls.log
	grep -F 'CUDA trace mutation controls passed' build/smol-cuda-controls.log

smol-cuda-host: build/test-smol-cuda-host build/smol-cuda-trace build/smol-words
	@d=$$(mktemp -d build/smol-traces.XXXXXXXX); trap 'rm -f "$$d/serial" "$$d/batched"; rmdir "$$d"' EXIT; \
	 python3 -BO -c 'import sys; sys.path.insert(0,"tests/inference"); import replay; replay.check_weight(replay.MODEL)'; \
	 $< .local/refs/smol-q4_0.gguf --traces "$$d/serial" "$$d/batched"; \
	 python3 -BO tests/inference/replay.py --compare "$$d/serial" "$$d/batched"; \
	 build/smol-cuda-trace "$$d/serial" >"build/smol-cuda-host.log" 2>&1; \
	 grep -F 'first scores[0] serial=c02f6561 batched=c02f6560' build/smol-cuda-host.log

.PHONY: q4-columns q4-limits
check: q4-limits
ifeq ($(ARCH),x86_64)
check: q4-columns
endif

build/q4-columns: tests/kernels/q4_columns.c kernels/x86_64/q4_columns.h \
    kernels/x86_64/llm_quantgemm.h kernels/x86_64/llm_quantdot.h tests/inference/targets.mk Makefile | build
	clang $(FLAGS) -march=x86-64-v4 -mavx512vnni $< -lm -o $@

build/q4-dispatch-%: tests/kernels/q4_dispatch.c $(SMOL_HEADERS) kernels/x86_64/q4_columns.h tests/inference/targets.mk Makefile | build
	clang $(FLAGS) -march=x86-64-v4 -mavx512vnni -DASIF_Q4_LAYOUT=$* -pthread $< -lm -o $@

LIMITS_DEPS := tests/kernels/q4_limits.c $(SMOL_HEADERS) kernels/x86_64/q4_columns.h tests/inference/targets.mk Makefile
build/q4-limits: $(LIMITS_DEPS) | build
	clang $(FLAGS) $(if $(filter x86_64,$(ARCH)),-march=x86-64) $< -lm -o $@

build/q4-limits-vnni: $(LIMITS_DEPS) | build
	clang $(FLAGS) -march=x86-64-v4 -mavx512vnni $< -lm -o $@

q4-limits: build/q4-limits
	$<

q4-columns: build/q4-columns build/q4-dispatch-1 build/q4-dispatch-2 build/q4-limits-vnni
	$<
	build/q4-dispatch-1
	build/q4-dispatch-2
	build/q4-limits-vnni

build/smol-columns-%: tests/inference/trace.c tests/inference/request.h $(SMOL_HEADERS) kernels/x86_64/q4_columns.h $(SMOL_OBJECT) tests/inference/targets.mk Makefile | build
	$(ROW_CC) -DASIF_Q4_LAYOUT=$* -pthread $< $(SMOL_OBJECT) -lm -o $@

build/smol-count-%: tests/inference/trace.c tests/inference/request.h tests/inference/column_counts.h $(SMOL_HEADERS) kernels/x86_64/q4_columns.h $(SMOL_OBJECT) tests/inference/targets.mk Makefile | build
	$(ROW_CC) -DASIF_Q4_LAYOUT=$* -DCOUNT_COLUMNS -pthread $< $(SMOL_OBJECT) -lm -o $@

.PHONY: smol-columns
smol-columns: smol-weights build/smol-columns-1 build/smol-columns-2 build/smol-count-1 build/smol-count-2
	@for mode in 1 2; do \
	  python3 -BO tests/inference/replay.py --binary build/smol-count-$$mode; \
	  python3 -BO tests/inference/replay.py --binary build/smol-count-$$mode --batch 41; \
	  python3 -BO tests/inference/replay.py --binary build/smol-columns-$$mode; \
	  python3 -BO tests/inference/replay.py --binary build/smol-columns-$$mode --batch 41 --threads 3; \
	  python3 -BO tests/inference/replay.py --binary build/smol-columns-$$mode --batch 7 --threads 4; \
	done

# Needs the private local weights. Keep separate from portable CI.
.PHONY: smol-device-controls
smol-device-controls: smol-weights $(AR_SPV) build/smol-words build/test-vulkan-llm-smol
	VK_DRIVER_FILES=$(call ICD,lvp) python3 -BO tests/inference/smol_device_controls.py

ifeq ($(ARCH),x86_64)
.PHONY: attention-isa
check portable-kernels: attention-isa
attention-isa: tests/inference/attention_isa.c | build
	rm -f build/attention-transformer-f.o build/attention-softmax-f.o
	clang $(FLAGS) -march=x86-64 -mavx512f -c $< -o build/attention-transformer-f.o
	clang $(FLAGS) -march=x86-64 -mavx512f -DTEST_SOFTMAX -c $< -o build/attention-softmax-f.o
	@test -s build/attention-transformer-f.o && test -s build/attention-softmax-f.o
	@echo 'Attention headers compiled for AVX-512F without DQ or VNNI'
endif

.PHONY: page-order page-compiler-repro
check portable-kernels: page-order
page-order: tests/inference/page_order.c tests/inference/page_tail.c | build
	$(ROW_CC) -Ikernels/x86_64 tests/inference/page_order.c -lm -o build/page-order
	$(ROW_CC) -Ikernels/x86_64 tests/inference/page_tail.c -lm -o build/page-tail
	./build/page-order
	python3 -BO tests/inference/page_tail.py build/page-tail

# Compiler diagnostic. The standalone original loop fails on native Clang 23 on z.
page-compiler-repro: tests/llvm/page_lookup.c | build
	$(ROW_CC) $< -o build/page-compiler-repro
	$(ROW_CC) -S -emit-llvm $< -o build/page-compiler-repro.ll
	./build/page-compiler-repro 1 2

.PHONY: inkling-portable
check portable-kernels: inkling-portable
inkling-portable: tests/inference/inkling/path_test.cpp tests/inference/inkling/path.h | build
	clang++ -std=c++17 -Wall -Wextra -Werror -O2 $< -o build/inkling-path
	build/inkling-path
	python3 -BO tests/inference/inkling/test_state.py
	python3 -BO tests/inference/inkling/test_project.py
	python3 -BO tests/inference/inkling/test_observation.py
	python3 -BO tests/inference/inkling/test_weights.py
	python3 -BO tests/inference/inkling/test_experts.py
	python3 -BO tests/inference/inkling/test_study.py
	python3 -BO tests/inference/inkling/test_carry.py
	python3 -BO tests/inference/inkling/test_record.py
	python3 -BO tests/inference/inkling/test_rms.py
	clang -std=c11 $(ORACLE_FLAGS) tests/inference/inkling/rms_probe_mpfr.c $$(pkg-config --cflags --libs mpfr) -o build/rms-probe-mpfr
	python3 -BO tests/inference/inkling/rms_probe.py build/rms-probe-mpfr

# The first target compares the independent integer oracle, block
# representation, precision bounds and rounding cuts without vector ISA.
.PHONY: nvfp4-portable nvfp4-vnni nvfp4-extended
check portable-kernels: nvfp4-portable
ifeq ($(ARCH),x86_64)
check: nvfp4-vnni
endif
NV_INPUTS := tests/inference/nv_matrix.c kernels/nvfp4.h kernels/nvfp4_cert.h tests/inference/targets.mk Makefile
NV_OPTIONS := $(FLAGS) -Ikernels -march=x86-64-v4 -mavx512vnni -DNV_NATIVE
build/nv-portable: $(NV_INPUTS) | build
	clang $(FLAGS) -Ikernels $< -o $@
build/nv-vnni: $(NV_INPUTS) kernels/x86_64/nvfp4.h | build
	clang $(NV_OPTIONS) $< -o $@
build/nv-gcc: $(NV_INPUTS) kernels/x86_64/nvfp4.h | build
	gcc $(NV_OPTIONS) $< -o $@
build/nv-sanitize: $(NV_INPUTS) kernels/x86_64/nvfp4.h | build
	clang $(NV_OPTIONS) -O1 -g -fsanitize=address $(UNDEFINED) -fno-sanitize-recover=all $< -o $@
Q8_INPUTS := tests/inference/nv_q8.c kernels/nv_q8.h kernels/nvfp4.h tests/inference/targets.mk Makefile
Q8_REPLAY := python3 -BO tests/inference/inkling/test_q8.py
build/nvq8-portable: $(Q8_INPUTS) | build
	clang $(FLAGS) -Ikernels $< -lm -o $@
build/nvq8-split: $(Q8_INPUTS) | build
	clang $(FLAGS) -Ikernels -DNV_NEGATIVE_SPLIT $< -lm -o $@
build/nvq8-vnni: $(Q8_INPUTS) kernels/x86_64/nv_q8.h | build
	clang $(NV_OPTIONS) $< -lm -o $@
build/nvq8-gcc: $(Q8_INPUTS) kernels/x86_64/nv_q8.h | build
	gcc $(NV_OPTIONS) $< -lm -o $@
build/nvq8-sanitize: $(Q8_INPUTS) kernels/x86_64/nv_q8.h | build
	clang $(NV_OPTIONS) -O1 -g -fsanitize=address $(UNDEFINED) -fno-sanitize-recover=all $< -lm -o $@
build/nv-peak.so: tests/inference/nv_peak.c kernels/nv_q8_guard.h tests/inference/targets.mk Makefile | build
	clang $(FLAGS) -Ikernels -shared -fPIC $< -o $@
.PHONY: nvfp4-peak-all
nvfp4-peak-all: build/nv-peak.so
	python3 -BO tests/inference/inkling/test_peak.py $< --all-four
nvfp4-portable: build/nv-portable build/nvq8-portable build/nv-peak.so build/nvq8-split
	python3 -BO tests/inference/nv_reference.py
	python3 -BO tests/inference/test_nv_matrix.py portable $<
	$(Q8_REPLAY) portable build/nvq8-portable
	python3 -BO tests/inference/inkling/test_positions.py portable build/nvq8-portable
	python3 -BO tests/inference/inkling/test_fusion.py
	python3 -BO tests/inference/inkling/test_peak.py build/nv-peak.so
	python3 -BO tests/inference/inkling/guard_report.py build/nv-peak.so build/nvq8-split
nvfp4-vnni: build/nv-vnni build/nvq8-vnni
	python3 -BO tests/inference/test_nv_matrix.py vnni $<
	$(Q8_REPLAY) vnni build/nvq8-vnni
	python3 -BO tests/inference/inkling/test_positions.py vnni build/nvq8-vnni
nvfp4-extended: nvfp4-portable nvfp4-vnni build/nv-gcc build/nv-sanitize build/nvq8-gcc build/nvq8-sanitize
	python3 -BO tests/inference/test_nv_matrix.py vnni build/nv-gcc
	python3 -BO tests/inference/test_nv_matrix.py vnni build/nv-sanitize
	$(Q8_REPLAY) vnni build/nvq8-gcc
	$(Q8_REPLAY) vnni build/nvq8-sanitize

.PHONY: nvfp4-mutations
nvfp4-mutations: | build
	python3 -BO tests/inference/nv_mutations.py
nvfp4-extended: nvfp4-mutations

# Linux extended replay with VBMI. This uses a stronger ISA than the
# ordinary VNNI test. Unsupported hosts must not claim this coverage.
DIRECT_INPUTS := $(Q8_INPUTS) tests/inference/nv_direct_check.h kernels/x86_64/nv_q8.h kernels/x86_64/nv_q8_direct.h \
	tests/inference/nv_scale_check.h kernels/x86_64/nv_q8_scale.h kernels/x86_64/nv_q8_stream.h \
	tests/inference/nv_scale_probe.h tests/inference/nv_scale_probe.c
DIRECT_OPTIONS := $(NV_OPTIONS) -mavx512vbmi -mf16c -D_GNU_SOURCE -DNV_DIRECT
build/nvq8-direct: $(DIRECT_INPUTS) | build
	clang $(DIRECT_OPTIONS) $(filter %.c,$^) -lm -o $@
build/nvq8-direct-gcc: $(DIRECT_INPUTS) | build
	gcc $(DIRECT_OPTIONS) $(filter %.c,$^) -lm -o $@
build/nvq8-direct-sanitize: $(DIRECT_INPUTS) | build
	clang $(DIRECT_OPTIONS) -O1 -g -fsanitize=address $(UNDEFINED) -fno-sanitize-recover=all $(filter %.c,$^) -lm -o $@
.PHONY: nvfp4-direct nvfp4-scope
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: nvfp4-scope
endif
nvfp4-scope: build/nvq8-direct build/nvq8-direct-gcc
	python3 -BO tests/inference/inkling/scale_scope.py objects
nvfp4-direct: nvfp4-scope build/nvq8-direct-sanitize
	$(Q8_REPLAY) direct build/nvq8-direct
	$(Q8_REPLAY) direct build/nvq8-direct-gcc
	$(Q8_REPLAY) direct build/nvq8-direct-sanitize
	python3 -BO tests/inference/inkling/test_fusion.py --driver build/nvq8-direct
	python3 -BO tests/inference/inkling/test_positions.py direct build/nvq8-direct
	python3 -BO tests/inference/inkling/test_fusion.py --driver build/nvq8-direct-gcc
	python3 -BO tests/inference/inkling/test_positions.py direct build/nvq8-direct-gcc
	python3 -BO tests/inference/inkling/test_fusion.py --driver build/nvq8-direct-sanitize
	python3 -BO tests/inference/inkling/test_positions.py direct build/nvq8-direct-sanitize
	python3 -BO tests/inference/inkling/scale_scope.py run
	python3 -BO tests/inference/inkling/nv_scale_mutations.py
	python3 -BO tests/inference/inkling/test_hints.py

.PHONY: grid-scale grid-scale-mx
check portable-kernels: grid-scale
grid-scale: tests/inference/grid_scale.c | build
	clang $(FLAGS) -frounding-math $< -lm -o build/grid-scale
	./build/grid-scale
ifeq ($(ARCH),x86_64)
check: grid-scale-mx
endif
grid-scale-mx: tests/inference/grid_scale.c | build
	clang $(FLAGS) -frounding-math -march=x86-64-v3 -DNV_MXCSR $< -lm -o build/grid-scale-mx
	./build/grid-scale-mx
