# Optional public benchmarks; none of these targets is part of `make check`.
LLAMA_REF := 9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567
LLAMA_DIR := .local/llama.cpp-$(LLAMA_REF)
LLAMA_BIN := build/llama/bin
LLAMA_LIB := $(LLAMA_BIN)/libllama.so
LLAMA_ENV := env -u NIX_ENFORCE_NO_NATIVE GIT_CEILING_DIRECTORIES="$(CURDIR)/.local"
LLAMA_OPT := -O3 -DNDEBUG -march=native -fno-fast-math -ffp-contract=off -fno-lto
LLAMA_INC := -I$(LLAMA_DIR)/include -I$(LLAMA_DIR)/ggml/include
LLAMA_LINK := -L$(LLAMA_BIN) -Wl,-rpath,$(CURDIR)/$(LLAMA_BIN) -lggml-cpu -lggml-base -lggml

.PHONY: llama-fetch smol-fetch llama-build ggml-rows
llama-fetch:
	python3 tools/reference.py llama

smol-fetch:
	python3 tools/reference.py smol

llama-build: llama-fetch | build
	$(LLAMA_ENV) cmake -G Ninja -S $(LLAMA_DIR) -B build/llama \
		-DCMAKE_BUILD_TYPE=Release -DCMAKE_EXPORT_COMPILE_COMMANDS=ON \
		-DBUILD_SHARED_LIBS=ON -DLLAMA_BUILD_COMMON=OFF -DLLAMA_BUILD_TESTS=OFF \
		-DLLAMA_BUILD_TOOLS=OFF -DLLAMA_BUILD_EXAMPLES=OFF -DLLAMA_BUILD_APP=OFF \
		-DLLAMA_BUILD_SERVER=OFF -DLLAMA_OPENSSL=OFF -DGGML_NATIVE=ON \
		-DGGML_OPENMP=OFF -DGGML_BLAS=OFF -DGGML_CCACHE=OFF \
		-DGGML_BUILD_COMMIT=9f7ebbcb92 -DLLAMA_BUILD_COMMIT=9f7ebbcb92 \
		-DCMAKE_C_FLAGS_RELEASE='$(LLAMA_OPT)' -DCMAKE_CXX_FLAGS_RELEASE='$(LLAMA_OPT)'
	$(LLAMA_ENV) cmake --build build/llama --target llama -j2

build/test-ggml: tests/kernels/ggml.c tests/kernels/vectors.h $(LLAMA_LIB) benchmarks/llama.mk
	$(ROW_CC) $(LLAMA_INC) $< $(LLAMA_LINK) -o $@

ggml-rows: build/test-ggml
	./$<
	llvm-objdump -d --disassemble-symbols=ggml_fp32_to_bf16_row,ggml_fp32_to_bf16_row_ref \
		$(LLAMA_BIN)/libggml-base.so > build/ggml-base.dis
	llvm-objdump -d --disassemble-symbols=ggml_cpu_fp32_to_bf16 \
		$(LLAMA_BIN)/libggml-cpu.so > build/ggml-cpu.dis
	grep -q vcvtne2ps2bf16 build/ggml-base.dis

SMOL_LIBS := -lllama $(LLAMA_LINK) -ldl
SMOL_DEPS := benchmarks/llama.c benchmarks/clock.h tests/kernels/vectors.h tests/kernels/live.h $(LLAMA_LIB) benchmarks/llama.mk
SMOL_ASM := build/row-x86_64.o
SMOL_OVERRIDE := -DCONVERTER='"as_if_bf16_row"' -DROW_TEXT -Wl,--export-dynamic

build/smol-stock: $(SMOL_DEPS)
	$(ROW_CC) $(LLAMA_INC) -DSTOCK $< $(SMOL_LIBS) -o $@

build/smol-trace: $(SMOL_DEPS) $(SMOL_ASM)
	$(ROW_CC) $(LLAMA_INC) -DTRACE $(SMOL_OVERRIDE) $< $(SMOL_ASM) $(SMOL_LIBS) -o $@

build/smol-time: $(SMOL_DEPS) $(SMOL_ASM)
	$(ROW_CC) $(LLAMA_INC) -DTIMING $(SMOL_OVERRIDE) $< $(SMOL_ASM) $(SMOL_LIBS) -o $@

build/smol-trace-pair64: $(SMOL_DEPS) experiments/bf16/schedule.S build/packed.o
	$(ROW_CC) $(LLAMA_INC) -DTRACE -DCONVERTER='"pair64"' -Wl,--export-dynamic $< \
		experiments/bf16/schedule.S build/packed.o $(SMOL_LIBS) -o $@

.PHONY: smol-check smol-text
smol-text: proof build/smol-trace build/smol-time
	python3 tools/check_text.py AsIf.X86.BF16Row.bytes as_if_bf16_row $(SMOL_ASM) build/smol-trace build/smol-time

smol-check: smol-text build/smol-stock
	python3 -B benchmarks/llama.py --check

MATRIX_TILES := $(DOT_TILES) build/fixed.o
MATRIX_SRC := benchmarks/llama.c benchmarks/matrix.c build/product.o $(MATRIX_TILES)
PRODUCT_DEPS := experiments/matrix/product.h experiments/matrix/fixed.h experiments/matrix/range.h experiments/matrix/batch24.h \
	kernels/x86_64/dot.h kernels/x86_64/fixed.h build/fixed.inc benchmarks/llama.mk
MATRIX_DEPS := $(PRODUCT_DEPS) benchmarks/matrix.h $(DOT_HEADERS) tests/kernels/ggml_text.h $(FIXED_HEADERS)
MATRIX_FLAGS := -Ibuild $(LLAMA_INC) -isystem $(LLAMA_DIR)/ggml/src -isystem $(LLAMA_DIR)/ggml/src/ggml-cpu \
	-DSTOCK -DMATRIX -Wl,--export-dynamic

build/test-ggml-dot: $(DOT_DEPS) $(LLAMA_LIB) tests/kernels/ggml_text.h benchmarks/llama.mk
	clang $(FLAGS) $(LLAMA_INC) -DGGML $< $(DOT_TILES) $(LLAMA_LINK) -ldl -o $@

.PHONY: ggml-dot
ggml-dot: build/test-ggml-dot
	./$<

build/test-ggml-fixed: $(FIXED_DEPS) $(LLAMA_LIB) tests/kernels/ggml_text.h benchmarks/llama.mk
	clang $(FLAGS) -Ibuild $(LLAMA_INC) -DGGML $< build/fixed.o $(LLAMA_LINK) -ldl -o $@

.PHONY: ggml-fixed fixed-library
ggml-fixed: build/test-ggml-fixed
	./$<

fixed-library: fixed-replay library-text ggml-fixed
	python3 -B tools/check_fixed.py --library build/test-ggml-fixed

build/smol-all: $(SMOL_DEPS)
	$(ROW_CC) $(LLAMA_INC) -DSTOCK -DALL_LOGITS $< $(SMOL_LIBS) -o $@

build/product.o: experiments/matrix/product.c $(PRODUCT_DEPS) | build
	$(ROW_CC) -Ibuild -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/matrix-trace build/matrix-all: $(SMOL_DEPS) $(MATRIX_SRC) $(MATRIX_DEPS)
	$(ROW_CC) $(MATRIX_FLAGS) -DMATRIX_TRACE $(if $(filter build/matrix-all,$@),-DALL_LOGITS) \
		$(MATRIX_SRC) $(SMOL_LIBS) -o $@

PRODUCT_TEST := tests/kernels/product.c tests/kernels/matrix_cases.h $(MATRIX_TILES) benchmarks/matrix.c $(LLAMA_LIB) $(MATRIX_DEPS)
build/test-product: $(PRODUCT_TEST) build/product.o
	$(ROW_CC) $(MATRIX_FLAGS) -DMATRIX_GUARDS $< benchmarks/matrix.c build/product.o $(MATRIX_TILES) $(LLAMA_LINK) -ldl -o $@

build/test-product-ubsan: $(PRODUCT_TEST) experiments/matrix/product.c
	$(ROW_CC) $(MATRIX_FLAGS) -DMATRIX_GUARDS -O2 -fsanitize=undefined -fsanitize-trap=all \
		$< benchmarks/matrix.c experiments/matrix/product.c $(MATRIX_TILES) $(LLAMA_LINK) -ldl -o $@

.PHONY: matrix-ubsan
matrix-ubsan: build/test-product-ubsan
	./$<

build/panel-isa: tests/isa/panel.c tests/isa/fixed_calls.h build/product.o $(PRODUCT_DEPS)
	$(ROW_CC) -Ibuild $< build/product.o -o $@

.PHONY: panel-isa
panel-isa: proof build/panel-isa
	./build/panel-isa | lake env lean -DwarningAsError=true --run tests/isa/Panel.lean
	./build/panel-isa --fixed | lake env lean -DwarningAsError=true --run tests/isa/FixedPanel.lean

.PHONY: matrix-check matrix-text matrix-products matrix-sweep bench-matrix
matrix-products: build/test-product
	./$<

matrix-text: proof build/matrix-trace build/matrix-all build/test-product build/test-ggml-dot
	$(call CHECK_TILES,build/matrix-trace build/matrix-all build/test-product build/test-ggml-dot)
	python3 -B tools/check_fixed.py --mapped-only build/matrix-trace build/matrix-all build/test-product

matrix-check: matrix-text panel-isa matrix-products build/smol-stock build/smol-all
	python3 -B benchmarks/matrix.py

matrix-sweep: matrix-text panel-isa build/smol-stock build/smol-all
	python3 -B benchmarks/matrix.py --sweep

MATRIX_TIME := build/matrix-time build/matrix-alt build/matrix-full build/matrix-full-alt
$(MATRIX_TIME): $(SMOL_DEPS) $(MATRIX_SRC) $(MATRIX_DEPS) benchmarks/inference_wait.h
	$(ROW_CC) $(MATRIX_FLAGS) -DTIMING $(if $(filter build/matrix-full%,$@),-DALL_LOGITS) \
		$(if $(filter %-alt,$@),build/fixed.o build/dot-narrow.o build/dot-x86_64.o build/product.o benchmarks/matrix.c benchmarks/llama.c,$(MATRIX_SRC)) \
		$(SMOL_LIBS) -o $@

bench-matrix: matrix-check library-isa $(MATRIX_TIME)
	$(call CHECK_TILES,$(MATRIX_TIME))
	python3 -B tools/check_fixed.py --mapped-only $(MATRIX_TIME)
	python3 -B benchmarks/matrix_time.py --check

.PHONY: bench-tiles
TILES_CPU ?= 11
bench-tiles: bench-matrix fixed-library
	python3 -B benchmarks/tiles.py --cpu $(TILES_CPU) --check

.PHONY: library-text library-isa
build/library-isa: tests/isa/library.c tests/isa/library.S tests/kernels/live.h tests/kernels/ggml_text.h $(LLAMA_LIB) benchmarks/llama.mk
	clang $(FLAGS) $< tests/isa/library.S $(LLAMA_LINK) -ldl -o $@

LIBRARY_TESTS := build/library-isa build/test-ggml-dot build/test-product build/matrix-trace build/matrix-all $(MATRIX_TIME)
library-text: proof $(LIBRARY_TESTS)
	python3 -B tools/check_library.py $(LLAMA_BIN)/libggml-cpu.so $(LIBRARY_TESTS)

library-isa: library-text
	./build/library-isa | lake env lean --run tests/isa/Library.lean

GREEDY := experiments/greedy
GREEDY_DRIVER := benchmarks/greedy.c $(GREEDY)/verify.c
GREEDY_UPSTREAM := build/ngram-map.o build/greedy-ngram.o
GREEDY_COMMON := $(GREEDY_DRIVER) $(GREEDY)/verify.h benchmarks/inference_wait.h benchmarks/clock.h \
	tests/kernels/live.h tests/kernels/ggml_text.h $(LLAMA_LIB) benchmarks/llama.mk $(GREEDY_UPSTREAM)
GREEDY_CPP := $(LLAMA_ENV) clang++ -std=c++17 $(LLAMA_OPT) -ffunction-sections -fdata-sections \
	$(LLAMA_INC) -isystem $(LLAMA_DIR)/common
GREEDY_LINK := $(GREEDY_UPSTREAM) -Wl,--gc-sections -lstdc++ $(SMOL_LIBS)
GREEDY_IMPL := benchmarks/matrix.c build/product.o $(MATRIX_TILES)
GREEDY_BINS := build/greedy build/greedy-alt
GREEDY_HEADERS := $(LLAMA_DIR)/common/common.h $(LLAMA_DIR)/common/log.h $(LLAMA_DIR)/common/ngram-map.h

build/ngram-map.o: $(LLAMA_DIR)/common/ngram-map.cpp $(GREEDY_HEADERS) benchmarks/llama.mk | build
	$(GREEDY_CPP) -c $< -o $@

build/greedy-ngram.o: benchmarks/greedy_ngram.cpp $(GREEDY_HEADERS) benchmarks/llama.mk | build
	$(GREEDY_CPP) -Wall -Wextra -Werror -c $< -o $@

build/greedy-plain: $(GREEDY_COMMON)
	$(ROW_CC) $(LLAMA_INC) -DPLAIN $(GREEDY_DRIVER) $(GREEDY_LINK) -o $@

build/greedy-reject: $(GREEDY_COMMON)
	$(ROW_CC) $(LLAMA_INC) -DPLAIN -DREJECTION_CONTROL $(GREEDY_DRIVER) $(GREEDY_LINK) -o $@

$(GREEDY_BINS): $(GREEDY_COMMON) $(GREEDY_IMPL) $(MATRIX_DEPS)
	$(ROW_CC) $(MATRIX_FLAGS) \
		$(if $(filter %-alt,$@),build/fixed.o build/dot-narrow.o build/dot-x86_64.o build/product.o \
			benchmarks/matrix.c $(GREEDY)/verify.c benchmarks/greedy.c,$(GREEDY_DRIVER) $(GREEDY_IMPL)) \
		$(GREEDY_LINK) -o $@

build/greedy-sanitize: $(GREEDY_COMMON) $(MATRIX_TILES) $(MATRIX_DEPS) benchmarks/matrix.c experiments/matrix/product.c
	$(ROW_CC) $(MATRIX_FLAGS) -O2 -fsanitize=address,undefined -fno-sanitize-recover=all \
		$(GREEDY_DRIVER) benchmarks/matrix.c experiments/matrix/product.c $(MATRIX_TILES) $(GREEDY_LINK) -o $@

.PHONY: greedy-text
greedy-text: proof build/greedy-plain $(GREEDY_BINS)
	$(call CHECK_TILES,$(GREEDY_BINS))
	python3 -B tools/check_fixed.py --mapped-only $(GREEDY_BINS)
	python3 -B tools/check_library.py $(LLAMA_BIN)/libggml-cpu.so build/greedy-plain $(GREEDY_BINS)

.PHONY: greedy-reference greedy-boundary greedy-check greedy-sanitize
greedy-reference: build/greedy-plain
	python3 -B benchmarks/greedy_check.py --cpu $(TILES_CPU) --stage reference

greedy-boundary: build/greedy-plain $(GREEDY_BINS) build/smol-stock
	python3 -B benchmarks/greedy_check.py --cpu $(TILES_CPU) --stage boundaries

greedy-check: greedy-text build/smol-stock
	python3 -B benchmarks/greedy_check.py --cpu $(TILES_CPU)

greedy-sanitize: build/greedy-sanitize build/greedy-plain build/smol-stock
	python3 -B benchmarks/greedy_check.py --cpu $(TILES_CPU) --stage sanitize

build/test-greedy build/test-greedy-sanitize: tests/kernels/greedy.c $(GREEDY)/verify.c $(GREEDY)/verify.h benchmarks/llama.mk | build
	$(ROW_CC) $(if $(filter %-sanitize,$@),-O2 -fsanitize=address -fsanitize=undefined -fno-sanitize-recover=all) \
		$< $(GREEDY)/verify.c -o $@

.PHONY: greedy-native greedy-isa
greedy-native: build/test-greedy build/test-greedy-sanitize
	./build/test-greedy
	./build/test-greedy-sanitize

greedy-isa: proof build/test-greedy
	./build/test-greedy --emit | lake env lean -DwarningAsError=true --run tests/isa/Greedy.lean

.PHONY: bench-greedy
bench-greedy: greedy-native greedy-isa greedy-check greedy-sanitize
	python3 -B benchmarks/greedy_time.py --cpu $(TILES_CPU) --check

RETAINED_DEPS := benchmarks/retained.c benchmarks/rejected.h benchmarks/inference_wait.h $(LLAMA_LIB) benchmarks/llama.mk \
	tests/kernels/ggml_text.h tests/kernels/live.h
build/retained-plain: $(RETAINED_DEPS)
	$(ROW_CC) $(LLAMA_INC) -DPLAIN $< $(SMOL_LIBS) -o $@

build/retained: $(RETAINED_DEPS) $(GREEDY_IMPL) $(MATRIX_DEPS)
	$(ROW_CC) $(MATRIX_FLAGS) $< $(GREEDY_IMPL) $(SMOL_LIBS) -o $@

build/retained-sanitize: $(RETAINED_DEPS) $(MATRIX_TILES) $(MATRIX_DEPS) benchmarks/matrix.c experiments/matrix/product.c
	$(ROW_CC) $(MATRIX_FLAGS) -O2 -fsanitize=address,undefined -fno-sanitize-recover=all \
		$< benchmarks/matrix.c experiments/matrix/product.c $(MATRIX_TILES) $(SMOL_LIBS) -o $@

.PHONY: retained-text retained-isa retained-check retained-sanitize retained-swaps
retained-text: proof build/retained build/retained-plain
	$(call CHECK_TILES,build/retained)
	python3 -B tools/check_fixed.py --mapped-only build/retained
	python3 -B tools/check_library.py $(LLAMA_BIN)/libggml-cpu.so build/retained-plain build/retained

retained-isa: proof build/retained-plain
	taskset -c $(TILES_CPU) ./build/retained-plain .local/refs/smol-bf16.gguf $(TILES_CPU) --one | \
		lake env lean -s 131072 -DwarningAsError=true --run tests/isa/Retained.lean

retained-check: retained-text retained-isa build/greedy-plain build/greedy build/smol-all
	python3 -B benchmarks/retained.py --cpu $(TILES_CPU)
	python3 -B benchmarks/retained.py --cpu $(TILES_CPU) --scan

retained-sanitize: build/retained-sanitize build/retained-plain build/greedy-plain build/greedy-sanitize build/smol-all
	python3 -B benchmarks/retained.py --cpu $(TILES_CPU) --sanitize

retained-swaps: build/retained build/retained-sanitize
	python3 -B benchmarks/retained.py --cpu $(TILES_CPU) --swap
	python3 -B benchmarks/retained.py --cpu $(TILES_CPU) --swap --sanitize

.PHONY: rejected rejected-sanitize rejected-sweep rejected-isa
rejected-isa: proof build/retained
	python3 -B benchmarks/rejected.py --cpu $(TILES_CPU) --emit | \
		lake env lean -s 131072 -DwarningAsError=true --run tests/isa/Rejected.lean

rejected rejected-sanitize rejected-sweep: build/greedy-reject
rejected: build/retained build/retained-plain build/greedy build/greedy-plain
	python3 -B benchmarks/rejected.py --cpu $(TILES_CPU)

rejected-sanitize: build/retained-sanitize build/retained-plain build/greedy-sanitize build/greedy-plain
	python3 -B benchmarks/rejected.py --cpu $(TILES_CPU) --sanitize

rejected-sweep: build/retained build/retained-plain build/greedy build/greedy-plain
	python3 -B benchmarks/rejected.py --cpu $(TILES_CPU) --sweep
