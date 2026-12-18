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

MATRIX_SRC := benchmarks/llama.c benchmarks/matrix.c
MATRIX_FLAGS := $(LLAMA_INC) -isystem $(LLAMA_DIR)/ggml/src -isystem $(LLAMA_DIR)/ggml/src/ggml-cpu \
	-DSTOCK -DMATRIX -Wl,--export-dynamic

build/test-ggml-dot: $(DOT_DEPS) $(LLAMA_LIB) benchmarks/llama.mk
	clang $(FLAGS) $(LLAMA_INC) -DGGML $< build/dot-x86_64.o $(LLAMA_LINK) -o $@

.PHONY: ggml-dot
ggml-dot: build/test-ggml-dot
	./$<

build/smol-all: $(SMOL_DEPS)
	$(ROW_CC) $(LLAMA_INC) -DSTOCK -DALL_LOGITS $< $(SMOL_LIBS) -o $@

build/matrix-trace build/matrix-all: $(SMOL_DEPS) $(MATRIX_SRC)
	$(ROW_CC) $(MATRIX_FLAGS) -DMATRIX_TRACE $(if $(filter build/matrix-all,$@),-DALL_LOGITS) \
		$(MATRIX_SRC) $(SMOL_LIBS) -o $@

.PHONY: matrix-check
matrix-check: build/smol-stock build/smol-all build/matrix-trace build/matrix-all
	python3 -B benchmarks/matrix.py
