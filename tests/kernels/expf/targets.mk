EXP_TEST := tests/kernels/expf
EXP_OPTIONS := $(FLAGS) -fno-builtin-expf

build/expf-oracle: $(EXP_TEST)/oracle.c $(EXP_TEST)/targets.mk Makefile | build
	clang $(FLAGS) $< -lmpfr -lgmp -o $@

build/expf-table: $(EXP_TEST)/table.c $(EXP_TEST)/targets.mk Makefile | build
	clang $(FLAGS) $< -lmpfr -lgmp -o $@

build/expf-lib: $(EXP_TEST)/lib.c $(EXP_TEST)/targets.mk Makefile | build
	clang $(EXP_OPTIONS) $< -lm -ldl -o $@

.PHONY: expf-design
check portable-kernels: expf-design
expf-design: build/expf-table build/expf-oracle
	python3 -BO $(EXP_TEST)/test_design.py

EXP_LIB := kernels/x86_64
EXP_HEADERS := $(EXP_LIB)/expf_round.h $(EXP_LIB)/expf_round.inc $(EXP_LIB)/expf_x86.h $(EXP_LIB)/expf_fma.h
EXP_ARRAY := $(EXP_TEST)/methods.c $(EXP_TEST)/methods.h $(EXP_TEST)/targets.mk $(EXP_HEADERS) Makefile
EXP_CC := $(EXP_OPTIONS) -fno-builtin-exp -I$(EXP_LIB)

build/expf-v3-clang.o build/expf-v3-gcc.o: build/expf-v3-%.o: $(EXP_ARRAY) | build
	$* $(EXP_CC) -DWIDTH=4 -march=x86-64-v3 -c $< -o $@
build/expf-v4-clang.o build/expf-v4-gcc.o: build/expf-v4-%.o: $(EXP_ARRAY) | build
	$* $(EXP_CC) -DWIDTH=8 -march=x86-64-v4 -c $< -o $@
build/expf-controls-clang.o build/expf-controls-gcc.o: build/expf-controls-%.o: $(EXP_ARRAY) $(EXP_LIB)/math_core_cr.h $(EXP_LIB)/math_core_avx512.h | build
	$* $(EXP_CC) -DWIDTH=16 -march=x86-64-v4 -Wno-unknown-pragmas -c $< -o $@
build/expf-compare-clang build/expf-compare-gcc: build/expf-compare-%: $(EXP_TEST)/compare.c build/expf-v3-%.o build/expf-v4-%.o build/expf-controls-%.o
	$* $(EXP_CC) -march=x86-64 $^ -lmvec -lm -o $@

build/expf-contractions: $(EXP_TEST)/contractions.c $(EXP_HEADERS) $(EXP_TEST)/targets.mk Makefile | build
	clang $(EXP_CC) -march=x86-64-v4 $< -lm -o $@
.PHONY: expf-binaries
expf-binaries: build/expf-compare-clang build/expf-compare-gcc build/expf-lib build/expf-contractions
