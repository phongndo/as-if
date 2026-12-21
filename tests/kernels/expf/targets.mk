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
