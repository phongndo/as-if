SQ_INPUTS := tests/kernels/ordered_sq.c tests/kernels/ordered_sq_visits.c
SQ_DEPS := $(SQ_INPUTS) kernels/ordered_sq.h kernels/x86_64/ordered_sq.h tests/kernels/ordered_sq.mk Makefile
SQ_X86 := -march=x86-64 -mavx2 -mfma -mpclmul -mpopcnt
SQ_REPLAY := python3 -BO tests/kernels/ordered_sq.py
SQ_SAN := -O1 -g -fsanitize=address $(UNDEFINED) -fno-sanitize-recover=all

build/sq-portable: $(SQ_DEPS) | build
	clang $(FLAGS) -Ikernels -DAS_IF_SQ_PORTABLE $(SQ_INPUTS) -lm -o $@
build/sq-avx2: $(SQ_DEPS) | build
	clang $(FLAGS) -Ikernels $(SQ_X86) $(SQ_INPUTS) -lm -o $@
build/sq-avx512: $(SQ_DEPS) | build
	clang $(FLAGS) -Ikernels $(SQ_X86) -mavx512f $(SQ_INPUTS) -lm -o $@
build/sq-gcc: $(SQ_DEPS) | build
	gcc $(FLAGS) -Ikernels $(SQ_X86) -mavx512f $(SQ_INPUTS) -lm -o $@
build/sq-sanitize: $(SQ_DEPS) | build
	clang $(FLAGS) -Ikernels $(SQ_X86) -mavx512f $(SQ_SAN) $(SQ_INPUTS) -lm -o $@

.PHONY: sq-portable sq-avx2 sq-avx512 sq-extended
check portable-kernels: sq-portable
ifeq ($(ARCH),x86_64)
check: sq-avx2 sq-avx512
endif
sq-portable: build/sq-portable
	$(SQ_REPLAY) portable $< --mutations
sq-avx2: build/sq-avx2
	$(SQ_REPLAY) avx2 $<
sq-avx512: build/sq-avx512
	$(SQ_REPLAY) avx512 $<
sq-extended: sq-portable sq-avx2 sq-avx512 build/sq-gcc build/sq-sanitize
	$(SQ_REPLAY) avx512 build/sq-gcc
	$(SQ_REPLAY) avx512 build/sq-sanitize
