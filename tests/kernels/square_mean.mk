MEAN_SRC := tests/kernels/square_mean.c
MEAN_DEPS := $(MEAN_SRC) kernels/square_mean.h tests/kernels/square_mean.mk Makefile
MEAN_CC := $(FLAGS) -fno-math-errno -Ikernels
MEAN_REPLAY := python3 -BO tests/kernels/square_mean.py
MEAN_SAN := -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all

build/mean-portable: $(MEAN_DEPS) | build
	clang $(MEAN_CC) -DAS_IF_MEAN_PORTABLE $< -lm -o $@
build/mean-avx2: $(MEAN_DEPS) | build
	clang $(MEAN_CC) -march=x86-64 -mavx2 $< -lm -o $@
build/mean-avx512: $(MEAN_DEPS) | build
	clang $(MEAN_CC) -march=x86-64 -mavx512f $< -lm -o $@
build/mean-gcc: $(MEAN_DEPS) | build
	gcc $(MEAN_CC) -march=x86-64 -mavx512f $< -lm -o $@
build/mean-sanitize: $(MEAN_DEPS) | build
	clang $(MEAN_CC) -march=x86-64 -mavx512f $(MEAN_SAN) $< -lm -o $@

.PHONY: mean-portable mean-avx2 mean-avx512 mean-extended
check portable-kernels: mean-portable
ifeq ($(ARCH),x86_64)
check: mean-avx2 mean-avx512
endif
mean-portable: build/mean-portable
	$(MEAN_REPLAY) portable $< --mutations
mean-avx2: build/mean-avx2
	$(MEAN_REPLAY) avx2 $<
mean-avx512: build/mean-avx512
	$(MEAN_REPLAY) avx512 $<
mean-extended: mean-portable mean-avx2 mean-avx512 build/mean-gcc build/mean-sanitize
	$(MEAN_REPLAY) avx512 build/mean-gcc
	$(MEAN_REPLAY) avx512 build/mean-sanitize
