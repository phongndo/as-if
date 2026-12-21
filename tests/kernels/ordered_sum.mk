SIGNED_SRC := tests/kernels/ordered_sum.c tests/kernels/ordered_sum.mk Makefile \
	kernels/ordered_sum.h tests/kernels/mean_io.h kernels/square_mean.h
SIGNED_CC := $(FLAGS) -fno-math-errno -Ikernels
SIGNED_TEST := python3 -BO tests/kernels/ordered_sum.py
SIGNED_AVX512 := -march=x86-64 -mavx512f -mfma -mprefer-vector-width=512

build/signed-portable: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) $< -lm -o $@
build/signed-avx2: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) -march=x86-64 -mavx2 -mfma $< -lm -o $@
build/signed-avx512: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) $(SIGNED_AVX512) $< -lm -o $@
build/signed-gcc: $(SIGNED_SRC) | build
	gcc $(SIGNED_CC) $(SIGNED_AVX512) $< -lm -o $@
build/signed-sanitize: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) -O1 -g -fsanitize=address,undefined \
		-fno-sanitize-recover=all $< -lm -o $@

.PHONY: signed-faults signed-portable signed-avx2 signed-avx512 signed-extended
check portable-kernels: signed-portable
ifeq ($(ARCH),x86_64)
check: signed-avx2 signed-avx512
endif
signed-portable: build/signed-portable
	$(SIGNED_TEST) portable $< --mutations
signed-avx2: build/signed-avx2
	$(SIGNED_TEST) avx2 $<
signed-avx512: build/signed-avx512
	$(SIGNED_TEST) avx512 $<
signed-faults: | build
	python3 -BO tests/kernels/ordered_sum_faults.py
signed-extended: signed-faults signed-portable signed-avx2 signed-avx512 build/signed-gcc build/signed-sanitize
	$(SIGNED_TEST) avx512 build/signed-gcc
	$(SIGNED_TEST) portable build/signed-sanitize
