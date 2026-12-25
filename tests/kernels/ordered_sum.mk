SIGNED_SRC := tests/kernels/ordered_sum.c tests/kernels/ordered_sum.mk Makefile \
	kernels/ordered_sum.h tests/kernels/mean_io.h kernels/square_mean.h
SIGNED_CC := $(FLAGS) -fno-math-errno -Ikernels
SIGNED_TEST := python3 -BO tests/kernels/ordered_sum.py
SIGNED_AVX512 := -march=x86-64 -mavx512f -mfma -mprefer-vector-width=512

build/signed-portable: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) -DAS_IF_SIGNED_FMA=0 $< -lm -o $@
build/signed-avx2: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) -march=x86-64 -mavx2 -mfma $< -lm -o $@
build/signed-avx512: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) $(SIGNED_AVX512) $< -lm -o $@
build/signed-gcc: $(SIGNED_SRC) | build
	gcc $(SIGNED_CC) $(SIGNED_AVX512) $< -lm -o $@
build/signed-sanitize: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) -DAS_IF_SIGNED_FMA=0 -O1 -g -fsanitize=address $(UNDEFINED) \
		-fno-sanitize-recover=all $< -lm -o $@

build/signed-fma-%: $(SIGNED_SRC) | build
	clang $(SIGNED_CC) -DAS_IF_SIGNED_FMA=$* $< -lm -o $@

.PHONY: signed-faults signed-portable signed-avx2 signed-avx512 signed-extended
check portable-kernels: signed-portable
ifeq ($(ARCH),x86_64)
check: signed-avx2 signed-avx512
endif
signed-portable: build/signed-portable
	$(SIGNED_TEST) --fma 0 portable $< --mutations
	python3 -B tests/kernels/signed_record.py
signed-avx2: build/signed-avx2
	$(SIGNED_TEST) --fma 3 avx2 $<
signed-avx512: build/signed-avx512
	$(SIGNED_TEST) --fma 3 avx512 $<
signed-faults: | build
	python3 -BO tests/kernels/ordered_sum_faults.py
signed-extended: signed-faults signed-portable signed-avx2 signed-avx512 build/signed-gcc build/signed-sanitize \
		build/signed-fma-1 build/signed-fma-2 build/signed-fma-3
	for mask in 1 2 3; do $(SIGNED_TEST) --fma $$mask portable build/signed-fma-$$mask; done
	$(SIGNED_TEST) --fma 3 avx512 build/signed-gcc
	$(SIGNED_TEST) --fma 0 portable build/signed-sanitize

.PHONY: loss-orders
check portable-kernels: loss-orders
loss-orders: | build
	clang $(FLAGS) -fno-builtin-expf -fno-builtin-logf tests/kernels/loss.c \
		-lmpfr -lgmp -lm -o build/rows-loss
	python3 -BO benchmarks/rows_loss.py build/rows-loss

.PHONY: one-plus one-plus-full
check portable-kernels: one-plus
build/one-plus: tests/kernels/one_plus.c kernels/one_plus.h tests/kernels/ordered_sum.mk Makefile | build
	clang $(FLAGS) -Ikernels $< -lm -o $@
one-plus: build/one-plus
	python3 -BO tests/kernels/one_plus.py $<
one-plus-full: build/one-plus
	python3 -BO tests/kernels/one_plus.py $< --full
