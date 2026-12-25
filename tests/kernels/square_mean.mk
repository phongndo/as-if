MEAN_SRC := tests/kernels/square_mean.c
MEAN_DEPS := tests/kernels/mean_io.h kernels/square_mean.h tests/kernels/square_mean.mk Makefile
MEAN_CC := $(FLAGS) -fno-math-errno -Ikernels
MEAN_REPLAY := python3 -BO tests/kernels/square_mean.py
MEAN_SAN := -O1 -g -fsanitize=address $(UNDEFINED) -fno-sanitize-recover=all

define mean_build_matrix
build/$(1)-portable: $(2) $(MEAN_DEPS) | build
	clang $(MEAN_CC) -DAS_IF_MEAN_PORTABLE $$< -lm -o $$@
build/$(1)-avx2: $(2) $(MEAN_DEPS) | build
	clang $(MEAN_CC) -march=x86-64 -mavx2 $$< -lm -o $$@
build/$(1)-avx512: $(2) $(MEAN_DEPS) | build
	clang $(MEAN_CC) -march=x86-64 -mavx512f $$< -lm -o $$@
build/$(1)-gcc: $(2) $(MEAN_DEPS) | build
	gcc $(MEAN_CC) -march=x86-64 -mavx512f $$< -lm -o $$@
build/$(1)-sanitize: $(2) $(MEAN_DEPS) | build
	clang $(MEAN_CC) -march=x86-64 -mavx512f $(MEAN_SAN) $$< -lm -o $$@
endef
$(eval $(call mean_build_matrix,mean,$(MEAN_SRC)))
$(eval $(call mean_build_matrix,scale,tests/kernels/observed_scale.c kernels/observed_scale.h))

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

SCALE_REPLAY := python3 -BO tests/kernels/observed_scale.py

.PHONY: scale-portable scale-avx2 scale-avx512 scale-extended
check portable-kernels: scale-portable
ifeq ($(ARCH),x86_64)
check: scale-avx2 scale-avx512
endif
scale-portable: build/scale-portable
	$(SCALE_REPLAY) portable $<
scale-avx2: build/scale-avx2
	$(SCALE_REPLAY) avx2 $<
scale-avx512: build/scale-avx512
	$(SCALE_REPLAY) avx512 $<
scale-extended: scale-portable scale-avx2 scale-avx512 build/scale-gcc build/scale-sanitize
	$(SCALE_REPLAY) avx512 build/scale-gcc
	$(SCALE_REPLAY) avx512 build/scale-sanitize
