# Keep the source path and function names identical through code generation.
# Rename symbols only afterwards. Link both orders of the very same objects.
OB_ARMS := stock prepared gcc optimized
OB_FLAGS := $(FLAGS) -march=znver5 -fno-math-errno -fPIC -ffunction-sections
OB_DEPS := benchmarks/ordered.mk Makefile
OB_prepare := build/PrepareOnly.so
OB_OBJS := $(MB_OBJS) build/loop-scale.o $(foreach a,$(OB_ARMS),build/adapt-$(a).o build/loop-$(a).o)
OB_LIBS := build/ordered.so build/ordered-alt.so

$(OB_prepare): benchmarks/ordered_prepare.cpp llvm/targets.mk $(OB_DEPS) | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

build/loop-prepared.o: PLUG := -fpass-plugin=$(OB_prepare)
build/loop-optimized.o: PLUG := -fpass-plugin=$(ORDERED_PASS)
build/loop-%.o: tests/llvm/ordered_mean.c $(OB_prepare) $(ORDERED_PASS) $(OB_DEPS) | build
	$(if $(filter gcc,$*),gcc,clang) $(OB_FLAGS) $(PLUG) -c $< -o $@.orig
	llvm-objcopy --redefine-sym normalize_rows=loop_$* --redefine-sym square_sum=sum_$* \
		--redefine-sym square_mean=mean_$* --dump-section .text.normalize_rows=$@.body $@.orig $@

build/loop-scale.o: benchmarks/ordered_scale.c kernels/observed_scale.h kernels/square_mean.h $(OB_DEPS) $(MB_DEPS) mean-abi
	clang $(MB_CFLAGS) -c $< -o $@

build/adapt-%.o: benchmarks/ordered_wrap.c $(OB_DEPS) $(MB_DEPS) mean-abi
	clang $(MB_CFLAGS) -DARM=$* -DLOOP=loop_$* -c $< -o $@

$(OB_LIBS): $(OB_OBJS)
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@

.PHONY: ordered-bench
ordered-bench: $(OB_LIBS)
	cmp build/loop-stock.o.body build/loop-prepared.o.body
