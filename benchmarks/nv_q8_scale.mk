# Single translation unit per implementation and compiler. Both layouts
# link the same objects, including the earlier matched row dispatcher.
NVQS_split := -DROW=asif_nv_q8_split
NVQS_late := -DROW=asif_nv_q8_late
NVQS_interleave := -DROW=asif_nv_q8_interleave
NVQS_plain := -DROW=asif_nv_q8_vec_dot
NVQS_raw := -DMATRIX=asif_nv_q8_direct
NVQS_scaled := -DMATRIX=asif_nv_q8_scaled
NVQS_grouped := -DMATRIX=asif_nv_q8_grouped
NVQS_VARIANTS := split late interleave raw scaled grouped
NVQS_NEW := $(addprefix c_,$(NVQS_VARIANTS)) g_plain $(addprefix g_,$(NVQS_VARIANTS))
NVQS_OBJS := $(PIN_TIMED) $(addprefix build/nvqs-,$(addsuffix .o,$(NVQS_NEW)))
NVQS_LIBS := build/nvqs.so build/nvqs-alt.so
build/nvqs-%.o: benchmarks/nv_q8_scale.c benchmarks/nv_q8_scale.mk $(NVQ_DEPS) \
		kernels/nv_q8.h kernels/nvfp4.h kernels/x86_64/nv_q8_direct.h \
		kernels/x86_64/nv_q8_scale.h | build
	$(if $(filter c_%,$*),clang,gcc) $(NVQ_FLAGS) -falign-functions=64 \
		-DARM=$* $(NVQS_$(lastword $(subst _, ,$*))) -c $< -o $@
$(NVQS_LIBS): $(NVQS_OBJS) benchmarks/nv_q8_scale.mk
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$(NVQS_OBJS)),$(NVQS_OBJS)) -lm -o $@

.PHONY: nv-q8-scale-bench nv-q8-scale-native
nv-q8-scale-bench: $(NVQS_LIBS)
nv-q8-scale-native: pin-mir nv-q8-scale-bench
	python3 -BO benchmarks/nv_q8_scale.py --controls
