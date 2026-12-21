# Raw matrix read-ahead and packed byte-lookup studies. Confirmatory
# timings are optional and never part of a CI target.
NVB_SRC := benchmarks/nv_q8.c
NVB_DEPS := benchmarks/nv_byte.mk $(NVQ_DEPS) kernels/nv_q8.h kernels/nvfp4.h
NVB_NEW := c_stock8 c_auto8 c_manual8 g_stock8 g_manual8 c_stock4 c_auto4 c_manual4 g_stock4 g_manual4
NVB_OBJS := build/nvq-timer.o build/nvq-ggml.o build/nvq-pack.o $(addprefix build/nvb-,$(addsuffix .o,$(NVB_NEW)))
NVB_LIBS := build/nvb.so build/nvb-alt.so
NVB_MANUAL := build/manual/x86_64/nv_q8.h

$(NVB_MANUAL): benchmarks/nv_probe.py kernels/x86_64/nv_q8.h $(NVB_DEPS) | build
	python3 -BO $< manual $@

build/nvb-%.o: $(NVB_SRC) $(NVB_DEPS) kernels/x86_64/nv_q8.h build/ByteLookup.so $(NVB_MANUAL)
	$(if $(filter c_%,$*),clang,gcc) $(if $(findstring manual,$*),-Ibuild/manual) $(NVQ_FLAGS) \
		-falign-functions=64 -DARM=$* $(if $(filter %8,$*),-DX86,-DLIFT) \
		$(if $(findstring auto,$*),-fpass-plugin=build/ByteLookup.so) -c $< -o $@

NVH_SCALE := g_grouped c_grouped g_interleave
NVH_VARIANTS := g_stream c_stream g_single g_three g_cover g_auto
NVH_CODES := g_here g_nop g_first g_d0 g_d16 g_d32 g_d48 g_d80 g_d96 g_d112 g_d127
NVH_EDITED := $(addprefix build/nvh-,$(addsuffix .o,$(NVH_CODES)))
NVH_OBJS := build/nvq-timer.o build/nvq-ggml.o build/nvq-pack.o \
    $(addprefix build/nvqs-,$(addsuffix .o,$(NVH_SCALE))) \
    $(addprefix build/nvh-,$(addsuffix .o,$(NVH_VARIANTS))) $(NVH_EDITED) build/nvb-c_auto8.o
NVH_LIBS := build/nvh.so build/nvh-alt.so

build/nvh-g_auto.o: benchmarks/nv_q8_scale.c $(NVB_DEPS) \
        kernels/x86_64/nv_q8_direct.h kernels/x86_64/nv_q8_scale.h | build
	gcc $(NVQ_FLAGS) -falign-functions=64 -fprefetch-loop-arrays \
		-DARM=g_auto -DMATRIX=asif_nv_q8_grouped -c $< -o $@
build/nvh-%.o: benchmarks/nv_q8_scale.c $(NVB_DEPS) benchmarks/nv_single.h \
        kernels/x86_64/nv_q8_direct.h kernels/x86_64/nv_q8_scale.h kernels/x86_64/nv_q8_stream.h | build
	$(if $(filter c_%,$*),clang,gcc) $(NVQ_FLAGS) -falign-functions=64 \
		-include x86_64/nv_q8_stream.h -include benchmarks/nv_single.h \
		-DARM=$* -DMATRIX=$(if $(filter g_single,$*),asif_nv_single,asif_nv_q8_$(lastword $(subst _, ,$*))) -c $< -o $@
$(NVH_EDITED): build/nvh-g_stream.o benchmarks/nv_probe.py benchmarks/nv_byte.mk
	python3 -BO benchmarks/nv_probe.py emit $@
$(NVB_LIBS): $(NVB_OBJS)
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@
$(NVH_LIBS): $(NVH_OBJS)
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@

.PHONY: nv-byte-bench nv-byte-native nv-byte-objects
nv-byte-bench: $(NVB_LIBS) $(NVH_LIBS)
ifeq ($(ARCH)-$(shell uname -s),x86_64-Linux)
check portable-kernels: nv-byte-objects
endif
nv-byte-objects: nv-byte-bench
	python3 -BO benchmarks/nv_byte.py --objects
nv-byte-native: nv-byte-bench
	python3 -BO benchmarks/nv_byte.py --controls
