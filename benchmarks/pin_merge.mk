# Both row functions have the same object-relative entry address. Align
# the object sections before link so the loops coincide modulo 64.
build/pin-aligned-%.o: build/pin-%.o benchmarks/pin_merge.mk
	llvm-objcopy --set-section-alignment=.text=64 --redefine-sym=row=$* $< $@
PIN_TIMED := build/nvq-timer.o build/nvq-ggml.o build/nvq-pack.o build/pin-aligned-row.o build/pin-aligned-merge.o
build/nvpm.so build/nvpm-alt.so: $(PIN_TIMED) benchmarks/pin_merge.mk
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$(PIN_TIMED)),$(PIN_TIMED)) -lm -o $@

.PHONY: pin-bench pin-native
pin-bench: build/nvpm.so build/nvpm-alt.so
pin-native: pin-mir pin-bench
	python3 -BO benchmarks/pin_merge.py --controls
	python3 -BO tests/llvm/pin_row_status.py --native

# Counterfactuals for the originally slow row. Only the VEX input varies.
PIN_EDITS := first2 second2 factor3 zero13
PIN_VARIANTS := row first2 second2 merge factor3 zero13
PIN_PREFIX_OBJS := build/prefix-timer.o build/nvq-ggml.o build/nvq-pack.o $(addprefix build/pin-aligned-,$(addsuffix .o,$(PIN_VARIANTS)))
build/prefix-timer.o: benchmarks/nv_q8_timer.c benchmarks/clock.h benchmarks/pin_merge.mk $(NVQ_DEPS) | build
	clang $(NVQ_FLAGS) -DPIN_PREFIX -c $< -o $@
$(addprefix build/pin-,$(addsuffix .mir,$(PIN_EDITS))): build/pin-row.mir benchmarks/pin_edges.py tests/llvm/pin.py benchmarks/pin_merge.mk
	python3 -BO benchmarks/pin_edges.py --emit $@
.PRECIOUS: $(addprefix build/pin-,$(addsuffix .o,$(PIN_EDITS)))
build/nvpe.so build/nvpe-alt.so: $(PIN_PREFIX_OBJS) benchmarks/pin_merge.mk
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$(PIN_PREFIX_OBJS)),$(PIN_PREFIX_OBJS)) -lm -o $@
.PHONY: pin-edges
pin-edges: pin-mir build/nvpe.so build/nvpe-alt.so
	python3 -BO benchmarks/pin_edges.py --objects
