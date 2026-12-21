# Keep each arm and the timer in separate translation units.
DX_FLAGS := $(FLAGS) -fno-math-errno -Ikernels/x86_64 -fPIC -mtune=znver5
DX8_FLAGS := $(DX_FLAGS) -march=x86-64-v3 -mprefer-vector-width=256
DX16_FLAGS := $(DX_FLAGS) -march=x86-64-v4 -mprefer-vector-width=512
DX_ARM_FLAGS = -DARM=$* -D$$(echo $* | tr 'a-z' 'A-Z')
DX_ARMS := source serial parallel reduced unscaled wrapped older
DX_DEPS := benchmarks/direct_x86.c kernels/x86_64/direct_root.h kernels/x86_64/rsqrt_cr.h benchmarks/direct_x86.mk Makefile
DX_TIMER := benchmarks/staged_timer.c benchmarks/clock.h benchmarks/direct_x86.mk Makefile

build/dx8-%.o: $(DX_DEPS) | build
	clang $(DX8_FLAGS) $(DX_ARM_FLAGS) -c $< -o $@
build/dx16-%.o: $(DX_DEPS) | build
	clang $(DX16_FLAGS) $(DX_ARM_FLAGS) -c $< -o $@
build/dx8-timer.o: $(DX_TIMER) | build
	clang $(DX8_FLAGS) -c $< -o $@
build/dx16-timer.o: $(DX_TIMER) | build
	clang $(DX16_FLAGS) -c $< -o $@

# Optional unmodified external scalar comparator. No fetch or vendored copy.
ifneq ($(CORE_RSQRT),)
DX_ARMS += core external
DX_SUFFIX := -core
build/dx8-external.o build/dx16-external.o: build/dx%-external.o: $(CORE_RSQRT) benchmarks/direct_x86.mk Makefile | build
	echo "24453439d9677c4f884f14ecd11c48a64dd78d13ac08e9ca89224f60ee78ba42  $<" | sha256sum -c -
	clang $(DX$*_FLAGS) -c $< -o $@
endif

DX8_OBJS := $(addprefix build/dx8-,$(addsuffix .o,timer $(DX_ARMS)))
DX16_OBJS := $(addprefix build/dx16-,$(addsuffix .o,timer $(DX_ARMS) legacy))
dx_reverse = $(if $1,$(call dx_reverse,$(wordlist 2,$(words $1),$1)) $(firstword $1))
DX_LIBS := $(foreach w,16 8,build/dx$(w)$(DX_SUFFIX).so build/dx$(w)$(DX_SUFFIX)-alt.so)
build/dx8$(DX_SUFFIX).so build/dx8$(DX_SUFFIX)-alt.so: $(DX8_OBJS)
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@
build/dx16$(DX_SUFFIX).so build/dx16$(DX_SUFFIX)-alt.so: $(DX16_OBJS)
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@

build/dx-check.so: benchmarks/direct_x86_control.cpp tests/colab/root_oracle.h benchmarks/direct_x86.mk Makefile | build
	clang++ -std=c++17 $(filter-out -std=c11,$(FLAGS)) -shared -fPIC $< -o $@

.PHONY: bench-direct
bench-direct: $(DX_LIBS) build/dx-check.so
	python3 -BO benchmarks/direct_x86.py --check $(if $(DX_SUFFIX),--core)

DX_LIFTS := build/dx-lifts.so build/dx-lifts-alt.so
DX_LIFT_ARMS := source serial unscaled wrapped converted subtracted
$(DX_LIFTS): $(addprefix build/dx8-,$(addsuffix .o,timer $(DX_LIFT_ARMS)))
	clang -shared -Wl,-z,defs $(if $(findstring -alt,$@),$(call dx_reverse,$^),$^) -lm -o $@

.PHONY: bench-direct-lifts
bench-direct-lifts: $(DX_LIFTS) build/dx-check.so
	python3 -BO benchmarks/direct_x86.py --check --lifts
