STAGED_FLAGS := $(FLAGS) -march=znver5 -mprefer-vector-width=512 -fno-math-errno -Ikernels/x86_64 -fPIC
STAGED_ARMS := native checked positive source
STAGED_OBJS := $(addprefix build/staged-,$(addsuffix .o,$(STAGED_ARMS)))
build/staged-%.o: benchmarks/staged.c $(STAGED_X86) benchmarks/staged.mk Makefile | build
	clang $(STAGED_FLAGS) -DARM=$* -D$$(echo $* | tr 'a-z' 'A-Z') -c $< -o $@

build/staged-timer.o: benchmarks/staged_timer.c benchmarks/clock.h benchmarks/staged.mk Makefile | build
	clang $(STAGED_FLAGS) -c $< -o $@

build/bench-staged.so: build/staged-timer.o $(STAGED_OBJS)
	clang -shared $^ -lm -o $@

build/bench-staged-alt.so: build/staged-timer.o $(STAGED_OBJS)
	clang -shared build/staged-{source,positive,checked,native,timer}.o -lm -o $@

.PHONY: bench-staged
bench-staged: build/bench-staged.so build/bench-staged-alt.so
	python3 -B benchmarks/staged.py --check

INVERSE_OBJS := $(addprefix build/staged-,native.o source.o fixup.o partial.o bias.o dual.o)
build/bench-inverse.so: build/staged-timer.o $(INVERSE_OBJS)
	clang -shared $^ -lm -o $@

build/bench-inverse-alt.so: build/staged-timer.o $(INVERSE_OBJS)
	clang -shared build/staged-{dual,bias,partial,fixup,source,native,timer}.o -lm -o $@

.PHONY: bench-inverse
bench-inverse: build/bench-inverse.so build/bench-inverse-alt.so
	python3 -B benchmarks/staged.py --inverse --check
