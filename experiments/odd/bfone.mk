# Compare early and late lowering with identical SROA input. The late
# native experiment also uses the input from the original as-if-odd study.
BFONE_DEPS := experiments/odd/bfone.mk $(ODD_DEPS)
BFONE_MACHINES := v3 zen
BFONE_IR := $(foreach a,$(BFONE_MACHINES),$(addprefix build/bfone-$(a)-,opt.ll late.ll stock.ll))
BFONE_ROWS := $(BFONE_IR:.ll=.o) build/bfone.o
BFONE_LLC := llc -O3 -relocation-model=pic -filetype=obj
BFONE_TWO := build/bfone-v3-two.o build/bfone-zen-two.o
BFONE_PACKED := build/bfone-v3-packed.o build/bfone-zen-packed.o
BFONE_CONTROLS := $(BFONE_TWO) $(BFONE_PACKED)
BFONE_UB := -O2 -fsanitize=undefined -fsanitize-trap=all

$(BFONE_PACKED) $(BFONE_PACKED:.o=-ub.o): build/bfone-%.o: $(ODD_DIR)/packed.c $(BFONE_DEPS) | build
	clang $(FLAGS) -march=$(if $(filter v3-%,$*),x86-64-v3,znver5) -fno-math-errno -fPIC \
		$(if $(filter %-ub,$*),$(BFONE_UB)) -c $< -o $@
	llvm-objdump -dr $@ > $@.dis
	grep -Eq 'vfmadd[0-9]+ps' $@.dis
	grep -q 'vpsraw' $@.dis
	! grep -Eq 'vcvtne|call' $@.dis
	test -z "$$(llvm-nm --undefined-only $@)"
	if [[ $* == zen-* ]]; then \
		grep -Fq '{rd-sae}' $@.dis; grep -Fq '{ru-sae}' $@.dis; \
	else ! grep -Eq 'zmm|%k[0-7]' $@.dis; fi

$(BFONE_TWO) $(BFONE_TWO:.o=-ub.o): build/bfone-%.o: $(ODD_DIR)/twosum.c $(BFONE_DEPS) | build
	clang $(FLAGS) -march=$(if $(filter v3-%,$*),x86-64-v3,znver5) -fno-math-errno -fPIC \
		$(if $(filter %-ub,$*),$(BFONE_UB)) -c $< -o $@
	llvm-objdump -dr $@ > $@.dis
	grep -q 'vmulpd' $@.dis
	grep -q 'vsubpd' $@.dis
	! grep -Eq 'vfm(add|sub)|vfnm(add|sub)' $@.dis
	test -z "$$(llvm-nm --undefined-only $@)"

build/bfone-before.ll: build/odd-stock.ll $(BFONE_DEPS)
	opt -passes=instnamer -verify-each -S $< -o $@

build/bfone-opt.ll: build/bfone-before.ll $(PLUGIN)
	$(OPT_BFONE) -S $< -o $@

build/bfone-zen-front.ll build/bfone-v3-front.ll: build/bfone-%-front.ll: $(ODD_DIR)/rows.c $(BFONE_DEPS) | build
	clang $(FLAGS) -march=$(if $(filter v3,$*),x86-64-v3,znver5) -fno-math-errno \
		-fPIC -S -emit-llvm -Xclang -disable-llvm-passes $< -o $@

build/bfone-%-init.ll: build/bfone-%-front.ll
	opt -passes='function(sroa,instnamer)' -verify-each -S $< -o $@

build/bfone-%-pass.ll: build/bfone-%-init.ll $(PLUGIN)
	$(OPT_BFONE) -S $< -o $@

build/bfone-%-opt.ll: build/bfone-%-pass.ll
	opt -passes='default<O3>' -verify-each -S $< -o $@

build/bfone-%-stock.ll: build/bfone-%-init.ll
	opt -passes='default<O3>,instnamer' -verify-each -S $< -o $@

build/bfone-%-late.ll: build/bfone-%-stock.ll $(PLUGIN)
	$(OPT_BFONE) -S $< -o $@

BFONE_INPUTS := $(foreach a,$(BFONE_MACHINES),$(addprefix build/bfone-$(a)-,init.ll pass.ll))
.SECONDARY: $(BFONE_INPUTS)

build/bfone.o: build/bfone-opt.ll
	$(BFONE_LLC) $< -o $@.raw
	llvm-objcopy --localize-symbol=half_fma --redefine-sym bfloat_fma=bfone_bfloat_fma $@.raw $@
	llvm-objdump -dr --disassemble-symbols=bfone_bfloat_fma $@ > $@.dis

$(BFONE_IR:.ll=.o): build/bfone-%.o: build/bfone-%.ll
	$(BFONE_LLC) $< -o $@.raw
	llvm-objcopy --localize-symbol=half_fma --redefine-sym bfloat_fma=$(subst -,_,$*)_bfloat_fma $@.raw $@
	llvm-objdump -dr --disassemble-symbols=$(subst -,_,$*)_bfloat_fma $@ > $@.dis

.PHONY: bfone-row-proof bfone-code bfone-shapes bfone-replay
bfone-row-proof: build/bfone-opt.ll $(BFONE_INPUTS) $(BFONE_IR) proof
	python3 -B tests/llvm/bfone.py --row

bfone-replay: bfone-row-proof bfone-proof
	for m in CheckBFOne CheckBFOneRow; do \
		LEAN_PATH=build LEAN_NUM_THREADS=1 lake env "$$(lean --print-prefix)/bin/leanchecker" \
			--fresh --verbose $$m; \
	done

bfone-code: $(BFONE_ROWS)
	for f in build/bfone.o build/bfone-{v3,zen}-{opt,late}.o; do \
		grep -Eq 'vfmadd[0-9]+ss' $$f.dis; \
		! grep -Eq 'call|vcvtne|\{r[du]-sae\}' $$f.dis || exit 1; \
	done
	for f in build/bfone.o build/bfone-{v3,zen}-opt.o build/bfone-zen-late.o; do \
		grep -Eq 'vfmadd[0-9]+ps' $$f.dis; done
	! grep -Eq 'zmm|%k[0-7]' build/bfone-v3-{stock,opt,late}.o.dis
	! grep -Eq 'vfmadd[0-9]+ps' build/bfone-v3-{late,stock}.o.dis
	grep -Fq '__truncsfbf2' build/bfone-v3-stock.o.dis
	grep -Fq 'vcvtne' build/bfone-zen-stock.o.dis

bfone-shapes: bfone-proof
	python3 -B tests/llvm/odd_shapes.py --bfone
	for cpu in native x86-64-v3; do \
		p=bfone; if [[ $$cpu == x86-64-v3 ]]; then p=bfone-v3; fi; \
		$(BFONE_LLC) -mcpu=$$cpu build/$$p-fixture.after.ll -o build/$$p-fixture.o; \
		$(BFONE_LLC) -mcpu=$$cpu build/bfone-call.ll -o build/$$p-call.o; \
		$(ODD_CC) -DBFONE -Ibuild tests/llvm/odd_shapes.c build/$$p-{fixture,call}.o -o build/$$p-shapes; \
		./build/$$p-shapes; \
	done

BFONE_TEST := tests/llvm/bfone.c tests/llvm/odd_oracle.h tests/kernels/vectors.h \
	$(BFONE_ROWS) build/odd-opt.o build/odd-controls.o $(BFONE_DEPS)
build/test-bfone: $(BFONE_TEST) $(BFONE_CONTROLS)
	$(ODD_CC) $< $(filter %.o,$^) -o $@

build/test-bfone-ubsan: $(BFONE_TEST) $(BFONE_CONTROLS:.o=-ub.o)
	$(ODD_CC) $(BFONE_UB) $< $(filter %.o,$^) -o $@

.PHONY: bfone-native bfone-ubsan bfone-isa
bfone-native: bfone-code build/test-bfone
	./build/test-bfone

bfone-ubsan: build/test-bfone-ubsan
	./build/test-bfone-ubsan

bfone-isa: proof build/test-bfone
	./build/test-bfone --emit | lake env lean --run tests/isa/BFOne.lean
