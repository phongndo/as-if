# Compare early and late lowering with identical SROA input. The late
# native experiment also uses the input from the original as-if-odd study.
BFONE_DEPS := experiments/odd/bfone.mk $(ODD_DEPS)
BFONE_MACHINES := v3 zen
BFONE_IR := $(foreach a,$(BFONE_MACHINES),$(addprefix build/bfone-$(a)-,opt.ll late.ll stock.ll))
BFONE_IR += $(addprefix build/bfone-,v3-force.ll v3-vec.ll v3-words.ll zen-words.ll)
BFONE_IR += $(addprefix build/bfone-,v3-clean.ll zen-clean.ll)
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

# Default O3 leaves the BF16 loop scalar on v3. Also compare both late
# substitutions with the same explicitly vectorized input at width 16.
build/bfone-v3-force.ll: build/bfone-v3-init.ll
	opt -force-vector-width=16 -passes='default<O3>,instnamer' -verify-each -S $< -o $@

build/bfone-v3-vec.ll: build/bfone-v3-force.ll $(PLUGIN)
	$(OPT_BFONE) -S $< -o $@

build/bfone-v3-words.ll: build/bfone-v3-force.ll $(PLUGIN)
	$(OPT_BFPACK) -S $< -o $@

build/bfone-zen-words.ll: build/bfone-zen-stock.ll $(PLUGIN)
	$(OPT_BFPACK) -S $< -o $@

# Re-type the loads and stores as i16 before legalizing the bitcasts.
build/bfone-%-clean.ll: build/bfone-%-words.ll
	opt -passes=instcombine -verify-each -S $< -o $@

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

# Invalidate each output before its generator runs. An omitted module must
# fail the audit even when a previous successful run populated build/.
BFONE_CERTS := CheckBFOne CheckBFOneRow CheckBFPack CheckBFPackRow
.PHONY: $(addprefix prepare-,$(BFONE_CERTS))
$(addprefix prepare-,$(BFONE_CERTS)):
	rm -f build/$(patsubst prepare-%,%,$@).{lean,olean,olean.server,olean.private}

bfone-proof: | prepare-CheckBFOne
bfpack-proof: | prepare-CheckBFPack

.PHONY: bfone-row-proof bfone-code bfone-shapes bfone-replay
bfone-row-proof: build/bfone-opt.ll $(BFONE_INPUTS) $(BFONE_IR) proof | prepare-CheckBFOneRow prepare-CheckBFPackRow
	python3 -B tests/llvm/bfone.py --row
	python3 -B tests/llvm/bfpack.py --row

# The legacy odd-input.ll recipe emits code for the build host. Use
# distinct IR names for the fixed Zen 5 target so subsequent native
# tests cannot silently link a previous cross-compilation.
.PHONY: bfone-cross-row bfone-cross-replay
bfone-cross-row: $(PLUGIN) $(ODD_DIR)/rows.c $(BFONE_INPUTS) $(BFONE_IR) proof | prepare-CheckBFOneRow prepare-CheckBFPackRow
	clang $(FLAGS) -march=znver5 -fno-math-errno -fPIC -S -emit-llvm $(ODD_DIR)/rows.c -o build/bfone-cross-input.ll
	opt -passes='default<O3>' -verify-each -S build/bfone-cross-input.ll -o build/bfone-cross-stock.ll
	opt -passes=instnamer -verify-each -S build/bfone-cross-stock.ll -o build/bfone-cross-before.ll
	$(OPT_BFONE) -S build/bfone-cross-before.ll -o build/bfone-cross-opt.ll
	python3 -BO tests/llvm/bfone.py --cross-row
	python3 -BO tests/llvm/bfpack.py --row

bfone-replay: bfone-row-proof
bfone-cross-replay: bfone-cross-row
bfone-replay bfone-cross-replay: bfone-proof bfpack-proof
	for m in $(BFONE_CERTS); do test -s build/$$m.lean; test -s build/$$m.olean; done
	bin="$$(lean --print-prefix)/bin"; \
	lake_path="$$(lake env printenv LEAN_PATH)"; \
	export LEAN_PATH="$$PWD/build:$$lake_path" LEAN_NUM_THREADS=1; \
	"$$bin/lean" -DwarningAsError=true tests/llvm/AuditBFOne.lean; \
	for m in $(BFONE_CERTS); do \
		"$$bin/leanchecker" --fresh --verbose "$$m"; \
	done

bfone-code: $(BFONE_ROWS)
	for f in build/bfone.o build/bfone-{v3,zen}-{opt,late,clean}.o build/bfone-{v3-vec,zen-words}.o; do \
		grep -Eq 'vfmadd[0-9]+ss' $$f.dis; \
		! grep -Eq 'call|vcvtne|\{r[du]-sae\}' $$f.dis || exit 1; \
	done
	for f in build/bfone.o build/bfone-{v3,zen}-{opt,words,clean}.o build/bfone-{v3-vec,zen-late}.o; do \
		grep -Eq 'vfmadd[0-9]+ps' $$f.dis; done
	for f in build/bfone-{v3,zen}-{words,clean}.o; do grep -q 'vpsraw' $$f.dis; done
	! grep -Eq 'zmm|%k[0-7]' build/bfone-v3-{stock,opt,late,vec,force,words,clean}.o.dis
	! grep -Eq 'vfmadd[0-9]+ps' build/bfone-v3-{late,stock,force}.o.dis
	test "$$(grep -c __truncsfbf2 build/bfone-v3-words.o.dis)" = 48
	test "$$(grep -c __truncsfbf2 build/bfone-v3-force.o.dis)" = 17
	grep -Fq '__truncsfbf2' build/bfone-v3-stock.o.dis
	grep -Fq 'vcvtne' build/bfone-zen-stock.o.dis

bfone-shapes: bfone-proof bfpack-proof
	python3 -B tests/llvm/odd_shapes.py --bfone
	for cpu in native x86-64-v3; do \
		s=; if [[ $$cpu == x86-64-v3 ]]; then s=-v3; fi; \
		$(BFONE_LLC) -mcpu=$$cpu build/bfone-call.ll -o build/bfone$$s-call.o; \
		for name in bfone bfpack; do \
			p=$$name$$s; \
			$(BFONE_LLC) -mcpu=$$cpu build/$$p-fixture.after.ll -o build/$$p-fixture.o; \
			$(ODD_CC) -DBFONE -DLABEL=\"$$p\" -Ibuild tests/llvm/odd_shapes.c \
				build/$$p-fixture.o build/bfone$$s-call.o -o build/$$p-shapes; \
			./build/$$p-shapes; \
		done; \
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

.PHONY: bfloat-load
bfloat-load: | build
	opt -passes=verify -disable-output tests/llvm/bfloat-load.ll
	llc -O3 -mcpu=x86-64-v3 -filetype=obj tests/llvm/bfloat-load.ll -o build/bfloat-load.o
	sed 's/@load_/@zen_/g' tests/llvm/bfloat-load.ll | \
		llc -O3 -mcpu=znver5 -filetype=obj -o build/bfloat-load-zen.o
	sed 's/@load_/@combined_/g' tests/llvm/bfloat-load.ll | \
		opt -passes=instcombine -verify-each -S -o build/bfloat-load-combined.ll
	llc -O3 -mcpu=x86-64-v3 -filetype=obj build/bfloat-load-combined.ll -o build/bfloat-load-combined.o
	llvm-objdump -dr build/bfloat-load{,-combined,-zen}.o > build/bfloat-load.dis
	test -z "$$(llvm-nm --undefined-only --just-symbol-name build/bfloat-load-combined.o)"
	$(ODD_CC) tests/llvm/bfloat-load.c build/bfloat-load{,-combined,-zen}.o -o build/bfloat-load
	./build/bfloat-load

# The two links use identical objects in reverse order. Include the
# original odd experiment's C input generator and indirect-call timer.
BFONE_BENCH := build/bfone-samples.o build/bfone-clock.o $(BFONE_ROWS) \
	build/odd-opt.o build/odd-controls.o $(BFONE_CONTROLS)
build/bfone-samples.o build/bfone-clock.o: build/bfone-%.o: tests/llvm/odd_oracle.h \
	benchmarks/clock.h $(BFONE_DEPS) | build
	$(ODD_CC) -c benchmarks/$(if $(filter samples,$*),bfone,odd).c -o $@
build/bfone-samples.o: benchmarks/bfone.c
build/bfone-clock.o: benchmarks/odd.c

build/bench-bfone-main.so: $(BFONE_BENCH)
	$(ODD_CC) -shared -Wl,-z,now,-z,defs $(BFONE_BENCH) -o $@

build/bench-bfone-alt.so: $(BFONE_BENCH)
	$(ODD_CC) -shared -Wl,-z,now,-z,defs $$(printf '%s\n' $(BFONE_BENCH) | tac) -o $@

.PHONY: bench-bfone
bench-bfone: bfone-native bfone-ubsan bfone-shapes bfone-isa bfone-row-proof bfloat-load \
		build/bench-bfone-main.so build/bench-bfone-alt.so
	python3 -B benchmarks/bfone.py --check
	python3 -B benchmarks/passes.py --study bfone --check
