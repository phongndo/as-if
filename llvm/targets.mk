PLUGIN := build/AsIf.so
PLUGIN_FLAGS := -fno-fast-math -ffp-contract=off -fno-lto -fPIC -shared -O2 -Wall -Wextra -Wno-unused-parameter -Werror
OPT_AS_IF := opt -load-pass-plugin=$(PLUGIN) -passes=as-if -verify-each
OPT_FMA := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-fma -verify-each
OPT_CUTS := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-cuts -verify-each
OPT_ODD := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-odd -verify-each
OPT_BFONE := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-bfone -verify-each
OPT_BFPACK := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-bfpack -verify-each
OPT_DIVIDE := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-divide -verify-each
OPT_RESIDUAL := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-divide-fma -verify-each
OPT_DIVIDE_BITS := opt -load-pass-plugin=$(PLUGIN) -passes=as-if-divide-bits -verify-each
# Controlled numerical experiments only, see docs/compiler-audit.md.
MATH_OPT := opt -load-pass-plugin=$(PLUGIN) -as-if-assume-math-contract
OPT_HYPOT := $(MATH_OPT) -passes=as-if-hypot -verify-each
OPT_CBRT := $(MATH_OPT) -passes=as-if-cbrt -verify-each
OPT_EXPLOG := $(MATH_OPT) -passes=as-if-explog -verify-each
OPT_ACTGATE := $(MATH_OPT) -passes=as-if-actgate -verify-each

$(PLUGIN): llvm/AsIf.cpp llvm/HardwareFP.h llvm/Lowering.h llvm/UpInverse.h llvm/MathContract.h llvm/Chain.h llvm/Odd.h llvm/BFOne.h llvm/Divide.h llvm/ReciprocalCycle.h llvm/Hypot.h llvm/Cbrt.h llvm/ExpLog.h llvm/ActGate.h llvm/Rsqrt.h llvm/Sigmoid.h llvm/Atan.h llvm/AsinAcos.h llvm/SinhCosh.h llvm/AsinhAtanh.h llvm/Expm1Log1p.h llvm/Exp10Log10.h llvm/Acosh.h llvm/Erfc.h llvm/Exp2m1Log2p1.h llvm/Exp10m1Log10p1.h llvm/InvTrigPi.h llvm/Softplus.h llvm/NormCdf.h llvm/ErfInv.h llvm/Rcbrt.h llvm/Lgamma.h llvm/BesselI.h llvm/BesselK.h llvm/Logit.h llvm/Trigamma.h llvm/LambertW.h llvm/ExpInt.h llvm/Gaussian.h llvm/Charbonnier.h llvm/Cardinal.h llvm/Prob.h llvm/Dist.h llvm/Century.h llvm/TanhErf.h kernels/x86_64/math_core_cr.h llvm/targets.mk | build
	clang++ $$(llvm-config --cxxflags) $(PLUGIN_FLAGS) $< \
		$$(llvm-config --ldflags --libs core support passes) -o $@

.PHONY: plugin root-ir root-proof
plugin: $(PLUGIN)

root-ir: $(PLUGIN)
	$(OPT_AS_IF) -S tests/llvm/root.ll -o build/root.after.ll
	FileCheck tests/llvm/root.ll --input-file=build/root.after.ll
	$(OPT_FMA) -S tests/llvm/dynamic.ll -o build/dynamic.fixture.ll
	FileCheck tests/llvm/dynamic.ll --input-file=build/dynamic.fixture.ll

root-proof: $(PLUGIN) proof
	python3 -B tests/llvm/roots.py
	python3 -B tests/llvm/dynamic.py

.PHONY: chain-ir chain-proof
chain-ir: $(PLUGIN)
	$(OPT_CUTS) -S tests/llvm/chains.ll -o build/chains.fixture.ll
	FileCheck tests/llvm/chains.ll --input-file=build/chains.fixture.ll

chain-proof: $(PLUGIN) proof
	python3 -B tests/llvm/chains.py

.PHONY: chain-native
chain-native: chain-proof
	python3 -B tests/llvm/chain_native.py
	$(ROW_CC) -fno-math-errno -Ibuild tests/llvm/chain_native.c build/chain-{call,stock,cuts,soft}.o -o build/test-chains
	./build/test-chains

.PHONY: odd-proof
odd-proof: $(PLUGIN) proof
	python3 -B tests/llvm/odd.py

.PHONY: bfone-proof bfpack-proof
bfone-proof: $(PLUGIN) proof
	python3 -B tests/llvm/bfone.py

bfpack-proof: $(PLUGIN) proof
	python3 -B tests/llvm/bfpack.py

.PHONY: reciprocal-cycle
reciprocal-cycle: $(PLUGIN)
	python3 -BO tests/llvm/reciprocal_cycle.py

.PHONY: divide-proof divide-native
divide-proof: $(PLUGIN) proof
	python3 -B tests/llvm/divide.py

divide-native: divide-proof
	python3 -B tests/llvm/divide_native.py
	$(ROW_CC) -Ibuild tests/llvm/divide_native.c build/divide-{call,stock,opt}.o -o build/test-divide
	./build/test-divide
	$(ROW_CC) -DRESIDUAL -Ibuild tests/llvm/divide_native.c build/residual-{call,stock,opt}.o -o build/test-residual
	./build/test-residual
	$(ROW_CC) -DRESIDUAL=2 -Ibuild tests/llvm/divide_native.c build/residual-{call,stock}.o build/mixed-opt.o -o build/test-mixed
	./build/test-mixed
	$(ROW_CC) -DPROMOTE=1 -Ibuild tests/llvm/divide_native.c build/promote-{call,stock,opt}.o -o build/test-promote
	./build/test-promote
	$(ROW_CC) -DPROMOTE=2 -Ibuild tests/llvm/divide_native.c build/promote_fma-{call,stock,opt}.o -o build/test-promote-fma
	./build/test-promote-fma
	$(ROW_CC) -DPROMOTE=3 -Ibuild tests/llvm/divide_native.c build/promote_fma-{call,stock}.o build/promote_bits-opt.o -o build/test-promote-bits
	./build/test-promote-bits

.PHONY: frozen-proof
frozen-proof: $(PLUGIN) proof
	rm -f build/CheckFrozen.{lean,olean,olean.server,olean.private}
	python3 -BO tests/llvm/frozen_record.py --reflect
	lake env lean -j1 -DwarningAsError=true --root=build -o build/CheckFrozen.olean build/CheckFrozen.lean
	bin="$$(lean --print-prefix)/bin"; \
	lake_path="$$(lake env printenv LEAN_PATH)"; \
	export LEAN_PATH="$$PWD/build:$$lake_path" LEAN_NUM_THREADS=1; \
	"$$bin/lean" -DwarningAsError=true tests/llvm/AuditFrozen.lean; \
	"$$bin/leanchecker" --fresh --verbose CheckFrozen; \
	python3 -BO tests/llvm/frozen_controls.py "$$bin/lean"

.PHONY: difference-proof difference-native
difference-proof: $(PLUGIN) proof
	python3 -B tests/llvm/difference.py

difference-native: difference-proof
	python3 -B tests/llvm/difference.py --native
	$(ROW_CC) -DDIFFERENCE=1 -Ibuild tests/llvm/divide_native.c build/difference-{call,stock,opt}.o -o build/test-difference
	./build/test-difference
	$(ROW_CC) -DDIFFERENCE=2 -Ibuild tests/llvm/divide_native.c build/difference_ext-{call,stock,opt}.o -o build/test-difference-ext
	./build/test-difference-ext

.PHONY: hypot-ir hypot-native
hypot-ir: $(PLUGIN)
	$(OPT_HYPOT) -S tests/llvm/hypot.ll -o build/hypot.after.ll
	FileCheck tests/llvm/hypot.ll --input-file=build/hypot.after.ll

hypot-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/hypot_native.c -o build/hypot_native.before.ll
	$(MATH_OPT) -passes="function(as-if-hypot)" -verify-each -S build/hypot_native.before.ll -o build/hypot_native.pass.ll
	python3 -BO tests/llvm/native_check.py hypot
	opt -passes="default<O3>" -verify-each build/hypot_native.pass.ll -o build/hypot_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/hypot_native.opt.bc -o build/hypot_native.opt.o
	llvm-objcopy --redefine-sym hypot=ref_hypot --redefine-sym hypot3f=ref_hypot3f build/hypot_native.opt.o build/hypot_native.bound.o
	$(ROW_CC) -fno-math-errno -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all tests/llvm/hypot_native.c tests/oracle/hypot_ref.c build/hypot_native.bound.o $$(pkg-config --cflags --libs mpfr) -lm -o build/test-hypot-llvm
	python3 -BO tests/llvm/native_check.py hypot --execute

.PHONY: cbrt-ir cbrt-native
cbrt-ir: $(PLUGIN)
	$(OPT_CBRT) -S tests/llvm/cbrt.ll -o build/cbrt.after.ll
	FileCheck tests/llvm/cbrt.ll --input-file=build/cbrt.after.ll

cbrt-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/cbrt_native.c -o build/cbrt_native.before.ll
	$(MATH_OPT) -passes="function(as-if-cbrt)" -verify-each -S build/cbrt_native.before.ll -o build/cbrt_native.pass.ll
	python3 -BO tests/llvm/native_check.py cbrt
	opt -passes="default<O3>" -verify-each build/cbrt_native.pass.ll -o build/cbrt_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/cbrt_native.opt.bc -o build/cbrt_native.opt.o
	$(ROW_CC) -fno-math-errno tests/llvm/cbrt_native.c build/cbrt_native.opt.o -lm -o build/test-cbrt-llvm
	python3 -BO tests/llvm/native_check.py cbrt --execute

.PHONY: multiarch-codegen
multiarch-codegen: $(PLUGIN)
	$(MATH_OPT) -passes="function(as-if-hypot,as-if-cbrt,as-if-explog,as-if-actgate,as-if-atan,as-if-asin-acos,as-if-sinh-cosh,as-if-asinh-atanh,as-if-expm1-log1p,as-if-exp10-log10,as-if-acosh,as-if-erfc,as-if-exp2m1-log2p1,as-if-exp10m1-log10p1,as-if-inv-trigpi,as-if-softplus,as-if-normcdf,as-if-erfinv,as-if-rcbrt,as-if-lgamma,as-if-bessel-i,as-if-bessel-k,as-if-logit,as-if-trigamma,as-if-lambertw,as-if-expint,as-if-gaussian,as-if-charbonnier,as-if-cardinal,as-if-prob,as-if-dist,as-if-century)" -verify-each -S tests/llvm/multiarch_codegen.ll -o build/multiarch_codegen.after.ll
	llc -O3 -mtriple=nvptx64-nvidia-cuda -mcpu=sm_90 build/multiarch_codegen.after.ll -o build/multiarch_nvptx.ptx
	FileCheck --check-prefix=NVPTX tests/llvm/multiarch_codegen.ll --input-file=build/multiarch_nvptx.ptx
	llc -O3 -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1100 build/multiarch_codegen.after.ll -o build/multiarch_amdgcn.s
	FileCheck --check-prefix=AMDGCN tests/llvm/multiarch_codegen.ll --input-file=build/multiarch_amdgcn.s
	llc -O3 -mtriple=aarch64-unknown-linux-gnu build/multiarch_codegen.after.ll -o build/multiarch_aarch64.s
	FileCheck --check-prefix=AARCH64 tests/llvm/multiarch_codegen.ll --input-file=build/multiarch_aarch64.s
	llc -O3 -mtriple=riscv64-unknown-linux-gnu -mattr=+d,+v build/multiarch_codegen.after.ll -o build/multiarch_riscv64.s
	FileCheck --check-prefix=RISCV tests/llvm/multiarch_codegen.ll --input-file=build/multiarch_riscv64.s

.PHONY: explog-ir explog-native
explog-ir: $(PLUGIN)
	$(OPT_EXPLOG) -S tests/llvm/explog.ll -o build/explog.after.ll
	FileCheck tests/llvm/explog.ll --input-file=build/explog.after.ll

explog-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/explog_native.c -o build/explog_native.before.ll
	$(MATH_OPT) -passes="function(as-if-explog)" -verify-each -S build/explog_native.before.ll -o build/explog_native.pass.ll
	python3 -BO tests/llvm/native_check.py explog
	opt -passes="default<O3>" -verify-each build/explog_native.pass.ll -o build/explog_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/explog_native.opt.bc -o build/explog_native.opt.o
	$(ROW_CC) -fno-math-errno -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all tests/llvm/explog_native.c build/explog_native.opt.o $$(pkg-config --cflags --libs mpfr) -lm -o build/test-explog-llvm
	python3 -BO tests/llvm/native_check.py explog --execute

.PHONY: actgate-ir actgate-native
actgate-ir: $(PLUGIN)
	$(OPT_ACTGATE) -S tests/llvm/actgate.ll -o build/actgate.after.ll
	FileCheck tests/llvm/actgate.ll --input-file=build/actgate.after.ll
	python3 -BO tests/llvm/actgate_interval.py build/actgate.after.ll

actgate-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/actgate_native.c -o build/actgate_native.before.ll
	$(MATH_OPT) -passes="function(as-if-actgate)" -verify-each -S build/actgate_native.before.ll -o build/actgate_native.pass.ll
	python3 -BO tests/llvm/native_check.py actgate
	opt -passes="default<O3>" -verify-each build/actgate_native.pass.ll -o build/actgate_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/actgate_native.opt.bc -o build/actgate_native.opt.o
	$(ROW_CC) -fno-math-errno -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all tests/llvm/actgate_native.c build/actgate_native.opt.o $$(pkg-config --cflags --libs mpfr) -lm -o build/test-actgate-llvm
	python3 -BO tests/llvm/native_check.py actgate --execute

# One list drives the IR fixtures and native sweeps. Plugin names keep
# their hyphens, e.g. as-if-tanh-erf uses the tanherf fixture.
LLVM_SWEEP_PASSES := rsqrt tanh-erf sigmoid atan asin-acos sinh-cosh asinh-atanh \
    expm1-log1p exp10-log10 acosh erfc exp2m1-log2p1 exp10m1-log10p1 inv-trigpi \
    softplus normcdf erfinv rcbrt lgamma bessel-i bessel-k logit trigamma \
    lambertw expint gaussian charbonnier cardinal prob dist century
LLVM_SWEEP_STEMS := $(subst -,,$(LLVM_SWEEP_PASSES))
LLVM_SWEEP_IR := $(addsuffix -ir,$(LLVM_SWEEP_STEMS))
LLVM_NATIVE_SWEEPS := $(addsuffix -native,$(LLVM_SWEEP_STEMS))
$(foreach p,$(LLVM_SWEEP_PASSES),$(eval LLVM_SWEEP_PASS_$(subst -,,$(p)) := as-if-$(p)))

.PHONY: $(LLVM_SWEEP_IR) $(LLVM_NATIVE_SWEEPS)
$(LLVM_SWEEP_IR): %-ir: $(PLUGIN) tests/llvm/%.ll
	$(MATH_OPT) -passes=$(LLVM_SWEEP_PASS_$*) -verify-each -S tests/llvm/$*.ll -o build/$*.after.ll
	FileCheck tests/llvm/$*.ll --input-file=build/$*.after.ll

# Inspect the isolated pass. A difference seen only after default<O3>
# would also be consistent with a no-op plugin and a stock optimization.
$(LLVM_NATIVE_SWEEPS): %-native: $(PLUGIN) tests/llvm/%_native.c tests/llvm/sweep_domain.h tests/sweep_threads.h
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/$*_native.c -o build/$*_native.before.ll
	$(MATH_OPT) -passes="function($(LLVM_SWEEP_PASS_$*))" -verify-each -S build/$*_native.before.ll -o build/$*_native.pass.ll
	python3 -BO tests/llvm/sweep_transform.py $*
	opt -passes="default<O3>" -verify-each build/$*_native.pass.ll -o build/$*_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/$*_native.opt.bc -o build/$*_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/$*_native.c build/$*_native.opt.o -lm -o build/test-$*-llvm
	./build/test-$*-llvm

LLVM_IR_CHECKS := root-ir chain-ir reciprocal-cycle hypot-ir cbrt-ir explog-ir actgate-ir $(LLVM_SWEEP_IR)
LLVM_PROOF_CHECKS := root-proof chain-proof odd-proof bfone-proof bfpack-proof divide-proof \
    difference-proof frozen-proof
LLVM_NATIVE_SAMPLES := hypot-native cbrt-native explog-native actgate-native
check: $(LLVM_IR_CHECKS) $(LLVM_PROOF_CHECKS) $(LLVM_NATIVE_SAMPLES) multiarch-codegen

# Every binary32 input for each math-library fold. CI runs these in shards.
.PHONY: llvm-sweeps
llvm-sweeps: $(LLVM_NATIVE_SWEEPS)


.PHONY: math-contracts
check: math-contracts
math-contracts: $(PLUGIN)
	python3 -B tests/llvm/adversarial/contracts.py
	sh tests/llvm/adversarial/libm.sh

.PHONY: math-preimages
math-preimages: $(PLUGIN) build/oracle
	python3 -B tests/llvm/adversarial/predicates.py --level O0 O3

.PHONY: hypot-preimages
hypot-preimages: $(PLUGIN)
	python3 -B tests/oracle/hypot_ir.py

.PHONY: llvm-lowering
llvm-lowering: $(PLUGIN)
	python3 -BO tests/llvm/lowering.py
check: llvm-lowering

# A known LLVM defect, reduced for an upstream report.
.PHONY: bf16-freeze
bf16-freeze: | build
	python3 -B tests/llvm/upstream/bf16_freeze.py
ifeq ($(shell uname -sm),Linux x86_64)
check: bf16-freeze
endif

# The other known defect: -fma(a, b, c) becomes FNMADD on AArch64, which gives +0 for -0.
.PHONY: aarch64-fnmadd
aarch64-fnmadd: | build
	python3 -B tests/llvm/upstream/aarch64_fnmadd.py
check: aarch64-fnmadd

.PHONY: nvptx-selp-param
nvptx-selp-param: | build
	python3 -B tests/llvm/upstream/nvptx_selp_param.py
check: nvptx-selp-param
