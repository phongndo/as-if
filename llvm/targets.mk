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
OPT_RSQRT := $(MATH_OPT) -passes=as-if-rsqrt -verify-each
OPT_SIGMOID := $(MATH_OPT) -passes=as-if-sigmoid -verify-each
OPT_ATAN := $(MATH_OPT) -passes=as-if-atan -verify-each
OPT_ASINACOS := $(MATH_OPT) -passes=as-if-asin-acos -verify-each
OPT_SINHCOSH := $(MATH_OPT) -passes=as-if-sinh-cosh -verify-each
OPT_ASINHATANH := $(MATH_OPT) -passes=as-if-asinh-atanh -verify-each
OPT_EXPM1LOG1P := $(MATH_OPT) -passes=as-if-expm1-log1p -verify-each
OPT_EXP10LOG10 := $(MATH_OPT) -passes=as-if-exp10-log10 -verify-each
OPT_ACOSH := $(MATH_OPT) -passes=as-if-acosh -verify-each
OPT_ERFC := $(MATH_OPT) -passes=as-if-erfc -verify-each
OPT_EXP2M1LOG2P1 := $(MATH_OPT) -passes=as-if-exp2m1-log2p1 -verify-each
OPT_EXP10M1LOG10P1 := $(MATH_OPT) -passes=as-if-exp10m1-log10p1 -verify-each
OPT_INVTRIGPI := $(MATH_OPT) -passes=as-if-inv-trigpi -verify-each
OPT_SOFTPLUS := $(MATH_OPT) -passes=as-if-softplus -verify-each
OPT_NORMCDF := $(MATH_OPT) -passes=as-if-normcdf -verify-each
OPT_ERFINV := $(MATH_OPT) -passes=as-if-erfinv -verify-each
OPT_RCBRT := $(MATH_OPT) -passes=as-if-rcbrt -verify-each
OPT_LGAMMA := $(MATH_OPT) -passes=as-if-lgamma -verify-each
OPT_BESSELI := $(MATH_OPT) -passes=as-if-bessel-i -verify-each
OPT_BESSELK := $(MATH_OPT) -passes=as-if-bessel-k -verify-each
OPT_LOGIT := $(MATH_OPT) -passes=as-if-logit -verify-each
OPT_TRIGAMMA := $(MATH_OPT) -passes=as-if-trigamma -verify-each
OPT_LAMBERTW := $(MATH_OPT) -passes=as-if-lambertw -verify-each
OPT_EXPINT := $(MATH_OPT) -passes=as-if-expint -verify-each
OPT_GAUSSIAN := $(MATH_OPT) -passes=as-if-gaussian -verify-each
OPT_CHARBONNIER := $(MATH_OPT) -passes=as-if-charbonnier -verify-each
OPT_CARDINAL := $(MATH_OPT) -passes=as-if-cardinal -verify-each
OPT_PROB := $(MATH_OPT) -passes=as-if-prob -verify-each
OPT_DIST := $(MATH_OPT) -passes=as-if-dist -verify-each
OPT_CENTURY := $(MATH_OPT) -passes=as-if-century -verify-each
OPT_TANHERF := $(MATH_OPT) -passes=as-if-tanh-erf -verify-each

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

actgate-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/actgate_native.c -o build/actgate_native.before.ll
	$(MATH_OPT) -passes="function(as-if-actgate)" -verify-each -S build/actgate_native.before.ll -o build/actgate_native.pass.ll
	python3 -BO tests/llvm/native_check.py actgate
	opt -passes="default<O3>" -verify-each build/actgate_native.pass.ll -o build/actgate_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/actgate_native.opt.bc -o build/actgate_native.opt.o
	$(ROW_CC) -fno-math-errno -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all tests/llvm/actgate_native.c build/actgate_native.opt.o $$(pkg-config --cflags --libs mpfr) -lm -o build/test-actgate-llvm
	python3 -BO tests/llvm/native_check.py actgate --execute

.PHONY: rsqrt-ir rsqrt-native
rsqrt-ir: $(PLUGIN)
	$(OPT_RSQRT) -S tests/llvm/rsqrt.ll -o build/rsqrt.after.ll
	FileCheck tests/llvm/rsqrt.ll --input-file=build/rsqrt.after.ll

rsqrt-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/rsqrt_native.c -o build/rsqrt_native.before.ll
	$(MATH_OPT) -passes="function(as-if-rsqrt),default<O3>" -verify-each build/rsqrt_native.before.ll -o build/rsqrt_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/rsqrt_native.opt.bc -o build/rsqrt_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/rsqrt_native.c build/rsqrt_native.opt.o -lm -o build/test-rsqrt-llvm
	./build/test-rsqrt-llvm

.PHONY: tanherf-ir tanherf-native
tanherf-ir: $(PLUGIN)
	$(OPT_TANHERF) -S tests/llvm/tanherf.ll -o build/tanherf.after.ll
	FileCheck tests/llvm/tanherf.ll --input-file=build/tanherf.after.ll

tanherf-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/tanherf_native.c -o build/tanherf_native.before.ll
	$(MATH_OPT) -passes="function(as-if-tanh-erf),default<O3>" -verify-each build/tanherf_native.before.ll -o build/tanherf_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/tanherf_native.opt.bc -o build/tanherf_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/tanherf_native.c build/tanherf_native.opt.o -lm -o build/test-tanherf-llvm
	./build/test-tanherf-llvm

.PHONY: sigmoid-ir sigmoid-native
sigmoid-ir: $(PLUGIN)
	$(OPT_SIGMOID) -S tests/llvm/sigmoid.ll -o build/sigmoid.after.ll
	FileCheck tests/llvm/sigmoid.ll --input-file=build/sigmoid.after.ll

sigmoid-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/sigmoid_native.c -o build/sigmoid_native.before.ll
	$(MATH_OPT) -passes="function(as-if-sigmoid),default<O3>" -verify-each build/sigmoid_native.before.ll -o build/sigmoid_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/sigmoid_native.opt.bc -o build/sigmoid_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/sigmoid_native.c build/sigmoid_native.opt.o -lm -o build/test-sigmoid-llvm
	./build/test-sigmoid-llvm

.PHONY: atan-ir atan-native
atan-ir: $(PLUGIN)
	$(OPT_ATAN) -S tests/llvm/atan.ll -o build/atan.after.ll
	FileCheck tests/llvm/atan.ll --input-file=build/atan.after.ll

atan-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/atan_native.c -o build/atan_native.before.ll
	$(MATH_OPT) -passes="function(as-if-atan),default<O3>" -verify-each build/atan_native.before.ll -o build/atan_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/atan_native.opt.bc -o build/atan_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/atan_native.c build/atan_native.opt.o -lm -o build/test-atan-llvm
	./build/test-atan-llvm

.PHONY: asinacos-ir asinacos-native
asinacos-ir: $(PLUGIN)
	$(OPT_ASINACOS) -S tests/llvm/asinacos.ll -o build/asinacos.after.ll
	FileCheck tests/llvm/asinacos.ll --input-file=build/asinacos.after.ll

asinacos-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/asinacos_native.c -o build/asinacos_native.before.ll
	$(MATH_OPT) -passes="function(as-if-asin-acos),default<O3>" -verify-each build/asinacos_native.before.ll -o build/asinacos_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/asinacos_native.opt.bc -o build/asinacos_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/asinacos_native.c build/asinacos_native.opt.o -lm -o build/test-asinacos-llvm
	./build/test-asinacos-llvm

.PHONY: sinhcosh-ir sinhcosh-native
sinhcosh-ir: $(PLUGIN)
	$(OPT_SINHCOSH) -S tests/llvm/sinhcosh.ll -o build/sinhcosh.after.ll
	FileCheck tests/llvm/sinhcosh.ll --input-file=build/sinhcosh.after.ll

sinhcosh-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/sinhcosh_native.c -o build/sinhcosh_native.before.ll
	$(MATH_OPT) -passes="function(as-if-sinh-cosh),default<O3>" -verify-each build/sinhcosh_native.before.ll -o build/sinhcosh_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/sinhcosh_native.opt.bc -o build/sinhcosh_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/sinhcosh_native.c build/sinhcosh_native.opt.o -lm -o build/test-sinhcosh-llvm
	./build/test-sinhcosh-llvm

.PHONY: asinhatanh-ir asinhatanh-native
asinhatanh-ir: $(PLUGIN)
	$(OPT_ASINHATANH) -S tests/llvm/asinhatanh.ll -o build/asinhatanh.after.ll
	FileCheck tests/llvm/asinhatanh.ll --input-file=build/asinhatanh.after.ll

asinhatanh-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/asinhatanh_native.c -o build/asinhatanh_native.before.ll
	$(MATH_OPT) -passes="function(as-if-asinh-atanh),default<O3>" -verify-each build/asinhatanh_native.before.ll -o build/asinhatanh_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/asinhatanh_native.opt.bc -o build/asinhatanh_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/asinhatanh_native.c build/asinhatanh_native.opt.o -lm -o build/test-asinhatanh-llvm
	./build/test-asinhatanh-llvm

.PHONY: expm1log1p-ir expm1log1p-native
expm1log1p-ir: $(PLUGIN)
	$(OPT_EXPM1LOG1P) -S tests/llvm/expm1log1p.ll -o build/expm1log1p.after.ll
	FileCheck tests/llvm/expm1log1p.ll --input-file=build/expm1log1p.after.ll

expm1log1p-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/expm1log1p_native.c -o build/expm1log1p_native.before.ll
	$(MATH_OPT) -passes="function(as-if-expm1-log1p),default<O3>" -verify-each build/expm1log1p_native.before.ll -o build/expm1log1p_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/expm1log1p_native.opt.bc -o build/expm1log1p_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/expm1log1p_native.c build/expm1log1p_native.opt.o -lm -o build/test-expm1log1p-llvm
	./build/test-expm1log1p-llvm

.PHONY: exp10log10-ir exp10log10-native
exp10log10-ir: $(PLUGIN)
	$(OPT_EXP10LOG10) -S tests/llvm/exp10log10.ll -o build/exp10log10.after.ll
	FileCheck tests/llvm/exp10log10.ll --input-file=build/exp10log10.after.ll

exp10log10-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/exp10log10_native.c -o build/exp10log10_native.before.ll
	$(MATH_OPT) -passes="function(as-if-exp10-log10),default<O3>" -verify-each build/exp10log10_native.before.ll -o build/exp10log10_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/exp10log10_native.opt.bc -o build/exp10log10_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/exp10log10_native.c build/exp10log10_native.opt.o -lm -o build/test-exp10log10-llvm
	./build/test-exp10log10-llvm

.PHONY: acosh-ir acosh-native
acosh-ir: $(PLUGIN)
	$(OPT_ACOSH) -S tests/llvm/acosh.ll -o build/acosh.after.ll
	FileCheck tests/llvm/acosh.ll --input-file=build/acosh.after.ll

acosh-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/acosh_native.c -o build/acosh_native.before.ll
	$(MATH_OPT) -passes="function(as-if-acosh),default<O3>" -verify-each build/acosh_native.before.ll -o build/acosh_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/acosh_native.opt.bc -o build/acosh_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/acosh_native.c build/acosh_native.opt.o -lm -o build/test-acosh-llvm
	./build/test-acosh-llvm

.PHONY: erfc-ir erfc-native
erfc-ir: $(PLUGIN)
	$(OPT_ERFC) -S tests/llvm/erfc.ll -o build/erfc.after.ll
	FileCheck tests/llvm/erfc.ll --input-file=build/erfc.after.ll

erfc-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/erfc_native.c -o build/erfc_native.before.ll
	$(MATH_OPT) -passes="function(as-if-erfc),default<O3>" -verify-each build/erfc_native.before.ll -o build/erfc_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/erfc_native.opt.bc -o build/erfc_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/erfc_native.c build/erfc_native.opt.o -lm -o build/test-erfc-llvm
	./build/test-erfc-llvm

.PHONY: exp2m1log2p1-ir exp2m1log2p1-native
exp2m1log2p1-ir: $(PLUGIN)
	$(OPT_EXP2M1LOG2P1) -S tests/llvm/exp2m1log2p1.ll -o build/exp2m1log2p1.after.ll
	FileCheck tests/llvm/exp2m1log2p1.ll --input-file=build/exp2m1log2p1.after.ll

exp2m1log2p1-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/exp2m1log2p1_native.c -o build/exp2m1log2p1_native.before.ll
	$(MATH_OPT) -passes="function(as-if-exp2m1-log2p1),default<O3>" -verify-each build/exp2m1log2p1_native.before.ll -o build/exp2m1log2p1_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/exp2m1log2p1_native.opt.bc -o build/exp2m1log2p1_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/exp2m1log2p1_native.c build/exp2m1log2p1_native.opt.o -lm -o build/test-exp2m1log2p1-llvm
	./build/test-exp2m1log2p1-llvm

.PHONY: exp10m1log10p1-ir exp10m1log10p1-native
exp10m1log10p1-ir: $(PLUGIN)
	$(OPT_EXP10M1LOG10P1) -S tests/llvm/exp10m1log10p1.ll -o build/exp10m1log10p1.after.ll
	FileCheck tests/llvm/exp10m1log10p1.ll --input-file=build/exp10m1log10p1.after.ll

exp10m1log10p1-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/exp10m1log10p1_native.c -o build/exp10m1log10p1_native.before.ll
	$(MATH_OPT) -passes="function(as-if-exp10m1-log10p1),default<O3>" -verify-each build/exp10m1log10p1_native.before.ll -o build/exp10m1log10p1_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/exp10m1log10p1_native.opt.bc -o build/exp10m1log10p1_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/exp10m1log10p1_native.c build/exp10m1log10p1_native.opt.o -lm -o build/test-exp10m1log10p1-llvm
	./build/test-exp10m1log10p1-llvm

.PHONY: invtrigpi-ir invtrigpi-native
invtrigpi-ir: $(PLUGIN)
	$(OPT_INVTRIGPI) -S tests/llvm/invtrigpi.ll -o build/invtrigpi.after.ll
	FileCheck tests/llvm/invtrigpi.ll --input-file=build/invtrigpi.after.ll

invtrigpi-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/invtrigpi_native.c -o build/invtrigpi_native.before.ll
	$(MATH_OPT) -passes="function(as-if-inv-trigpi),default<O3>" -verify-each build/invtrigpi_native.before.ll -o build/invtrigpi_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/invtrigpi_native.opt.bc -o build/invtrigpi_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/invtrigpi_native.c build/invtrigpi_native.opt.o -lm -o build/test-invtrigpi-llvm
	./build/test-invtrigpi-llvm

.PHONY: softplus-ir softplus-native
softplus-ir: $(PLUGIN)
	$(OPT_SOFTPLUS) -S tests/llvm/softplus.ll -o build/softplus.after.ll
	FileCheck tests/llvm/softplus.ll --input-file=build/softplus.after.ll

softplus-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/softplus_native.c -o build/softplus_native.before.ll
	$(MATH_OPT) -passes="function(as-if-softplus),default<O3>" -verify-each build/softplus_native.before.ll -o build/softplus_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/softplus_native.opt.bc -o build/softplus_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/softplus_native.c build/softplus_native.opt.o -lm -o build/test-softplus-llvm
	./build/test-softplus-llvm

.PHONY: normcdf-ir normcdf-native
normcdf-ir: $(PLUGIN)
	$(OPT_NORMCDF) -S tests/llvm/normcdf.ll -o build/normcdf.after.ll
	FileCheck tests/llvm/normcdf.ll --input-file=build/normcdf.after.ll

normcdf-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/normcdf_native.c -o build/normcdf_native.before.ll
	$(MATH_OPT) -passes="function(as-if-normcdf),default<O3>" -verify-each build/normcdf_native.before.ll -o build/normcdf_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/normcdf_native.opt.bc -o build/normcdf_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/normcdf_native.c build/normcdf_native.opt.o -lm -o build/test-normcdf-llvm
	./build/test-normcdf-llvm

.PHONY: erfinv-ir erfinv-native
erfinv-ir: $(PLUGIN)
	$(OPT_ERFINV) -S tests/llvm/erfinv.ll -o build/erfinv.after.ll
	FileCheck tests/llvm/erfinv.ll --input-file=build/erfinv.after.ll

erfinv-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/erfinv_native.c -o build/erfinv_native.before.ll
	$(MATH_OPT) -passes="function(as-if-erfinv),default<O3>" -verify-each build/erfinv_native.before.ll -o build/erfinv_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/erfinv_native.opt.bc -o build/erfinv_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/erfinv_native.c build/erfinv_native.opt.o -lm -o build/test-erfinv-llvm
	./build/test-erfinv-llvm

.PHONY: rcbrt-ir rcbrt-native
rcbrt-ir: $(PLUGIN)
	$(OPT_RCBRT) -S tests/llvm/rcbrt.ll -o build/rcbrt.after.ll
	FileCheck tests/llvm/rcbrt.ll --input-file=build/rcbrt.after.ll

rcbrt-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/rcbrt_native.c -o build/rcbrt_native.before.ll
	$(MATH_OPT) -passes="function(as-if-rcbrt),default<O3>" -verify-each build/rcbrt_native.before.ll -o build/rcbrt_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/rcbrt_native.opt.bc -o build/rcbrt_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/rcbrt_native.c build/rcbrt_native.opt.o -lm -o build/test-rcbrt-llvm
	./build/test-rcbrt-llvm

.PHONY: lgamma-ir lgamma-native
lgamma-ir: $(PLUGIN)
	$(OPT_LGAMMA) -S tests/llvm/lgamma.ll -o build/lgamma.after.ll
	FileCheck tests/llvm/lgamma.ll --input-file=build/lgamma.after.ll

lgamma-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/lgamma_native.c -o build/lgamma_native.before.ll
	$(MATH_OPT) -passes="function(as-if-lgamma),default<O3>" -verify-each build/lgamma_native.before.ll -o build/lgamma_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/lgamma_native.opt.bc -o build/lgamma_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/lgamma_native.c build/lgamma_native.opt.o -lm -o build/test-lgamma-llvm
	./build/test-lgamma-llvm

.PHONY: besseli-ir besseli-native
besseli-ir: $(PLUGIN)
	$(OPT_BESSELI) -S tests/llvm/besseli.ll -o build/besseli.after.ll
	FileCheck tests/llvm/besseli.ll --input-file=build/besseli.after.ll

besseli-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/besseli_native.c -o build/besseli_native.before.ll
	$(MATH_OPT) -passes="function(as-if-bessel-i),default<O3>" -verify-each build/besseli_native.before.ll -o build/besseli_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/besseli_native.opt.bc -o build/besseli_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/besseli_native.c build/besseli_native.opt.o -lm -o build/test-besseli-llvm
	./build/test-besseli-llvm

.PHONY: besselk-ir besselk-native
besselk-ir: $(PLUGIN)
	$(OPT_BESSELK) -S tests/llvm/besselk.ll -o build/besselk.after.ll
	FileCheck tests/llvm/besselk.ll --input-file=build/besselk.after.ll

besselk-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/besselk_native.c -o build/besselk_native.before.ll
	$(MATH_OPT) -passes="function(as-if-bessel-k),default<O3>" -verify-each build/besselk_native.before.ll -o build/besselk_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/besselk_native.opt.bc -o build/besselk_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/besselk_native.c build/besselk_native.opt.o -lm -o build/test-besselk-llvm
	./build/test-besselk-llvm

.PHONY: logit-ir logit-native
logit-ir: $(PLUGIN)
	$(OPT_LOGIT) -S tests/llvm/logit.ll -o build/logit.after.ll
	FileCheck tests/llvm/logit.ll --input-file=build/logit.after.ll

logit-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/logit_native.c -o build/logit_native.before.ll
	$(MATH_OPT) -passes="function(as-if-logit),default<O3>" -verify-each build/logit_native.before.ll -o build/logit_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/logit_native.opt.bc -o build/logit_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/logit_native.c build/logit_native.opt.o -lm -o build/test-logit-llvm
	./build/test-logit-llvm

.PHONY: trigamma-ir trigamma-native
trigamma-ir: $(PLUGIN)
	$(OPT_TRIGAMMA) -S tests/llvm/trigamma.ll -o build/trigamma.after.ll
	FileCheck tests/llvm/trigamma.ll --input-file=build/trigamma.after.ll

trigamma-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/trigamma_native.c -o build/trigamma_native.before.ll
	$(MATH_OPT) -passes="function(as-if-trigamma),default<O3>" -verify-each build/trigamma_native.before.ll -o build/trigamma_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/trigamma_native.opt.bc -o build/trigamma_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/trigamma_native.c build/trigamma_native.opt.o -lm -o build/test-trigamma-llvm
	./build/test-trigamma-llvm

.PHONY: lambertw-ir lambertw-native
lambertw-ir: $(PLUGIN)
	$(OPT_LAMBERTW) -S tests/llvm/lambertw.ll -o build/lambertw.after.ll
	FileCheck tests/llvm/lambertw.ll --input-file=build/lambertw.after.ll

lambertw-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/lambertw_native.c -o build/lambertw_native.before.ll
	$(MATH_OPT) -passes="function(as-if-lambertw),default<O3>" -verify-each build/lambertw_native.before.ll -o build/lambertw_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/lambertw_native.opt.bc -o build/lambertw_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/lambertw_native.c build/lambertw_native.opt.o -lm -o build/test-lambertw-llvm
	./build/test-lambertw-llvm

.PHONY: expint-ir expint-native
expint-ir: $(PLUGIN)
	$(OPT_EXPINT) -S tests/llvm/expint.ll -o build/expint.after.ll
	FileCheck tests/llvm/expint.ll --input-file=build/expint.after.ll

expint-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/expint_native.c -o build/expint_native.before.ll
	$(MATH_OPT) -passes="function(as-if-expint),default<O3>" -verify-each build/expint_native.before.ll -o build/expint_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/expint_native.opt.bc -o build/expint_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/expint_native.c build/expint_native.opt.o -lm -o build/test-expint-llvm
	./build/test-expint-llvm

.PHONY: gaussian-ir gaussian-native
gaussian-ir: $(PLUGIN)
	$(OPT_GAUSSIAN) -S tests/llvm/gaussian.ll -o build/gaussian.after.ll
	FileCheck tests/llvm/gaussian.ll --input-file=build/gaussian.after.ll

gaussian-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/gaussian_native.c -o build/gaussian_native.before.ll
	$(MATH_OPT) -passes="function(as-if-gaussian),default<O3>" -verify-each build/gaussian_native.before.ll -o build/gaussian_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/gaussian_native.opt.bc -o build/gaussian_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/gaussian_native.c build/gaussian_native.opt.o -lm -o build/test-gaussian-llvm
	./build/test-gaussian-llvm

.PHONY: charbonnier-ir charbonnier-native
charbonnier-ir: $(PLUGIN)
	$(OPT_CHARBONNIER) -S tests/llvm/charbonnier.ll -o build/charbonnier.after.ll
	FileCheck tests/llvm/charbonnier.ll --input-file=build/charbonnier.after.ll

charbonnier-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/charbonnier_native.c -o build/charbonnier_native.before.ll
	$(MATH_OPT) -passes="function(as-if-charbonnier),default<O3>" -verify-each build/charbonnier_native.before.ll -o build/charbonnier_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/charbonnier_native.opt.bc -o build/charbonnier_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/charbonnier_native.c build/charbonnier_native.opt.o -lm -o build/test-charbonnier-llvm
	./build/test-charbonnier-llvm

.PHONY: cardinal-ir cardinal-native
cardinal-ir: $(PLUGIN)
	$(OPT_CARDINAL) -S tests/llvm/cardinal.ll -o build/cardinal.after.ll
	FileCheck tests/llvm/cardinal.ll --input-file=build/cardinal.after.ll

cardinal-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/cardinal_native.c -o build/cardinal_native.before.ll
	$(MATH_OPT) -passes="function(as-if-cardinal),default<O3>" -verify-each build/cardinal_native.before.ll -o build/cardinal_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/cardinal_native.opt.bc -o build/cardinal_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/cardinal_native.c build/cardinal_native.opt.o -lm -o build/test-cardinal-llvm
	./build/test-cardinal-llvm

.PHONY: prob-ir prob-native
prob-ir: $(PLUGIN)
	$(OPT_PROB) -S tests/llvm/prob.ll -o build/prob.after.ll
	FileCheck tests/llvm/prob.ll --input-file=build/prob.after.ll

prob-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/prob_native.c -o build/prob_native.before.ll
	$(MATH_OPT) -passes="function(as-if-prob),default<O3>" -verify-each build/prob_native.before.ll -o build/prob_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/prob_native.opt.bc -o build/prob_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/prob_native.c build/prob_native.opt.o -lm -o build/test-prob-llvm
	./build/test-prob-llvm

.PHONY: dist-ir dist-native
dist-ir: $(PLUGIN)
	$(OPT_DIST) -S tests/llvm/dist.ll -o build/dist.after.ll
	FileCheck tests/llvm/dist.ll --input-file=build/dist.after.ll

dist-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/dist_native.c -o build/dist_native.before.ll
	$(MATH_OPT) -passes="function(as-if-dist),default<O3>" -verify-each build/dist_native.before.ll -o build/dist_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/dist_native.opt.bc -o build/dist_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/dist_native.c build/dist_native.opt.o -lm -o build/test-dist-llvm
	./build/test-dist-llvm

.PHONY: century-ir century-native
century-ir: $(PLUGIN)
	$(OPT_CENTURY) -S tests/llvm/century.ll -o build/century.after.ll
	FileCheck tests/llvm/century.ll --input-file=build/century.after.ll

century-native: $(PLUGIN)
	$(ROW_CC) -O1 -fno-math-errno -DBUILD_KERNELS -S -emit-llvm tests/llvm/century_native.c -o build/century_native.before.ll
	$(MATH_OPT) -passes="function(as-if-century),default<O3>" -verify-each build/century_native.before.ll -o build/century_native.opt.bc
	$(ROW_CC) -Wno-unused-command-line-argument -fno-math-errno -c build/century_native.opt.bc -o build/century_native.opt.o
	$(ROW_CC) -fno-math-errno -pthread tests/llvm/century_native.c build/century_native.opt.o -lm -o build/test-century-llvm
	./build/test-century-llvm

# The longer native drivers include full word sweeps and exploratory timings.
LLVM_IR_CHECKS := root-ir chain-ir reciprocal-cycle hypot-ir cbrt-ir explog-ir actgate-ir rsqrt-ir tanherf-ir \
    sigmoid-ir atan-ir asinacos-ir sinhcosh-ir asinhatanh-ir expm1log1p-ir exp10log10-ir \
    acosh-ir erfc-ir exp2m1log2p1-ir exp10m1log10p1-ir invtrigpi-ir softplus-ir normcdf-ir \
    erfinv-ir rcbrt-ir lgamma-ir besseli-ir besselk-ir logit-ir trigamma-ir lambertw-ir \
    expint-ir gaussian-ir charbonnier-ir cardinal-ir prob-ir dist-ir century-ir
LLVM_PROOF_CHECKS := root-proof chain-proof odd-proof bfone-proof bfpack-proof divide-proof \
    difference-proof
LLVM_NATIVE_SAMPLES := hypot-native cbrt-native explog-native actgate-native
LLVM_NATIVE_SWEEPS := rsqrt-native tanherf-native sigmoid-native atan-native asinacos-native \
    sinhcosh-native asinhatanh-native expm1log1p-native exp10log10-native acosh-native \
    erfc-native exp2m1log2p1-native exp10m1log10p1-native invtrigpi-native softplus-native \
    normcdf-native erfinv-native rcbrt-native lgamma-native besseli-native besselk-native \
    logit-native trigamma-native lambertw-native expint-native gaussian-native \
    charbonnier-native cardinal-native prob-native dist-native century-native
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
