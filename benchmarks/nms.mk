# Optional Linux x86-64 CPU study. Only the explicit fetch targets use
# the network. The detector uses an isolated CPython environment.
NMS_VISION := .local/vision-4174d08e42fb04453a373a1208bb086913347adf/torchvision/csrc/ops
NMS_TORCH := .local/torch-2.16.0+cpu/torch
NMS_CXX := env -u NIX_ENFORCE_NO_NATIVE clang++ -std=c++20 -O3 -Wall -Wextra -Werror \
	-march=native -fno-fast-math -ffp-contract=off -fno-math-errno -fno-lto -fPIC \
	-isystem $(NMS_TORCH)/include -I$(NMS_VISION) -I$(NMS_VISION)/cpu -Iexperiments/nms
NMS_LIBS := -Wl,-z,defs -Wl,-rpath,$(abspath $(NMS_TORCH)/lib) -L$(NMS_TORCH)/lib -ltorch_cpu -lc10
NMS_ENV := env OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
NMS_DEPS := $(NMS_TORCH)/include/torch/csrc/stable/ops.h $(NMS_VISION)/StableABICompat.h \
	$(NMS_VISION)/nms.h $(NMS_VISION)/../macros.h benchmarks/nms.mk

.PHONY: nms-fetch detector-fetch detector-capture
nms-fetch:
	python3 -B tools/reference.py nms

detector-fetch:
	python3 -B tools/reference.py detector

build/nms-api.o: $(NMS_VISION)/nms.cpp $(NMS_DEPS) | build
	$(NMS_CXX) -c $< -o $@

build/nms-kernel.o: $(NMS_VISION)/cpu/nms_kernel.cpp $(NMS_DEPS) | build
	$(NMS_CXX) -c $< -o $@
	llvm-objdump -dr $@ > $@.dis

build/nms-original.so: benchmarks/nms.cpp build/nms-api.o build/nms-kernel.o $(NMS_DEPS) benchmarks/clock.h
	$(NMS_CXX) -DORIGINAL -shared $< build/nms-{api,kernel}.o $(NMS_LIBS) -o $@

# Use the same libstdc++ that Nix linked into the native test. The
# unmodified upstream Python wheels have no Nix store search path.
DETECTOR := $(NMS_ENV) XDG_CACHE_HOME="$(CURDIR)/.local/detector-cache" \
	TORCH_HOME="$(CURDIR)/.local/detector-cache/torch" \
	LD_LIBRARY_PATH="$$(ldd build/nms-original.so | awk '$$1=="libstdc++.so.6" {sub(/\/libstdc.*$$/, "", $$3); print $$3}')" \
	.local/detector-venv/bin/python -I -B benchmarks/detector.py

detector-capture: build/nms-original.so
	$(DETECTOR) --capture

.PHONY: nms-original
nms-original: build/nms-original.so
	$(NMS_ENV) python3 -B benchmarks/nms.py --original

NMS_HEADERS := experiments/nms/scan.h experiments/nms/iou.h experiments/divide/plan.h \
	experiments/divide/promote.h benchmarks/nms.mk
NMS_BUILDS := build/nms-main.so build/nms-alt.so build/nms-trace.so

build/nms-scalar.inc: experiments/nms/scalar.py $(NMS_VISION)/cpu/nms_kernel.cpp | build
	python3 -B $<

build/nms-scan.o: experiments/nms/scan.cpp $(NMS_HEADERS) | build
	$(NMS_CXX) -fvisibility=hidden -c $< -o $@
	llvm-objdump -dr --demangle $@ > $@.dis

build/nms-operator-%.o: experiments/nms/operator.cpp experiments/nms/order.h build/nms-scalar.inc $(NMS_HEADERS) $(NMS_DEPS)
	$(NMS_CXX) -fvisibility=hidden -Ibuild -DNMS_NAMESPACE=asif_nms_$* \
		$(if $(filter trace,$*),-DNMS_TRACE) -c $< -o $@

build/nms-driver.o: benchmarks/nms.cpp $(NMS_DEPS) benchmarks/clock.h | build
	$(NMS_CXX) -c $< -o $@

.SECONDARY: build/nms-operator-main.o build/nms-operator-alt.o build/nms-operator-trace.o
$(NMS_BUILDS): build/nms-%.so: build/nms-operator-%.o build/nms-scan.o build/nms-driver.o
	$(NMS_CXX) -shared $(if $(filter alt,$*),build/nms-driver.o build/nms-scan.o $<,$^) $(NMS_LIBS) -o $@

.PHONY: nms-build
nms-build: build/nms-original.so $(NMS_BUILDS)

build/nms-guards: tests/kernels/nms.cpp experiments/nms/order.h build/nms-scan.o $(NMS_HEADERS)
	$(NMS_CXX) $< build/nms-scan.o -o $@

# Needs neither PyTorch nor the network.
.PHONY: nms-guards
check: nms-guards
nms-guards: build/nms-guards
	./$<

.PHONY: nms-check
nms-check: nms-original nms-build nms-guards
	$(NMS_ENV) python3 -B benchmarks/nms_check.py

.PHONY: detector-check
detector-check: nms-build
	$(DETECTOR) --check

.PHONY: bench-nms detector-time
bench-nms: nms-check
	$(NMS_ENV) python3 -B benchmarks/nms_time.py --check

detector-time: nms-build
	$(DETECTOR) --time "$(LAYOUT)" --cpu "$(CPU)" --out "$(OUT)"
