# Stable argsort in NumPy. See docs/stable-argsort.md.
# Needs the builds of benchmarks/numpy_argsort/build.sh, so it is not part of check.
.PHONY: numpy-argsort
numpy-argsort:
	python3 -B tests/kernels/argsort.py
	python3 -B tests/kernels/argsort.py defects
