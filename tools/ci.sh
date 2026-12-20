#!/usr/bin/env bash
# Run each suite in a separate clean checkout inside the pinned Nix shell.
set -euo pipefail

case "$1" in
  proofs)
    if [[ -n ${GITHUB_STEP_SUMMARY:-} ]]; then
      echo "Hosted CI excludes real SmolLM2 weights, physical GPU execution and fresh speed measurements." >> "$GITHUB_STEP_SUMMARY"
    fi
    # These checks work even when the runner cannot execute AVX-512.
    targets=(doctor replay x86-text row-text multiarch-text shader-image scalar-isa)
    missing=()
    for feature in avx512f avx512bw avx512dq avx512vl avx512_bf16 avx512_vnni bmi2; do
      if ! grep -qw "$feature" /proc/cpuinfo; then
        missing+=("$feature")
      fi
    done
    if (( ${#missing[@]} == 0 )); then
      targets+=(check)
    else
      message="Portable coverage only. Full make check omitted. Missing CPU features: ${missing[*]}"
      echo "::warning::$message"
      if [[ -n ${GITHUB_STEP_SUMMARY:-} ]]; then
        echo "$message" >> "$GITHUB_STEP_SUMMARY"
      fi
    fi
    make "${targets[@]}"
    ;;
  kernels)
    make doctor ir smoke artifacts multiarch-codegen root-ir chain-ir \
      hypot-ir cbrt-ir explog-ir actgate-ir rsqrt-ir test-discover cpu-all gpu-soft exhaustive
    ;;
  evidence)
    make -j4 -k --output-sync=target evidence
    ;;
  *)
    echo "Usage: bash tools/ci.sh {proofs|kernels|evidence}" >&2
    exit 2
    ;;
esac
