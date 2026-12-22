{
  mkShell,
  llvmPackages_23,
  elan,
  git,
  jujutsu,
  gnumake,
  cmake,
  ninja,
  nasm,
  vorbis-tools,
  pkg-config,
  flint,
  mpfr,
  gmp,
  python3,
  uv,
  curl,
  jq,
  patch,
  unzip,
  zlib,
  openssl,
  libpng,
  lib,
  stdenv,
  util-linux,
  spirv-tools,
  vulkan-loader,
  vulkan-headers,
  vulkan-tools,
  vulkan-validation-layers,
  mesa,
}:

let
  llvm = llvmPackages_23;
in
mkShell {
  # Elan honors lean-toolchain. nixpkgs.lean4 at this pin is an older release.
  packages = [
    elan
    llvm.clang
    llvm.llvm
    llvm.llvm.dev
    git
    jujutsu
    gnumake
    cmake
    ninja
    pkg-config
    flint
    mpfr
    gmp
    python3
    uv
    curl
    jq
    patch
    unzip
    zlib
    libpng
    spirv-tools
  ]
  ++ lib.optionals stdenv.hostPlatform.isLinux [
    util-linux
    vorbis-tools
    vulkan-loader
    vulkan-headers
    vulkan-tools
    openssl
  ]
  ++ lib.optional stdenv.hostPlatform.isx86_64 nasm;

  # Set VK_DRIVER_FILES only for explicitly targeted tests, never globally.
  AS_IF_ICD_DIR = lib.optionalString stdenv.hostPlatform.isLinux "${mesa}/share/vulkan/icd.d";
  AS_IF_LAYER_DIR = lib.optionalString stdenv.hostPlatform.isLinux "${vulkan-validation-layers}/share/vulkan/explicit_layer.d";
  LLVM_DIR = "${llvm.llvm.dev}/lib/cmake/llvm";
  shellHook = ''
    export CC=clang CXX=clang++
    if [ -z "''${LEAN_NUM_THREADS:-}" ]; then
      if [ -r /proc/meminfo ] && [ "$(awk '/^MemTotal:/{print int($2/1048576)}' /proc/meminfo)" -le 36 ]; then
        export LEAN_NUM_THREADS=2
      else
        export LEAN_NUM_THREADS=4
      fi
    fi
    export CMAKE_BUILD_PARALLEL_LEVEL="''${CMAKE_BUILD_PARALLEL_LEVEL:-4}"
    if [ -d "$PWD/.venv/bin" ]; then
      export PATH="$PWD/.venv/bin:$PATH"
    fi
  '';
}
