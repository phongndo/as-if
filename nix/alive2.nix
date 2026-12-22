# Alive2 built against the LLVM that the passes use. The nixpkgs package
# follows an older LLVM. See docs/refinement.md.
{
  alive2,
  fetchFromGitHub,
  llvmPackages_23,
}:

(alive2.override { llvm = llvmPackages_23.llvm; }).overrideAttrs {
  version = "21.0-unstable-2026-07-23";
  src = fetchFromGitHub {
    owner = "AliveToolkit";
    repo = "alive2";
    rev = "a68009c9e81575bdcc249d3cc534514a76112221";
    hash = "sha256-Aaktd78j9lwcme8HS6+Ex1vL9++V71q2vt1hYMVMsCI=";
  };
}
