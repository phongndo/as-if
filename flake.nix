{
  description = "as-if — formally verified software optimization";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs =
    { nixpkgs, ... }:
    let
      eachSystem = nixpkgs.lib.genAttrs [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
    in
    {
      devShells = eachSystem (system: {
        default = nixpkgs.legacyPackages.${system}.callPackage ./nix/shell.nix { };
        cross = with nixpkgs.legacyPackages.${system}; mkShell {
          packages = [ llvmPackages_23.clang llvmPackages_23.lld llvmPackages_23.llvm qemu-user gnumake python3 ];
        };
        oracle = with nixpkgs.legacyPackages.${system}; mkShell {
          packages = [ llvmPackages_23.clang gnumake python3 pkg-config flint mpfr gmp ];
        };
        alive = with nixpkgs.legacyPackages.${system}; mkShell {
          packages = [ llvmPackages_23.clang llvmPackages_23.llvm llvmPackages_23.llvm.dev gnumake python3 bitwuzla (callPackage ./nix/alive2.nix { }) ];
        };
      });
      formatter = eachSystem (system: nixpkgs.legacyPackages.${system}.nixfmt);
    };
}
