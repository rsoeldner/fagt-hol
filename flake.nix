{
  description = "FAGT in HOL4: Poly/ML + holbuild (with MCP server) build environment";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    # holbuild with `holbuild mcp serve` (not yet in a release): Robert's fork,
    # branch mcp, pinned. Swap to a release tarball once the MCP server ships.
    holbuild-src = {
      url = "github:rsoeldner/holbuild/eadcd1b0f324bcc9def6a2e7fae9cb11e8dd10cb";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, holbuild-src }:
    let
      systems = [ "aarch64-darwin" "x86_64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs { inherit system; }));

      mkHolbuild = pkgs: pkgs.stdenv.mkDerivation {
        pname = "holbuild";
        version = "0.15.75-mcp";
        src = holbuild-src;
        nativeBuildInputs = [ pkgs.polyml pkgs.pkg-config pkgs.makeWrapper ];
        buildInputs = [ pkgs.gmp ];
        makeFlags = [ "POLYC=${pkgs.polyml}/bin/polyc" "PREFIX=${placeholder "out"}" ];
        # The Makefile's install target installs bin, share/holbuild runtime
        # sources and completions under PREFIX.
        installTargets = [ "install" ];
        # Fixes to the pinned fork's MCP server, ours until they are upstream:
        # worker files installed and found after the build; theory names from
        # `Theory X` headers and *Script.sml files; hol_build in a worktree
        # (`directory`); the build log's tail in the job reply.
        patches = [ ./tools/holbuild-mcp.patch ];
        doCheck = false;
      };

      tex = pkgs: pkgs.texliveSmall.withPackages (ps: [ ps.tikz-cd ps.standalone ]);
    in {
      packages = forAllSystems (pkgs: {
        holbuild = mkHolbuild pkgs;
        default = mkHolbuild pkgs;
      });

      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          # polyml gives poly + polyc (holbuild builds its HOL toolchain with
          # them); gmp + cc + pkg-config are what HOL's bin/build links.
          nativeBuildInputs = [ pkgs.stdenv.cc pkgs.pkg-config ];
          buildInputs = [
            pkgs.polyml pkgs.gmp (mkHolbuild pkgs)
            pkgs.python3 pkgs.python3Packages.pytest pkgs.gh pkgs.jq
            (tex pkgs)
          ];
        };
      });
    };
}
