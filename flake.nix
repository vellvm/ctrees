{
  description = "CTrees: a cousin of Interaction Trees, dubbed Choice Trees, with native support for non-determinism.";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    # AI: elpi-based rocq-coinduction fork (same commit as pin-depends in rocq-ctree.opam).
    coinduction-repo = {
      url = "github:rogerburtonpatel/companion-tower-coinduction/b2646ca0e55307fa6fd2f96464c27d1e0d7a0dab";
      flake = false;
    };
    relation-algebra-repo = {
      url = "github:damien-pous/relation-algebra/v1.9.2";
      flake = false;
    };
    # AI: rocq-itree is not released; this is the rocq-coinduction port of
    # InteractionTrees, built with the dune files generated below.
    itree-repo = {
      url = "github:rogerburtonpatel/InteractionTrees/post-bugfix";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, flake-utils, coinduction-repo, relation-algebra-repo, itree-repo }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs { inherit system; };
        rocqPkgs = pkgs.rocqPackages_9_3;
        rocq = rocqPkgs.rocq-core;
        ocamlPkgs = rocq.ocamlPackages;

        # AI: dune-project uses (lang dune 3.25); nixpkgs ships an older dune.
        dune = ocamlPkgs.dune_3.overrideAttrs (_: rec {
          version = "3.25.0";
          src = pkgs.fetchurl {
            url = "https://github.com/ocaml/dune/releases/download/${version}/dune-${version}.tbz";
            hash = "sha256-HXBnefqEBXaaGuZn5LqvQiDth+ydi+nU/qDPdb15ATs=";
          };
        });

        duneNativeBuildInputs = [ pkgs.which dune ocamlPkgs.ocaml ocamlPkgs.findlib ];

        coinduction = rocqPkgs.mkRocqDerivation {
          owner = "damien-pous";
          pname = "coinduction";
          version = "elpi-fixes";
          src = coinduction-repo;
          mlPlugin = true;
          propagatedBuildInputs = [ rocqPkgs.stdlib rocqPkgs.rocq-elpi ];
        };

        relation-algebra = rocqPkgs.mkRocqDerivation {
          owner = "damien-pous";
          pname = "relation-algebra";
          version = "1.9.2";
          src = relation-algebra-repo;
          mlPlugin = true;
          propagatedBuildInputs = [ rocqPkgs.stdlib ];
        };

        itree = rocqPkgs.mkRocqDerivation {
          owner = "rogerburtonpatel";
          pname = "itree";
          version = "post-bugfix";
          opam-name = "rocq-itree";
          useDune = true;
          src = itree-repo;
          overrideNativeBuildInputs = duneNativeBuildInputs;
          propagatedBuildInputs = [ rocqPkgs.stdlib rocqPkgs.ExtLib coinduction ];
          postPatch = ''
            find . -name dune -not -path ./theories/dune -delete
            rm -f *.opam *.opam.template
            cat > dune-project <<'EOF'
            (lang dune 3.25)
            (using rocq 0.14)
            (name rocq-itree)
            (package (name rocq-itree))
            EOF
            cat > theories/dune <<'EOF'
            (include_subdirs qualified)
            (rocq.theory
             (name ITree)
             (package rocq-itree)
             (theories Stdlib ExtLib elpi elpi_elpi Coinduction))
            EOF
          '';
        };
      in rec {
        packages = {
          inherit coinduction relation-algebra itree;
          default = rocqPkgs.mkRocqDerivation {
            owner = "vellvm";
            pname = "ctrees";
            version = "dev";
            opam-name = "rocq-ctree";
            useDune = true;
            src = ./.;
            overrideNativeBuildInputs = duneNativeBuildInputs;
            propagatedBuildInputs = with rocqPkgs; [
              stdlib ExtLib equations coinduction relation-algebra itree
            ];
          };
        };

        defaultPackage = packages.default;

        devShells.default = pkgs.mkShell {
          inputsFrom = [ packages.default ];
          shellHook = ''
            unset COQPATH
          '';
        };

        devShell = devShells.default;
      });
}
