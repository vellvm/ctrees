# Choice Trees
[![Docker CI](https://github.com/vellvm/ctrees/workflows/Docker%20CI/badge.svg?branch=dev)](https://github.com/vellvm/ctrees/actions?query=workflow:"Docker%20CI")
[![Nix](https://github.com/vellvm/ctrees/actions/workflows/nix-build.yml/badge.svg)](https://github.com/vellvm/ctrees/actions/workflows/nix-build.yml)

We develop a cousin of Interaction Trees, dubbed _Choice Trees_, with native support for non-determinism.

The optional `ctree-itree-compat` package embeds Interaction Trees into Choice Trees (`compat/Injection.v`) and proves the embedding injective: two ITrees whose images are equal under `equ` are equal under `eq_itree`.
To check these proofs, make `rocq-itree` available and run `dune build compat`; plain `dune build` leaves them out.

## Meta

- Author(s):
  - Nicolas Chappe
  - Paul He
  - Ludovic Henrio
  - Eleftherios Ioannidis
  - Yannick Zakowski
  - Steve Zdancewic
- License: MIT License
- Compatible Rocq versions: 9.2 or later (CI runs 9.3)
- Additional dependencies:
  - dune 3.25 or later
  - [Equations](https://github.com/mattam82/Coq-Equations)
  - [Coinduction](https://github.com/damien-pous/coinduction)
  - [RelationAlgebra](https://github.com/damien-pous/relation-algebra)
- Rocq namespace: `CTree`
- Optional package `ctree-itree-compat` (namespace `CTreeITreeCompat`): embedding of
  [InteractionTrees](https://github.com/DeepSpec/InteractionTrees) into CTrees.
  Additional dependencies: `rocq-itree` and
  [ExtLib](https://github.com/coq-community/coq-ext-lib)

## Related papers

- https://hal.science/hal-05154458
- https://dl.acm.org/doi/10.1145/3571254 (old)

## Building instructions

### Installing dependencies

Installing the opam dependencies
```shell
opam install dune rocq-relation-algebra rocq-coinduction rocq-equations
```

### Obtaining the project

```shell
git clone https://github.com/vellvm/ctrees
cd ctrees
```

### Building the project

```shell
dune build
```

This builds the core library, the examples and the extraction test; it does not
need InteractionTrees or ExtLib.

The `.opam` files are generated from `dune-project`. After changing it, `dune build`
fails with a diff until they are updated with `dune build @opam --auto-promote`.

### Installing

The core library:
```shell
opam install ./rocq-ctree.opam
```

The optional ITree bridge, after making `rocq-itree` available (for example from
the [DeepSpec/InteractionTrees](https://github.com/DeepSpec/InteractionTrees)
repository):
```shell
opam install ./ctree-itree-compat.opam
```
It is used with `From CTreeITreeCompat Require Import Injection.` To build it
in-tree, run `dune build compat`. `opam install .` selects both packages.
The Nix flake provides neither InteractionTrees nor ExtLib, so the bridge does not
build in its development shell; use an opam switch.

