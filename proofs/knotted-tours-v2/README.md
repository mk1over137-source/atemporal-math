# Knotted Tours · Lean proofs and programs 2.0.0

*Local limits for the Casson invariant and knotting in spatial complete graphs* · [Paper series](https://hexagonmath.org/2612.08551) · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045)

Choose a tour uniformly from the Hamiltonian cycles of a complete graph embedded in three-dimensional space. How likely is a prescribed knot? The second edition follows the spatial curve through the calculation of its invariants to a probability bound, even when the edges bend.

## What Lean verifies

| Result | Where to start in the extracted archive |
| --- | --- |
| Theorem 1 bounds the probability of any one value of the second Conway coefficient by $C/n^2$. For straight edges some value attains this order. | `src/tours/tour-decay/ConMainOne.lean` |
| Theorem 4 bounds the probability of each prescribed knot type, Jones polynomial or Conway polynomial. Each probability decays faster than any inverse power of the number of vertices. | `src/tours/tour-decay/ConJonesStarSharp.lean` |
| Proposition 11 guarantees that more than half the tours are knotted from 31,384 vertices onward. This is a sufficient threshold. | `src/tours/tour-decay/ConCertThresholds.lean` |
| The two parities of the second Conway coefficient become equally likely, uniformly over tame embeddings. | `src/tours/tour-decay/ConQuadSpatial.lean` |

Theorems 2 and 3, including the local limit theorem, retain paper proofs. Section 18 of the paper describes the scope. For the precise statements and their axiom lists, see `src/tours/tour-decay/theorems.txt`.

## Get the archive

Download `knotted-tours-lean-v2.0.0.zip` from [Zenodo v2.0.0](https://doi.org/10.5281/zenodo.25733703) or the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/knotted-tours-v2.0.0). Choose the named ZIP under **Assets**. GitHub’s automatic source archives contain the repository snapshot. The proof modules, their dependency pins and third-party notices are in the named ZIP.

SHA-256 of the ZIP

```text
92659a470cce804e3b1b37953f73263db3b14fad4e1e9335b5964bf10671dbdd
```

Use Python 3.11 or later. From the download directory, extract the ZIP and run the file and finite-example checks.

```sh
python3 -m zipfile -e knotted-tours-lean-v2.0.0.zip .
cd knotted-tours-lean-v2.0.0
python3 -IBu verify.py --examples
```

For a full proof check, use Git and [elan](https://github.com/leanprover/elan). From the extracted directory, prepare the pinned packages and choose a fresh build directory outside the archive. Allow several hours.

```sh
elan toolchain install leanprover/lean4:v4.33.1
(cd deps && lake exe cache get)
python3 -IBu verify.py --full --work ../knotted-tours-build --jobs 3
```

The full command compiles 3,027 modules, replays them in the Lean kernel and checks the dependencies of 1,505 selected declarations from an empty environment. See the archive’s `README.md` for offline instructions and a map of the remaining results.

## Credits and earlier versions

Mohan Kolli directed the research. OpenAI Codex developed the second-edition formalization and programs. Codex and Anthropic’s Claude contributed to the first edition. No specialist has reviewed the work.

The original software uses Apache 2.0. The archive includes 1,968 unmodified Lean files from [quantum-topology](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf) by Jordan, Longpre and contributors. Its source uses Apache 2.0 and its accompanying text uses CC BY 4.0. See `NOTICE` and the license files in the archive.

[Software series](https://doi.org/10.5281/zenodo.25661222) · [First-edition source files](../knotted-tours/README.md) · [Version 1.0.0 archive](https://doi.org/10.5281/zenodo.25661223) · [First edition of the paper](https://hexagonmath.org/2612.08551v1)
