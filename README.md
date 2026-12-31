<p align="center"><img src="docs/mark.png" width="320" alt="A teal and copper serpent forms an infinity symbol among mathematical symbols and geometric arcs."></p>
<h1 align="center">Atemporal Research</h1>

<p align="center"><em>Timeless knowledge.</em></p>

[Atemporal Research](https://atemporalresearch.org) publishes new results in mathematics and physics as open preprints. This repository holds Lean proofs, programs and data for them.

It also holds Atemporal Math, our atlas of the connections between theorems in Lean. Each arrow leads from a theorem to a result it uses. Hide the names and dates, and you can explore the structure of a proof on its own.

Explore [fourteen recent proofs](#explore-recent-proofs) or try the [ten-node example](#try-it-locally).

## Predict which theorems a proof uses

Our first experiment starts with the Riemann hypothesis. Given just its statement and an earlier library of theorems, can a predictor anticipate which results a later proof will use?

[Download the interactive viewer](https://github.com/mk1over137-source/atemporal-math/releases/download/v0.1.0/atemporal-math-infinity.html) · [Read the experiment](experiments/riemann/README.md) · [Get the data](data/README.md) · [Find the proof sources](sources/README.md)

[![Interactive viewer comparing seven rankings and tracing a predicted theorem to its caller](docs/overview.png)](https://github.com/mk1over137-source/atemporal-math/releases/download/v0.1.0/atemporal-math-infinity.html)

Open the downloaded HTML file in a browser. Try the second prediction under **Hybrid** and follow the path to the arithmetic fact it found. All 350 predictions and their scores work offline. Links to the original source lines need internet access.

## Try it locally

Use Python 3.11 or newer. The CLI uses only the standard library. Run the commands from the checkout.

```sh
git clone https://github.com/mk1over137-source/atemporal-math.git
cd atemporal-math
python3 -m mathatlas sample
python3 -m mathatlas sample --reveal
python3 -m mathatlas verify
python3 -m mathatlas trace 2
```

The ten-node sample contains three zeta theorems that share a dependency. Compare the two views. Can you tell which node they share before seeing its name?

## Explore recent proofs

[Pairwise FCC crystallization for localized radial interactions](proofs/pairwise-fcc/) studies how a force that depends only on distance selects the stacking of triangular layers. For a class of very narrow wells in three dimensions, the infimum of the excess energy has surface order $N^{2/3}$, and only face-centred cubic crystals attain the bulk energy among periodic configurations. [Read the statement](proofs/pairwise-fcc/lean/FccClaim.lean) or [download the Lean proof and verification logs](https://doi.org/10.5281/zenodo.25714455). The [main proof](proofs/pairwise-fcc/lean/FccFull.lean) supplies all three geometric inputs.

[Sharp Lieb–Oxford and free-energy bounds for the one-dimensional log gas](https://hexagonmath.org/2612.09804v1) proves the sharp Lieb–Oxford inequality for $N$ particles on a line or a circle that repel through the logarithm of their distance. If $\rho$ is their summed density, the mean interaction energy is at least $\tfrac12\iint\log\frac1{|x-y|} \rho(x)\rho(y) dx dy-\tfrac12\int\rho\log(2\pi\rho) dx$ on the line. The paper finds every case of equality, and it proves the sharp bound for the free energy at every inverse temperature $\beta>0$. A [supplement](https://hexagonmath.org/2612.09489v1) treats stability below $\beta=2$ and related determinant bounds. Lean 4.37.1 proves the bound for the energy, the bounds for the free energy with their cases of equality in the circle chart, and one stability theorem of the supplement. The cases of equality for the energy and the critical deficit of the supplement are proved only on paper. Read [the proof files](proofs/log-gas-1d/README.md), download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25693577) or choose `log-gas-1d-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/log-gas-1d-v1.0.0). Start with `lean/LogGas.lean` for the energy and `lean/Thermal.lean` for the free energy.

[The sharp constant for reducing quantum state discrimination to pairs](https://hexagonmath.org/2612.08558v1) answers a question that Lee and Lami asked in 2026. One of $N$ known quantum states is given. Let $E$ be the least error in identifying it and $p$ the sum of the least errors for all pairs of states. Then $E\le C_Np$ with $C_N=(1+\sqrt{1-2/N})^2$, and no smaller constant is possible for any $N\ge2$. For three states the paper finds all pairs $(p,E)$. Lean 4.37.1 proves these statements and a bound for the pretty good measurement. The full characterization of equality in that bound is proved only in the paper. Read [the proof files](proofs/pairwise-errors/README.md), download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25661201) or choose `pairwise-errors-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/pairwise-errors-v1.0.0). Start with `lean/PairAll.lean`.

*Local limits for the Casson invariant and knotting in spatial complete graphs* ([paper series](https://hexagonmath.org/2612.08551)) asks how often the same knot can occur when a tour visits every vertex once. In every tame embedding of the complete graph, even the most likely knot has probability tending to zero faster than any inverse power of the number of vertices. More than half of all tours are knotted for $n\ge31{,}384$. Version 2.0.0 uses Lean 4.33.1 to prove the knot and polynomial bounds in Theorem 4 and the largest point mass bound for the Casson invariant in Theorem 1. Theorems 2 and 3 retain paper proofs. [Read the verification guide](proofs/knotted-tours-v2/README.md) or download the software from [Zenodo v2.0.0](https://doi.org/10.5281/zenodo.25733703) or [GitHub](https://github.com/mk1over137-source/atemporal-math/releases/tag/knotted-tours-v2.0.0).

[The number of cancellable petal permutations](https://hexagonmath.org/2612.08439v1) answers a question that Even-Zohar, Hass, Linial and Nowik asked in 2018. A petal diagram describes a knot by a permutation of $2n+1$ heights. Some of these permutations shrink to a single petal by repeatedly deleting two neighbours at neighbouring heights, which shows that the knot is trivial. Their number is $27^n n!\,e^{-cn^{1/3}+O(\log n)}$, where $c\approx4.0147$ comes from the largest zero of the Airy function. Lean 4.37.1 proves an exact recurrence, explicit bounds for every $n$ and the constant $c$ as a limit. The error term $O(\log n)$ is proved in the paper. Read [the proof files](proofs/petal-count/README.md), download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25658572) or choose `petal-count-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/petal-count-v1.0.0). Start with `lean/PetalRecurrence.lean` for the recurrence and `lean/StretchAiry.lean` for the constant.

[Limit laws for finite type invariants of random knots](https://hexagonmath.org/2612.08006v1) proves a conjecture of Even-Zohar, Hass, Linial and Nowik. On random petal diagrams every knot invariant of finite type converges in distribution after scaling. The same holds for random grid diagrams and random polygons, so a long random polygon with independent vertices is almost always knotted. Lean 4.33.1 proves the petal case for one invariant from three known facts about knots, which are assumptions there. Read [the proof files](proofs/random-knots/README.md), download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25642618) or choose `random-knots-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/random-knots-v1.0.0). Start with `lean/PetalTheorem.lean`.

[Linking number, signature and writhe of random two-component two-bridge links](https://hexagonmath.org/2612.08000v1) proves a joint local limit theorem for these invariants of a uniformly random link with a given number of crossings. Lean 4.33.1 verifies the limit theorems and the second moments for a combinatorial model of the links. The paper cites the classical theorems that connect the model with links in space. Read [the proof files](proofs/writhe/README.md), download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25642616) or choose `writhe-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/writhe-v1.0.0). Start with `lean/WritheTheorems.lean`.

[Chirally cosmetic bandings and distance-one surgeries on lens spaces](https://hexagonmath.org/2612.06010v2) classifies the chiral lens spaces of prime order that admit a distance-one surgery to their mirror image. Two families and $L(29,8)$ give the complete list at prime order, up to orientation. The [computations and data](https://doi.org/10.5281/zenodo.25761449) include an exact classification below order one million for surgeries along null-homologous knots.

For $n\ge3$ the only two-strand torus link $T(2,n)$ with a single band to its mirror is $T(2,5)$. The [Lean proof](https://github.com/mk1over137-source/chiral-banding) covers the $n=9$ case left open by Charles Livingston. Its [current archive](https://doi.org/10.5281/zenodo.25754562) uses Lean 4.37.1. For the original Lean 4.33.1 proof, download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25529011) or choose `chiral-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/chiral-v1.0.0). Start with `law/End.lean` for the final theorem and `joint/LinkSignature.lean` for the bound that it contradicts.

[Equal quantum dimensions and different Hopf link invariants beyond any fixed Casimir degree](https://hexagonmath.org/2612.05988v1) constructs, for every degree bound, two colours of some $\mathfrak{sl}_N$ with the same central characters through that degree and the same quantum dimension but different Hopf link invariants. Lean 4.33.1 verifies the construction for coordinates and formal series. The paper supplies the step to representations and link invariants. Download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25527130) or choose `hopf-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/hopf-v1.0.0). Start with `lean/HopfSeparation.lean` for the general theorem and `lean/HopfNine.lean` for an explicit pair.

[Exact Distance from Tripartite GHZ States to the Null Cone in Local Dimensions Three and Four](https://hexagonmath.org/2612.05987v1) shows that a unit tensor in the null cone has squared overlap at most 5/6 with the three-level GHZ state and at most 7/8 with the four-level one, and that both values are attained. Lean 4.33.1 verifies the three-level values. The four-level proof uses six integer certificates. Download [both archives from Zenodo](https://doi.org/10.5281/zenodo.25527022) or choose `ghz-null-cone-lean-v1.0.0.zip` and `ghz-null-cone-supplement-v1.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/ghz-null-cone-v1.0.0). Start with `lean/Sharp.lean` for the three-level theorem.

[Sharp Dirichlet energy bounds for two-point oscillations of Lipschitz functions on nested balls](https://hexagonmath.org/2612.05614v1) gives an exact fourth-order expansion of the optimal two-point energy ratio and classifies its minimizers at all feasible positive gaps. For the Lean 4.33.1 proof, download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25503497) or choose `lieb-oxford-neumann-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/lieb-oxford-neumann-v1.0.0). Start with `global/small-gap/FourthGap.lean` and `global/rotation/RotationClassification.lean`.

[Antipodal placement minimizes the Dirichlet energy of two plates in a ball](https://hexagonmath.org/2612.05601v1) classifies all minimizing pairs of centers under a common Lipschitz bound. For the Lean 4.33.1 proof, download [the archive from Zenodo](https://doi.org/10.5281/zenodo.25502511) or choose `two-plates-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/two-plates-v1.0.0). Start with `WeightedAntipodal.lean` for the classification.

[A Lean proof of Yong Li’s Lieb–Oxford bound and a numerical refinement](https://hexagonmath.org/2612.05146v1) appeared on Hexagon on 21 December 2026. For the Lean 4.33.1 sources and verification logs, download [the proof ZIP from Zenodo](https://doi.org/10.5281/zenodo.25466960) or choose `lieb-oxford-li-lean-v1.0.0.zip` from the [GitHub release](https://github.com/mk1over137-source/atemporal-math/releases/tag/lieb-oxford-li-v1.0.0). The proof is distributed separately from the benchmark.

The [December 29 research guide](sources/2026-12-29/README.md) covers eight new OpenAI manuscripts, the corrected finiteness proof, external BSD checks, fourteen DeepMind formalizations and selected model-assisted papers. It identifies which nine challenges needed patched sources and which registry entries still contain placeholders.

The [December 20 research guide](sources/2026-12-20/README.md) covers 17 papers and reports from OpenAI, Anthropic, Google Research, DeepMind and their collaborators. It links full manuscripts, available proof sources and pinned dependencies. The guide separates upstream claims and reported checks from static source evidence. The [registry index](sources/2026-12-20/registry.json) follows two updates to Formal Conjectures and their Palomar references.

```sh
python3 scripts/research.py list
python3 scripts/research.py show bsd-rank
python3 scripts/sources.py show claude-fermat
```

The [Cogentic collection](sources/cogentic/README.md) links eight full manuscripts, three Lean projects and their pinned dependencies. The offline reader traces 64 selected proof steps to the pages where they occur. These sources remain separate from the frozen Riemann experiment.

```sh
python3 -m mathatlas.cogentic fetch all
python3 -m mathatlas.cogentic reader
```

## Reproduce the benchmark

```sh
python3 -m mathatlas fetch
python3 -m mathatlas reproduce
```

The download is about 74 MiB. Each asset is pinned by size and SHA-256. Reproduction runs the frozen predictor in a temporary directory, then reconstructs the reachable proof graph and checks the saved paths. The earlier library contains 313,107 declarations, including **251,931 theorems**. The held-out build contains 61,094 distinct declaration names. No local Lean installation is needed for these commands.

| Ranking | Matches in first 10 | Matches in first 50 |
| --- | ---: | ---: |
| Hybrid, chosen before scoring | 5 | 23 |
| Similar statements | 0 | 0 |
| Neighbor votes | 10 | 45 |
| Global popularity | 10 | 49 |
| Popularity among zeta proofs | 10 | 50 |
| Deterministic hash order | 0 | 1 |
| Hybrid with zeta statements filtered out | 8 | 31 |

**The popularity baseline beat the primary method.** Of the hybrid’s first ten predictions, five matched. All five were routine arithmetic or typeclass facts. This metric rewards widely used infrastructure. It tells us little about discovering the central argument.

Our test measures retrieval against a [pinned Lean community edition](https://github.com/leanprover-community/riemann-hypothesis/tree/6825a87285a4e3f7504c68d78a5963a2c93ed67c). The Riemann and Dirichlet GRH endpoints share the same eligible target set. Treat them as one experiment. We extracted dependencies from the upstream build without independently replaying the proof.

[Clay’s December 23 update](https://www.claymath.org/news/millennium-prize-problems-update-2/) discusses the work of understanding the announced proof. Clay [lists the Riemann Hypothesis as active](sources/README.md#millennium-prize-status). The update announced no prize decision.

## Use the atlas

| Goal | Start here |
| --- | --- |
| Explore the proof without installing tools | Open [docs/index.html](docs/index.html) from the clone |
| Follow an earlier theorem’s dependencies | After fetching, run `python3 -m mathatlas lookup riemannZeta_zero` |
| Test your own ranking | [Blind inputs, schema and scoring](data/README.md#try-another-ranking) |
| Inspect formal proof sources or Millennium statements | [Public source ledger](sources/README.md) and `python3 scripts/sources.py list` |
| Regenerate data from the pinned builds | [Lean extraction guide](extract/README.md) |
| Suggest an experiment or add a source | [Contributing](CONTRIBUTING.md) and [maintenance](docs/maintenance.md) |

This is a research sample. Discovery dates are absent from the predictor, but mathematical choices made by library authors remain visible in the structure. The public edition distributes reference graphs, selected reproducible results and a source ledger. Third-party papers, compiler caches and entire dependency archives stay with their respective providers.

## Contact

- **Research and collaboration** — [research@atemporalresearch.org](mailto:research@atemporalresearch.org)
- **General inquiries** — [contact@atemporalresearch.org](mailto:contact@atemporalresearch.org)

## License and attribution

Research lead · [Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Atemporal Research](https://atemporalresearch.org/)

[Individual mathematical contributions and citation links](CONTRIBUTIONS.md)

Original project code and documentation are available under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for transformations, upstream authors and data terms. Linked upstream projects retain their own licenses.

Use [CITATION.cff](CITATION.cff) to cite the project and credit the upstream proof sources separately. The Cogentic reader and current artwork arrived after the original release.

- For the original benchmark, cite `v0.1.0`.
- For the Cogentic reader, cite the commit shown by `git rev-parse HEAD`.
- For the standalone viewer, cite its exact filename and checksum from the [release notes](https://github.com/mk1over137-source/atemporal-math/releases/tag/v0.1.0).
