# Cogentic proof collection · 18 December 2026

Explore eight manuscripts from the [Google Research announcement](https://research.google/blog/mathematical-proof-discovery-with-gemini/) and the accompanying [methods paper](https://arxiv.org/abs/2609.40324v2). Start with one of the papers below or use the offline reader to follow 64 selected proof steps to their physical PDF pages.

| Result ID and full manuscript | Scope | Formal evidence in this snapshot |
| --- | --- | --- |
| [five-torsion](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/cohen_lenstra/average_5_torsion.pdf) | Mean size of the 5-torsion subgroup for imaginary quadratic fields | [Lean archive](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/cohen_lenstra/cohen_lenstra_5_torsion.tar.gz) · Main asymptotic. The global class field theory correspondence in the corollary remains outside this formalization. |
| [three-torsion](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/cohen_lenstra/second_moment_3_torsion.pdf) | Second moment bound for real and imaginary quadratic fields | [Lean archive](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/cohen_lenstra/cohen_lenstra_3_torsion_second_moment.tar.gz) · Imaginary quadratic bound only |
| [erdos-hajnal](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/FutureMath/Erdos-Hajnal/Erdos_Hajnal.pdf) | All paths, complements and several other families | [Lean project](https://github.com/google-deepmind/superhuman/tree/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/FutureMath/Erdos-Hajnal) · See [Nguyen’s earlier proof](https://arxiv.org/abs/2610.24887) for paths |
| [nash](https://github.com/google-research/google-research/blob/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers/bimatrix_nash_equilibrium/paper.pdf) | Regret at most 1/5 in rational bimatrix games | Lean companion announced |
| [edge-reconstruction](https://github.com/google-research/google-research/blob/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers/edge_reconstruction/paper.pdf) | Graphs on n ≥ 4 vertices with at least 1000n edges | Lean companion announced |
| [fictitious-play](https://github.com/google-research/google-research/blob/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers/fictitious_play_convergence/Fictitious_Play_Convergence.pdf) | Slow convergence in a family of games with fixed tie-breaking | Paper · [Concurrent work](https://arxiv.org/abs/2610.08768) |
| [log-rank](https://github.com/google-research/google-research/blob/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers/logrank_conjecture/paper.pdf) | Communication complexity bound with exponent below 1/2 | Lean companion announced |
| [sample-compression](https://arxiv.org/abs/2611.25011v1) | Near-quadratic compression for binary VC classes | Paper · [Google edition](https://github.com/google-research/google-research/blob/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers/vc_sample_compression/Near_Quadratic_Sample_Compression.pdf) |

The announcement's three results on integer factoring and discrete logarithms have bibliographic entries only. Their proof files and dependencies are excluded. The counts above cover eight distinct mathematical manuscripts. The second edition of the compression paper and the methods paper are counted separately in the download.

## Read the papers offline

The offline reader requires all 69 files (about 100 MiB). From the repository root with Python 3.11 or newer, run

```sh
python3 -m mathatlas.cogentic fetch all
python3 -m mathatlas.cogentic reader
```

Open the printed path, `.cache/cogentic/index.html`. The reader works offline with the adjacent downloads. It links selected proof steps to pages in the eight primary papers, which span 481 pages. Most PDF viewers support page links. Otherwise use the physical page number.

To read just one paper, run `python3 -m mathatlas.cogentic fetch nash`. Replace `nash` with any result ID or `methods` for the methods paper. Open the PDF directly using the path printed by `fetch`. Each result includes its available Lean sources and libraries. To build the reader later, run both commands above.

Only `fetch` contacts the network. It checks each file’s size and SHA-256 before placing it in the cache, refuses redirects and leaves existing files intact. Nothing from a proof project is executed.

## Inspect the evidence

```sh
python3 -m mathatlas.cogentic list
python3 -m mathatlas.cogentic show edge-reconstruction
python3 -m mathatlas.cogentic imports three-torsion
python3 -m mathatlas.cogentic imports erdos-hajnal ErdosHajnal.Proof
python3 -m mathatlas.cogentic verify
```

- [Collection](collection.json) gives authors or credited system, versions, result boundaries and eight selected dependencies per manuscript. Each entry points from a result to an ingredient, with a page and the role it plays. These are AI-assisted readings of the manuscripts. The maps are selective and have no independent referee assessment.
- [Paper index](references.json) locates printed result labels, bibliography entries and citation numbers. These are automated text matches. A mention can be background, a definition or a proof step. Formula layout can produce omissions and false matches.
- [Source graphs](graphs/) cover 4,837 Lean source files and 63,328 internal import edges. Every module has a source digest and an import list. The entry points, lines and reverse lookup by module distinguish comparator challenges from solutions. The nine detected placeholder tokens occur in the two challenge files. The graphs measure module imports. They do not establish which lemmas the kernel used. No independent kernel replay was performed here.
- [File ledger](files.json) pins the papers, original project artifacts, attribution records and 18 library archives. Both torsion projects use the same Mathlib revision. For 5-torsion the package file supplies only Mathlib. For 3-torsion the manifest omits LeanSearchClient. We include the additional pins from Mathlib’s own manifest. The 3-torsion toolchain specifies Lean 4.33.0 and its Mathlib specifies 4.33.1. We preserve the upstream versions. A successful local build remains unconfirmed.

The Erdős–Hajnal paper illustrates why the evidence types matter. Page 30 calls the four-vertex path a cograph, which conflicts with the definition on page 7. The five-vertex case already suffices for that step by induced containment. The [Lean induction](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/FutureMath/Erdos-Hajnal/ErdosHajnal/UniversalTerminalPathAndAllPaths.lean#L2357-L2358) uses a [different base case](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/FutureMath/Erdos-Hajnal/ErdosHajnal/P9BaselineProof.lean#L837-L839).

## Reproduce and maintain

`verify` checks the ledger, graph digests and any cached files. After `fetch all`, run `python3 -m mathatlas.cogentic verify --complete` to require all downloads, rebuild each static graph and compare package pins against Mathlib’s manifest. Add `--references` to reproduce PDF locations with Poppler’s `pdftotext`. Text extraction can vary with the Poppler version. Review differences before updating a snapshot. Keep later editions separate from the frozen Riemann study.

The pinned [Google Research](https://github.com/google-research/google-research/tree/49a903f099d140bc4793760b115ded6cc2845e2b/cogentic_research_papers) and [Google DeepMind](https://github.com/google-deepmind/superhuman/tree/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9) repositories supply the papers and software. See each record’s attribution file for contributor credits and terms. The source code, manuscripts and library archives remain with their providers. Google’s applicable terms include Apache 2.0 and CC BY 4.0. The arXiv editions retain the terms shown on their version pages.
