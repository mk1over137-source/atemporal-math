# Sources and modifications

The counts below partition the 645 Lean modules in [lakefile.toml](lakefile.toml) by source. They describe where the code came from. Mathematical influences also cross these boundaries. The nine archived specifications in [versions/02/spec](../versions/02/spec/) duplicate statements for comparison and are outside the 645. See [LICENSE](LICENSE) and [NOTICE](NOTICE) for the companion and the separate notices below for each contribution.

| Source | Modules | Scope |
|---|---:|---|
| Four-neighbours project | 352 | Joint import graph of the two spherical certificates |
| Further adaptation of that project | 1 | [FccShellReduction](FccShellReduction.lean) |
| Sergio Conti, including work by Scott Armstrong and Julia Kempe | 93 | Rigidity and Sobolev imports |
| Dave Goel | 5 | From classified contact stars to layers |
| Marek Wrzos | 2 | Kissing-number reduction |
| Remaining FCC development | 192 | Interfaces, estimates, bridges, assembly and related results |

## Two spherical certificates and the geometric reduction

The [pinned four-neighbours project](https://github.com/bigdog69-lab/open-math-agents/tree/14d5320024ad869589bf68b3d46ccf25826f0949/research/chemistry/four-neighbours-lean) credits @nlhoahiep for the formulation and neighbour definition, @drdedge for the two intermediate statements and [geometric reduction](https://github.com/lefttosolve2/open-math-agents/pull/355617), and @bigdog69-lab with OpenAI Codex for the finite reductions, search and proofs. The [license](third-party/four-neighbours/LICENSE) and [notice](third-party/four-neighbours/NOTICE) are also under [pinned](../pinned/) for the file headers.

[ContactCount](ContactCount.lean) and [CoverAnnulus](CoverAnnulus.lean) give the two estimates. The port omits the upstream final assembly and factors common parts of Counting and Covering into SphereCells. It updates imports and conditionals, preserves definition names through exports, splits proofs, revises documentation and removes resource overrides. The upstream files already include Small1 through Small4 and 324 PieceB modules in groups of 65, 70, 89 and 100. The order of hexadecimal entries in both tables is unchanged. TableSmall now processes four rows per full batch in place of seven. TableB already used four.

The additional bridge adapts [the original GeometricReduction.lean](https://github.com/bigdog69-lab/open-math-agents/blob/14d5320024ad869589bf68b3d46ccf25826f0949/research/chemistry/four-neighbours-lean/sources/GeometricReduction.lean) to Goel's coordinates and gives a gap for all pairs before the classification. The port also includes [GeometricReduction.lean](GeometricReduction.lean). [FccContactEstimate](FccContactEstimate.lean) uses the first estimate, [FccAllStars](FccAllStars.lean) classifies the local stars, and [FccFull](FccFull.lean) uses the second estimate to finish the classification.

## Geometric rigidity

The companion uses the import graph of [FJMAffine](Rigidity/FJMAffine.lean) from [Conti's rigidity library](https://github.com/sergioconti/rigidity/tree/c67183651842cb267e2e4c786532ad6e18a03543). The 93 files comprise 62 under Rigidity, 15 directly under Sobolev and 16 under Sobolev/DeGiorgi. Of the three additional Sobolev files identified in Conti's notice as containing derived code, this subset includes ZeroSetP. The [original provenance report](third-party/conti/PROVENANCE.md) describes Conti's full upstream tree in relation to [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi/tree/4c1b307). The account below covers the further port to Lean 4.37.1.

* Of the 93 files, 58 match the upstream bytes and 35 differ, including eight under DeGiorgi. All 179 import lines agree. Compare the [list of changed paths](../logs/conti-diff.txt) and [per-file hashes and line counts](../logs/rigidity-changes.tsv), which include each added modification notice.
* The port drops an explicit `[NeZero n]` or `[NeZero d]` from 19 theorem or lemma headers and nine definitions or abbreviations. It also drops `[Countable ι]` from `tsum_setLIntegral_cube_le` and adds 54 local `omit` directives for unused section hypotheses. The endpoint file is byte-identical and retains its dimension hypothesis.
* The helper theorems `exists_ae_tendsto_of_eLpNorm_tendsto` and `tendstoInMeasure_of_eLpNorm_tendsto` were removed. The two proofs now use the Mathlib implications directly. Other edits include norm conversions with the required conditions on the exponent, explicit evaluation of continuous linear maps, tactic updates and documentation. The port removes five section-variable linter overrides and five heartbeat overrides.

| Previous identifier | Current identifier |
|---|---|
| `C_gns` | `gnsConstant` |
| `zeroExtend_memW1pWitness_p` | `zeroExtendMemW1pWitnessP` |
| `MemW1pWitness.mul_smooth_bounded_p` | `MemW1pWitness.mulSmoothBoundedP` |
| `MemW1pWitness.of_contDiff_hasCompactSupport` | `MemW1pWitness.ofContDiffHasCompactSupport` |
| `MemW1pWitness.unitBallDilate_largeBall` | `MemW1pWitness.unitBallDilateLargeBall` |
| `MemW1pWitness.rescale_to_unitBall` | `MemW1pWitness.rescaleToUnitBall` |

The FCC bridge [transfers the estimate](FccTransferBall.lean) to the balls and maps used in the proof and derives [rigidityProof](FccWithRigidity.lean). See Conti's [license](third-party/conti/LICENSE), [notice](third-party/conti/NOTICE) and [citation](third-party/conti/CITATION.cff), and Armstrong and Kempe's [license](Sobolev/DeGiorgi/LICENSE), [notice](Sobolev/DeGiorgi/NOTICE) and [citation](Sobolev/DeGiorgi/CITATION.cff).

## Stars, layers and the surface count

The following adaptations select declarations from [Goel's v3 Lean sources](https://github.com/david44hello/paper_3d-steep-lennard-jones-crystallization/tree/88417dd9481d309e49e7894b95a5f721a6781aad/lean/Crystal), change imports and namespace, adjust documentation and formatting, and port the proofs to Lean 4.37.1. Ranges below refer to upstream Lean files relative to `lean/Crystal`.

| Module | Selected lines |
|---|---|
| [FccGoelSites](FccGoelSites.lean) | Defs/All 748–768, Geo/Defs 13–17, Geo/Coordinates 15–65, 72–74, 80–105, 110–117, 142–159 |
| [FccGoelStars](FccGoelStars.lean) | Geo/StarFacts 37–41, 53–55, Geo/Shells 153–154, 48–61, Geo/Types 109–115, 131–135, 139–150 |
| [FccGoelHex](FccGoelHex.lean) | Geo/StarHexagon 13–244 |
| [FccGoelLayer](FccGoelLayer.lean) | Geo/FullLayer 15–313 |
| [FccGoelStack](FccGoelStack.lean) | Geo/AllLayers 13–199 |

[FccRingCompletion](FccRingCompletion.lean) uses Goel's `star_of_hex`. The P38 argument in [FccDiscrete](FccDiscrete.lean) follows the coordinate exits and three projections in Goel's Exposed and Projection files, linked in the [reading guide](README.md). This is an additional mathematical debt beyond the five adaptations. The [upstream terms](third-party/goel/LICENSE) distinguish Lean sources and manuscript. See the [Apache license](third-party/goel/LICENSE-APACHE) and [notice](third-party/goel/NOTICE).

## Kissing bound

[FccKissingBasic](FccKissingBasic.lean) and [FccKissingCore](FccKissingCore.lean) adapt Basic and Musin from [Wrzos's proof](https://github.com/Pendzoncymisio/kissing-number-lean/tree/2e403b0d1afe84f41a90cb77d926bc31666a8972). See the [license](third-party/wrzos/LICENSE) and [line ranges and changes](third-party/wrzos/NOTICE). The six FccCap files use the polynomial majorant and replace the last two cap estimates with moment inequalities and rational interval bounds. [FccKissing](FccKissing.lean) assembles the upper bound and [FccWithKissing](FccWithKissing.lean) applies it. Those eight files are included in the remaining 192.
