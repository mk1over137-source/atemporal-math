# Fourier estimates for four windows

Mohan Kolli (https://orcid.org/0009-0008-0270-2045) · 25 December 2026 · Lean 4.37.1

OpenAI Codex developed the Lean proofs from the section on Fourier decay of the paper. Claude added [FourLarge](FourLarge.lean) and [WindowsLimit](WindowsLimit.lean) on 25 December.

The decay theorem of the paper is not proved here. No tour, petal diagram, grid diagram or knot invariant is defined in this project. The theorems with the exponents 1/22 and 1/6 concern a family φ(n,t) of complex numbers of modulus at most one. They assume that φ(n,t) is a finite average of window expansions with stated exceptional probabilities, or for the diagram models a limit of such averages. The predicates `TourWindows`, `Adjacency.Windows` and `Adjacency.RankExperiment` are conditions on one complex number. Three facts are proved only in the paper. The characteristic function of straight tours satisfies `TourWindows`, that of petal diagrams satisfies `Adjacency.RankExperiment`, and those of petal and grid diagrams are limits of numbers satisfying `Adjacency.Windows`.

## Unconditional calculations

* [FourBase](FourBase.lean) defines a difference of two independent fair bits, a sum of m differences, four independent copies and their product. [FourMoments](FourMoments.lean) and [FourProduct](FourProduct.lean) establish the moment formulas for the finite uniform law, including m = 0.
* [FourChar](FourChar.lean) proves that the complex average is real and nonnegative. [FourBlocks](FourBlocks.lean) factors independent groups even with different signs. [FourPeriod](FourPeriod.lean) reduces the argument to its distance from the integers.
* [FourWidth](FourWidth.lean) chooses the larger of 1 and the integer part of the square root of 1/(256u). [FourGap](FourGap.lean) proves an explicit gap of 1/268435456 for 0 < u ≤ 1/2. The proof uses a global quartic majorant for cosine and a separate one-step bound.
* [FourFailure](FourFailure.lean) bounds the probability that at least half of g independent records fail by (11/16)^g when each record fails with probability at most 1/8. The records may use different tests.

## Applying the estimates

[FourExpansion](FourExpansion.lean) specifies a sum of signed products of four window weights and a finite remainder. Each term of the remainder must ignore at least one window. The mixed difference eliminates the entire remainder. [FourDecay](FourDecay.lean) uses the finite Cauchy–Schwarz argument to give the bound exp(−g/4294967296) away from resonance with the chosen window size. [FourAverage](FourAverage.lean) permits an exceptional set and adds its expected cost.

[FourTour](FourTour.lean) derives the exponent 1/22 in `FourWalk.tour_decay` for a finite experiment admitting the specified expansion and exceptional cost. It requires positive group count and positive distance of t from the integers. [FourIndependent](FourIndependent.lean) derives the exponent 1/6 at positive distance of bt from the integers, given independent finite records, the per-group failure bound and the expansion when a strict majority succeed. The number of retained groups must be at least half of the prescribed count.

These results still require constructions of the underlying random experiments and their window decompositions. The petal case b = 16 also needs control near multiples of 1/16. The next part handles the analytic estimate.

## Adjacent ranks

[AdjacentExpansion](AdjacentExpansion.lean) allows arbitrary terms supported on only one swap group. [AdjacentRank](AdjacentRank.lean) requires an upper triangular bilinear part with diagonal entries ±1. Above the diagonal the coefficients can be arbitrary. [AdjacentQuad](AdjacentQuad.lean) averages out one group of differences. [AdjacentTriangle](AdjacentTriangle.lean) eliminates the remaining differences from last to first. [AdjacentPhase](AdjacentPhase.lean) proves the uniform bound for each shifted factor.

[AdjacentEstimate](AdjacentEstimate.lean) gives the bound at the original frequency assuming two exact representations of the **same** complex number. The first needs a linear number of adjacent-rank swaps outside an exponentially small exceptional event. The other needs the four-window representation only away from the exact resonances. The finite models, their conditioning maps and the probability of successful geometric trials remain to be constructed. The project consequently does not establish the unconditional decay theorem for the three knot models.

## All sizes and frequencies

Write ‖t‖ for the distance from t to the integers. [FourLarge](FourLarge.lean) contains the version for straight tours that fits the paper. `FourWalk.all_tours_large` assumes the four-window representation only when n²‖t‖ is at least a threshold Z, and it gives the bound C exp(−d (n²‖t‖)^(1/22)) for all n and t. The constants depend only on Z and on the constant c in the exceptional probability. They do not depend on the family φ, so they are uniform over embeddings.

[FourComplete](FourComplete.lean) contains the earlier version `FourWalk.all_tours`. It assumes the representation for all large n as soon as n²‖t‖ is at least one. The construction in the paper does not give this, since it needs n²‖t‖ above a large absolute constant. Do not cite `all_tours` for the paper. The file also proves `all_grids` and `all_petals` for all sizes and all real frequencies under the stated hypotheses for large sizes. There no representation is needed while b₀ (n²‖t‖)^(1/6) is below one, and the paper takes b₀ small. In these theorems the constants are stated after the family φ. The uniform forms are `FourWalk.independent_diagrams` and `Adjacency.petal_estimate`. Each law must have modulus at most one. No experiment is required at a frequency with zero groups. In the petal model the two conditions use the group counts at the original frequency and at sixteen times that frequency, respectively.

## Continuous records

The hypotheses above ask for averages over finite sets. The paper uses independent continuous records for petal and grid diagrams, so their characteristic functions are only limits of such averages: round the records to a fine grid, break ties by position, and let the mesh tend to zero. [WindowsLimit](WindowsLimit.lean) proves the estimates for limits. Use `Adjacency.limit_estimate` for grid diagrams and `Adjacency.petal_limit` for petal diagrams. That the characteristic functions of the two models are such limits is a paper step.

## Reproduction

The four supporting modules TrigapFactor, ShuffleCSLaw, ShuffleCSStep and ShuffleCS are unchanged copies from the spatial project. The supplied driver checks an independent build of this directory with the pinned dependencies, joint kernel replay, declaration audits and two lint passes per module. From this directory run

```sh
shasum -a 256 -c verification/SOURCES.sha256
lake exe cache get
python3 -IB verify.py
```

## Origin

Mohan Kolli directed the work. OpenAI Codex developed the files. Anthropic's Claude compared the statements with the paper and wrote FourLarge and WindowsLimit, because the paper does not give the hypothesis of `all_tours` as stated. No human specialist has read the statements or the proofs.
