# Cancellable petal permutations in Lean

Mohan Kolli (https://orcid.org/0009-0008-0270-2045) · 26 December 2026 · Lean 4.37.1

[Combined theorem](Theorem26.lean) · [Stretched exponential](StretchAiry.lean) · [Bounds for every size](StretchMain.lean) · [Growth](PetalGrowth.lean) · [Recurrence](PetalRecurrence.lean) · [Exact values](PetalValues.lean) · [Elaborated statements and axioms](verification/audit.log)

The number in the name `Theorem26.cancel` comes from an earlier draft. In the paper the counting results are Theorems 1 and 2 and the ambient lower bound is the first inequality of Corollary 5 for the regular star. The [Stretch files](#the-stretched-exponential) prove the constant of Theorem 3 as a limit, and the explicit bounds of Theorem 4 for every size.

## What is proved

`Theorem26.cancel` has no hypotheses. Its count `PetalCyclic.F N` is the cardinality of a subset of all permutations of `Fin N`. Both position and height adjacency are cyclic. Survivors keep their original labels, so `neighbours_iff` tests emptiness of one of the two open arcs in the induced order at each deletion.

For N = 2n+1 the conclusions include the following.

* The nth root of F(N)/n! converges to 27. This concerns the family admitting deletions. The decay rate for all unknots remains open.
* F(N) ≤ N 4ⁿ n! choose(3n,n) ≤ N 27ⁿ n! for all n including zero.
* The signed recurrence is the rational finite sum in the statement with coefficients of integer formal power series. `PetalSeries.geom_inv` verifies the denominator. `PetalRecurrence.last` and `step` isolate the unknown term.
* A uniform permutation has probability at least F(N)/N! of being ambient isotopic to a great circle in the unit three-sphere, using the equally spaced star.

| N | 1 | 3 | 5 | 7 | 9 | 11 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| F(N) | 1 | 6 | 110 | 3,934 | 223,470 | 17,896,406 | 1,871,944,750 |

`PetalValues.values` proves each number by the recurrence. The proof does not import a table as an axiom or call a native evaluator.

## The ambient unknot event

The endpoint is an equality of sets in the unit sphere in Euclidean four-space. In [AmbientSphere](AmbientSphere.lean), `AmbientIsotopic X Y` means that a family of homeomorphisms of the entire sphere starts at the identity and takes X onto Y at time one. Evaluation of the family and evaluation of its inverse are both jointly continuous. The reference great circle is the intersection with the coordinate plane where coordinates 0 and 2 vanish.

For a permutation of size 2n+1 the regular star is drawn in the affine chart with first homogeneous coordinate one. Each strand joins successive tips in star traversal at its own height. The tip step is n+1 modulo 2n+1. Two successive strands meet through a vertical segment at their common tip. The tips lie on the circle of centre (1/2, 0) and radius 1/2. The convention at n=0 is the reference great circle.

1. [AmbientRegular](AmbientRegular.lean) gives the trigonometric coordinates, including the last-to-first spacing. `regular_embedding` proves that every permutation represents the image of an embedded circle. `regular_unknot` needs just a successful cyclic cancellation. `regular_probability` counts the resulting subset of the ambient unknot event.
2. [AmbientRegularStar](AmbientRegularStar.lean) also handles arbitrary strictly increasing real chart parameters. [AmbientRegularDrawing](AmbientRegularDrawing.lean) moves the tips while preserving their order. The elementary motion uses separation by affine cuts and a controlled slide at the incident heights. The integer parameter version agrees with [AmbientOrdinary](AmbientOrdinary.lean).
3. [AmbientDiagram](AmbientDiagram.lean) relates the lifted straight chords and vertical connectors to the join of two systems of rays. [AmbientBend](AmbientBend.lean) opens a page, and [AmbientChord](AmbientChord.lean) straightens the two spokes. [AmbientEmbed](AmbientEmbed.lean) constructs the circle parametrization from arcs and transports the embedding.
4. [AmbientPetal](AmbientPetal.lean) uses the cyclic polygon induction. The charts for empty intervals include wraparound. The face replacements use explicit homogeneous homeomorphisms. [AmbientCollapse](AmbientCollapse.lean) handles a deletion and [AmbientSquare](AmbientSquare.lean) handles the last square. Radial normalization in [AmbientSphere](AmbientSphere.lean) gives the sphere isotopies.
5. `Theorem26.class_bound` and `Theorem26.transport` remain available for the separate triangle-move representation. The ambient probability in `Theorem26.cancel` has no move-invariance, classification or transport hypothesis. There is no claim here that every unknot admits these deletions.

## The stretched exponential

These 23 files use the files on which the count rests. Write N = 2n+1 and x = n^(1/3). `PetalUpper.stageCount 0 1 n` is the sum over nesting stages, a finite sum of products of ballot numbers and factorials.

### The constant

```lean
theorem Stretched.stretched_exponential : ∃ (A : ℝ → ℝ) (a : ℝ), IsAiry A a ∧
    -2.33811 < a ∧ a < -2.3381 ∧
    Tendsto (fun n : ℕ => Real.log ((PetalCyclic.F (2*n+1) : ℝ) / (27^n * n.factorial)) /
      (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 (airyScale * a))
```

Here `airyScale` is 3(3/16)^(1/3), so the limit is −4.0147 rounded to four decimals (`airy_constant_bounds`). `IsAiry A a` says that A is three times continuously differentiable with A″(x) = xA(x), that A vanishes at a, and that A is positive and bounded to the right of a. Mathlib has no Airy function. [StretchAiryZero](StretchAiryZero.lean) proves that such a pair exists (`exists_airy`), that a does not depend on A (`airy_unique`) and that A is unique up to a positive factor (`airy_proportional`, `isAiry_iff`). So A is a multiple of the classical function Ai and a is its largest zero. This identification with the textbook function is not a Lean statement. The same limit holds for the stage sum (`airy_limit_stageCount`) and for the number L(n) of reducible linear words (`airy_limit_words`).

### Bounds for every n

These statements have no hypotheses and hold for every natural number n.

| Statement | Lean | Constants |
|---|---|---|
| Words, cyclic words and the stage sum agree up to a power of N | [`StretchAlt.counts_agree`](StretchAltSharp.lean), sharper in `StretchAlt.words_sharp` | β = 8 log 2/log 1.64 as in the paper, then 6 log 2/log(3/2) = 10.257 |
| Lower bound for the stage sum | [`StretchLower.stageCount_lower_explicit`](StretchLower.lean) | exponent 20 |
| Upper bound for the stage sum | [`StretchUpper.stageCount_two`](StretchUpperTwo.lean) | factor 3e⁶ and exponent 2 |
| Both bounds for F(N) | [`Stretched.count`](StretchMain.lean) | as above |
| The order n^(1/3) of the logarithm | [`Stretched.log_bounds`](StretchMain.lean) | between −21 and −1 for large n |

```lean
theorem Stretched.count (n : ℕ) :
    (2*n+1 : ℝ)^(1 - loss) * (27^n * n.factorial * exp (-20 * (n:ℝ)^((1:ℝ)/3))) ≤ F (2*n+1) ∧
    (F (2*n+1) : ℝ) ≤
      3 * exp 6 * (2*n+1)^2 * 27^n * n.factorial * exp (-2 * (n:ℝ)^((1:ℝ)/3))
```

Here `F` is `PetalCyclic.F`, the count of Theorem26.cancel, and `loss` is 6 log 2/log(3/2).

**On paper only.** The paper states its results for the number of matched words. That this number equals the stage sum is a lemma with a paper proof. No statement about F(N) depends on it. Lean proves the constant as a limit of logarithms. The error term O(log n), the power n^(−7/12) for the stage sum and the multiplicative constant are proved on paper.

**Method.** [StretchLowerWalk](StretchLowerWalk.lean) refines the stage sum to single decisions, a walk of the number v of open slots with the steps −1 and +2 and a penalty that depends on the current stage. For the explicit bounds, [StretchLower](StretchLower.lean) compares it with a test function on a strip of width 6(s+2)^(1/3) after s steps. [StretchUpperStage](StretchUpperStage.lean) turns a one-stage inequality for a potential into a bound for the sum, and [StretchUpperTwo](StretchUpperTwo.lean) gives the potential.

For the constant, [StretchAiryDefs](StretchAiryDefs.lean) defines strict upper and lower solutions of f″ = (x − λ)f on the half line x ≥ 0. [StretchAiryUpper](StretchAiryUpper.lean) proves that an upper solution bounds the walk with the exponent λ, and [StretchAiryLower](StretchAiryLower.lean) proves the lower bound from a lower solution. Each has a file for the single step and one for the walk or the scale. [StretchAirySeries](StretchAirySeries.lean), [StretchAiryODE](StretchAiryODE.lean) and [StretchAiryZero](StretchAiryZero.lean) construct the decaying solution of Airy's equation from power series and enclose its largest zero. [StretchAiryTest](StretchAiryTest.lean) builds upper solutions for every λ < −a and lower solutions for every λ > −a from it, and [StretchAiry](StretchAiry.lean) combines the parts.

The StretchAlt files compare words with the stage sum: [StretchAltAlgebra](StretchAltAlgebra.lean) derives a layer recurrence, [StretchAltGaps](StretchAltGaps.lean) counts the places for a new layer, [StretchAltBad](StretchAltBad.lean) and [StretchAltClean](StretchAltClean.lean) bound the accidental adjacencies, and [StretchAltLayer](StretchAltLayer.lean) and [StretchAltSharp](StretchAltSharp.lean) add one layer at a time.

## Reading the proof

| Files in proof order | Main step |
|---|---|
| PetalCyclic | Successful deletion is invariant under any legal first choice. |
| PetalLinear, PetalTimed, PetalCount | Timed deletions describe the two linear orders. Cutting at one survivor and inserting a final maximum give N L(n) ≤ F(N) ≤ N² L(n). |
| PetalMarks, PetalPattern | Inclusion and exclusion, including the fully marked term, and contraction to the odd runs. |
| PetalSeries, PetalBlocks | Count lengths, orientations and the two choices of roots. Each fixed pair of cuts gives a bijection. |
| PetalRecurrence, PetalValues | Clear the denominators, obtain the power series and integer formulas, and evaluate the latter. |
| PetalUpper, PetalStages | Encode a successful schedule by alternating nesting stages. A recurrence for ternary forests gives the all-size upper bound. |
| PetalRepair, PetalInsert | Bound the loss under conflict repair, reconstruct inserted blocks and prove the count for words with forced layers. |
| PetalLayout, PetalGaps | Encode gaps, pad restrictions and count a balanced subset by weak compositions. |
| PetalRate | Obtain the initial base 16 and pass to the growing layers using Stirling estimates, then take the depth limit. |
| PetalGrowth | Discharge all the finite inputs to the asymptotic proof for the original permutation count. |
| PetalProbability, PetalTriangle, PetalGrid, Theorem26 | Prove the polygonal conclusion and combine the statements. |

## Reproduction

Install Lean using the supplied toolchain file, and use Python 3.11 or newer. In this directory run the following commands with access to the pinned dependencies.

```sh
shasum -a 256 -c verification/SOURCES.sha256
lake exe cache get
python3 -IB verify.py
```

Check the manifest first. The verifier replaces it during the run. The default build uses one worker to limit simultaneous file opens. The checker copies the sources to a fresh directory and uses the local pinned dependency checkouts. It verifies each dependency revision, builds all 71 modules, and replays them with Lean's kernel checker. It checks signatures and axiom dependencies of the source declarations, including private declarations, and runs the default lints and unused-argument linter. The only accepted axioms are propext, Classical.choice and Quot.sound. The checker records the source hashes after all checks pass. Dependency binaries came from a prebuilt cache.

## Origin

The question is due to Even-Zohar, Hass, Linial and Nowik, who asked it at the conference Permutation Patterns 2018. Mohan Kolli directed the work. A review by Anthropic's Claude supplied the value 27 before the argument with forced layers was developed, and later the alternating nesting argument for the explicit upper bound. OpenAI Codex developed the Petal and Ambient files. Claude wrote the Stretch files. Other AI sessions read the statements of the Stretch files before the paper, restated the main theorems from scratch and found no hidden hypothesis. No human specialist has read the statements or the proofs.
