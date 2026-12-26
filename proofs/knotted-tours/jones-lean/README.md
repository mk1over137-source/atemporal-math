# The conditional Jones bound in Lean

Lean proofs of 24 December 2026. Mohan Kolli, [ORCID](https://orcid.org/0009-0008-0270-2045). OpenAI Codex wrote and checked the formalization. No specialist has read the proofs.

No knot and no Jones polynomial is defined in this project. The theorem below concerns a finite experiment with the listed data. That the data exist for the knots of the paper is proved only there, in Section 15.

## Start here

[Greedy search and theorem](JonesSearch.lean) · [General bound](JonesBounds.lean) · [Elaborated statements](verification/audit.log) · [Checksums](verification/SOURCES.sha256)

`JonesBounds.prescribed_of_scores` is a theorem about a finite uniform experiment. A sample has an integer vector X indexed by orders 2 through M. Put L = log n, M = floor(L/20000), R = floor(n^(1/20)), q = 2^floor(log₂(n)/200) and H = floor(q / 2^(24M+1)). Assume L ≥ 80000. For every nonzero integer vector a with |aᵢ| < H, supply the data in `JonesBounds.ScoreSelection` below. Then every event E forcing X to equal a given vector modulo q has

    |E| / |Ω| ≤ exp(−(log n)² / 20000000).

In the application Ω is the set of vertex permutations, and X is the vector of coefficients of V(1+x). A prescribed polynomial, hence a prescribed knot type, fixes those coefficients. Lean uses total division even on an empty sample space. Only nonempty experiments have the probability interpretation.

## What must be supplied for an actual knot

1. **Order and encoding.** Pick an active coordinate ℓ and set m = ℓ+2, using zero-based indexing. The paper uses the highest active order. Give a bijection from a finite base of size B times 4m−2 vectors of R bits to Ω times a nonempty finite auxiliary set. For a nonempty experiment this forces B > 0. The first output is the randomized tour. The second can retain all original randomizing bits. Undoing the order and swap operations and recomputing the chosen sites gives the inverse on paper. Even after a failed search one site in each window must be designated.
2. **Integer scores and reorderings.** Supply one integer table Q(b,i,t) of trial scores on base outcomes b. Stage i = mr+j tries the next pair in row r, with 0 ≤ r < R and 0 ≤ j < m. The number of trials per stage, called T in the Lean search, is floor(floor(n/(8mR))/2). In the paper the candidate is the next partial response multiplied by the preceding determinant, with the Schur correction on the last step. Values at unreachable stages are immaterial. For each stage and trial, supply a list of permutations of the base indexed by ordered eight-tuples from S = 12(2m+R)+24 positions. Each permutation must preserve the condition of still waiting at this trial and the incoming score c on that set.
3. **Minor identity.** On each waiting input supply integer matrices L and E with odd det L and zero det E. For each entry specify nine indices from the permutation list. The sum of the nine values Q(σb,i,t) must equal 16 times the corresponding entry of cL+E. The knot application uses the triangle rank theorem, two expansions in quadruples and the rank bound for the error matrix.
4. **Two identities for the same C.** For every outcome completing the search give a matrix C with determinant equal to the final output of the search. For this C, give the exact mixed difference of the real angle, including 2π/q, as the row sum with C applied to the first bit difference and products of the other 4m−3 differences. This uses the Schur determinant formula, the Jones skein calculation, vanishing at higher orders and cancellation of transversals that mix groups.
5. **Event.** Give the implication that membership of E fixes the stated congruences. The knot interpretation, construction of the score table, reorderings, bijection and identities above are paper arguments. Lean defines neither knots nor the Jones polynomial here. No bound on a Fourier coefficient is an input.

## What the search checks

[The recurrence](JonesSearch.lean) starts with output one. At the start of a row it multiplies the previous output by the signed star coefficient (−1)^m 3·2^(2m−3). Otherwise the previous output is the incoming score c. When c has exact two-adic valuation v, the first trial t in the budget for which 2^(v+5) does not divide Q(b,i,t) supplies the new output. Exhaustion gives output zero. The code derives nonzero input at every reached stage, constructs the waiting sets, covers failures by their first exhausted stage and reads the accepted path from the same Q used for the minor sums. The final determinant identity with C remains an input.

The earlier theorem [`prescribed_le`](JonesBounds.lean) remains available under `Selection`. The following equivalences explain why its abstract witnesses do not by themselves certify an actual selection.

- [`minor_iff_switches`](JonesSampling.lean) proves that `MinorTrials` is equivalent to `Switches`, which asks for a successful listed reordering at every live input, with nested sets and coverage of failure. One can encode any such switch with a one-by-one minor and a single nonzero candidate.
- [`path_iff_bound`](JonesPath.lean) proves for m ≥ 2 and R ≥ 1 that `PathCertificate m R D` is equivalent to nondivisibility of D by 2^((6m−3)R+1). The proof of the converse uses abstract powers of two. The exact Lean expression also covers m = 1 by using truncated subtraction in the star exponent.

Those separate witnesses need not come from one table. In the new theorem, [`selection_of_scores`](JonesSearch.lean) constructs both witnesses from the supplied score data. The score table, trial permutations and minors are existential inputs. Each trial permutation must preserve the waiting condition and incoming score on waiting outcomes. The code derives a successful reordering from the nine-score identity. It does not check whether a table comes from an embedding or its entries are scores of the chosen blocks. Those identifications, including the final determinant and mixed difference, are paper arguments.

## What is proved

| Source | Verified conclusion |
|---|---|
| [JonesSurvive](JonesSurvive.lean) | Parity and a singular correction force a candidate with loss at most four. |
| [JonesTrials](JonesTrials.lean), [JonesSampling](JonesSampling.lean) | Uniform averaging follows from the bijection. Counting inverse images of successful switches gives the contraction 1−S⁻⁸. |
| [JonesWindows](JonesWindows.lean) | All stages together fail with probability at most exp(−n^(1/3))/2. A weaker exponent 1/40 is enough for the main proof. |
| [JonesPath](JonesPath.lean) | For m ≥ 2 propagation along all rows gives valuation at most (6m−3)R. The fibre proof uses the rounded bound 6mR. |
| [JonesOrder](JonesOrder.lean) | Repeated Cauchy–Schwarz and averaging the independent differences give the product of cosine factors. |
| [JonesDyadic](JonesDyadic.lean) | A binary basis lift bounds the size of a fibre and the number of inputs with sparse output. |
| [JonesDecay](JonesDecay.lean), [JonesCost](JonesCost.lean) | A short multiplier preserves detectable residues. The cosine gap, sparse count and all repeated roots give conditional error at most exp(−n^(1/40))/2. |
| [JonesFejer](JonesFejer.lean) | A finite squared character average majorizes a congruence event, with the stated dimension, width and exponent estimates. |
| [JonesBounds](JonesBounds.lean) | Combines these results, including the error from bad outcomes, to prove the bound for every prescribed residue event. |
| [JonesSearch](JonesSearch.lean) | Derives the bound from the single score table, the finite encoding and the stated identities. |

## Replay

Use the pinned [Lean 4.37.1](lean-toolchain) and [Mathlib 58f6e1ab](lake-manifest.json), with elan, Git and Python 3.11 or later. Populate dependencies using the committed manifest, then run from this directory.

```sh
shasum -a 256 -c verification/SOURCES.sha256
lake exe cache get
python3 -IB verify.py
```

The verifier checks the dependency revisions, copies the sources into a fresh project using the existing dependency cache, builds all modules, replays them in the kernel and checks declarations, including private helpers. It rejects warnings, missing targets and axioms outside propext, Classical.choice and Quot.sound. It runs both the default Mathlib lint and the unused-argument lint. The verifier replaces its logs on each run.

[Toolchain](verification/toolchain.log) · [Build](verification/build.log) · [Replay](verification/kernel.log) · [Axioms](verification/audit.log) · [Lint](verification/lint.log)
