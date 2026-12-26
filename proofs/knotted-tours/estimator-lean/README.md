# Cutoff density estimates in Lean

Mohan Kolli (https://orcid.org/0009-0008-0270-2045) · 24 December 2026 · Lean 4.37.1

OpenAI Codex developed these proofs for the paper.

## Main implication

[DensityEstimate.density_rate](EstimatorFinal.lean) concerns N positive independent samples of a real law μ. The target law ν is the distribution of a square-integrable variable X. A positive integer M specifies the time resolution. B ≥ 1 is the Fourier cutoff. H bounds the sum of the fourth powers of the replacement scales. The conclusion bounds the expected uniform error, the expected absolute error at zero and the expected absolute error of the peak height by

    rateConstant C c K (2T² + U) · (B³/M + B⁵ H + B/√N + exp(−(c/2) B^(1/6))).

The [constant](EstimatorRate.lean) depends only on the decay constants C and c, moment bound K and traces T and U. Angular frequency t equals 2πs. The cutoff estimator is the complex average of the N integrals in the paper. The two scalar conclusions use its real part. Taking real parts can only reduce the error against a real target.

The proof requires the following inputs.

* The variance of X and the variance of its conditional expectation on the selected sub-σ-algebra have the stated full and time-only formulas for the same trace parameters T and U.
* For each frequency in the band there is a [replacement](BlockReplacement.lean) from that conditional law to μ. This means a convergent sequence of finite comparisons with a common expected leading polynomial on both sides at each step, a uniform fourth and second moment bound K, and total fourth power at most H.
* The target characteristic function in cycles per unit is bounded by C exp(−c |s|^(1/6)) on the real line.

For the intended application H is bounded in terms of the fourth trace discarded beyond the cutoff. The rates R⁻³ and R⁻³ log R of that trace are not part of `density_rate`. [EstimatorTrace](EstimatorTrace.lean) proves bounds for the bare sums, and no other file imports it. Constructing the Brownian kernels, proving the covariance and conditional projection formulas for those kernels, obtaining the matching moments and limits in the replacement procedure, and proving the model decay are steps of the paper. They are not done in Lean. No simulated density or maximum is certified.

## Verified ingredients

* [EmpiricalMean](EmpiricalMean.lean) bounds the expected absolute error of a complex empirical mean of modulus-bounded observations by 1/√N. The proof applies the product variance formula to both real coordinates. [EmpiricalFourier](EmpiricalFourier.lean) proves the exact frequency representation, measurability and integrability of the supremum. [DensityEstimate](DensityEstimate.lean) integrates the empirical error by Fubini to give 2B/√N. [EstimatorPeak](EstimatorPeak.lean) handles the peak without assuming a maximizer.
* [EstimatorTail](EstimatorTail.lean) integrates the omitted Fourier tail. [ProjectionBias](ProjectionBias.lean) proves that the error in the characteristic function is at most t²/2 times the squared projection error, with cancellation from conditional expectation.
* [BlockTaylor](BlockTaylor.lean) bounds the complex Taylor remainder after a sign flip. [BlockInput](BlockInput.lean) constructs a block comparison from a symmetric joint law and moment bounds. [BlockReplacement](BlockReplacement.lean) sums the errors and passes to the limit. [EstimatorResult](EstimatorResult.lean) combines the results with a given mean squared projection error.
* [TimeVariance](TimeVariance.lean) proves the projection error identity by total variance and a time loss bound (2T²+U)/M from the stated variances. [BinAverage](BinAverage.lean) evaluates the ordered bin pairs including the diagonal. [EstimatorFinal](EstimatorFinal.lean) checks the five multiplicity contributions against the variance polynomial. [EstimatorTrace](EstimatorTrace.lean) gives upper bounds 2/R³ and 6(1+log R)/R³ for the positive-index fourth-power tails, before the model scaling and multiplicities.
* [LatticeLimit](LatticeLimit.lean) and [LatticeDensity](LatticeDensity.lean) are unchanged copies from the spatial project for an independent build. They supply the integrable envelope and the density identified by Fourier inversion.

## Reproduction

With Python 3.11 or newer and the pinned toolchain, from this directory run

```sh
shasum -a 256 -c verification/SOURCES.sha256
lake exe cache get
python3 -IB verify.py
```

The verifier checks the package checkout revisions, builds fresh project outputs with cached dependencies, replays the modules jointly in Lean's kernel and checks the axioms of the individual source declarations. It runs both Mathlib lint checks on each module.

## Origin

Mohan Kolli directed the work. OpenAI Codex developed the files. No human specialist has read the statements or the proofs.
