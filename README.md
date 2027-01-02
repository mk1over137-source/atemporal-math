# Sharp asymptotics for the free-energy gap in the circular log gas

**Lean 4 proof, version 1.0.0** · [Article](https://hexagonmath.org/2701.01035v1) · [Statement](Challenge.lean) · [Proof imports](Solution.lean) · [Citation](CITATION.cff)

[Mohan Kolli](https://orcid.org/0009-0008-0270-2045) · [Atemporal Research](https://atemporalresearch.org/)

Fix the number of labelled particles on the circle. Impose a lower bound $t$ on joint relative entropy, and require the summed one-body density to have zero first moment. How far below the first splitting threshold can the free-energy deficit lie? Both the intensity and the dependence between particles can vary.

The answer changes at inverse temperature one. The theorem computes the leading coefficient and gives a single equivalent that remains accurate across the transition.

## Reading the statement

The Haar measure has mass $2\pi$. Write $n$ for the actual count and $\gamma=\beta/2$ for half the inverse temperature. In the Lean statements, $N$ is a ceiling on $n$. The set [`gaps`](Thermal/RateStatement.lean) contains **strictly positive** differences between the splitting threshold and the deficit. Its supremum is the quantity denoted by $R$ in the paper. Attainment and permutation symmetry are not assumptions.

[`leading_term`](Thermal/LeadingMain.lean) has three clauses in the namespace `Thermal.Stability.Rate.Leading`. The [formulas](Thermal/LeadingDefs.lean) give every factor explicitly.

| Clause | Quantifiers | Conclusion |
| --- | --- | --- |
| `compactLimit` | $2\le n\le N$ and $\gamma\in[a,b]\subset(0,1)$ | For each relative tolerance one onset works for the whole range. The gap set is then nonempty and bounded, and the prediction is positive. |
| `fixedLimit` | $n\ge2$ and $0<\gamma<1$ fixed | Dividing by the corresponding scale below gives a positive limit, `leading n γ`. |
| `movingLimit` | $n$ fixed, $t\to\infty$ and $\gamma\to 1/2$ along sequences | The ratio to `window n γ t` tends to one. There is no rate restriction on the approach to the transition. |

At fixed parameters, the three scales in Lean are

$$
\begin{cases}
  e^{-\beta t/2} & 0<\beta<1,\\
  (1+t)e^{-t/2} & \beta=1,\\
  e^{-t/2} & 1<\beta<2.
\end{cases}
$$

The middle scale is equivalent to $t e^{-t/2}$ in the article. The two-particle critical coefficient is $1/(2\pi^{3/2})$. When the temperature varies, the formula uses the entropy offset at the current value of $\beta$.

## Where uniformity fails

A common multiple of the three scales and a common onset of relative accuracy for the matched formula are different requirements. The six companion theorems keep their quantifiers separate.

| Theorem | What it rules out |
| --- | --- |
| [`count_ceiling`](Thermal/LeadingCount.lean) | Fix γ and the cutoff first. All sufficiently large counts violate the proposed relative accuracy. |
| [`small_temperature_parameter`](Thermal/LeadingSmall.lean) | The path β = t⁻² violates the equivalent by a positive relative amount. |
| [`count_obstruction`](Thermal/LeadingLower.lean) | Even an onset depending on the count cannot rescue a common upper multiple of the original scale. |
| [`critical_obstruction`](Thermal/LeadingCritical.lean) | Any proposed upper multiple fails arbitrarily late at each sufficiently close off-critical parameter. |
| [`no_common_upper`](Thermal/LeadingCommon.lean) | A single arbitrarily late cutoff works on a punctured neighbourhood of the transition. |
| [`no_common_lower`](Thermal/LeadingEndpoint.lean) | For any positive lower multiple and any fixed cutoff, the lower estimate eventually fails as β increases to two. |

## From the law to the proof

The [admissible data](Thermal/StabCircleData.lean) use a joint probability density on labelled configurations and a summed marginal of mass $n$. The [entropy and deficit](Thermal/StabDefs.lean) are written as integrals. The [upper estimate](Thermal/LeadingUpper.lean) controls each admissible law. The [lower estimate](Thermal/LeadingLower.lean) constructs trials. [Width transfer](Thermal/LeadingTransfer.lean) passes to the entropy cutoff before [the fixed](Thermal/LeadingFixed.lean) and [moving](Thermal/LeadingMoving.lean) limits are extracted.

The formal argument and the article establish the same leading equivalent. They use different entropy estimates and adjust the upper-temperature trial differently. This software does not verify every line of the article, identify its particular trial laws or cover its example without centring. The [formalization record](formalization.yaml) specifies the scope and provenance.

## Reproduce

Start from [the versioned tree](https://github.com/mk1over137-source/atemporal-math/tree/log-gas-gap-v1.0.0) or its source archive. Use [Elan](https://github.com/leanprover/elan) to select Lean 4.37.1. The [manifest](lake-manifest.json) pins Mathlib to [58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and its dependencies. Run these commands from this directory.

```sh
unset LEAN_VERIFY_CACHE LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
lake exe cache get
lake build
```

The default build includes `Solution`, 27 examples in [LeadingChecks.lean](LeadingChecks.lean), five in [Boundary.lean](Boundary.lean) and the [order theorem](Thermal/RateEntropyLaw.lean). To perform an isolated rebuild, replay each local proof module by name and run the type, axiom and lint checks, supply a new directory outside the source tree. This step requires Python 3.11 or later, Git and the dependency checkouts populated above.

```sh
python3 -IB verify.py ../log-gas-audit --jobs 2
```

The script checks [SHA256SUMS](SHA256SUMS), builds into fresh output and writes a log per module. It checks the twelve endpoint types and axiom reports, verifies the named declarations and fields, and compares the printed statement types and supporting definitions in separate environments. Both copies give the witness of `Nat.AtLeastTwo 2` the same name so that Lean elaborates the real numeral 2 identically across files. The script requires all 41 type displays and the 34 supporting declarations to agree verbatim. It then uses the pinned `leanexport` and the Lake library to compare the original exported declarations and check the seven proofs’ axioms. This local test uses trusted inputs and leaves the exports in the audit directory. The diagnostic copies add Mathlib's lint commands. The accepted proof axioms are `propext`, `Classical.choice` and `Quot.sound`. To stop launching work, create a file named `STOP` inside the audit directory. For a fresh run choose another directory.

[Challenge.lean](Challenge.lean) is a standalone specification for [Comparator](https://github.com/leanprover/comparator). It imports Mathlib alone and has seven intentional `sorry` markers for the seven statements in [comparator.json](comparator.json). It is outside the default proof build. [Solution.lean](Solution.lean) imports their completed proofs and never imports the specification. Local diagnostics do not replace Comparator or independent mathematical review.

## Attribution and citation

Mohan Kolli directed the work. OpenAI Codex developed the extension, its proofs, the module conversion and the verification scripts. This project adapts 151 modules from the [earlier software](https://doi.org/10.5281/zenodo.25693577) developed with Anthropic Claude and OpenAI Codex. Google Gemini supplied AI critiques of an earlier draft. No human specialist review or endorsement is claimed.

**Preferred software citation**

Mohan Kolli (2027). *Sharp asymptotics for the free-energy gap in the circular log gas: Lean 4 formalization*. Version 1.0.0. [Atemporal Math](https://github.com/mk1over137-source/atemporal-math/tree/log-gas-gap-v1.0.0). [ORCID](https://orcid.org/0009-0008-0270-2045).

**Article**

Mohan Kolli (2027). *Sharp asymptotics for the free-energy gap in the circular log gas*. [Hexagon 2701.01035v1](https://hexagonmath.org/2701.01035v1). See the record for the contributor and human-understanding declarations.

The [Apache License 2.0](LICENSE) covers this software. The article is distributed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) for earlier work and credits.
